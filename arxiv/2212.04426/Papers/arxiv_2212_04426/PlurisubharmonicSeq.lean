module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramanpreet Kaur, "Baker Domain for a
   transcendental skew-product", arXiv:2212.04426, https://arxiv.org/abs/2212.04426. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04426.BakerDomain
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Auxiliary Sequence $u_n$, Lemma 2, and Non-Plurisubharmonicity Counterexample

This module defines the auxiliary functions
$$u_{\mathrm{base}}(z, w) = -\frac{\mathrm{Re}\,w - \mathrm{Re}\,z}{|w| + |z|} - 1, \qquad
u_n(p) = u_{\mathrm{base}}(F^n(p))$$
from Ramanpreet Kaur, *Baker domain for a transcendental skew-product* (`arXiv:2212.04426v2`,
Section 2, lines 125--141), proves the uniform bounds $-2 \le u_n \le 0$ and Lemma 2 (`\label{l2}`)
on $A = \bigcup_{n \in \mathbb{N}} F^{-n}(L)$, and proves that $u_n$ fails to be plurisubharmonic
on $L$ and on $U$ for every $n \in \mathbb{N}$, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04426.uBase`, `Papers.arxiv_2212_04426.uIter`: the auxiliary potential
  $u_{\mathrm{base}}$ and its pullbacks $u_n = u_{\mathrm{base}} \circ F^n$.
* `Papers.arxiv_2212_04426.neg_two_le_uBase`, `Papers.arxiv_2212_04426.uBase_nonpos`,
  `Papers.arxiv_2212_04426.neg_two_le_uIter`, `Papers.arxiv_2212_04426.uIter_nonpos`,
  `Papers.arxiv_2212_04426.limsup_uIter_le_zero`,
  `Papers.arxiv_2212_04426.neg_two_le_limsup_uIter`: uniform bounds on $u_n$ and its $\limsup$.
* `Papers.arxiv_2212_04426.eventually_uIter_lt_neg_one_of_mem_absorbingUnion`,
  `Papers.arxiv_2212_04426.limsup_uIter_le_neg_one_of_mem_absorbingUnion`,
  `Papers.arxiv_2212_04426.limsup_uIter_eq_neg_one_of_mem_absorbingUnion`,
  `Papers.arxiv_2212_04426.exists_finset_subset_preimage_invariantSlice_of_isCompact`,
  `Papers.arxiv_2212_04426.limsup_uIter_le_neg_one_on_isCompact`: Lemma 2 and
  exact limit $-1$ on the absorbing union $A$.
* `Papers.arxiv_2212_04426.not_isPlurisubharmonicOn_uIter_invariantSet`,
  `Papers.arxiv_2212_04426.not_isPlurisubharmonicOn_uIter`: counterexample showing $u_n$ is not
  plurisubharmonic on $L$ or on $U$ for any $n \in \mathbb{N}$.

## Source correspondence

* `main.tex`, Section 2, lines 125--141 (definition of $u_n$, upper
  bound $\limsup_{n\to\infty} u_n \le 0$, and Lemma 2).

## Formalization notes

* In `arXiv:2212.04426v2`, Section 2, lines 125--127 state that the functions $u_n : U \to
  \mathbb{R}$ given by $u_n(z_0, w_0) = -(\mathrm{Re}\,w_n - \mathrm{Re}\,z_n) / (|w_n| + |z_n|)
  - 1$ are plurisubharmonic on $U$. Along the complex slice $\zeta \mapsto (2 + \zeta, 4)$ in
  $L \subseteq U$, the second coordinate $W_n = \mathrm{skewSnd}^n(4) \in (1, \infty)$ is constant
  in $\zeta$, while the first coordinate $Z_n(\zeta)$ satisfies $Z_n(0) = X_n \in [2, W_n)$ with
  $W_n \le 2 X_n$ and $Z_n'(0) > 0$. Evaluating the Levi diagonal gives
  $\mathcal{L}(u_n(2 + \cdot, 4))(0; 1) = |Z_n'(0)|^2 (W_n^2 - X_n^2 - 4 W_n X_n) /
  (4 X_n (W_n + X_n)^3) < 0$, so $u_n$ is not plurisubharmonic on $L$ or on $U$ for any
  $n \in \mathbb{N}$ (`not_isPlurisubharmonicOn_uIter_invariantSet`,
  `not_isPlurisubharmonicOn_uIter`).
-/

public section
noncomputable section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2212_04426

/-! ### Base Potential $u_{\mathrm{base}}$ and Iterates $u_n$ -/

/-- The base auxiliary function
$u_{\mathrm{base}}(z, w) = -(\mathrm{Re}\,w - \mathrm{Re}\,z) / (\|w\| + \|z\|) - 1$. -/
def uBase (p : ℂ × ℂ) : ℝ := -(p.2.re - p.1.re) / (‖p.2‖ + ‖p.1‖) - 1

/-- Definitional formula for `uBase`. -/
theorem uBase_def (p : ℂ × ℂ) :
    uBase p = -(p.2.re - p.1.re) / (‖p.2‖ + ‖p.1‖) - 1 := by rfl

/-- Simp characterization of `uBase` on ordered pairs. -/
@[simp]
theorem uBase_apply (z w : ℂ) :
    uBase (z, w) = -(w.re - z.re) / (‖w‖ + ‖z‖) - 1 := by rfl

/-- Uniform lower bound `-2 ≤ uBase p`. -/
theorem neg_two_le_uBase (p : ℂ × ℂ) : -2 ≤ uBase p := by
  rw [uBase_def]
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ ‖p.2‖ + ‖p.1‖) with h0 | hpos
  · simp [← h0]
  · have hre : p.2.re - p.1.re ≤ ‖p.2‖ + ‖p.1‖ := by
      have h1 : p.2.re ≤ ‖p.2‖ := (le_abs_self _).trans (Complex.abs_re_le_norm p.2)
      have h2 : -p.1.re ≤ ‖p.1‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm p.1)
      linarith
    have hdiv : -1 ≤ -(p.2.re - p.1.re) / (‖p.2‖ + ‖p.1‖) := by
      rw [le_div_iff₀ hpos]; linarith
    linarith

/-- Uniform upper bound `uBase p ≤ 0`. -/
theorem uBase_nonpos (p : ℂ × ℂ) : uBase p ≤ 0 := by
  rw [uBase_def]
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ ‖p.2‖ + ‖p.1‖) with h0 | hpos
  · simp [← h0]
  · have hre : -(p.2.re - p.1.re) ≤ ‖p.2‖ + ‖p.1‖ := by
      have h1 : -p.2.re ≤ ‖p.2‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm p.2)
      have h2 : p.1.re ≤ ‖p.1‖ := (le_abs_self _).trans (Complex.abs_re_le_norm p.1)
      linarith
    have hdiv : -(p.2.re - p.1.re) / (‖p.2‖ + ‖p.1‖) ≤ 1 := by
      rw [div_le_one hpos]; exact hre
    linarith

/-- Whenever `p.1.re < p.2.re`, we have `uBase p < -1`. -/
theorem uBase_lt_neg_one_of_re_lt {p : ℂ × ℂ} (h : p.1.re < p.2.re) : uBase p < -1 := by
  rw [uBase_def]
  have hpos : 0 < ‖p.2‖ + ‖p.1‖ := by
    have hdiff : 0 < |p.2.re - p.1.re| := abs_pos.mpr (sub_ne_zero.mpr h.ne')
    have hle : |p.2.re - p.1.re| ≤ ‖p.2‖ + ‖p.1‖ :=
      (abs_sub _ _).trans (add_le_add (Complex.abs_re_le_norm p.2) (Complex.abs_re_le_norm p.1))
    linarith
  have hneg : -(p.2.re - p.1.re) < 0 := by linarith
  have hdiv : -(p.2.re - p.1.re) / (‖p.2‖ + ‖p.1‖) < 0 := div_neg_of_neg_of_pos hneg hpos
  linarith

/-- The $n$-th iterate pullback $u_n(p) = u_{\mathrm{base}}(F^n(p))$. -/
def uIter (n : ℕ) (p : ℂ × ℂ) : ℝ := uBase (skewMap^[n] p)

/-- Definitional formula for `uIter`. -/
theorem uIter_def (n : ℕ) (p : ℂ × ℂ) : uIter n p = uBase (skewMap^[n] p) := by rfl

/-- Simp characterization of `uIter`. -/
@[simp]
theorem uIter_apply (n : ℕ) (p : ℂ × ℂ) : uIter n p = uBase (skewMap^[n] p) := by rfl

/-- Uniform lower bound `-2 ≤ uIter n p`. -/
theorem neg_two_le_uIter (n : ℕ) (p : ℂ × ℂ) : -2 ≤ uIter n p :=
  neg_two_le_uBase (skewMap^[n] p)

/-- Uniform upper bound `uIter n p ≤ 0`. -/
theorem uIter_nonpos (n : ℕ) (p : ℂ × ℂ) : uIter n p ≤ 0 :=
  uBase_nonpos (skewMap^[n] p)

private lemma isBoundedUnder_le_uIter (p : ℂ × ℂ) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ uIter n p) :=
  isBoundedUnder_of ⟨0, fun n ↦ uIter_nonpos n p⟩

private lemma isBoundedUnder_ge_uIter (p : ℂ × ℂ) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ uIter n p) :=
  isBoundedUnder_of ⟨-2, fun n ↦ neg_two_le_uIter n p⟩

private lemma isCoboundedUnder_le_uIter (p : ℂ × ℂ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ uIter n p) :=
  (isBoundedUnder_ge_uIter p).isCoboundedUnder_le

/-- Uniform upper bound `limsup_{n → ∞} u_n(p) ≤ 0`. -/
theorem limsup_uIter_le_zero (p : ℂ × ℂ) :
    Filter.limsup (fun n ↦ uIter n p) Filter.atTop ≤ 0 :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_uIter p)
    (Eventually.of_forall fun n ↦ uIter_nonpos n p)

/-- Uniform lower bound `-2 ≤ limsup_{n → ∞} u_n(p)`. -/
theorem neg_two_le_limsup_uIter (p : ℂ × ℂ) :
    -2 ≤ Filter.limsup (fun n ↦ uIter n p) Filter.atTop :=
  Filter.le_limsup_of_frequently_le
    ((Eventually.of_forall fun n ↦ neg_two_le_uIter n p).frequently)
    (isBoundedUnder_le_uIter p)

/-! ### Lemma 2: Behavior of $u_n$ on the Absorbing Union $A$ -/

/-- Every point $p \in A$ eventually satisfies $u_n(p) < -1$. -/
theorem eventually_uIter_lt_neg_one_of_mem_absorbingUnion {p : ℂ × ℂ}
    (hp : p ∈ absorbingUnion) : ∀ᶠ n : ℕ in Filter.atTop, uIter n p < -1 := by
  obtain ⟨m, hm⟩ := mem_absorbingUnion_iff.mp hp
  refine eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [uIter_apply, add_comm m k, Function.iterate_add_apply]
  have hmem : skewMap^[k] (skewMap^[m] p) ∈ invariantSet :=
    mapsTo_skewMap_invariantSet.iterate k hm
  have hre := (mem_invariantSet_iff_re.mp hmem).1
  exact uBase_lt_neg_one_of_re_lt (by linarith)

/-- Every point $p \in A$ satisfies $\limsup_{n \to \infty} u_n(p) \le -1$. -/
theorem limsup_uIter_le_neg_one_of_mem_absorbingUnion {p : ℂ × ℂ}
    (hp : p ∈ absorbingUnion) : Filter.limsup (fun n ↦ uIter n p) Filter.atTop ≤ -1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_uIter p)
    ((eventually_uIter_lt_neg_one_of_mem_absorbingUnion hp).mono fun _ h ↦ h.le)

private lemma sq_add_one_le_four_mul_two_pow (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num
    · rcases eq_or_ne n 1 with rfl | hn1
      · norm_num
      · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        have hstep : ((n : ℝ) + 1 + 1) ^ 2 ≤ 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith
        have hpow : 4 * (2 : ℝ) ^ (n + 1) = 2 * (4 * (2 : ℝ) ^ n) := by ring
        push_cast; linarith

/-- Every point $p \in A$ actually satisfies $\lim_{n \to \infty} u_n(p) = -1$, hence
$\limsup_{n \to \infty} u_n(p) = -1$. -/
theorem limsup_uIter_eq_neg_one_of_mem_absorbingUnion {p : ℂ × ℂ}
    (hp : p ∈ absorbingUnion) : Filter.limsup (fun n ↦ uIter n p) Filter.atTop = -1 := by
  obtain ⟨m, hm⟩ := mem_absorbingUnion_iff.mp hp
  let q : ℂ × ℂ := skewMap^[m] p
  have hq : q ∈ rightQuadrant := invariantSet_subset_rightQuadrant hm
  have hq_re : 1 < q.1.re ∧ 1 < q.2.re := mem_rightQuadrant_iff.mp hq
  have hshift : Tendsto (fun k : ℕ ↦ uIter (m + k) p) atTop (𝓝 (-1)) := by
    have hnorm_ge : ∀ k : ℕ, (2 : ℝ) ^ k ≤ ‖(skewMap^[k] q).2‖ := fun k ↦ by
      rw [skewMap_iterate_snd]
      have h1 : (2 : ℝ) ^ k * 1 ≤ (2 : ℝ) ^ k * q.2.re := by
        have hq2 : 1 < q.2.re := hq_re.2
        gcongr
      have hre : (skewSnd^[k] q.2).re ≤ ‖skewSnd^[k] q.2‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      linarith [re_skewSnd_iterate_ge_two_pow hq_re.2 k]
    have hdiff_le : ∀ k : ℕ,
        ‖(skewMap^[k] q).2 - (skewMap^[k] q).1‖ ≤ ‖q.2 - q.1‖ + 3 * (k : ℝ) := fun k ↦ by
      have hmem : ∀ i : ℕ, skewMap^[i] q ∈ rightQuadrant :=
        fun i ↦ mapsTo_skewMap_rightQuadrant.iterate i hq
      have hsum1 : ‖∑ i ∈ Finset.range k, Complex.exp (-2 * (skewMap^[i] q).2)‖ ≤ (k : ℝ) := by
        refine (norm_sum_le _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans (by simp))
        have harg : (-2 * (skewMap^[i] q).2).re ≤ 0 := by
          simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.neg_im,
            Complex.im_ofNat]
          linarith [(mem_rightQuadrant_iff.mp (hmem i)).2]
        rw [Complex.norm_exp]
        exact Real.exp_le_one_iff.mpr harg
      have hsum2 :
          ‖∑ i ∈ Finset.range k, Complex.exp (-((skewMap^[i] q).1 + (skewMap^[i] q).2))‖ ≤
            (k : ℝ) := by
        refine (norm_sum_le _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans (by simp))
        have hi := mem_rightQuadrant_iff.mp (hmem i)
        have harg : (-((skewMap^[i] q).1 + (skewMap^[i] q).2)).re ≤ 0 := by
          simp only [Complex.neg_re, Complex.add_re]
          linarith [hi.1, hi.2]
        rw [Complex.norm_exp]
        exact Real.exp_le_one_iff.mpr harg
      rw [coord_diff_iterate]
      have htri1 := norm_sub_le
        (q.2 - q.1 + (k : ℂ) + ∑ i ∈ Finset.range k, Complex.exp (-2 * (skewMap^[i] q).2))
        (∑ i ∈ Finset.range k, Complex.exp (-((skewMap^[i] q).1 + (skewMap^[i] q).2)))
      have htri2 := norm_add_le (q.2 - q.1 + (k : ℂ))
        (∑ i ∈ Finset.range k, Complex.exp (-2 * (skewMap^[i] q).2))
      have htri3 := norm_add_le (q.2 - q.1) (k : ℂ)
      have hkn : ‖(k : ℂ)‖ = (k : ℝ) := Complex.norm_natCast k
      linarith
    have hinv_seq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmaj : Tendsto (fun k : ℕ ↦ (4 * ‖q.2 - q.1‖ + 12) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hinv_seq
    have hquot0 : Tendsto (fun k : ℕ ↦
        -((skewMap^[k] q).2.re - (skewMap^[k] q).1.re) /
          (‖(skewMap^[k] q).2‖ + ‖(skewMap^[k] q).1‖)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hmaj)
      intro k
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hden : (2 : ℝ) ^ k ≤ ‖(skewMap^[k] q).2‖ + ‖(skewMap^[k] q).1‖ := by
        linarith [hnorm_ge k, norm_nonneg (skewMap^[k] q).1]
      have hden_pos : 0 < ‖(skewMap^[k] q).2‖ + ‖(skewMap^[k] q).1‖ := lt_of_lt_of_le h2pos hden
      have hnum : |((skewMap^[k] q).2.re - (skewMap^[k] q).1.re)| ≤
          ‖q.2 - q.1‖ + 3 * (k : ℝ) := by
        have hre_norm : |((skewMap^[k] q).2 - (skewMap^[k] q).1).re| ≤
            ‖(skewMap^[k] q).2 - (skewMap^[k] q).1‖ := Complex.abs_re_le_norm _
        simpa [Complex.sub_re] using hre_norm.trans (hdiff_le k)
      have hsq := sq_add_one_le_four_mul_two_pow k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hlin : (k : ℝ) + 1 ≤ 4 * (2 : ℝ) ^ k := by nlinarith
      have hqnn : 0 ≤ ‖q.2 - q.1‖ := norm_nonneg _
      have hqmul : ‖q.2 - q.1‖ * ((k : ℝ) + 1) ≤ 4 * ‖q.2 - q.1‖ * (2 : ℝ) ^ k := by nlinarith
      have hk_mul : 3 * (k : ℝ) * ((k : ℝ) + 1) ≤ 12 * (2 : ℝ) ^ k := by nlinarith
      have hfrac : (‖q.2 - q.1‖ + 3 * (k : ℝ)) / (2 : ℝ) ^ k ≤
          (4 * ‖q.2 - q.1‖ + 12) * ((k : ℝ) + 1)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ h2pos (by positivity)]
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hden_pos]
      exact (div_le_div₀ (by positivity) hnum h2pos hden).trans hfrac
    have heq : (fun k : ℕ ↦ uIter (m + k) p) = fun k : ℕ ↦
        -((skewMap^[k] q).2.re - (skewMap^[k] q).1.re) /
          (‖(skewMap^[k] q).2‖ + ‖(skewMap^[k] q).1‖) - 1 := funext fun k ↦ by
      simp only [uIter_apply, add_comm m k, Function.iterate_add_apply, uBase_def, q]
    rw [heq]
    simpa using hquot0.sub tendsto_const_nhds
  have htend : Tendsto (fun n : ℕ ↦ uIter n p) atTop (𝓝 (-1)) :=
    (tendsto_add_atTop_iff_nat m).mp (by simpa [add_comm m] using hshift)
  exact htend.limsup_eq

/-- Compact-cover step of Lemma 2 (`\label{l2}`): every compact subset $H \subseteq A$ is
covered by finitely many preimages $F^{-n}(L_\alpha)$ with $\alpha > 1$. -/
theorem exists_finset_subset_preimage_invariantSlice_of_isCompact {H : Set (ℂ × ℂ)}
    (hH : IsCompact H) (hHA : H ⊆ absorbingUnion) :
    ∃ (S : Finset (ℕ × ℝ)), (∀ x ∈ S, 1 < x.2) ∧
      H ⊆ ⋃ x ∈ S, skewMap^[x.1] ⁻¹' invariantSlice x.2 := by
  classical
  let ι := {x : ℕ × ℝ // 1 < x.2}
  let U : ι → Set (ℂ × ℂ) := fun x ↦ skewMap^[x.1.1] ⁻¹' invariantSlice x.1.2
  have hopen : ∀ x : ι, IsOpen (U x) := fun x ↦
    (isOpen_invariantSlice x.1.2).preimage (differentiable_skewMap.continuous.iterate x.1.1)
  have hcov : H ⊆ ⋃ x : ι, U x := by
    intro p hpH
    obtain ⟨n, hn⟩ := mem_absorbingUnion_iff.mp (hHA hpH)
    obtain ⟨α, hα, hpα⟩ := mem_invariantSet_iff.mp hn
    exact mem_iUnion.mpr ⟨⟨(n, α), hα⟩, hpα⟩
  obtain ⟨t, ht⟩ := hH.elim_finite_subcover U hopen hcov
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.2
  · intro p hpH
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.mp (ht hpH)
    exact mem_iUnion₂.mpr ⟨y.1, Finset.mem_image_of_mem _ hy, hpy⟩

/-- Lemma 2 (`\label{l2}`): if $H$ is a compact subset of $A$, then
$\limsup_{n \to \infty} u_n(p) \le -1$ for all $p \in H$. -/
theorem limsup_uIter_le_neg_one_on_isCompact {H : Set (ℂ × ℂ)} (hH : IsCompact H)
    (hHA : H ⊆ absorbingUnion) :
    ∀ p ∈ H, Filter.limsup (fun n ↦ uIter n p) Filter.atTop ≤ -1 := by
  obtain ⟨S, hS, hcov⟩ := exists_finset_subset_preimage_invariantSlice_of_isCompact hH hHA
  intro p hpH
  obtain ⟨⟨m, α⟩, hxS, hpx⟩ := mem_iUnion₂.mp (hcov hpH)
  have hα : 1 < α := hS (m, α) hxS
  have hev : ∀ᶠ n : ℕ in atTop, uIter n p < -1 := by
    refine eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [uIter_apply, add_comm m k, Function.iterate_add_apply]
    have hmem : skewMap^[k] (skewMap^[m] p) ∈ invariantSlice α :=
      (mapsTo_skewMap_invariantSlice hα).iterate k hpx
    have hre := (mem_invariantSlice_iff.mp hmem).1
    exact uBase_lt_neg_one_of_re_lt (by linarith)
  exact Filter.limsup_le_of_le (isCoboundedUnder_le_uIter p) (hev.mono fun _ h ↦ h.le)

/-! ### Counterexample: $u_n$ Is Not Plurisubharmonic on $L$ or on $U$ -/

private def coordSlice (n : ℕ) (ζ : ℂ) : ℂ := (skewMap^[n] (2 + ζ, 4)).1

private lemma differentiable_coordSlice (n : ℕ) : Differentiable ℂ (coordSlice n) := by
  have h0 : Differentiable ℂ (fun ζ : ℂ ↦ (2 + ζ, (4 : ℂ))) :=
    ((differentiable_const 2).add differentiable_id).prodMk (differentiable_const 4)
  exact differentiable_fst.comp ((differentiable_skewMap.iterate n).comp h0)

private lemma coordSlice_succ (n : ℕ) (ζ : ℂ) :
    coordSlice (n + 1) ζ =
      Complex.exp (-(coordSlice n ζ + skewSnd^[n] 4)) + coordSlice n ζ + skewSnd^[n] 4 := by
  simp only [coordSlice, Function.iterate_succ_apply', skewMap_fst, skewFst_def]
  have hsnd : (skewMap^[n] (2 + ζ, 4)).2 = skewSnd^[n] 4 := skewMap_iterate_snd n (2 + ζ, 4)
  rw [hsnd]

private lemma orbit_two_four_props (n : ℕ) :
    (coordSlice n 0).im = 0 ∧
      (skewSnd^[n] (4 : ℂ)).im = 0 ∧
      2 ≤ (coordSlice n 0).re ∧
      (coordSlice n 0).re < (skewSnd^[n] (4 : ℂ)).re ∧
      (skewSnd^[n] (4 : ℂ)).re ≤ 2 * (coordSlice n 0).re ∧
      0 < (deriv (coordSlice n) 0).re ∧
      (deriv (coordSlice n) 0).im = 0 := by
  induction n with
  | zero =>
    have hd0 : deriv (coordSlice 0) 0 = 1 := by
      have heq : coordSlice 0 = fun ζ : ℂ ↦ 2 + ζ := funext fun _ ↦ rfl
      rw [heq]
      exact ((hasDerivAt_id 0).const_add (2 : ℂ)).deriv
    simp [coordSlice, hd0]
    norm_num
  | succ n ih =>
    rcases ih with ⟨hXim, hWim, hX2, hXW, hW2X, hdre, hdim⟩
    set X : ℝ := (coordSlice n 0).re
    set W : ℝ := (skewSnd^[n] (4 : ℂ)).re
    have hXc : coordSlice n 0 = (X : ℂ) := Complex.ext rfl hXim
    have hWc : skewSnd^[n] (4 : ℂ) = (W : ℂ) := Complex.ext rfl hWim
    have hX1c : coordSlice (n + 1) 0 =
        ((Real.exp (-(X + W)) + X + W : ℝ) : ℂ) := by
      rw [coordSlice_succ, hXc, hWc]
      have hexp : Complex.exp (-((X : ℂ) + (W : ℂ))) = (Real.exp (-(X + W)) : ℂ) := by
        rw [Complex.ofReal_exp]
        push_cast
        rfl
      rw [hexp]
      push_cast
      ring
    have hW1c : skewSnd^[n + 1] (4 : ℂ) =
        ((Real.exp (-2 * W) + 2 * W + 1 : ℝ) : ℂ) := by
      rw [Function.iterate_succ_apply', skewSnd_def, hWc]
      have hexp : Complex.exp (-2 * (W : ℂ)) = (Real.exp (-2 * W) : ℂ) := by
        rw [Complex.ofReal_exp]
        push_cast
        rfl
      rw [hexp]
      push_cast
      ring
    have hX1_im : (coordSlice (n + 1) 0).im = 0 := by rw [hX1c, Complex.ofReal_im]
    have hW1_im : (skewSnd^[n + 1] (4 : ℂ)).im = 0 := by rw [hW1c, Complex.ofReal_im]
    have hX1_re : (coordSlice (n + 1) 0).re = Real.exp (-(X + W)) + X + W := by
      rw [hX1c, Complex.ofReal_re]
    have hW1_re : (skewSnd^[n + 1] (4 : ℂ)).re = Real.exp (-2 * W) + 2 * W + 1 := by
      rw [hW1c, Complex.ofReal_re]
    have hexp1_pos : 0 < Real.exp (-(X + W)) := Real.exp_pos _
    have hexp1_lt : Real.exp (-(X + W)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hexp2_pos : 0 < Real.exp (-2 * W) := Real.exp_pos _
    have hexp2_lt : Real.exp (-2 * W) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsucc_deriv :
        deriv (coordSlice (n + 1)) 0 =
          ((1 - Real.exp (-(X + W)) : ℝ) : ℂ) * deriv (coordSlice n) 0 := by
      have hd_n : HasDerivAt (coordSlice n) (deriv (coordSlice n) 0) 0 :=
        (differentiable_coordSlice n 0).hasDerivAt
      have hd_exp : HasDerivAt (fun ζ : ℂ ↦ Complex.exp (-(coordSlice n ζ + skewSnd^[n] 4)))
          (Complex.exp (-(coordSlice n 0 + skewSnd^[n] 4)) * (-deriv (coordSlice n) 0)) 0 :=
        (hd_n.add_const (skewSnd^[n] (4 : ℂ))).neg.cexp
      have hd_sum : HasDerivAt (coordSlice (n + 1))
          (Complex.exp (-(coordSlice n 0 + skewSnd^[n] 4)) * (-deriv (coordSlice n) 0) +
            deriv (coordSlice n) 0) 0 := by
        have heq : coordSlice (n + 1) = fun ζ : ℂ ↦
            Complex.exp (-(coordSlice n ζ + skewSnd^[n] 4)) + coordSlice n ζ + skewSnd^[n] 4 :=
          funext (coordSlice_succ n)
        rw [heq]
        exact (hd_exp.add hd_n).add_const (skewSnd^[n] (4 : ℂ))
      rw [hd_sum.deriv, hXc, hWc]
      have hexp : Complex.exp (-((X : ℂ) + (W : ℂ))) = (Real.exp (-(X + W)) : ℂ) := by
        rw [Complex.ofReal_exp]
        push_cast
        rfl
      rw [hexp]
      push_cast
      ring
    have hd1_re : (deriv (coordSlice (n + 1)) 0).re =
        (1 - Real.exp (-(X + W))) * (deriv (coordSlice n) 0).re := by
      rw [hsucc_deriv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hd1_im : (deriv (coordSlice (n + 1)) 0).im = 0 := by
      rw [hsucc_deriv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, hdim,
        mul_zero, add_zero]
    refine ⟨hX1_im, hW1_im, ?_, ?_, ?_, ?_, hd1_im⟩
    · linarith
    · linarith
    · linarith
    · rw [hd1_re]; exact mul_pos (sub_pos.mpr hexp1_lt) hdre

private lemma ball_half_subset_preimage_invariantSet (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) (1 / 2)) :
    (2 + ζ, (4 : ℂ)) ∈ invariantSet := by
  rw [mem_ball_zero_iff] at hζ
  have hre : |ζ.re| < 1 / 2 := (Complex.abs_re_le_norm ζ).trans_lt hζ
  obtain ⟨h1, h2⟩ := abs_lt.mp hre
  rw [mem_invariantSet_iff_re]
  simp only [Complex.add_re, Complex.re_ofNat]
  constructor <;> linarith

private lemma contDiffAt_psi {W : ℝ} (hW : 0 < W) {Z : ℂ} (hZ : Z ≠ 0) :
    ContDiffAt ℝ 2 (fun z : ℂ ↦ (z.re - W) / (W + ‖z‖) - 1) Z := by
  have hnum : ContDiffAt ℝ 2 (fun z : ℂ ↦ z.re - W) Z :=
    (Complex.reCLM.contDiff.sub contDiff_const).contDiffAt
  have hnorm_sq : ContDiffAt ℝ 2 (fun z : ℂ ↦ ‖z‖ ^ 2) Z := (contDiff_norm_sq ℂ).contDiffAt
  have hsqrt : ContDiffAt ℝ 2 (fun z : ℂ ↦ Real.sqrt (‖z‖ ^ 2)) Z :=
    (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ))).comp Z hnorm_sq
  have hnorm : ContDiffAt ℝ 2 (fun z : ℂ ↦ ‖z‖) Z := by
    have heq : (fun z : ℂ ↦ Real.sqrt (‖z‖ ^ 2)) = fun z : ℂ ↦ ‖z‖ :=
      funext fun z ↦ Real.sqrt_sq (norm_nonneg z)
    rwa [heq] at hsqrt
  have hden : ContDiffAt ℝ 2 (fun z : ℂ ↦ W + ‖z‖) Z := contDiffAt_const.add hnorm
  have hden_ne : W + ‖Z‖ ≠ 0 := by positivity
  exact (hnum.div hden hden_ne).sub contDiffAt_const

private lemma hessian_psi_one {X W : ℝ} (hX : 0 < X) (hW : 0 < W) :
    TauCeti.hessianQuadraticForm (fun z : ℂ ↦ (z.re - W) / (W + ‖z‖) - 1) (X : ℂ) 1 =
      -4 * W / (W + X) ^ 3 := by
  let ψ : ℂ → ℝ := fun z ↦ (z.re - W) / (W + ‖z‖) - 1
  let γ : ℝ → ℂ := fun t ↦ (X : ℂ) + t • (1 : ℂ)
  have hψ : ContDiffAt ℝ 2 ψ (γ 0) := by
    simpa [γ] using contDiffAt_psi hW (Complex.ofReal_ne_zero.mpr hX.ne')
  have hγ : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγd : deriv γ 0 = 1 := by
    have h1 : HasDerivAt γ (1 : ℂ) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add (X : ℂ)
    exact h1.deriv
  have hγd2 : iteratedDeriv 2 γ 0 = 0 := by
    have hconst : deriv γ = fun _ : ℝ ↦ (1 : ℂ) := funext fun t ↦ by
      have ht : HasDerivAt γ (1 : ℂ) t := by
        simpa [γ] using ((hasDerivAt_id t).ofReal_comp).const_add (X : ℂ)
      exact ht.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hconst, deriv_const]
  have hcomp := TauCeti.iteratedDeriv_two_comp (𝕜 := ℝ) hψ hγ.contDiffAt
  rw [hγd, hγd2, map_zero, add_zero] at hcomp
  have hhess : TauCeti.hessianQuadraticForm ψ (X : ℂ) 1 = iteratedDeriv 2 (ψ ∘ γ) 0 := by
    rw [TauCeti.hessianQuadraticForm_apply]
    simpa [γ] using hcomp.symm
  rw [hhess]
  let g₁ : ℝ → ℝ := fun t ↦ -2 * W * (W + X + t)⁻¹
  have hev : (ψ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] g₁ := by
    filter_upwards [Ioo_mem_nhds (by linarith : -X < 0) hX] with t ht
    have hXt : 0 < X + t := by linarith [ht.1]
    have hden_pos : 0 < W + X + t := by linarith
    have hre : (γ t).re = X + t := by simp [γ]
    have hnorm : ‖γ t‖ = X + t := by
      have hgt : γ t = ((X + t : ℝ) : ℂ) := by simp [γ]
      rw [hgt, Complex.norm_real, Real.norm_of_nonneg hXt.le]
    simp only [Function.comp_apply, ψ, g₁, hre, hnorm]
    field_simp [hden_pos.ne']
    ring
  rw [(hev.iteratedDeriv 2).eq_of_nhds, iteratedDeriv_succ, iteratedDeriv_one]
  have hev_deriv : deriv g₁ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ 2 * W * ((W + X + t) ^ 2)⁻¹ := by
    filter_upwards [Ioi_mem_nhds (by linarith : -(W + X) < 0)] with t ht
    have hden_ne : W + X + t ≠ 0 := by linarith [mem_Ioi.mp ht]
    have hd_add : HasDerivAt (fun s : ℝ ↦ W + X + s) 1 t :=
      (hasDerivAt_id t).const_add (W + X)
    have hd_inv : HasDerivAt (fun s : ℝ ↦ (W + X + s)⁻¹) (-1 / (W + X + t) ^ 2) t :=
      hd_add.inv hden_ne
    have hd_g : HasDerivAt g₁ (2 * W * ((W + X + t) ^ 2)⁻¹) t := by
      convert hd_inv.const_mul (-2 * W) using 1
      ring
    exact hd_g.deriv
  rw [hev_deriv.deriv.eq_of_nhds]
  have hd_add0 : HasDerivAt (fun t : ℝ ↦ W + X + t) 1 0 := (hasDerivAt_id 0).const_add (W + X)
  have hd_sq0 : HasDerivAt (fun t : ℝ ↦ (W + X + t) ^ 2) (2 * (W + X)) 0 := by
    convert hd_add0.pow 2 using 1
    ring
  have hsq_ne : (W + X + 0) ^ 2 ≠ 0 := by positivity
  have hd_inv0 : HasDerivAt (fun t : ℝ ↦ ((W + X + t) ^ 2)⁻¹)
      (-(2 * (W + X)) / ((W + X + 0) ^ 2) ^ 2) 0 := hd_sq0.inv hsq_ne
  have hd_final : HasDerivAt (fun t : ℝ ↦ 2 * W * ((W + X + t) ^ 2)⁻¹)
      (-4 * W / (W + X) ^ 3) 0 := by
    convert hd_inv0.const_mul (2 * W) using 1
    have hWX : W + X ≠ 0 := by positivity
    field_simp [hWX]
    ring
  exact hd_final.deriv

private lemma hessian_psi_I {X W : ℝ} (hX : 0 < X) (hW : 0 < W) :
    TauCeti.hessianQuadraticForm (fun z : ℂ ↦ (z.re - W) / (W + ‖z‖) - 1) (X : ℂ) Complex.I =
      (W - X) / (X * (W + X) ^ 2) := by
  let ψ : ℂ → ℝ := fun z ↦ (z.re - W) / (W + ‖z‖) - 1
  let γ : ℝ → ℂ := fun t ↦ (X : ℂ) + t • Complex.I
  have hψ : ContDiffAt ℝ 2 ψ (γ 0) := by
    simpa [γ] using contDiffAt_psi hW (Complex.ofReal_ne_zero.mpr hX.ne')
  have hγ : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγd : deriv γ 0 = Complex.I := by
    have h1 : HasDerivAt γ Complex.I 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add (X : ℂ)
    exact h1.deriv
  have hγd2 : iteratedDeriv 2 γ 0 = 0 := by
    have hconst : deriv γ = fun _ : ℝ ↦ Complex.I := funext fun t ↦ by
      have ht : HasDerivAt γ Complex.I t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const Complex.I).const_add (X : ℂ)
      exact ht.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hconst, deriv_const]
  have hcomp := TauCeti.iteratedDeriv_two_comp (𝕜 := ℝ) hψ hγ.contDiffAt
  rw [hγd, hγd2, map_zero, add_zero] at hcomp
  have hhess : TauCeti.hessianQuadraticForm ψ (X : ℂ) Complex.I = iteratedDeriv 2 (ψ ∘ γ) 0 := by
    rw [TauCeti.hessianQuadraticForm_apply]
    simpa [γ] using hcomp.symm
  rw [hhess, iteratedDeriv_succ, iteratedDeriv_one]
  let s : ℝ → ℝ := fun t ↦ Real.sqrt (X ^ 2 + t ^ 2)
  let q₂ : ℝ → ℝ := fun t ↦ (W - X) / (s t * (W + s t) ^ 2)
  have hs_pos : ∀ t : ℝ, 0 < s t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
  have hs_deriv : ∀ t : ℝ, HasDerivAt s (t / s t) t := fun t ↦ by
    have hinner : HasDerivAt (fun u : ℝ ↦ X ^ 2 + u ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id t).pow 2).const_add (X ^ 2)
    have hne : X ^ 2 + t ^ 2 ≠ 0 := by positivity
    convert hinner.sqrt hne using 1
    dsimp only [s]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < X ^ 2 + t ^ 2)).ne']
  have hcomp_eq : (ψ ∘ γ) = fun t : ℝ ↦ (X - W) * (W + s t)⁻¹ - 1 := funext fun t ↦ by
    have hre : (γ t).re = X := by simp [γ, Complex.real_smul]
    have hnorm : ‖γ t‖ = s t := by
      have hsq : ‖γ t‖ ^ 2 = X ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [γ, Complex.real_smul, pow_two]
      rw [← Real.sqrt_sq (norm_nonneg (γ t)), hsq]
    simp only [Function.comp_apply, ψ, hre, hnorm, div_eq_mul_inv]
  have hderiv_eq : deriv (ψ ∘ γ) = fun t : ℝ ↦ t * q₂ t := funext fun t ↦ by
    rw [hcomp_eq]
    have hden_ne : W + s t ≠ 0 := by positivity
    have hd_inv : HasDerivAt (fun u : ℝ ↦ (W + s u)⁻¹) (-(t / s t) / (W + s t) ^ 2) t :=
      ((hs_deriv t).const_add W).inv hden_ne
    have hd_psi : HasDerivAt (fun u : ℝ ↦ (X - W) * (W + s u)⁻¹ - 1) (t * q₂ t) t := by
      convert (hd_inv.const_mul (X - W)).sub_const 1 using 1
      simp only [q₂]
      field_simp [(hs_pos t).ne', hden_ne]
      ring
    exact hd_psi.deriv
  rw [hderiv_eq]
  have hq₂_diff : DifferentiableAt ℝ q₂ 0 := by
    have hs0 : DifferentiableAt ℝ s 0 := (hs_deriv 0).differentiableAt
    have hden0 : DifferentiableAt ℝ (fun t : ℝ ↦ s t * (W + s t) ^ 2) 0 :=
      hs0.mul ((hs0.const_add W).pow 2)
    have hden_ne0 : s 0 * (W + s 0) ^ 2 ≠ 0 := by positivity
    exact (differentiableAt_const (W - X)).div hden0 hden_ne0
  have hd_prod : HasDerivAt (fun t : ℝ ↦ t * q₂ t) (1 * q₂ 0 + 0 * deriv q₂ 0) 0 :=
    (hasDerivAt_id 0).mul hq₂_diff.hasDerivAt
  rw [hd_prod.deriv, one_mul, zero_mul, add_zero]
  have hs0_eq : s 0 = X := by
    simp [s, Real.sqrt_sq hX.le]
  simp [q₂, hs0_eq]

/-- For every $n \in \mathbb{N}$, $u_n$ is not plurisubharmonic on the invariant domain $L$. -/
theorem not_isPlurisubharmonicOn_uIter_invariantSet (n : ℕ) :
    ¬ Complex.IsPlurisubharmonicOn (fun p ↦ (uIter n p : EReal)) invariantSet := by
  intro hpsh
  obtain ⟨hXim, hWim, hX2, hXW, hW2X, hdre, hdim⟩ := orbit_two_four_props n
  set X : ℝ := (coordSlice n 0).re
  set W : ℝ := (skewSnd^[n] (4 : ℂ)).re
  have hXpos : 0 < X := by linarith
  have hWpos : 0 < W := by linarith
  have hXc : coordSlice n 0 = (X : ℂ) := Complex.ext rfl hXim
  have hWc : skewSnd^[n] (4 : ℂ) = (W : ℂ) := Complex.ext rfl hWim
  let ψ : ℂ → ℝ := fun z ↦ (z.re - W) / (W + ‖z‖) - 1
  let Lmap : ℂ →L[ℂ] ℂ × ℂ := ContinuousLinearMap.inl ℂ ℂ ℂ
  have hpsh_pull : Complex.IsPlurisubharmonicOn
      (fun ζ : ℂ ↦ (uIter n (Lmap ζ + (2, 4)) : EReal))
      {ζ : ℂ | Lmap ζ + (2, 4) ∈ invariantSet} :=
    hpsh.comp_continuousLinearMap_add_const Lmap (2, 4)
  have hcont_slice : Continuous (coordSlice n) := (differentiable_coordSlice n).continuous
  have hne0_nhds : ∀ᶠ ζ in 𝓝 (0 : ℂ), coordSlice n ζ ≠ 0 := by
    have hXne : coordSlice n 0 ≠ 0 := by rw [hXc]; exact Complex.ofReal_ne_zero.mpr hXpos.ne'
    exact hcont_slice.continuousAt.eventually_ne hXne
  obtain ⟨r₁, hr₁, hr₁_ne⟩ := Metric.eventually_nhds_iff_ball.mp hne0_nhds
  let r : ℝ := min (1 / 2) r₁
  have hr : 0 < r := lt_min (by norm_num) hr₁
  have hball_sub : ball (0 : ℂ) r ⊆ {ζ : ℂ | Lmap ζ + (2, 4) ∈ invariantSet} := fun ζ hζ ↦ by
    have hζ_half : ζ ∈ ball (0 : ℂ) (1 / 2) := ball_subset_ball (min_le_left _ _) hζ
    have hmem := ball_half_subset_preimage_invariantSet ζ hζ_half
    simpa [Lmap, add_comm] using hmem
  let g : ℂ → ℝ := ψ ∘ coordSlice n
  have hg_eq : ∀ ζ : ℂ, uIter n (Lmap ζ + (2, 4)) = g ζ := fun ζ ↦ by
    have harg : Lmap ζ + (2, 4) = (2 + ζ, 4) := by
      ext <;> simp [Lmap, add_comm]
    rw [harg, uIter_apply, uBase_def]
    have hfst : (skewMap^[n] (2 + ζ, 4)).1 = coordSlice n ζ := rfl
    have hsnd : (skewMap^[n] (2 + ζ, 4)).2 = (W : ℂ) := by
      rw [skewMap_iterate_snd, hWc]
    have hWnorm : ‖(W : ℂ)‖ = W := by rw [Complex.norm_real, Real.norm_of_nonneg hWpos.le]
    simp only [g, Function.comp_apply, ψ, hfst, hsnd, Complex.ofReal_re, hWnorm]
    ring
  have hpsh_ball : Complex.IsPlurisubharmonicOn (fun ζ : ℂ ↦ (g ζ : EReal)) (ball 0 r) :=
    (hpsh_pull.mono hball_sub).congr fun ζ _ ↦ by simp only [hg_eq ζ]
  have hg_c2 : ContDiffOn ℝ 2 g (ball 0 r) := by
    intro ζ hζ
    have hζ_r1 : ζ ∈ ball (0 : ℂ) r₁ := ball_subset_ball (min_le_right _ _) hζ
    have hslice_ne : coordSlice n ζ ≠ 0 := hr₁_ne ζ hζ_r1
    have hψ_at : ContDiffAt ℝ 2 ψ (coordSlice n ζ) := contDiffAt_psi hWpos hslice_ne
    have hcs_at : ContDiffAt ℝ 2 (coordSlice n) ζ :=
      ((differentiable_coordSlice n).contDiff.contDiffAt).restrict_scalars ℝ
    exact (hψ_at.comp ζ hcs_at).contDiffWithinAt
  have hlevi_nonneg : 0 ≤ (TauCeti.leviForm g 0 1 1).re :=
    (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball hg_c2).1 hpsh_ball 0
      (mem_ball_self hr) 1
  have hψ_at0 : ContDiffAt ℝ 2 ψ (coordSlice n 0) := by
    rw [hXc]; exact contDiffAt_psi hWpos (Complex.ofReal_ne_zero.mpr hXpos.ne')
  have hcs_at0 : ContDiffAt ℂ 2 (coordSlice n) 0 :=
    (differentiable_coordSlice n).contDiff.contDiffAt
  have hlevi_comp : TauCeti.leviForm g 0 1 1 =
      TauCeti.leviForm ψ (X : ℂ) (fderiv ℂ (coordSlice n) 0 1) (fderiv ℂ (coordSlice n) 0 1) := by
    simpa [g, hXc] using TauCeti.leviForm_comp_apply hψ_at0 hcs_at0 1 1
  let c : ℂ := deriv (coordSlice n) 0
  have hfd : fderiv ℂ (coordSlice n) 0 1 = c := by
    have hd : HasFDerivAt (coordSlice n) ((ContinuousLinearMap.id ℂ ℂ).smulRight c) 0 :=
      (differentiable_coordSlice n 0).hasDerivAt.hasFDerivAt
    simpa using congr($(hd.fderiv) 1)
  have hc_ne : c ≠ 0 := by
    intro hc0
    have := congrArg Complex.re hc0
    simp only [c, Complex.zero_re] at this
    linarith
  have hlevi_scale : TauCeti.leviForm ψ (X : ℂ) c c =
      (starRingEnd ℂ c * c) * TauCeti.leviForm ψ (X : ℂ) 1 1 := by
    have h1 : c = c • (1 : ℂ) := (mul_one c).symm
    have hA : TauCeti.leviForm ψ (X : ℂ) (c • (1 : ℂ)) =
        starRingEnd ℂ c • TauCeti.leviForm ψ (X : ℂ) 1 :=
      map_smulₛₗ (TauCeti.leviForm ψ (X : ℂ)) c 1
    have hB : TauCeti.leviForm ψ (X : ℂ) c (c • (1 : ℂ)) =
        c • TauCeti.leviForm ψ (X : ℂ) c 1 :=
      map_smul (TauCeti.leviForm ψ (X : ℂ) c) c 1
    calc
      TauCeti.leviForm ψ (X : ℂ) c c = TauCeti.leviForm ψ (X : ℂ) c (c • 1) := by
        conv_lhs => arg 2; rw [h1]
      _ = c • TauCeti.leviForm ψ (X : ℂ) c 1 := hB
      _ = c • (TauCeti.leviForm ψ (X : ℂ) (c • 1)) 1 := by
        conv_lhs => arg 2; arg 1; rw [h1]
      _ = c • (starRingEnd ℂ c • TauCeti.leviForm ψ (X : ℂ) 1) 1 := by rw [hA]
      _ = (starRingEnd ℂ c * c) * TauCeti.leviForm ψ (X : ℂ) 1 1 := by
        rw [LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
  have hcc : (starRingEnd ℂ c * c : ℂ) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hlevi_psi : (TauCeti.leviForm ψ (X : ℂ) 1 1).re =
      (W ^ 2 - X ^ 2 - 4 * W * X) / (4 * X * (W + X) ^ 3) := by
    have hself := TauCeti.leviForm_apply_self
      (by simpa [hXc] using hψ_at0 : ContDiffAt ℝ 2 ψ (X : ℂ)) (1 : ℂ)
    rw [smul_eq_mul, mul_one, hessian_psi_one hXpos hWpos, hessian_psi_I hXpos hWpos] at hself
    have hre := congrArg Complex.re hself
    rw [Complex.ofReal_re] at hre
    rw [hre]
    have hXne : X ≠ 0 := hXpos.ne'
    have hWXne : W + X ≠ 0 := by positivity
    field_simp [hXne, hWXne]
    ring
  have hlevi_re : (TauCeti.leviForm g 0 1 1).re =
      ‖c‖ ^ 2 * ((W ^ 2 - X ^ 2 - 4 * W * X) / (4 * X * (W + X) ^ 3)) := by
    rw [hlevi_comp, hfd, hlevi_scale, hcc, Complex.re_ofReal_mul, hlevi_psi]
  have hcnorm_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc_ne)
  have hnum_neg : W ^ 2 - X ^ 2 - 4 * W * X < 0 := by nlinarith
  have hden_pos : 0 < 4 * X * (W + X) ^ 3 := by positivity
  have hquot_neg : (W ^ 2 - X ^ 2 - 4 * W * X) / (4 * X * (W + X) ^ 3) < 0 :=
    div_neg_of_neg_of_pos hnum_neg hden_pos
  have hlevi_neg : (TauCeti.leviForm g 0 1 1).re < 0 := by
    rw [hlevi_re]
    exact mul_neg_of_pos_of_neg hcnorm_pos hquot_neg
  linarith

/-- For every $n \in \mathbb{N}$, $u_n$ is not plurisubharmonic on the Baker domain $U$. -/
theorem not_isPlurisubharmonicOn_uIter (n : ℕ) :
    ¬ Complex.IsPlurisubharmonicOn (fun p ↦ (uIter n p : EReal)) bakerDomain := fun h ↦
  not_isPlurisubharmonicOn_uIter_invariantSet n (h.mono invariantSet_subset_bakerDomain)

end Papers.arxiv_2212_04426
