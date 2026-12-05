module

public import PaperLib.Analysis.BoundedVariation.VariableWiener.Basic
public import PaperLib.Analysis.BoundedVariation.VariableWiener.Norm
public import PaperLib.Analysis.BoundedVariation.VariableWiener.Regularity
public import PaperLib.Analysis.BoundedVariation.VariableWiener.TaggedBV

import Mathlib.MeasureTheory.Function.EssSup

/-!
# Generalized Wiener Bounded Variation Spaces $WBV_{p(\cdot)}[a, b]$: Definitions & Basic Structure

Formalizes Section 2 (Definition 2.1, Remarks 2.1–2.2, Herda's modular bridge, and Theorem 2.1)
of Ani Ozbetelashvili and Shalva Zviadadze, *"On the generalized Wiener bounded variation spaces
with $p$-variable"*, `arXiv:2201.11537v1` (CC0 1.0).

## Main declarations

- `Papers.arxiv_2201_11537.harmonicMeanExp_eq_inv_average`: unnumbered display equation
  $\bar{p}(Q) = \bigl(\frac{1}{|Q|}\int_Q \frac{1}{p(x)}\,dx\bigr)^{-1}$ (`main.tex:84–86`).
- `Papers.arxiv_2201_11537.wbvVariation_eq`,
  `Papers.arxiv_2201_11537.wbvLuxemburgNorm_eq`,
  `Papers.arxiv_2201_11537.wbvSpace_membership_iff`: Definition 2.1 (`main.tex:88–103`,
  eq. `(2.1)`).
- `Papers.arxiv_2201_11537.remark_unbounded_exponent_permitted`: Remark 2.1 (`main.tex:105–108`),
  showing nontriviality of $WBV_{p(\cdot)}[a, b]$ for an essentially unbounded exponent $p \ge 1$.
- `Papers.arxiv_2201_11537.herdaModular_eq_eVarWBV`: bridge (`main.tex:110–111`) identifying
  Herda's two-variable modular $V_p^H(f)$ with $V_a^b(p, f)$.
- `Papers.arxiv_2201_11537.wbvSpace_completeSpace`: Theorem 2.1 (`main.tex:113–115`),
  completeness (Banach space structure) of $WBV_{p(\cdot)}[a, b]$.
- `Papers.arxiv_2201_11537.remark_harmonicMeanExp_essInf_essSup_iff`: Remark 2.2
  (`main.tex:120–122`), equivalence of $1 < \inf_Q \bar{p}(Q) \le \sup_Q \bar{p}(Q) < \infty$ with
  $1 < \mathrm{ess\,inf}_{[a,b]} p \le \mathrm{ess\,sup}_{[a,b]} p < \infty$.

## Source correspondence

- `main.tex:84–86`: `harmonicMeanExp_eq_inv_average`
- `main.tex:88–103` (Definition 2.1, eq. `(2.1)`): `wbvVariation_eq`, `wbvLuxemburgNorm_eq`,
  `wbvSpace_membership_iff`
- `main.tex:105–108` (Remark 2.1): `remark_unbounded_exponent_permitted`
- `main.tex:110–111`: `herdaModular_eq_eVarWBV`
- `main.tex:113–115` (Theorem 2.1): `wbvSpace_completeSpace`
- `main.tex:120–122` (Remark 2.2): `remark_harmonicMeanExp_essInf_essSup_iff`
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter MeasureTheory Set VariableWiener

namespace Papers.arxiv_2201_11537

/-- Display equation (`main.tex:84–86`): for an interval $Q = [c, d]$ ($c < d$), the harmonic mean
exponent $\bar{p}(Q)$ equals $\bigl(\frac{1}{d - c} \int_c^d \frac{1}{p(x)}\,dx\bigr)^{-1}$. -/
theorem harmonicMeanExp_eq_inv_average (p : ℝ → ℝ) (c d : ℝ) :
    harmonicMeanExp p c d = ((d - c)⁻¹ * ∫ x in c..d, (p x)⁻¹)⁻¹ :=
  harmonicMeanExp_def p c d

/-- Definition 2.1 (`main.tex:88–93`, eq. `(2.1)`): the generalized Wiener $p(\cdot)$-variation
$V_a^b(p, f)$ equals the supremum over all finite partitions $a = t_0 < t_1 < \dots < t_n = b$ of
$\sum_{k=1}^n |f(t_k) - f(t_{k-1})|^{\bar{p}([t_{k-1}, t_k])}$. -/
theorem wbvVariation_eq (p f : ℝ → ℝ) (a b : ℝ) :
    eVarWBV p f a b =
      ⨆ P : Partition a b, ∑ k : Fin P.n,
        ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
          harmonicMeanExp p (P.left k) (P.right k)) :=
  eVarWBV_def p f a b

/-- Definition 2.1 (`main.tex:98–102`): the Luxemburg norm $\|f\|_{WBV_{p(\cdot)}}$ equals
$\inf\{\lambda > 0 \mid V_a^b(p, f / \lambda) \le 1\}$. -/
theorem wbvLuxemburgNorm_eq (p f : ℝ → ℝ) (a b : ℝ) :
    wbvNorm p f a b =
      sInf {r : ℝ | 0 < r ∧ eVarWBV p (fun x ↦ f x / r) a b ≤ 1} :=
  wbvNorm_def p f a b

/-- Definition 2.1 (`main.tex:94–97`): a function $g : [a, b] \to \mathbb{R}$ belongs to
$WBV_{p(\cdot)}[a, b]$ if and only if $g(a) = 0$ and its zero-extended Luxemburg norm is finite
(equivalently, $\exists \lambda > 0, V_a^b(p, \tilde{g}/\lambda) \le 1$). -/
theorem wbvSpace_membership_iff {a b : ℝ} {p : ℝ → ℝ} (hab : a ≤ b)
    (g : Icc a b → ℝ) :
    (∃ f : WBVSpace a b p, (f : Icc a b → ℝ) = g) ↔
      g ⟨a, left_mem_Icc.mpr hab⟩ = 0 ∧
        ∃ r : ℝ, 0 < r ∧
          eVarWBV p (fun x ↦ (if hx : x ∈ Icc a b then g ⟨x, hx⟩ else 0) / r) a b ≤ 1 := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.map_left hab, f.mem'⟩
  · rintro ⟨h0, hmem⟩
    exact ⟨⟨g, fun _ ↦ h0, hmem⟩, rfl⟩

/-- Remark 2.1 (`main.tex:105–108`): in Definition 2.1 the exponent $p$ need not be bounded;
even for an essentially unbounded exponent $p : [a, b] \to [1, \infty)$ on $a < b$, the space
$WBV_{p(\cdot)}[a, b]$ is nontrivial (containing the affine ramp $x \mapsto x - a$). -/
theorem remark_unbounded_exponent_permitted {a b : ℝ} (hab : a < b) :
    ∃ (p : ℝ → ℝ) (hp : Measurable p) (hp1 : ∀ x ∈ Icc a b, 1 ≤ p x),
      (¬ ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M) ∧
      ∃ f : WBVSpace a b p,
        let _ : Fact (Measurable p) := ⟨hp⟩
        let _ : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) :=
          ⟨ae_restrict_of_forall_mem measurableSet_Icc hp1⟩
        f ≠ 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let u : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 1)
  let I : ℕ → Set ℝ := fun n ↦ Ioc (u (n + 1)) (u n)
  let p : ℝ → ℝ := fun x ↦ 1 + ∑' n : ℕ, (n : ℝ) * (I n).indicator 1 x
  have hu_anti : StrictAnti u := fun m n h ↦ by
    dsimp [u]
    have hden : (m : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ h
    exact add_lt_add_right (div_lt_div_of_pos_left hba (by positivity) hden) a
  have hI_disj : Pairwise (fun m n ↦ Disjoint (I m) (I n)) := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact disjoint_left.mpr fun _ hxm hxn ↦
        ((hu_anti.antitone (Nat.succ_le_of_lt hlt)).trans_lt hxm.1).not_ge hxn.2
    · exact absurd rfl hmn
    · exact disjoint_left.mpr fun _ hxm hxn ↦
        ((hu_anti.antitone (Nat.succ_le_of_lt hgt)).trans_lt hxn.1).not_ge hxm.2
  have hI_sub : ∀ n : ℕ, I n ⊆ Icc a b := fun n x hx ↦ by
    refine ⟨?_, hx.2.trans ?_⟩
    · exact (lt_add_of_pos_right a (div_pos hba (by positivity))).le.trans hx.1.le
    · have hdiv : (b - a) / ((n : ℝ) + 1) ≤ b - a :=
        div_le_self hba.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
      dsimp [u]; linarith
  have hp_meas : Measurable p :=
    measurable_const.add (by
      refine measurable_of_tendsto_metrizable
        (f := fun N x ↦ ∑ n ∈ Finset.range N, (n : ℝ) * (I n).indicator 1 x)
        (fun N ↦ Finset.measurable_sum _ fun n _ ↦
          (measurable_const.indicator measurableSet_Ioc).const_mul _)
        (tendsto_pi_nhds.mpr fun x ↦ ?_)
      by_cases hx : ∃ n : ℕ, x ∈ I n
      · obtain ⟨n₀, hxn₀⟩ := hx
        refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN ↦ ?_
        have htsum : (∑' n : ℕ, (n : ℝ) * (I n).indicator 1 x) = (n₀ : ℝ) := by
          rw [tsum_eq_single n₀]
          · simp [Set.indicator_of_mem hxn₀]
          · intro n hn
            have hnot : x ∉ I n := disjoint_left.mp (hI_disj hn.symm) hxn₀
            simp [Set.indicator_of_notMem hnot]
        rw [htsum, Finset.sum_eq_single n₀]
        · simp [Set.indicator_of_mem hxn₀]
        · intro n _ hn
          have hnot : x ∉ I n := disjoint_left.mp (hI_disj hn.symm) hxn₀
          simp [Set.indicator_of_notMem hnot]
        · intro hn₀; exact absurd (Finset.mem_range.mpr hN) hn₀
      · push Not at hx
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
        simp [Set.indicator_of_notMem (hx _)])
  have hp1 : ∀ x ∈ Icc a b, 1 ≤ p x := fun x _ ↦ by
    dsimp [p]
    by_cases hx : ∃ n : ℕ, x ∈ I n
    · obtain ⟨n₀, hxn₀⟩ := hx
      have htsum : (∑' n : ℕ, (n : ℝ) * (I n).indicator 1 x) = (n₀ : ℝ) := by
        rw [tsum_eq_single n₀]
        · simp [Set.indicator_of_mem hxn₀]
        · intro n hn
          simp [Set.indicator_of_notMem (disjoint_left.mp (hI_disj hn.symm) hxn₀)]
      rw [htsum]; linarith [Nat.cast_nonneg (α := ℝ) n₀]
    · push Not at hx
      have htsum : (∑' n : ℕ, (n : ℝ) * (I n).indicator 1 x) = 0 := by
        simp [Set.indicator_of_notMem (hx _)]
      rw [htsum]; norm_num
  have hp_unbdd : ¬ ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M := by
    rintro ⟨M, hM⟩
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have hvol_pos : 0 < volume.restrict (Icc a b) (I N) := by
      rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr (hI_sub N),
        Real.volume_Ioc, ENNReal.ofReal_pos]
      exact sub_pos.mpr (hu_anti (Nat.lt_succ_self N))
    have hsub : I N ⊆ {x | ¬ p x ≤ M} := fun x hxI hxM ↦ by
      have htsum : (∑' n : ℕ, (n : ℝ) * (I n).indicator 1 x) = (N : ℝ) := by
        rw [tsum_eq_single N]
        · simp [Set.indicator_of_mem hxI]
        · intro n hn
          simp [Set.indicator_of_notMem (disjoint_left.mp (hI_disj hn.symm) hxI)]
      have hpx : p x = 1 + (N : ℝ) := by dsimp [p]; rw [htsum]
      linarith
    exact hvol_pos.ne' (measure_mono_null hsub hM)
  have hp1_ae : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t :=
    ae_restrict_of_forall_mem measurableSet_Icc hp1
  have : Fact (Measurable p) := ⟨hp_meas⟩
  have : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) := ⟨hp1_ae⟩
  let f := WBVSpace.ramp a b p hab hp_meas hp1_ae
  have hf_ne : f ≠ 0 := by
    intro h0
    have hb : f ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 := by rw [h0, WBVSpace.zero_apply]
    rw [WBVSpace.ramp_apply] at hb
    linarith
  exact ⟨p, hp_meas, hp1, hp_unbdd, f, hf_ne⟩

/-- Herda modular identification (`main.tex:110–111`): setting $p(y, x) = \bar{p}([y, x])$ on
$\{(x, y) \mid a \le y < x \le b\}$ identifies Herda's two-variable modular $V_p^H(f)$ with
$V_a^b(p, f)$ for all functions $f : \mathbb{R} \to \mathbb{R}$. -/
theorem herdaModular_eq_eVarWBV (p f : ℝ → ℝ) (a b : ℝ) :
    eHerdaVar (fun y x ↦ harmonicMeanExp p y x) f a b = eVarWBV p f a b :=
  eHerdaVar_harmonicMeanExp p f a b

/-- Theorem 2.1 (`main.tex:113–115`): for any measurable exponent $p : \mathbb{R} \to [1, \infty)$
a.e. on $[a, b]$, $WBV_{p(\cdot)}[a, b]$ equipped with the Luxemburg norm is a complete normed
real vector space (a Banach space). -/
theorem wbvSpace_completeSpace (a b : ℝ) (p : ℝ → ℝ)
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    CompleteSpace (WBVSpace a b p) :=
  inferInstance

/-- Remark 2.2 (`main.tex:120–122`): for $a < b$ and measurable $p$ with $p \ge 1$ a.e. on
$[a, b]$, the interval-harmonic-mean condition
$1 < \inf_Q \bar{p}(Q) \le \sup_Q \bar{p}(Q) < \infty$ is equivalent to
$1 < \mathrm{ess\,inf}_{[a,b]} p \le \mathrm{ess\,sup}_{[a,b]} p < \infty$. -/
theorem remark_harmonicMeanExp_essInf_essSup_iff {a b : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x) :
    (1 < ⨅ q : SubInterval a b, harmonicMeanExp p q.1.1 q.1.2 ∧
      BddAbove (Set.range fun q : SubInterval a b ↦ harmonicMeanExp p q.1.1 q.1.2)) ↔
    ∃ p₀ M : ℝ, 1 < p₀ ∧
      ∀ᵐ x ∂(volume.restrict (Icc a b)), p₀ ≤ p x ∧ p x ≤ M :=
  iInf_harmonicMeanExp_gt_one_and_bddAbove_iff hab hp hp1

end Papers.arxiv_2201_11537
