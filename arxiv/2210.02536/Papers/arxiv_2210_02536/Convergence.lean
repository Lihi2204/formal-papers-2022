module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fouad Maouche, "An hybrid
   deterministic-stochastic iterative procedure to solve the heat equation", arXiv:2210.02536 (v1),
   https://arxiv.org/abs/2210.02536. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_02536.PreliminaryDecay

import PaperLib.Probability.Concentration.HilbertHoeffding
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Covering.LiminfLimsup
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Metrizable.Basic

/-!
# Exponential Tail Inequalities and Almost Complete Convergence for Hybrid Heat-Equation Iteration

This module formalizes Section 3 (`Exponential inequalities and convergence results`) and the
end-to-end hybrid Crank–Nicolson / Robbins–Monro convergence theorem of Fouad Maouche, *An hybrid
deterministic-stochastic iterative procedure to solve the heat equation* (`arXiv:2210.02536v1`):

1. **Definition of almost complete convergence (`a.co`, Definition 1, `articlef.tex:492-503`)**:
   `TendstoAlmostCompletely P X X_ex`, asserting
   $\sum_{k=1}^\infty P(\|X_{(k+1)} - X_{(ex)}\| > \varepsilon) < \infty$ in
   $\mathbb{R}_{\ge 0\infty}$ for all $\varepsilon > 0$ (equivalent to
   `Summable fun k ↦ P.real {ω | ε < ‖X (k + 1) ω - X_ex ω‖}` whenever $P$ is a finite measure),
   together with `TendstoAlmostCompletely.tendsto_ae` deducing almost sure convergence via the
   Borel–Cantelli lemma.
2. **Theorem 1 (compiled counter Theorem 2, Eq. (15), `articlef.tex:505-519`)**: Hoeffding–Pinelis
   exponential tail inequality
   $$\mathbb{P}\bigl(\|X_{(k+1)} - X_{(ex)}\| > \varepsilon\bigr)
     \le 2 \exp\left(-\frac{(k + 1)^{2p} \varepsilon^2}{\alpha}\right)$$
   for all $\varepsilon > 0$ and $k \ge 1$ under positive spectral abscissa
   $\delta \le \mathrm{Re}(z)$, with no separability assumption on the real Hilbert space $H$.
3. **Corollary 1 Part 1 (Eq. (22), `articlef.tex:620-626`)**: almost complete (`a.co`) and almost
   sure (`a.s.`) convergence of the Robbins–Monro iterates to $X_{(ex)}$.
4. **Corollary 1 Part 2 (Eq. (23), `articlef.tex:628-632`, sharp rate)**: for every $0 < r < p$,
   the scaled tail probabilities $\sum_{k=1}^\infty \mathbb{P}(\|X_{(k+1)} - X_{(ex)}\| > A k^{-r})$
   converge for every $A > 0$, and almost surely $\|X_{(k+1)} - X_{(ex)}\| = O(k^{-r})$ (see
   `README.md#formalization-notes` and `Papers/arxiv_2210_02536/ErrataCounterexamples.lean`
   for why the literal exponent $-2p$ with $p > 1/2$ fails).
5. **End-to-end hybrid Crank–Nicolson / Robbins–Monro theorem**: joint instantiation on the
   Crank–Nicolson system $A_{m+1} u_{m+1} + r_{m+1} = B_m u_m + w_m$ (Eqs. (2)–(3),
   `articlef.tex:220, 286`) on `EuclideanSpace ℝ (Fin M)`.

## Main declarations

- `Papers.arxiv_2210_02536.TendstoAlmostCompletely`,
  `Papers.arxiv_2210_02536.tendstoAlmostCompletely_iff_summable_measureReal`, and
  `Papers.arxiv_2210_02536.TendstoAlmostCompletely.tendsto_ae`: almost complete convergence
  (`a.co`) and implication to almost sure convergence.
- `Papers.arxiv_2210_02536.robbinsMonro_tail_bound`: Theorem 1 (Eq. (15)).
- `Papers.arxiv_2210_02536.robbinsMonro_tendstoAlmostCompletely` and
  `Papers.arxiv_2210_02536.robbinsMonro_tendsto_ae`: Corollary 1 Part 1 (Eq. (22)).
- `Papers.arxiv_2210_02536.robbinsMonro_polynomial_rate`: Corollary 1 Part 2 (Eq. (23), sharp
  rate $O(k^{-r})$ for $0 < r < p$).
- `Papers.arxiv_2210_02536.hybrid_crankNicolson_robbinsMonro_convergence`: complete end-to-end
  theorem combining Sections 1–3 on the Crank–Nicolson heat-equation discretization.
- `Papers.arxiv_2210_02536.hybrid_crankNicolson_robbinsMonro_nondegenerate_witness`:
  unconditional non-degenerate joint-satisfiability witness on a 2-interior-node ($N = 3$)
  Crank–Nicolson discretization with non-zero solution and i.i.d.\ Rademacher noise.

## Source correspondence

Corresponds to `articlef.tex` (`arXiv:2210.02536v1`), Section 3:
- Definition 1 (`articlef.tex:492-503`): `TendstoAlmostCompletely`,
  `tendstoAlmostCompletely_iff_summable_measureReal`, `TendstoAlmostCompletely.tendsto_ae`.
- Theorem 1 (compiled counter Theorem 2, Eq. (15), `articlef.tex:505-611`):
  `robbinsMonro_tail_bound`.
- Corollary 1 (Eq. (22), `articlef.tex:620-626`): `robbinsMonro_tendstoAlmostCompletely`,
  `robbinsMonro_tendsto_ae`.
- Corollary 1 (Eq. (23), `articlef.tex:628-632`): `robbinsMonro_polynomial_rate`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2210_02536

/-! ### 1. Almost Complete Convergence (`a.co`, Definition at lines 492–503) -/

section AlmostCompleteConvergence

/-- A sequence of random variables $(X_{(k)})_{k \ge 1}$ converges *almost completely* (`a.co`)
to a random variable $X_{(ex)}$ under measure $P$ if for every $\varepsilon > 0$,
$$\sum_{k=1}^{+\infty} P\bigl(\|X_{(k+1)} - X_{(ex)}\| > \varepsilon\bigr) < \infty$$
in $\mathbb{R}_{\ge 0\infty}$. -/
def TendstoAlmostCompletely
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℕ → Ω → E) (X_ex : Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∑' k : ℕ, P {ω | ε < ‖X (k + 1) ω - X_ex ω‖}) ≠ ⊤

/-- On any finite (in particular probability) measure space, almost complete convergence (`a.co`)
is equivalent to real-valued summability of the tail probabilities
$\sum_{k=0}^\infty P_{\mathbb{R}}(\|X_{(k+1)} - X_{(ex)}\| > \varepsilon) < +\infty$. -/
theorem tendstoAlmostCompletely_iff_summable_measureReal
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → E} {X_ex : Ω → E} :
    TendstoAlmostCompletely P X X_ex ↔
      ∀ ε : ℝ, 0 < ε → Summable fun k : ℕ ↦ P.real {ω | ε < ‖X (k + 1) ω - X_ex ω‖} := by
  refine forall₂_congr fun ε _ ↦ ?_
  let E_set : ℕ → Set Ω := fun k ↦ {ω | ε < ‖X (k + 1) ω - X_ex ω‖}
  constructor
  · intro h_ne_top
    have h_summ : Summable fun k : ℕ ↦ (P (E_set k)).toReal :=
      ENNReal.summable_toReal h_ne_top
    simpa [E_set, Measure.real] using h_summ
  · intro h_summ
    have h_eq : (fun k : ℕ ↦ P (E_set k)) = fun k : ℕ ↦ ENNReal.ofReal (P.real (E_set k)) := by
      ext k
      exact (ENNReal.ofReal_toReal (measure_ne_top P (E_set k))).symm
    rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) h_summ]
    exact ENNReal.ofReal_ne_top

/-- Almost complete convergence (`a.co`) implies almost sure convergence (`a.s.`) via the
first Borel–Cantelli lemma. -/
theorem TendstoAlmostCompletely.tendsto_ae
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {X : ℕ → Ω → E} {X_ex : Ω → E}
    (h_aco : TendstoAlmostCompletely P X X_ex) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ X (k + 1) ω) atTop (𝓝 (X_ex ω)) := by
  have h_each : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      ‖X (k + 1) ω - X_ex ω‖ ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let E_set : ℕ → Set Ω := fun k ↦ {ω | ε < ‖X (k + 1) ω - X_ex ω‖}
    have h_limsup : P (limsup E_set atTop) = 0 :=
      measure_limsup_atTop_eq_zero (h_aco ε hε)
    have h_ae_not_mem : ∀ᵐ ω ∂P, ω ∉ limsup E_set atTop := by
      rw [ae_iff]
      simpa using h_limsup
    filter_upwards [h_ae_not_mem] with ω hω
    rw [limsup_eq_iInf_iSup_of_nat] at hω
    change ω ∉ ⋂ n : ℕ, ⋃ i : ℕ, ⋃ (_ : n ≤ i), E_set i at hω
    rw [Set.mem_iInter] at hω
    push Not at hω
    rcases hω with ⟨N, hN⟩
    rw [eventually_atTop]
    refine ⟨N, fun k hk ↦ ?_⟩
    have hnot : ω ∉ E_set k := fun hmem ↦ hN (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hmem⟩⟩)
    simp only [E_set, Set.mem_ofPred_eq, not_lt] at hnot
    exact hnot
  have h_ae_all : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k in atTop,
      ‖X (k + 1) ω - X_ex ω‖ ≤ 1 / ((m : ℝ) + 1) :=
    ae_all_iff.mpr h_each
  filter_upwards [h_ae_all] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h_inv_lt : 1 / ((m : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : 1 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
    nlinarith
  rcases eventually_atTop.mp (hω m) with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hN k hk) h_inv_lt

end AlmostCompleteConvergence

/-! ### 2. Theorem 1 (Eq. (15)) and Corollary 1 (Eqs. (22)–(23)) -/

section ConvergenceTheorems

private lemma exists_separable_submodule_ae_mem
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} {ι : Type*} (s : Finset ι) (Y : ι → Ω → H)
    (hY : ∀ i ∈ s, AEStronglyMeasurable (Y i) P) :
    ∃ K : Submodule ℝ H, CompleteSpace K ∧ TopologicalSpace.SeparableSpace K ∧
      ∀ i ∈ s, ∀ᵐ ω ∂P, Y i ω ∈ K := by
  have hg : ∀ i : s, ∃ f : Ω → H, StronglyMeasurable f ∧ Y i.1 =ᵐ[P] f := fun i ↦
    hY i.1 i.2
  choose g hg_sm hg_ae using hg
  let C₀ : Set H := ⋃ (i : s) (n : ℕ), (((hg_sm i).approx n).range : Set H)
  have : Finite s := Finset.finite_toSet s
  have : Countable s := Finite.to_countable
  have hC₀_count : C₀.Countable :=
    Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Finset.countable_toSet _
  let K : Submodule ℝ H := (Submodule.span ℝ C₀).topologicalClosure
  have hK_closed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have hK_comp : CompleteSpace K := hK_closed.completeSpace_coe
  have : Countable C₀ := hC₀_count.to_subtype
  let eval : List (C₀ × ℚ) → H := fun l ↦ (l.map fun p ↦ (p.2 : ℝ) • (p.1 : H)).sum
  let D : Set H := Set.range eval
  have hD_count : D.Countable := Set.countable_range eval
  have hmem_cl : ∀ v ∈ C₀, v ∈ closure D := fun v hv ↦
    subset_closure ⟨[⟨⟨v, hv⟩, 1⟩], by simp [eval]⟩
  have hzero_cl : (0 : H) ∈ closure D := subset_closure ⟨[], by simp [eval]⟩
  have hadd_cl : ∀ x y : H, x ∈ closure D → y ∈ closure D → x + y ∈ closure D := by
    intro x y hx hy
    rw [Metric.mem_closure_iff] at hx hy ⊢
    intro ε hε
    obtain ⟨dx, ⟨lx, rfl⟩, hdx⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨dy, ⟨ly, rfl⟩, hdy⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨eval (lx ++ ly), ⟨lx ++ ly, rfl⟩, ?_⟩
    have hev : eval (lx ++ ly) = eval lx + eval ly := by
      simp [eval, List.map_append, List.sum_append]
    rw [hev, dist_eq_norm]
    rw [dist_eq_norm] at hdx hdy
    calc ‖x + y - (eval lx + eval ly)‖
        = ‖(x - eval lx) + (y - eval ly)‖ := by abel_nf
      _ ≤ ‖x - eval lx‖ + ‖y - eval ly‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdx hdy
      _ = ε := add_halves ε
  have hq_cl : ∀ (q : ℚ) (x : H), x ∈ closure D → (q : ℝ) • x ∈ closure D := by
    intro q x hx
    have hmap : Set.MapsTo (fun z : H ↦ (q : ℝ) • z) D D := by
      rintro _ ⟨l, rfl⟩
      refine ⟨l.map (fun p ↦ (p.1, q * p.2)), ?_⟩
      simp only [eval]
      clear hx
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, Rat.cast_mul, mul_smul, smul_add]
        rw [ih]
    have hcont : Continuous (fun z : H ↦ (q : ℝ) • z) := continuous_const_smul (q : ℝ)
    exact (closure_minimal (hmap.subset_preimage.trans (preimage_mono subset_closure))
      (isClosed_closure.preimage hcont)) hx
  have hsmul_cl : ∀ (r : ℝ) (x : H), x ∈ closure D → r • x ∈ closure D := by
    intro r x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / (2 * (‖x‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show r - δ < r + δ by linarith)
    have hq_dist : |r - (q : ℝ)| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hqx_cl : (q : ℝ) • x ∈ closure D := hq_cl q x hx
    obtain ⟨d, hd_mem, hd_dist⟩ := Metric.mem_closure_iff.mp hqx_cl (ε / 2) (half_pos hε)
    refine ⟨d, hd_mem, ?_⟩
    have hrx_dist : dist (r • x) ((q : ℝ) • x) < ε / 2 := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have h1 : |r - (q : ℝ)| * ‖x‖ < δ * (‖x‖ + 1) := by
        calc |r - (q : ℝ)| * ‖x‖
            ≤ |r - (q : ℝ)| * (‖x‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < δ * (‖x‖ + 1) := mul_lt_mul_of_pos_right hq_dist (by positivity)
      have h2 : δ * (‖x‖ + 1) = ε / 2 := by
        dsimp [δ]
        field_simp [(by positivity : ‖x‖ + 1 ≠ 0)]
      linarith
    exact (dist_triangle (r • x) ((q : ℝ) • x) d).trans_lt (by linarith)
  have hspan_sub : (Submodule.span ℝ C₀ : Set H) ⊆ closure D := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem v hv => exact hmem_cl v hv
    | zero => exact hzero_cl
    | add _ _ _ _ hx hy => exact hadd_cl _ _ hx hy
    | smul r _ _ hx => exact hsmul_cl r _ hx
  have hK_sub : (K : Set H) ⊆ closure D := by
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal hspan_sub isClosed_closure
  have hK_isSep : TopologicalSpace.IsSeparable (K : Set H) := ⟨D, hD_count, hK_sub⟩
  have hK_sep : TopologicalSpace.SeparableSpace K := hK_isSep.separableSpace
  refine ⟨K, hK_comp, hK_sep, fun i hi ↦ ?_⟩
  have hg_mem : ∀ ω : Ω, g ⟨i, hi⟩ ω ∈ K := by
    intro ω
    refine hK_closed.mem_of_tendsto ((hg_sm ⟨i, hi⟩).tendsto_approx ω) ?_
    refine Eventually.of_forall fun n ↦ ?_
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩,
      Set.mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr (SimpleFunc.mem_range_self _ ω)⟩⟩
  filter_upwards [hg_ae ⟨i, hi⟩] with ω hω
  rw [hω]
  exact hg_mem ω

private lemma summable_exp_neg_mul_rpow {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Summable fun k : ℕ ↦ Real.exp (-c * ((k : ℝ) + 1) ^ q) := by
  have h_lim : Tendsto (fun x : ℝ ↦ x ^ (2 / q) * Real.exp (-c * x)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero ⌈2 / q⌉₊
    have h2 : Tendsto (fun u : ℝ ↦ u ^ (⌈2 / q⌉₊ : ℝ) * Real.exp (-u)) atTop (𝓝 0) := by
      simpa [Real.rpow_natCast] using h1
    have h3 : Tendsto (fun x : ℝ ↦ (c * x) ^ (⌈2 / q⌉₊ : ℝ) * Real.exp (-(c * x))) atTop (𝓝 0) :=
      h2.comp (tendsto_id.const_mul_atTop hc)
    have h4 : Tendsto (fun x : ℝ ↦ (c ^ (⌈2 / q⌉₊ : ℝ))⁻¹ *
        ((c * x) ^ (⌈2 / q⌉₊ : ℝ) * Real.exp (-(c * x)))) atTop (𝓝 0) := by
      simpa using h3.const_mul ((c ^ (⌈2 / q⌉₊ : ℝ))⁻¹)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
    · rw [eventually_atTop]
      exact ⟨0, fun x hx ↦ mul_nonneg (Real.rpow_nonneg hx _) (Real.exp_nonneg _)⟩
    · rw [eventually_atTop]
      refine ⟨1, fun x hx ↦ ?_⟩
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have h_ceil : 2 / q ≤ (⌈2 / q⌉₊ : ℝ) := Nat.le_ceil (2 / q)
      have h_rpow : x ^ (2 / q) ≤ x ^ (⌈2 / q⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx h_ceil
      have h_c_ne : c ^ (⌈2 / q⌉₊ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
      have h_eq : (c ^ (⌈2 / q⌉₊ : ℝ))⁻¹ * ((c * x) ^ (⌈2 / q⌉₊ : ℝ) * Real.exp (-(c * x))) =
          x ^ (⌈2 / q⌉₊ : ℝ) * Real.exp (-c * x) := by
        rw [Real.mul_rpow hc.le hx_pos.le, neg_mul]
        field_simp [h_c_ne]
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right h_rpow (Real.exp_nonneg _)
  have h_comp : Tendsto
      (fun k : ℕ ↦ (((k : ℝ) + 1) ^ q) ^ (2 / q) * Real.exp (-c * ((k : ℝ) + 1) ^ q))
      atTop (𝓝 0) :=
    h_lim.comp ((tendsto_rpow_atTop hq).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have h_ev : ∀ᶠ k : ℕ in atTop,
      Real.exp (-c * ((k : ℝ) + 1) ^ q) ≤ (((k : ℝ) + 1) ^ 2)⁻¹ := by
    filter_upwards [h_comp.eventually (eventually_lt_nhds zero_lt_one)] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h_sq : (((k : ℝ) + 1) ^ q) ^ (2 / q) = ((k : ℝ) + 1) ^ 2 := by
      rw [← Real.rpow_mul hk_pos.le, mul_div_cancel₀ _ hq.ne', Real.rpow_two]
    rw [h_sq] at hk
    have hk2_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    rw [← one_div]
    exact le_div_iff₀ hk2_pos |>.mpr (by linarith)
  have h_base : Summable fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹ := by
    have h1 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
      simp only [← one_div]
      exact (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    simpa using (summable_nat_add_iff 1).mpr h1
  exact Summable.of_norm_bounded_eventually_nat h_base
    (h_ev.mono fun k hk ↦ by simpa [Real.norm_of_nonneg (Real.exp_nonneg _)] using hk)

/-- **Theorem 1 (compiled counter Theorem 2, Eq. (15), `articlef.tex:505-519`):**
Let $A \in \mathcal{B}(H)$ on a real Hilbert space $H$ satisfy $\delta \le \mathrm{Re}(z)$ for all
$z \in \sigma_{\mathbb{C}}(A_{\mathbb{C}})$ ($\delta > 0$),
let $A x_{\mathrm{ex}} = \mathrm{rhs}$, and let $(\xi_{(k)})_{k \ge 1}$ be mutually independent
zero-mean $H$-valued random variables with $\|\xi_{(k)}\| \le b$ a.s. ($b > 0$) and initial error
$\|X_{(1)} - x_{\mathrm{ex}}\| \le R$ a.s. ($R \ge 0$). Then there exist $p \in (0, 1/2)$ and
$\alpha > 0$ such that for every $\varepsilon > 0$ and every $k \ge 1$,
$$\mathbb{P}\bigl(\|X_{(k+1)} - x_{\mathrm{ex}}\| > \varepsilon\bigr)
  \le 2 \exp\left(-\frac{(k + 1)^{2p} \varepsilon^2}{\alpha}\right).$$ -/
theorem robbinsMonro_tail_bound
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H]
    {P : Measure Ω} {A : H →L[ℝ] H} {δ : ℝ} (hδ : 0 < δ)
    (hspec : ∀ z ∈ spectrum ℂ A.complexify, δ ≤ z.re)
    {rhs xEx : H} (hex : A xEx = rhs)
    {x₁ : Ω → H} {R : ℝ} (hR : 0 ≤ R) (hx₁_bound : ∀ᵐ ω ∂P, ‖x₁ ω - xEx‖ ≤ R)
    {ξ : ℕ → Ω → H} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ k : ℕ, AEStronglyMeasurable (ξ k) P)
    (h_mean : ∀ k : ℕ, ∫ ω, ξ k ω ∂P = 0)
    {b : ℝ} (hb : 0 < b) (h_bound : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖ξ k ω‖ ≤ b) :
    ∃ p : ℝ, 0 < p ∧ p < 1 / 2 ∧ ∃ α : ℝ, 0 < α ∧
      ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 1 ≤ k →
        P.real {ω | ε < ‖robbinsMonroSeq A rhs (x₁ ω) (fun j ↦ ξ j ω) (k + 1) - xEx‖} ≤
          2 * Real.exp (-(((k : ℝ) + 1) ^ (2 * p) * ε ^ 2) / α) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨γ, hγ, p, hp_pos, hp_half, C, hC_pos, h_euler, h_sum_sq⟩ :=
    sum_eulerProduct_div_sq_le hδ hspec
  let C₁ : ℝ := γ * ‖eulerFactor A 1‖
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  let α : ℝ := max (8 * C * (γ * b) ^ 2)
    ((4 ^ (p + 1) * C₁ ^ 2 * R ^ 2) / Real.log 2) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := by
    have h1 : 0 < 8 * C * (γ * b) ^ 2 := by positivity
    have h2 : 0 ≤ (4 ^ (p + 1) * C₁ ^ 2 * R ^ 2) / Real.log 2 := by positivity
    dsimp [α]
    linarith [le_max_left (8 * C * (γ * b) ^ 2) ((4 ^ (p + 1) * C₁ ^ 2 * R ^ 2) / Real.log 2)]
  refine ⟨p, hp_pos, hp_half, α, hα_pos, fun ε hε k hk ↦ ?_⟩
  let X_next : Ω → H := fun ω ↦ robbinsMonroSeq A rhs (x₁ ω) (fun j ↦ ξ j ω) (k + 1)
  let D_k : ℝ := ‖eulerProd A 0 k‖ * R
  have h_euler0 : ‖eulerProd A 0 k‖ ≤ C₁ * (2 / ((k : ℝ) + 1)) ^ p := by
    have hsplit : eulerProd A 0 k = eulerProd A 1 k * eulerFactor A 1 :=
      eulerProd_zero_right A hk
    calc
      ‖eulerProd A 0 k‖ ≤ ‖eulerProd A 1 k‖ * ‖eulerFactor A 1‖ := by
            rw [hsplit]; exact norm_mul_le _ _
      _ ≤ (γ * ((((1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) ^ p) * ‖eulerFactor A 1‖ :=
            mul_le_mul_of_nonneg_right (h_euler 1 k le_rfl hk) (norm_nonneg _)
      _ = C₁ * (2 / ((k : ℝ) + 1)) ^ p := by
            rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num]
            dsimp [C₁]
            ring
  have hDk_le : D_k ≤ C₁ * R * (2 / ((k : ℝ) + 1)) ^ p := by
    dsimp [D_k]
    calc
      ‖eulerProd A 0 k‖ * R ≤ (C₁ * (2 / ((k : ℝ) + 1)) ^ p) * R :=
        mul_le_mul_of_nonneg_right h_euler0 hR
      _ = C₁ * R * (2 / ((k : ℝ) + 1)) ^ p := by ring
  by_cases hDk : ε / 2 < D_k
  · have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hε_lt : ε < 2 * C₁ * R * (2 / ((k : ℝ) + 1)) ^ p := by linarith
    have h_mul_rpow : ((k : ℝ) + 1) ^ p * ε < 2 ^ (p + 1) * C₁ * R := by
      have h1 := mul_lt_mul_of_pos_left hε_lt (Real.rpow_pos_of_pos hk_pos p)
      have h_cancel : ((k : ℝ) + 1) ^ p * (2 * C₁ * R * (2 / ((k : ℝ) + 1)) ^ p) =
          2 ^ (p + 1) * C₁ * R := by
        rw [Real.div_rpow (by norm_num) hk_pos.le,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hk_pos p).ne']
      linarith
    have h_sq : ((k : ℝ) + 1) ^ (2 * p) * ε ^ 2 < 4 ^ (p + 1) * C₁ ^ 2 * R ^ 2 := by
      have h_lhs : ((k : ℝ) + 1) ^ (2 * p) * ε ^ 2 = (((k : ℝ) + 1) ^ p * ε) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ p) 2, ← Real.rpow_mul hk_pos.le]
        ring_nf
      have h_rhs : 4 ^ (p + 1) * C₁ ^ 2 * R ^ 2 = (2 ^ (p + 1) * C₁ * R) ^ 2 := by
        have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
        have h4p : (4 : ℝ) ^ (p + 1) = ((2 : ℝ) ^ (p + 1)) ^ (2 : ℕ) := by
          rw [h4, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (p + 1)) 2, ← Real.rpow_mul (by norm_num),
            Nat.cast_ofNat, mul_comm 2 (p + 1)]
        rw [h4p]
        ring
      rw [h_lhs, h_rhs]
      exact sq_lt_sq.mpr (by
        rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hk_pos p) hε),
          abs_of_nonneg (by positivity)]
        exact h_mul_rpow)
    have h_div_lt : (((k : ℝ) + 1) ^ (2 * p) * ε ^ 2) / α < Real.log 2 := by
      rw [div_lt_iff₀ hα_pos]
      have h_branch : (4 ^ (p + 1) * C₁ ^ 2 * R ^ 2) / Real.log 2 ≤ α := by
        dsimp [α]
        linarith [le_max_right (8 * C * (γ * b) ^ 2) ((4 ^ (p + 1) * C₁ ^ 2 * R ^ 2) / Real.log 2)]
      have h_mul_log : 4 ^ (p + 1) * C₁ ^ 2 * R ^ 2 ≤ α * Real.log 2 :=
        (div_le_iff₀ hlog2_pos).mp h_branch
      linarith
    have h_exp_gt : 1 ≤ 2 * Real.exp (-(((k : ℝ) + 1) ^ (2 * p) * ε ^ 2) / α) := by
      have h1 : Real.exp (-Real.log 2) < Real.exp (-(((k : ℝ) + 1) ^ (2 * p) * ε ^ 2) / α) := by
        refine Real.exp_lt_exp.mpr ?_
        have : -Real.log 2 < -((((k : ℝ) + 1) ^ (2 * p) * ε ^ 2) / α) := neg_lt_neg h_div_lt
        simpa [neg_div] using this
      rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1
      linarith
    exact measureReal_le_one.trans h_exp_gt
  · push Not at hDk
    let L : ℕ → H →L[ℝ] H := fun i ↦ (i : ℝ)⁻¹ • eulerProd A i k
    let Y : ℕ → Ω → H := fun i ω ↦ L i (ξ i ω)
    let d : ℕ → ℝ := fun i ↦ ‖L i‖ * b
    let s : Finset ℕ := Finset.Icc 1 k
    have hY_indep : iIndepFun Y P :=
      h_indep.comp (fun i x ↦ L i x) (fun i ↦ (L i).continuous.measurable)
    have hY_meas : ∀ i ∈ s, AEStronglyMeasurable (Y i) P := fun i _ ↦
      (L i).continuous.comp_aestronglyMeasurable (h_meas i)
    have hY_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂P = 0 := by
      intro i _
      dsimp [Y]
      have h_int : Integrable (ξ i) P := Integrable.of_bound (h_meas i) b (h_bound i)
      rw [(L i).integral_comp_comm h_int, h_mean i, map_zero]
    have hd_nonneg : ∀ i ∈ s, 0 ≤ d i := fun i _ ↦ by dsimp [d]; positivity
    have hY_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ d i := by
      intro i _
      filter_upwards [h_bound i] with ω hω
      calc
        ‖L i (ξ i ω)‖ ≤ ‖L i‖ * ‖ξ i ω‖ := (L i).le_opNorm _
        _ ≤ ‖L i‖ * b := mul_le_mul_of_nonneg_left hω (norm_nonneg _)
    have h_sub_event : {ω | ε < ‖X_next ω - xEx‖} ∩ {ω | ‖x₁ ω - xEx‖ ≤ R} ⊆
        {ω | ε / 2 < ‖∑ i ∈ s, Y i ω‖} := by
      rintro ω ⟨hω_gt, hω_x1⟩
      simp only [Set.mem_ofPred_eq] at hω_gt hω_x1 ⊢
      have h_decomp := robbinsMonroSeq_sub_exact A hex (x₁ ω) (fun j ↦ ξ j ω) hk
      have h_det : ‖eulerProd A 0 k (x₁ ω - xEx)‖ ≤ ε / 2 := by
        calc
          ‖eulerProd A 0 k (x₁ ω - xEx)‖ ≤ ‖eulerProd A 0 k‖ * ‖x₁ ω - xEx‖ :=
            (eulerProd A 0 k).le_opNorm _
          _ ≤ ‖eulerProd A 0 k‖ * R := mul_le_mul_of_nonneg_left hω_x1 (norm_nonneg _)
          _ = D_k := rfl
          _ ≤ ε / 2 := hDk
      have h_tri : ‖X_next ω - xEx‖ ≤
          ‖eulerProd A 0 k (x₁ ω - xEx)‖ + ‖∑ i ∈ s, Y i ω‖ := by
        dsimp [X_next, Y, L, s]
        rw [h_decomp]
        refine (norm_add_le _ _).trans_eq ?_
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      linarith
    have h_meas_le : P.real {ω | ε < ‖X_next ω - xEx‖} ≤
        P.real {ω | ε / 2 < ‖∑ i ∈ s, Y i ω‖} := by
      have h_ae_eq :
          {ω | ε < ‖X_next ω - xEx‖} ∩ {ω | ‖x₁ ω - xEx‖ ≤ R} =ᵐ[P]
            {ω | ε < ‖X_next ω - xEx‖} :=
        inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.mpr (ae_iff.mp hx₁_bound))
      rw [← measureReal_congr h_ae_eq]
      exact measureReal_mono h_sub_event
    set V : ℝ := ∑ i ∈ s, d i ^ 2
    have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hV_nonneg with hV0 | hV_pos
    · have hd0 : ∀ i ∈ s, d i = 0 := by
        intro i hi
        have hsq0 : d i ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hV0.symm i hi
        exact sq_eq_zero_iff.mp hsq0
      have hY0 : ∀ i ∈ s, ∀ᵐ ω ∂P, Y i ω = 0 := by
        intro i hi
        filter_upwards [hY_bound i hi] with ω hω
        rw [hd0 i hi] at hω
        exact norm_le_zero_iff.mp hω
      have hsum0 : ∀ᵐ ω ∂P, ∑ i ∈ s, Y i ω = 0 := by
        have h_all : ∀ᵐ ω ∂P, ∀ i ∈ s, Y i ω = 0 :=
          (s.eventually_all (l := ae P)).mpr hY0
        filter_upwards [h_all] with ω hω
        exact Finset.sum_eq_zero hω
      have h_tail_zero : P.real {ω | ε / 2 < ‖∑ i ∈ s, Y i ω‖} = 0 := by
        have h_empty_ae : ∀ᵐ ω ∂P, ω ∉ {ω | ε / 2 < ‖∑ i ∈ s, Y i ω‖} := by
          filter_upwards [hsum0] with ω hω
          simp [hω]
          linarith
        have h_null : P {ω | ε / 2 < ‖∑ i ∈ s, Y i ω‖} = 0 := by
          simpa using ae_iff.mp h_empty_ae
        simp [Measure.real, h_null]
      refine h_meas_le.trans ?_
      rw [h_tail_zero]
      positivity
    · have hV_le : V ≤ (C * (γ * b) ^ 2) / ((k : ℝ) + 1) ^ (2 * p) := by
        have h_factor : V = b ^ 2 * ∑ i ∈ s, ‖L i‖ ^ 2 := by
          dsimp [V, d]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [h_factor]
        calc
          b ^ 2 * ∑ i ∈ s, ‖L i‖ ^ 2
            ≤ b ^ 2 * (C * (γ ^ 2 / ((k : ℝ) + 1) ^ (2 * p))) :=
                mul_le_mul_of_nonneg_left (h_sum_sq k hk) (sq_nonneg b)
          _ = (C * (γ * b) ^ 2) / ((k : ℝ) + 1) ^ (2 * p) := by ring
      obtain ⟨K, hK_comp, hK_sep, hY_mem⟩ := exists_separable_submodule_ae_mem s Y hY_meas
      have : CompleteSpace K := hK_comp
      have : TopologicalSpace.SeparableSpace K := hK_sep
      have : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
      let : MeasurableSpace K := borel K
      have : BorelSpace K := ⟨rfl⟩
      let Y' : ℕ → Ω → K := fun i ω ↦ K.orthogonalProjectionOnto (Y i ω)
      have hY'_indep : iIndepFun Y' P :=
        hY_indep.comp (fun _ x ↦ K.orthogonalProjectionOnto x)
          (fun _ ↦ K.orthogonalProjectionOnto.continuous.measurable)
      have hY'_meas : ∀ i ∈ s, AEStronglyMeasurable (Y' i) P := fun i hi ↦
        K.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable (hY_meas i hi)
      have hY'_mean : ∀ i ∈ s, ∫ ω, Y' i ω ∂P = 0 := by
        intro i hi
        have h_int : Integrable (Y i) P :=
          Integrable.of_bound (hY_meas i hi) (d i) (hY_bound i hi)
        rw [K.orthogonalProjectionOnto.integral_comp_comm h_int, hY_mean i hi, map_zero]
      have hY'_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖Y' i ω‖ ≤ d i := by
        intro i hi
        filter_upwards [hY_bound i hi] with ω hω
        exact (K.norm_orthogonalProjectionOnto_apply_le (Y i ω)).trans hω
      have h_all_mem : ∀ᵐ ω ∂P, ∀ i ∈ s, Y i ω ∈ K :=
        (s.eventually_all (l := ae P)).mpr hY_mem
      have h_set_ae :
          {ω | ε / 2 < ‖∑ i ∈ s, Y i ω‖} =ᵐ[P]
            {ω | ε / 2 < ‖∑ i ∈ s, Y' i ω‖} := by
        filter_upwards [h_all_mem] with ω hω
        have hsum_coe : ((∑ i ∈ s, Y' i ω : K) : H) = ∑ i ∈ s, Y i ω := by
          change K.subtype (∑ i ∈ s, Y' i ω) = ∑ i ∈ s, Y i ω
          rw [map_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          change ((K.orthogonalProjectionOnto (Y i ω) : K) : H) = Y i ω
          rw [K.coe_orthogonalProjectionOnto_apply, K.starProjection_eq_self_iff.mpr (hω i hi)]
        have hnorm_eq : ‖∑ i ∈ s, Y' i ω‖ = ‖∑ i ∈ s, Y i ω‖ := by
          change ‖((∑ i ∈ s, Y' i ω : K) : H)‖ = ‖∑ i ∈ s, Y i ω‖
          rw [hsum_coe]
        simp [hnorm_eq]
      have h_pinelis := hY'_indep.measureReal_norm_sum_gt_le_of_norm_le
        hY'_meas hY'_mean hd_nonneg hY'_bound hV_pos (half_pos hε).le
      rw [measureReal_congr h_set_ae] at h_meas_le
      refine (h_meas_le.trans h_pinelis).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have h_denom : 2 * V ≤ 2 * (C * (γ * b) ^ 2 / ((k : ℝ) + 1) ^ (2 * p)) := by
        linarith
      have h_pos1 : 0 < 2 * V := mul_pos two_pos hV_pos
      have h_step1 : (ε / 2) ^ 2 / (2 * (C * (γ * b) ^ 2 / ((k : ℝ) + 1) ^ (2 * p))) ≤
          (ε / 2) ^ 2 / (2 * V) :=
        div_le_div_of_nonneg_left (sq_nonneg _) h_pos1 h_denom
      have h_step2 : (ε / 2) ^ 2 / (2 * (C * (γ * b) ^ 2 / ((k : ℝ) + 1) ^ (2 * p))) =
          (((k : ℝ) + 1) ^ (2 * p) * ε ^ 2) / (8 * C * (γ * b) ^ 2) := by
        field_simp [(by positivity : ((k : ℝ) + 1) ^ (2 * p) ≠ 0),
          (by positivity : 8 * C * (γ * b) ^ 2 ≠ 0)]
        ring
      have h_step3 : (((k : ℝ) + 1) ^ (2 * p) * ε ^ 2) / α ≤
          (((k : ℝ) + 1) ^ (2 * p) * ε ^ 2) / (8 * C * (γ * b) ^ 2) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        dsimp [α]
        linarith [le_max_left (8 * C * (γ * b) ^ 2) ((4 ^ (p + 1) * C₁ ^ 2 * R ^ 2) / Real.log 2)]
      change -(ε / 2) ^ 2 / (2 * V) ≤ -(((k : ℝ) + 1) ^ (2 * p) * ε ^ 2) / α
      rw [neg_div, neg_div]
      exact neg_le_neg (h_step3.trans (h_step2.symm ▸ h_step1))

/-- **Corollary 1 Part 1 (Eq. (22), `articlef.tex:620-626`):** Under the hypotheses of Theorem 1,
the Robbins–Monro procedure (Eq. (4), `articlef.tex:294-308`) converges almost completely (`a.co`)
to the exact solution $x_{\mathrm{ex}}$. -/
theorem robbinsMonro_tendstoAlmostCompletely
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H]
    {P : Measure Ω} {A : H →L[ℝ] H} {δ : ℝ} (hδ : 0 < δ)
    (hspec : ∀ z ∈ spectrum ℂ A.complexify, δ ≤ z.re)
    {rhs xEx : H} (hex : A xEx = rhs)
    {x₁ : Ω → H} {R : ℝ} (hR : 0 ≤ R) (hx₁_bound : ∀ᵐ ω ∂P, ‖x₁ ω - xEx‖ ≤ R)
    {ξ : ℕ → Ω → H} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ k : ℕ, AEStronglyMeasurable (ξ k) P)
    (h_mean : ∀ k : ℕ, ∫ ω, ξ k ω ∂P = 0)
    {b : ℝ} (hb : 0 < b) (h_bound : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖ξ k ω‖ ≤ b) :
    TendstoAlmostCompletely P
      (fun k ω ↦ robbinsMonroSeq A rhs (x₁ ω) (fun j ↦ ξ j ω) k)
      (fun _ ↦ xEx) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨p, hp_pos, _, α, hα_pos, h_tail⟩ :=
    robbinsMonro_tail_bound hδ hspec hex hR hx₁_bound h_indep h_meas h_mean hb h_bound
  refine tendstoAlmostCompletely_iff_summable_measureReal.mpr fun ε hε ↦ ?_
  have h_summ : Summable fun k : ℕ ↦
      2 * Real.exp (-(ε ^ 2 / α) * ((k : ℝ) + 1) ^ (2 * p)) :=
    (summable_exp_neg_mul_rpow (div_pos (sq_pos_of_pos hε) hα_pos) (by positivity)).mul_left 2
  refine Summable.of_norm_bounded_eventually_nat h_summ ?_
  rw [eventually_atTop]
  refine ⟨1, fun k hk ↦ ?_⟩
  rw [Real.norm_of_nonneg measureReal_nonneg]
  refine (h_tail ε hε k hk).trans_eq ?_
  congr 2
  ring

/-- **Almost sure convergence corollary of Corollary 1 Part 1 (Eq. (22)):** under the hypotheses
of Theorem 1, $X_{(k+1)} \to x_{\mathrm{ex}}$ almost surely as $k \to \infty$. -/
theorem robbinsMonro_tendsto_ae
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H]
    {P : Measure Ω} {A : H →L[ℝ] H} {δ : ℝ} (hδ : 0 < δ)
    (hspec : ∀ z ∈ spectrum ℂ A.complexify, δ ≤ z.re)
    {rhs xEx : H} (hex : A xEx = rhs)
    {x₁ : Ω → H} {R : ℝ} (hR : 0 ≤ R) (hx₁_bound : ∀ᵐ ω ∂P, ‖x₁ ω - xEx‖ ≤ R)
    {ξ : ℕ → Ω → H} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ k : ℕ, AEStronglyMeasurable (ξ k) P)
    (h_mean : ∀ k : ℕ, ∫ ω, ξ k ω ∂P = 0)
    {b : ℝ} (hb : 0 < b) (h_bound : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖ξ k ω‖ ≤ b) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ robbinsMonroSeq A rhs (x₁ ω) (fun j ↦ ξ j ω) (k + 1))
      atTop (𝓝 xEx) :=
  (robbinsMonro_tendstoAlmostCompletely hδ hspec hex hR hx₁_bound
    h_indep h_meas h_mean hb h_bound).tendsto_ae

/-- **Corollary 1 Part 2 (Eq. (23), `articlef.tex:628-632`, sharp polynomial convergence rate):**
under the hypotheses of Theorem 1, there exists $p \in (0, 1/2)$ such that for every $0 < r < p$
and every $A_0 > 0$,
$$\sum_{k=1}^{+\infty}
  \mathbb{P}\bigl(\|X_{(k+1)} - x_{\mathrm{ex}}\| > A_0 k^{-r}\bigr) < +\infty$$
and almost surely $\|X_{(k+1)} - x_{\mathrm{ex}}\| = O(k^{-r})$ as $k \to \infty$. -/
theorem robbinsMonro_polynomial_rate
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H]
    {P : Measure Ω} {A : H →L[ℝ] H} {δ : ℝ} (hδ : 0 < δ)
    (hspec : ∀ z ∈ spectrum ℂ A.complexify, δ ≤ z.re)
    {rhs xEx : H} (hex : A xEx = rhs)
    {x₁ : Ω → H} {R : ℝ} (hR : 0 ≤ R) (hx₁_bound : ∀ᵐ ω ∂P, ‖x₁ ω - xEx‖ ≤ R)
    {ξ : ℕ → Ω → H} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ k : ℕ, AEStronglyMeasurable (ξ k) P)
    (h_mean : ∀ k : ℕ, ∫ ω, ξ k ω ∂P = 0)
    {b : ℝ} (hb : 0 < b) (h_bound : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖ξ k ω‖ ≤ b) :
    ∃ p : ℝ, 0 < p ∧ p < 1 / 2 ∧
      (∀ r : ℝ, 0 < r → r < p → ∀ A₀ : ℝ, 0 < A₀ →
        Summable fun k : ℕ ↦
          P.real {ω | A₀ * ((k : ℝ) + 1) ^ (-r) <
            ‖robbinsMonroSeq A rhs (x₁ ω) (fun j ↦ ξ j ω) (k + 1) - xEx‖}) ∧
      (∀ r : ℝ, 0 < r → r < p → ∀ᵐ ω ∂P,
        Asymptotics.IsBigO atTop
          (fun k : ℕ ↦ robbinsMonroSeq A rhs (x₁ ω) (fun j ↦ ξ j ω) (k + 1) - xEx)
          (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-r))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨p, hp_pos, hp_half, α, hα_pos, h_tail⟩ :=
    robbinsMonro_tail_bound hδ hspec hex hR hx₁_bound h_indep h_meas h_mean hb h_bound
  have h_summ_rate : ∀ r : ℝ, 0 < r → r < p → ∀ A₀ : ℝ, 0 < A₀ →
      Summable fun k : ℕ ↦
        P.real {ω | A₀ * ((k : ℝ) + 1) ^ (-r) <
          ‖robbinsMonroSeq A rhs (x₁ ω) (fun j ↦ ξ j ω) (k + 1) - xEx‖} := by
    intro r hr hrp A₀ hA₀
    have hq_pos : 0 < 2 * (p - r) := by linarith
    have hc_pos : 0 < A₀ ^ 2 / α := div_pos (sq_pos_of_pos hA₀) hα_pos
    have h_maj : Summable fun k : ℕ ↦
        2 * Real.exp (-(A₀ ^ 2 / α) * ((k : ℝ) + 1) ^ (2 * (p - r))) :=
      (summable_exp_neg_mul_rpow hc_pos hq_pos).mul_left 2
    refine Summable.of_norm_bounded_eventually_nat h_maj ?_
    rw [eventually_atTop]
    refine ⟨1, fun k hk ↦ ?_⟩
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let ε : ℝ := A₀ * ((k : ℝ) + 1) ^ (-r)
    have hε : 0 < ε := by dsimp [ε]; positivity
    refine (h_tail ε hε k hk).trans_eq ?_
    congr 2
    dsimp [ε]
    have hrpow_sq : (((k : ℝ) + 1) ^ (-r)) ^ 2 = ((k : ℝ) + 1) ^ (-2 * r) := by
      rw [← Real.rpow_natCast (((k : ℝ) + 1) ^ (-r)) 2, ← Real.rpow_mul hk_pos.le]
      ring_nf
    calc
      -(((k : ℝ) + 1) ^ (2 * p) * (A₀ * ((k : ℝ) + 1) ^ (-r)) ^ 2) / α
        = -(A₀ ^ 2 / α) * (((k : ℝ) + 1) ^ (2 * p) * (((k : ℝ) + 1) ^ (-r)) ^ 2) := by ring
      _ = -(A₀ ^ 2 / α) * (((k : ℝ) + 1) ^ (2 * p) * ((k : ℝ) + 1) ^ (-2 * r)) := by rw [hrpow_sq]
      _ = -(A₀ ^ 2 / α) * ((k : ℝ) + 1) ^ (2 * (p - r)) := by
            rw [← Real.rpow_add hk_pos]
            congr 2
            ring
  refine ⟨p, hp_pos, hp_half, h_summ_rate, fun r hr hrp ↦ ?_⟩
  let E_set : ℕ → Set Ω := fun k ↦
    {ω | ((k : ℝ) + 1) ^ (-r) <
      ‖robbinsMonroSeq A rhs (x₁ ω) (fun j ↦ ξ j ω) (k + 1) - xEx‖}
  have h_summ1 := h_summ_rate r hr hrp 1 zero_lt_one
  have h_tsum_ne_top : (∑' k : ℕ, P (E_set k)) ≠ ⊤ := by
    have h_eq : (fun k : ℕ ↦ P (E_set k)) = fun k : ℕ ↦ ENNReal.ofReal (P.real (E_set k)) := by
      ext k
      exact (ENNReal.ofReal_toReal (measure_ne_top P (E_set k))).symm
    have h_summ1' : Summable fun k : ℕ ↦ P.real (E_set k) := by
      simpa [E_set] using h_summ1
    rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) h_summ1']
    exact ENNReal.ofReal_ne_top
  have h_ae_not_mem : ∀ᵐ ω ∂P, ω ∉ limsup E_set atTop := by
    rw [ae_iff]
    simpa using measure_limsup_atTop_eq_zero h_tsum_ne_top
  filter_upwards [h_ae_not_mem] with ω hω
  rw [limsup_eq_iInf_iSup_of_nat] at hω
  change ω ∉ ⋂ n : ℕ, ⋃ i : ℕ, ⋃ (_ : n ≤ i), E_set i at hω
  rw [Set.mem_iInter] at hω
  push Not at hω
  rcases hω with ⟨N, hN⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩⟩
  have hnot : ω ∉ E_set k := fun hmem ↦ hN (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hmem⟩⟩)
  simp only [E_set, Set.mem_ofPred_eq, not_lt] at hnot
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _), one_mul]
  exact hnot

end ConvergenceTheorems

/-! ### 3. End-to-End Hybrid Crank–Nicolson / Robbins–Monro Convergence Theorem -/

section EndToEndHybrid

/-- **Main Hybrid Theorem (Eqs. (1)–(4), (15), (22)–(23)):**
For the 1-D heat equation discretized by Crank–Nicolson with positive diffusivity
$D > 0$, time step $\Delta t > 0$, spatial step $\Delta x > 0$, and $M = N - 1$ interior grid
nodes satisfying `crankNicolsonStencilResidual D dt dx u n m = 0` for all $1 \le n \le M$, the
left-hand side matrix $A_{m+1}$ satisfies $\mathrm{Re}(z) \ge 2 > 0$ on
$\sigma_{\mathbb{C}}((A_{m+1})_{\mathbb{C}})$, the interior slice $u_{m+1} \in \mathbb{R}^M$ solves
$A_{m+1} u_{m+1} = B_m u_m + w_m - r_{m+1}$ (Eqs. (2)–(3), `articlef.tex:220, 286`), and for any
independent zero-mean bounded noise sequence $(\xi_{(k)})_{k \ge 1}$ in $\mathbb{R}^M$, the
Robbins–Monro iterates (`robbinsMonroSeq`) converge almost completely (`a.co`, Eq. (22)) and almost
surely to $u_{m+1}$ with polynomial rate $O(k^{-r})$ almost surely for every $0 < r < p$. -/
theorem hybrid_crankNicolson_robbinsMonro_convergence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : ℕ) {D dt dx : ℝ} (hD : 0 < D) (hdt : 0 < dt) (hdx : 0 < dx)
    (u : ℕ → ℕ → ℝ) (m : ℕ)
    (h_stencil : ∀ n : ℕ, 1 ≤ n → n ≤ M →
      crankNicolsonStencilResidual D dt dx u n m = 0)
    {x₁ : Ω → EuclideanSpace ℝ (Fin M)} {R : ℝ} (hR : 0 ≤ R)
    (hx₁_bound :
      ∀ᵐ ω ∂P, ‖x₁ ω - (WithLp.equiv 2 (Fin M → ℝ)).symm
        (fun i ↦ u (i.1 + 1) (m + 1))‖ ≤ R)
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin M)} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ k : ℕ, AEStronglyMeasurable (ξ k) P)
    (h_mean : ∀ k : ℕ, ∫ ω, ξ k ω ∂P = 0)
    {b : ℝ} (hb : 0 < b) (h_bound : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖ξ k ω‖ ≤ b) :
    let a := crankNicolsonRatio D dt dx
    let uₘ : EuclideanSpace ℝ (Fin M) :=
      (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦ u (i.1 + 1) m
    let uₘ₁ : EuclideanSpace ℝ (Fin M) :=
      (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦ u (i.1 + 1) (m + 1)
    let rₘ₁ := crankNicolsonBoundaryLHS M a (u 0 (m + 1)) (u (M + 1) (m + 1))
    let wₘ := crankNicolsonBoundaryRHS M a (u 0 m) (u (M + 1) m)
    let rhs := crankNicolsonRHS M a uₘ + wₘ - rₘ₁
    (∀ z ∈ spectrum ℂ (crankNicolsonLHS M a).complexify, 2 ≤ z.re) ∧
      crankNicolsonLHS M a uₘ₁ = rhs ∧
      TendstoAlmostCompletely P
        (fun k ω ↦ robbinsMonroSeq (crankNicolsonLHS M a) rhs (x₁ ω) (fun j ↦ ξ j ω) k)
        (fun _ ↦ uₘ₁) ∧
      (∀ᵐ ω ∂P, Tendsto
        (fun k : ℕ ↦ robbinsMonroSeq (crankNicolsonLHS M a) rhs (x₁ ω) (fun j ↦ ξ j ω) (k + 1))
        atTop (𝓝 uₘ₁)) ∧
      (∃ p : ℝ, 0 < p ∧ p < 1 / 2 ∧
        ∀ r : ℝ, 0 < r → r < p → ∀ᵐ ω ∂P,
          Asymptotics.IsBigO atTop
            (fun k : ℕ ↦
              robbinsMonroSeq (crankNicolsonLHS M a) rhs (x₁ ω) (fun j ↦ ξ j ω) (k + 1) - uₘ₁)
            (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-r))) := by
  intro a uₘ uₘ₁ rₘ₁ wₘ rhs
  have ha : 0 ≤ a := crankNicolsonRatio_nonneg hD.le hdt.le
  have hspec : ∀ z ∈ spectrum ℂ (crankNicolsonLHS M a).complexify, (2 : ℝ) ≤ z.re :=
    fun z hz ↦ crankNicolsonLHS_complexify_spectralAbscissa_ge_two ha hz
  let uPrev : Fin (M + 2) → ℝ := fun j ↦ u j.1 m
  let uNext : Fin (M + 2) → ℝ := fun j ↦ u j.1 (m + 1)
  have h_stencil_fin : ∀ i : Fin M,
      a * uPrev i.castSucc.castSucc + (2 - 2 * a) * uPrev i.castSucc.succ +
          a * uPrev i.succ.succ =
        -a * uNext i.castSucc.castSucc + (2 + 2 * a) * uNext i.castSucc.succ -
          a * uNext i.succ.succ := by
    intro i
    have h0 := (crankNicolsonStencilResidual_eq_zero_iff hdt.ne' hdx.ne' u (i.1 + 1) m).mp
      (h_stencil (i.1 + 1) (by omega) (by omega))
    simpa [uPrev, uNext, a, Nat.add_sub_cancel] using h0
  have hequiv := crankNicolson_matrix_system_iff_stencil M a uPrev uNext
  have h_ck1 : crankNicolsonLHS M a uₘ₁ + rₘ₁ = crankNicolsonRHS M a uₘ + wₘ := by
    simpa [uPrev, uNext, uₘ, uₘ₁, rₘ₁, wₘ, Fin.last] using hequiv.2.mpr h_stencil_fin
  have hex : crankNicolsonLHS M a uₘ₁ = rhs := eq_sub_of_add_eq h_ck1
  obtain ⟨p, hp_pos, hp_half, _, h_bigo⟩ :=
    robbinsMonro_polynomial_rate zero_lt_two hspec hex hR hx₁_bound
      h_indep h_meas h_mean hb h_bound
  exact ⟨hspec, hex,
    robbinsMonro_tendstoAlmostCompletely zero_lt_two hspec hex hR hx₁_bound
      h_indep h_meas h_mean hb h_bound,
    robbinsMonro_tendsto_ae zero_lt_two hspec hex hR hx₁_bound
      h_indep h_meas h_mean hb h_bound,
    ⟨p, hp_pos, hp_half, h_bigo⟩⟩

/-- **Non-degenerate joint-satisfiability witness:** on $M = 2$ interior grid points ($N = 3$
subintervals) with $D = \Delta t = \Delta x = 1$ ($a = 1 > 0$), continuous steady linear heat
profile $u_{\mathrm{cont}}(x, t) = x$ solving `IsHeatEquationSolution Set.univ 1 f u_cont`,
discrete grid values $u_{n,m} = n$ satisfying the Crank–Nicolson stencil identically with non-zero
solution $u_{m+1} = (1, 2) \ne 0$ and non-zero boundary vectors $r_{m+1}, w_m \ne 0$, and i.i.d.\
symmetric Rademacher perturbations along the first coordinate on $\Omega = \mathbb{N} \to
\mathrm{Bool}$, all hypotheses of `hybrid_crankNicolson_robbinsMonro_convergence` hold jointly
without degeneracy. -/
theorem hybrid_crankNicolson_robbinsMonro_nondegenerate_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (M : ℕ) (D dt dx : ℝ) (f : ℝ → ℝ) (u_cont : ℝ → ℝ → ℝ) (u : ℕ → ℕ → ℝ) (m : ℕ)
      (x₁ : Ω → EuclideanSpace ℝ (Fin M)) (R : ℝ)
      (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (b : ℝ),
      IsProbabilityMeasure P ∧
      2 ≤ M ∧ 0 < D ∧ 0 < dt ∧ 0 < dx ∧
      IsHeatEquationSolution Set.univ D f u_cont ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ M → crankNicolsonStencilResidual D dt dx u n m = 0) ∧
      ((WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦ u (i.1 + 1) (m + 1)) ≠ 0 ∧
      crankNicolsonBoundaryLHS M (crankNicolsonRatio D dt dx) (u 0 (m + 1)) (u (M + 1) (m + 1)) ≠
        0 ∧
      crankNicolsonBoundaryRHS M (crankNicolsonRatio D dt dx) (u 0 m) (u (M + 1) m) ≠ 0 ∧
      0 ≤ R ∧
      (∀ᵐ ω ∂P, ‖x₁ ω - (WithLp.equiv 2 (Fin M → ℝ)).symm
        (fun i ↦ u (i.1 + 1) (m + 1))‖ ≤ R) ∧
      iIndepFun ξ P ∧
      (∀ k : ℕ, AEStronglyMeasurable (ξ k) P) ∧
      (∀ k : ℕ, ∫ ω, ξ k ω ∂P = 0) ∧
      0 < b ∧ (∀ k : ℕ, ∀ᵐ ω ∂P, ‖ξ k ω‖ ≤ b) ∧
      (∃ ω : Ω, ξ 0 ω ≠ 0) ∧
      let a := crankNicolsonRatio D dt dx
      let uₘ : EuclideanSpace ℝ (Fin M) :=
        (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦ u (i.1 + 1) m
      let uₘ₁ : EuclideanSpace ℝ (Fin M) :=
        (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦ u (i.1 + 1) (m + 1)
      let rₘ₁ := crankNicolsonBoundaryLHS M a (u 0 (m + 1)) (u (M + 1) (m + 1))
      let wₘ := crankNicolsonBoundaryRHS M a (u 0 m) (u (M + 1) m)
      let rhs := crankNicolsonRHS M a uₘ + wₘ - rₘ₁
      TendstoAlmostCompletely P
        (fun k ω ↦ robbinsMonroSeq (crankNicolsonLHS M a) rhs (x₁ ω) (fun j ↦ ξ j ω) k)
        (fun _ ↦ uₘ₁) ∧
      (∀ᵐ ω ∂P, Tendsto
        (fun k : ℕ ↦ robbinsMonroSeq (crankNicolsonLHS M a) rhs (x₁ ω) (fun j ↦ ξ j ω) (k + 1))
        atTop (𝓝 uₘ₁)) := by
  let Ω := ℕ → Bool
  let μBool : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hμBool_prob : IsProbabilityMeasure μBool := ⟨by simp [μBool, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ μBool)
  let M : ℕ := 2
  let f : ℝ → ℝ := fun x ↦ x
  let u_cont : ℝ → ℝ → ℝ := fun x _ ↦ x
  let u : ℕ → ℕ → ℝ := fun n _ ↦ (n : ℝ)
  let uₘ₁ : EuclideanSpace ℝ (Fin M) :=
    (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦ u (i.1 + 1) 1
  let x₁ : Ω → EuclideanSpace ℝ (Fin M) := fun _ ↦ 0
  let R : ℝ := ‖uₘ₁‖
  let e₀ : EuclideanSpace ℝ (Fin M) :=
    (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦ if i.1 = 0 then (1 : ℝ) else 0
  let φ : Bool → EuclideanSpace ℝ (Fin M) := fun b ↦ (if b then (1 : ℝ) else (-1 : ℝ)) • e₀
  let ξ : ℕ → Ω → EuclideanSpace ℝ (Fin M) := fun k ω ↦ φ (ω k)
  have hpde : IsHeatEquationSolution Set.univ 1 f u_cont := by
    rw [isHeatEquationSolution_iff]
    refine ⟨fun x _ t _ ↦ ?_, fun _ _ ↦ rfl⟩
    refine ⟨differentiableAt_const x, differentiableAt_id, ?_, ?_⟩
    · have hd : deriv (fun y : ℝ ↦ y) = fun _ ↦ (1 : ℝ) := by
        ext y; exact deriv_id y
      rw [hd]
      exact differentiableAt_const (1 : ℝ)
    · rw [heatEquationResidual_def]
      dsimp [u_cont]
      have hd : deriv (fun y : ℝ ↦ y) = fun _ ↦ (1 : ℝ) := by
        ext y; exact deriv_id y
      rw [deriv_const, hd, deriv_const]
      ring
  have h_stencil : ∀ n : ℕ, 1 ≤ n → n ≤ M → crankNicolsonStencilResidual 1 1 1 u n 0 = 0 := by
    intro n hn _
    rw [crankNicolsonStencilResidual_eq_zero_iff one_ne_zero one_ne_zero]
    dsimp [u]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hsub]
    push_cast
    ring
  have ha_eq : crankNicolsonRatio 1 1 1 = 1 := by
    rw [crankNicolsonRatio_def]
    norm_num
  have hu_ne : uₘ₁ ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v 0) h0
    simp [uₘ₁, u] at hcoord
  have hr_ne : crankNicolsonBoundaryLHS M (crankNicolsonRatio 1 1 1) (u 0 1) (u (M + 1) 1) ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v 1) h0
    simp [crankNicolsonBoundaryLHS_apply, ha_eq, M, u] at hcoord
  have hw_ne : crankNicolsonBoundaryRHS M (crankNicolsonRatio 1 1 1) (u 0 0) (u (M + 1) 0) ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v 1) h0
    simp [crankNicolsonBoundaryRHS_apply, ha_eq, M, u] at hcoord
  have hx₁_bound : ∀ᵐ ω ∂P, ‖x₁ ω - uₘ₁‖ ≤ R :=
    Eventually.of_forall fun _ ↦ by simp [x₁, R]
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have h_indep : iIndepFun ξ P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μBool) (X := fun _ b ↦ φ b) (fun _ ↦ hφ_meas)
  have h_meas : ∀ k : ℕ, AEStronglyMeasurable (ξ k) P := fun k ↦
    (hφ_meas.comp (measurable_pi_apply k)).aestronglyMeasurable
  have h_eval (k : ℕ) : MeasurePreserving (fun ω : Ω ↦ ω k) P μBool :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μBool) k
  have h_mean : ∀ k : ℕ, ∫ ω, ξ k ω ∂P = 0 := by
    intro k
    have h_meas_f : AEStronglyMeasurable φ μBool := hφ_meas.aestronglyMeasurable
    have h_int : ∫ ω, ξ k ω ∂P = ∫ b : Bool, φ b ∂μBool := by
      rw [← (h_eval k).map_eq]
      exact (integral_map (h_eval k).measurable.aemeasurable
        ((h_eval k).map_eq.symm ▸ h_meas_f)).symm
    rw [h_int, integral_fintype Integrable.of_finite]
    have ht : μBool.real {true} = 1 / 2 := by simp [μBool, Measure.real]
    have hf : μBool.real {false} = 1 / 2 := by simp [μBool, Measure.real]
    simp [ht, hf, φ, neg_smul]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  have h_bound : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖ξ k ω‖ ≤ (1 : ℝ) := by
    intro k
    refine Eventually.of_forall fun ω ↦ ?_
    dsimp [ξ, φ]
    split_ifs <;> simp [he₀_norm]
  have h_nontriv : ∃ ω : Ω, ξ 0 ω ≠ 0 := by
    refine ⟨fun _ ↦ true, fun h0 ↦ ?_⟩
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v 0) h0
    simp [ξ, φ, e₀] at hcoord
  have hconv := hybrid_crankNicolson_robbinsMonro_convergence M zero_lt_one zero_lt_one zero_lt_one
    u 0 h_stencil (norm_nonneg uₘ₁) hx₁_bound h_indep h_meas h_mean zero_lt_one h_bound
  exact ⟨Ω, inferInstance, P, M, 1, 1, 1, f, u_cont, u, 0, x₁, R, ξ, 1,
    inferInstance, le_rfl, zero_lt_one, zero_lt_one, zero_lt_one, hpde,
    h_stencil, hu_ne, hr_ne, hw_ne, norm_nonneg uₘ₁, hx₁_bound,
    h_indep, h_meas, h_mean, zero_lt_one, h_bound, h_nontriv,
    hconv.2.2.1, hconv.2.2.2.1⟩

end EndToEndHybrid

end Papers.arxiv_2210_02536
