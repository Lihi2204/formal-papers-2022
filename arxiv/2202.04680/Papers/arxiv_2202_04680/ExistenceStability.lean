module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Johannes Schwab, Sebastien
   Court, Elke Gizewski, Markus Haltmeier, "Lifting-based variational multiclass segmentation
   algorithm: design, convergence analysis, and implementation with applications in medical
   imaging", arXiv:2202.04680 (v3), https://arxiv.org/abs/2202.04680. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04680.ReducedFormulation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
import TauCeti.Topology.Instances.ENNReal

/-!
# Existence and Stability of Variational Multiclass Segmentation Minimizers

Formalizes Section 2.3 (Theorem 2.4) and Section 2.4 (Theorem 2.5) of Gruber et al.
(`arXiv:2202.04680v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04680.exists_tendsto_subseq_of_abs_le`: sequential compactness of bounded
  prototype sequences in `(Fin K → ℝ) × (Fin K → ℝ)`.
* `Papers.arxiv_2202_04680.ofReal_dataFidelity_le_liminf_of_ae_tendsto` and
  `Papers.arxiv_2202_04680.dataFidelity_le_liminf_of_ae_tendsto`: Fatou lower semicontinuity of
  `𝒟_φ`.
* `Papers.arxiv_2202_04680.tendsto_dataFidelity_of_tendsto_lp_top`: continuity of `𝒟_φ(u, a, b)`
  with respect to `φ ∈ L^∞(Ω)^K`.
* `Papers.arxiv_2202_04680.exists_minimizer_reducedEnergy` and
  `Papers.arxiv_2202_04680.exists_minimizer_segmentationEnergy`: Theorem 2.4.
* `Papers.arxiv_2202_04680.stability_reducedEnergy` and
  `Papers.arxiv_2202_04680.stability_segmentationEnergy`: Theorem 2.5.

## Source correspondence & errata

* `main.tex`, lines 374–454. Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04680

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

/-! ### Prototype compactness, `L^∞` continuity, and Fatou lower semicontinuity of `𝒟_φ` -/

/-- Bounded prototype sequences in `(Fin K → ℝ) × (Fin K → ℝ)` admit a convergent subsequence. -/
theorem exists_tendsto_subseq_of_abs_le {K : ℕ} {a_seq b_seq : ℕ → Fin K → ℝ} {M : ℝ}
    (hbdd : ∀ n k, |a_seq n k| ≤ M ∧ |b_seq n k| ≤ M) :
    ∃ (ρ : ℕ → ℕ) (a b : Fin K → ℝ), StrictMono ρ ∧
      (∀ k, |a k| ≤ M ∧ |b k| ≤ M) ∧
      Tendsto (fun m ↦ a_seq (ρ m)) atTop (𝓝 a) ∧
      Tendsto (fun m ↦ b_seq (ρ m)) atTop (𝓝 b) := by
  let box : Set (Fin K → ℝ) := Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (-M) M
  have hcomp : IsCompact (box ×ˢ box) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hmem : ∀ n, (a_seq n, b_seq n) ∈ box ×ˢ box := fun n ↦
    ⟨fun k _ ↦ abs_le.mp (hbdd n k).1, fun k _ ↦ abs_le.mp (hbdd n k).2⟩
  obtain ⟨⟨a, b⟩, hab_mem, ρ, hρ, hlim⟩ := hcomp.tendsto_subseq hmem
  have ha : Tendsto (fun m ↦ a_seq (ρ m)) atTop (𝓝 a) := by
    simpa [Function.comp_def] using (continuous_fst.tendsto (a, b)).comp hlim
  have hb : Tendsto (fun m ↦ b_seq (ρ m)) atTop (𝓝 b) := by
    simpa [Function.comp_def] using (continuous_snd.tendsto (a, b)).comp hlim
  exact ⟨ρ, a, b, hρ, fun k ↦ ⟨abs_le.mpr (hab_mem.1 k (mem_univ k)),
    abs_le.mpr (hab_mem.2 k (mem_univ k))⟩, ha, hb⟩

private theorem tendsto_finset_sum_atTop {α : Type*} (s : Finset α) {f : ℕ → α → ℝ} {g : α → ℝ}
    (h : ∀ a ∈ s, Tendsto (fun n ↦ f n a) atTop (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f n a) atTop (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private theorem sum_liminf_le_liminf_sum_ennreal {α : Type*} (s : Finset α) (f : α → ℕ → ℝ≥0∞) :
    ∑ a ∈ s, liminf (f a) atTop ≤ liminf (fun n ↦ ∑ a ∈ s, f a n) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (by gcongr : liminf (f a) atTop + ∑ b ∈ s, liminf (f b) atTop ≤
      liminf (f a) atTop + liminf (fun n ↦ ∑ b ∈ s, f b n) atTop).trans (ENNReal.le_liminf_add _ _)

private theorem le_liminf_real_of_ofReal_le_liminf {f : ℕ → ℝ} {y : ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hbdd : ∃ B : ℝ, ∀ n, f n ≤ B)
    (hle : ENNReal.ofReal y ≤ liminf (fun n ↦ ENNReal.ofReal (f n)) atTop) :
    y ≤ liminf f atTop := by
  rcases hbdd with ⟨B, hB⟩
  set lR := liminf f atTop
  have hbddAbove : BddAbove {x : ℝ | ∀ᶠ n in atTop, x ≤ f n} :=
    ⟨B, fun x hx ↦ let ⟨n, hn⟩ := (hx.and (Eventually.of_forall hB)).exists; hn.1.trans hn.2⟩
  have hlR_nn : 0 ≤ lR := le_csSup hbddAbove (Eventually.of_forall hf_nn)
  have hliminf_le : liminf (fun n ↦ ENNReal.ofReal (f n)) atTop ≤ ENNReal.ofReal lR :=
    sSup_le fun c hc ↦ by
      obtain ⟨n, hn⟩ := (hc.and (Eventually.of_forall hB)).exists
      have hc_top : c ≠ ∞ :=
        ((hn.1.trans (ENNReal.ofReal_le_ofReal hn.2)).trans_lt ENNReal.ofReal_lt_top).ne
      have hc_le : c.toReal ≤ lR := le_csSup hbddAbove (hc.mono fun m hm ↦ by
        have hm' := (ENNReal.toReal_le_toReal hc_top ENNReal.ofReal_ne_top).mpr hm
        rwa [ENNReal.toReal_ofReal (hf_nn m)] at hm')
      exact (ENNReal.ofReal_toReal hc_top).symm.trans_le (ENNReal.ofReal_le_ofReal hc_le)
  exact (ENNReal.ofReal_le_ofReal_iff hlR_nn).mp (hle.trans hliminf_le)

private theorem eventually_sub_lt_of_ofReal_le_liminf {f : ℕ → ℝ} {x₀ : ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hle : ENNReal.ofReal x₀ ≤ liminf (fun n ↦ ENNReal.ofReal (f n)) atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, x₀ - δ < f n := by
  by_cases hpos : x₀ - δ / 2 ≤ 0
  · exact Eventually.of_forall fun n ↦ by linarith [hf_nn n]
  · push Not at hpos
    have hlt : ENNReal.ofReal (x₀ - δ / 2) < ENNReal.ofReal x₀ :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨c, hc_mem, hc_gt⟩ := lt_sSup_iff.mp (hlt.trans_le hle)
    exact hc_mem.mono fun n hn ↦ by
      linarith [(ENNReal.ofReal_le_ofReal_iff (hf_nn n)).mp (hc_gt.le.trans hn)]

private theorem tendsto_of_ofReal_le_liminf_add_le {x y R : ℕ → ℝ} {x₀ y₀ z : ℝ}
    (hx_nn : ∀ n, 0 ≤ x n) (hy_nn : ∀ n, 0 ≤ y n)
    (hx_lsc : ENNReal.ofReal x₀ ≤ liminf (fun n ↦ ENNReal.ofReal (x n)) atTop)
    (hy_lsc : ENNReal.ofReal y₀ ≤ liminf (fun n ↦ ENNReal.ofReal (y n)) atTop)
    (hsum_le : ∀ n, x n + y n ≤ R n) (hR : Tendsto R atTop (𝓝 z)) (hz : z ≤ x₀ + y₀) :
    Tendsto x atTop (𝓝 x₀) := by
  rw [(nhds_basis_Ioo_pos x₀).tendsto_right_iff]
  rintro ε hε
  filter_upwards [eventually_sub_lt_of_ofReal_le_liminf hx_nn hx_lsc hε,
    eventually_sub_lt_of_ofReal_le_liminf hy_nn hy_lsc (half_pos hε),
    hR.eventually (gt_mem_nhds (by linarith : z < z + ε / 2))] with n hxn hyn hRn
  exact ⟨hxn, by linarith [hsum_le n]⟩

section WeakMeasure

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}

/-- Convergence in `L^∞(Ω)^K` implies pointwise a.e. convergence of all `K` channels on `Ω`. -/
theorem ae_tendsto_of_tendsto_lp_top {K : ℕ}
    {φ_seq : ℕ → Fin K → Lp ℝ ∞ (μ.restrict Ω)} {φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    (hφ : Tendsto φ_seq atTop (𝓝 φ)) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ k,
      Tendsto (fun n ↦ (φ_seq n k : E → ℝ) x) atTop (𝓝 ((φ k : E → ℝ) x)) := by
  have hnorm : ∀ k, Tendsto (fun n ↦ ‖φ_seq n k - φ k‖) atTop (𝓝 0) := fun k ↦
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_pi_nhds.mp hφ k)
  have hbd : ∀ᵐ x ∂μ.restrict Ω, ∀ (n : ℕ) (k : Fin K),
      |(φ_seq n k : E → ℝ) x - (φ k : E → ℝ) x| ≤ ‖φ_seq n k - φ k‖ := by
    rw [eventually_countable_forall]; intro n; rw [eventually_all]; intro k
    filter_upwards [Lp.coeFn_sub (φ_seq n k) (φ k), ae_abs_le_norm_lp_top (φ_seq n k - φ k)]
      with x hsub hle
    simpa only [hsub, Pi.sub_apply] using hle
  filter_upwards [hbd] with x hx k
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ hx n k) (hnorm k)

private theorem tendsto_integral_sq_sub_mul_of_tendsto_lp_top
    {ψ_seq : ℕ → Lp ℝ ∞ (μ.restrict Ω)} {ψ : Lp ℝ ∞ (μ.restrict Ω)}
    (hψ : Tendsto ψ_seq atTop (𝓝 ψ)) {w : E → ℝ} (hw : IntegrableOn w Ω μ) (c : ℝ) :
    Tendsto (fun n ↦ ∫ x in Ω, (c - ψ_seq n x) ^ 2 * w x ∂μ) atTop
      (𝓝 (∫ x in Ω, (c - ψ x) ^ 2 * w x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let B : ℕ → ℝ := fun n ↦
    ‖ψ_seq n - ψ‖ * (2 * |c| + ‖ψ_seq n‖ + ‖ψ‖) * ∫ x in Ω, |w x| ∂μ
  have hB_zero : Tendsto B atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ ‖ψ_seq n - ψ‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hψ
    have hmid : Tendsto (fun n ↦ 2 * |c| + ‖ψ_seq n‖ + ‖ψ‖) atTop
        (𝓝 (2 * |c| + ‖ψ‖ + ‖ψ‖)) :=
      (tendsto_const_nhds.add hψ.norm).add tendsto_const_nhds
    simpa [B] using (hsub.mul hmid).mul tendsto_const_nhds
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hB_zero
  have hint_n := integrableOn_sq_sub_mul_of_integrableOn (ψ_seq n) hw c
  have hint_0 := integrableOn_sq_sub_mul_of_integrableOn ψ hw c
  rw [← integral_sub hint_n hint_0, Real.norm_eq_abs]
  have hnorm_int : |∫ x in Ω, ((c - ψ_seq n x) ^ 2 * w x - (c - ψ x) ^ 2 * w x) ∂μ| ≤
      ∫ x in Ω, |(c - ψ_seq n x) ^ 2 * w x - (c - ψ x) ^ 2 * w x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (f := fun x ↦ (c - ψ_seq n x) ^ 2 * w x - (c - ψ x) ^ 2 * w x)
  refine hnorm_int.trans ?_
  have hpt : ∀ᵐ x ∂μ.restrict Ω,
      |(c - ψ_seq n x) ^ 2 * w x - (c - ψ x) ^ 2 * w x| ≤
        (‖ψ_seq n - ψ‖ * (2 * |c| + ‖ψ_seq n‖ + ‖ψ‖)) * |w x| := by
    filter_upwards [Lp.coeFn_sub (ψ_seq n) ψ, ae_abs_le_norm_lp_top (ψ_seq n - ψ),
      ae_abs_le_norm_lp_top (ψ_seq n), ae_abs_le_norm_lp_top ψ] with x hsub hdiff hn h0
    have hdiff' : |ψ x - ψ_seq n x| ≤ ‖ψ_seq n - ψ‖ := by
      rw [abs_sub_comm]; simpa only [hsub, Pi.sub_apply] using hdiff
    have hsum' : |2 * c - ψ_seq n x - ψ x| ≤ 2 * |c| + ‖ψ_seq n‖ + ‖ψ‖ := by
      have h1 := abs_sub (2 * c - ψ_seq n x) (ψ x)
      have h2 := abs_sub (2 * c) (ψ_seq n x)
      have h3 : |2 * c| = 2 * |c| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hid : (c - ψ_seq n x) ^ 2 * w x - (c - ψ x) ^ 2 * w x =
        ((ψ x - ψ_seq n x) * (2 * c - ψ_seq n x - ψ x)) * w x := by ring
    rw [hid, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hdiff' hsum' (abs_nonneg _) (by positivity)) (abs_nonneg _)
  exact (integral_mono_ae (hint_n.sub hint_0).norm (hw.norm.const_mul _) hpt).trans_eq
    (integral_const_mul _ _)

end WeakMeasure

section DataFidelityProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Explicit upper bound on `dataFidelity` for any `u ∈ 𝔸` on a bounded domain `Ω`. -/
theorem dataFidelity_le_of_mem_admissibleSet (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) {u : Fin K → BV μ Ω}
    (hu : u ∈ admissibleSet μ Ω K) (a b : Fin K → ℝ) :
    dataFidelity φ u a b ≤
      K * (((‖a‖ + ‖φ‖) ^ 2 + (‖b‖ + ‖φ‖) ^ 2) * ∫ _ in (Ω : Set E), (1 : ℝ) ∂μ) := by
  set M : ℝ := (‖a‖ + ‖φ‖) ^ 2 + (‖b‖ + ‖φ‖) ^ 2
  have h1_int : IntegrableOn (fun _ : E ↦ (1 : ℝ)) Ω μ :=
    integrableOn_const (hs := hΩ.measure_lt_top.ne)
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      channelFidelity μ Ω (φ k) (u k) (a k) (b k) ≤ M * ∫ _ in (Ω : Set E), (1 : ℝ) ∂μ := by
    intro k _
    rw [channelFidelity_def, ← integral_const_mul]
    refine integral_mono_ae (integrableOn_channelFidelity_integrand hΩ (φ k) (u k) (a k) (b k))
      (h1_int.const_mul M) ?_
    filter_upwards [ae_abs_le_norm_lp_top (φ k),
      ae_nonneg_and_le_one_of_mem_admissibleSet hu k] with x hφx ⟨hu0, hu1⟩
    have ha_le : |a k - φ k x| ≤ ‖a‖ + ‖φ‖ := by
      linarith [abs_sub (a k) (φ k x), Real.norm_eq_abs (a k) ▸ norm_le_pi_norm a k,
        norm_le_pi_norm φ k]
    have hb_le : |b k - φ k x| ≤ ‖b‖ + ‖φ‖ := by
      linarith [abs_sub (b k) (φ k x), Real.norm_eq_abs (b k) ▸ norm_le_pi_norm b k,
        norm_le_pi_norm φ k]
    have hsq_a : (a k - φ k x) ^ 2 ≤ (‖a‖ + ‖φ‖) ^ 2 := by
      nlinarith [abs_nonneg (a k - φ k x), sq_abs (a k - φ k x)]
    have hsq_b : (b k - φ k x) ^ 2 ≤ (‖b‖ + ‖φ‖) ^ 2 := by
      nlinarith [abs_nonneg (b k - φ k x), sq_abs (b k - φ k x)]
    dsimp only [M]
    nlinarith [sub_nonneg.mpr hu1, sq_nonneg (‖a‖ + ‖φ‖), sq_nonneg (‖b‖ + ‖φ‖)]
  rw [dataFidelity_def]
  exact (Finset.sum_le_sum hterm).trans_eq (by simp)

/-- `ℝ≥0∞`-valued Fatou lower semicontinuity of `𝒟_φ` along sequences `(φ_n, u_n, a_n, b_n)` on
a bounded open domain `Ω` where `φ_n → φ` in `L^∞(Ω)^K`, `u_n ∈ 𝔸` converges a.e. to `u ∈ 𝔸`,
and `(a_n, b_n) → (a, b)`. -/
theorem ofReal_dataFidelity_le_liminf_of_ae_tendsto (hΩ : Bornology.IsBounded (Ω : Set E))
    {K : ℕ} {φ_seq : ℕ → Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    {φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)} (hφ : Tendsto φ_seq atTop (𝓝 φ))
    {u_seq : ℕ → Fin K → BV μ Ω} (hu_seq : ∀ n, u_seq n ∈ admissibleSet μ Ω K)
    {u : Fin K → BV μ Ω} (hu : u ∈ admissibleSet μ Ω K)
    (hu_ae : ∀ᵐ x ∂μ.restrict Ω, ∀ k,
      Tendsto (fun n ↦ (u_seq n k : E → ℝ) x) atTop (𝓝 ((u k : E → ℝ) x)))
    {a_seq b_seq : ℕ → Fin K → ℝ} {a b : Fin K → ℝ}
    (ha : Tendsto a_seq atTop (𝓝 a)) (hb : Tendsto b_seq atTop (𝓝 b)) :
    ENNReal.ofReal (dataFidelity φ u a b) ≤
      liminf (fun n ↦ ENNReal.ofReal (dataFidelity (φ_seq n) (u_seq n) (a_seq n) (b_seq n)))
        atTop := by
  have hφ_ae := ae_tendsto_of_tendsto_lp_top hφ
  have hch_lsc : ∀ k : Fin K,
      ENNReal.ofReal (channelFidelity μ Ω (φ k) (u k) (a k) (b k)) ≤
        liminf (fun n ↦ ENNReal.ofReal
          (channelFidelity μ Ω (φ_seq n k) (u_seq n k) (a_seq n k) (b_seq n k))) atTop := by
    intro k
    let g : ℕ → E → ℝ := fun n x ↦
      (a_seq n k - φ_seq n k x) ^ 2 * (u_seq n k : E → ℝ) x +
        (b_seq n k - φ_seq n k x) ^ 2 * (1 - (u_seq n k : E → ℝ) x)
    let g_lim : E → ℝ := fun x ↦
      (a k - φ k x) ^ 2 * (u k : E → ℝ) x + (b k - φ k x) ^ 2 * (1 - (u k : E → ℝ) x)
    have hg_int : ∀ n, Integrable (g n) (μ.restrict Ω) := fun n ↦
      integrableOn_channelFidelity_integrand hΩ (φ_seq n k) (u_seq n k) (a_seq n k) (b_seq n k)
    have hg_lim_int : Integrable g_lim (μ.restrict Ω) :=
      integrableOn_channelFidelity_integrand hΩ (φ k) (u k) (a k) (b k)
    have hg_nn : ∀ n, 0 ≤ᵐ[μ.restrict Ω] g n := fun n ↦
      (ae_nonneg_and_le_one_of_mem_admissibleSet (hu_seq n) k).mono fun x ⟨h0, h1⟩ ↦ by
        have h1' : 0 ≤ 1 - (u_seq n k : E → ℝ) x := sub_nonneg.mpr h1
        dsimp only [g]; positivity
    have hg_lim_nn : 0 ≤ᵐ[μ.restrict Ω] g_lim :=
      (ae_nonneg_and_le_one_of_mem_admissibleSet hu k).mono fun x ⟨h0, h1⟩ ↦ by
        have h1' : 0 ≤ 1 - (u k : E → ℝ) x := sub_nonneg.mpr h1
        dsimp only [g_lim]; positivity
    have hmeas : ∀ n, AEMeasurable (fun x ↦ ENNReal.ofReal (g n x)) (μ.restrict Ω) := fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable (hg_int n).aemeasurable
    have ha_k : Tendsto (fun n ↦ a_seq n k) atTop (𝓝 (a k)) := tendsto_pi_nhds.mp ha k
    have hb_k : Tendsto (fun n ↦ b_seq n k) atTop (𝓝 (b k)) := tendsto_pi_nhds.mp hb k
    have hae_lim : ∀ᵐ x ∂μ.restrict Ω,
        ENNReal.ofReal (g_lim x) = liminf (fun n ↦ ENNReal.ofReal (g n x)) atTop := by
      filter_upwards [hφ_ae, hu_ae] with x hφx hux
      have hgx : Tendsto (fun n ↦ g n x) atTop (𝓝 (g_lim x)) :=
        (((ha_k.sub (hφx k)).pow 2).mul (hux k)).add
          (((hb_k.sub (hφx k)).pow 2).mul (tendsto_const_nhds.sub (hux k)))
      exact (ENNReal.tendsto_ofReal hgx).liminf_eq.symm
    have heq_lim : ENNReal.ofReal (channelFidelity μ Ω (φ k) (u k) (a k) (b k)) =
        ∫⁻ x, ENNReal.ofReal (g_lim x) ∂μ.restrict Ω := by
      rw [channelFidelity_def]
      exact ofReal_integral_eq_lintegral_ofReal hg_lim_int hg_lim_nn
    have heq_n : ∀ n,
        ENNReal.ofReal (channelFidelity μ Ω (φ_seq n k) (u_seq n k) (a_seq n k) (b_seq n k)) =
          ∫⁻ x, ENNReal.ofReal (g n x) ∂μ.restrict Ω := fun n ↦ by
      rw [channelFidelity_def]
      exact ofReal_integral_eq_lintegral_ofReal (hg_int n) (hg_nn n)
    rw [heq_lim, lintegral_congr_ae hae_lim]
    simpa only [heq_n] using lintegral_liminf_le' hmeas
  have hsum_lim : ENNReal.ofReal (dataFidelity φ u a b) =
      ∑ k, ENNReal.ofReal (channelFidelity μ Ω (φ k) (u k) (a k) (b k)) := by
    rw [dataFidelity_def, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      channelFidelity_nonneg_of_ae (a k) (b k) (ae_nonneg_and_le_one_of_mem_admissibleSet hu k)]
  have hsum_n : ∀ n,
      ENNReal.ofReal (dataFidelity (φ_seq n) (u_seq n) (a_seq n) (b_seq n)) =
        ∑ k, ENNReal.ofReal
          (channelFidelity μ Ω (φ_seq n k) (u_seq n k) (a_seq n k) (b_seq n k)) := fun n ↦ by
    rw [dataFidelity_def, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      channelFidelity_nonneg_of_ae (a_seq n k) (b_seq n k)
        (ae_nonneg_and_le_one_of_mem_admissibleSet (hu_seq n) k)]
  rw [hsum_lim]; simp_rw [hsum_n]
  exact (Finset.sum_le_sum fun k _ ↦ hch_lsc k).trans
    (sum_liminf_le_liminf_sum_ennreal Finset.univ _)

/-- Real-valued Fatou lower semicontinuity `𝒟_φ(u, a, b) ≤ liminf 𝒟_{φ_n}(u_n, a_n, b_n)` on a
bounded open domain `Ω` when `φ_n → φ` in `L^∞(Ω)^K`, `u_n ∈ 𝔸` converges a.e. to `u ∈ 𝔸`, and
`(a_n, b_n) → (a, b)`. -/
theorem dataFidelity_le_liminf_of_ae_tendsto (hΩ : Bornology.IsBounded (Ω : Set E))
    {K : ℕ} {φ_seq : ℕ → Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    {φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)} (hφ : Tendsto φ_seq atTop (𝓝 φ))
    {u_seq : ℕ → Fin K → BV μ Ω} (hu_seq : ∀ n, u_seq n ∈ admissibleSet μ Ω K)
    {u : Fin K → BV μ Ω} (hu : u ∈ admissibleSet μ Ω K)
    (hu_ae : ∀ᵐ x ∂μ.restrict Ω, ∀ k,
      Tendsto (fun n ↦ (u_seq n k : E → ℝ) x) atTop (𝓝 ((u k : E → ℝ) x)))
    {a_seq b_seq : ℕ → Fin K → ℝ} {a b : Fin K → ℝ}
    (ha : Tendsto a_seq atTop (𝓝 a)) (hb : Tendsto b_seq atTop (𝓝 b)) :
    dataFidelity φ u a b ≤
      liminf (fun n ↦ dataFidelity (φ_seq n) (u_seq n) (a_seq n) (b_seq n)) atTop := by
  obtain ⟨Mφ, hMφ⟩ := (Metric.isBounded_range_of_tendsto φ_seq hφ).exists_norm_le
  obtain ⟨Ma, hMa⟩ := (Metric.isBounded_range_of_tendsto a_seq ha).exists_norm_le
  obtain ⟨Mb, hMb⟩ := (Metric.isBounded_range_of_tendsto b_seq hb).exists_norm_le
  have hvol_nn : 0 ≤ ∫ _ in (Ω : Set E), (1 : ℝ) ∂μ := integral_nonneg fun _ ↦ zero_le_one
  refine le_liminf_real_of_ofReal_le_liminf
    (fun n ↦ dataFidelity_nonneg_of_mem_admissibleSet (φ_seq n) (hu_seq n) (a_seq n) (b_seq n))
    ⟨K * (((Ma + Mφ) ^ 2 + (Mb + Mφ) ^ 2) * ∫ _ in (Ω : Set E), (1 : ℝ) ∂μ), fun n ↦ ?_⟩
    (ofReal_dataFidelity_le_liminf_of_ae_tendsto hΩ hφ hu_seq hu hu_ae ha hb)
  refine (dataFidelity_le_of_mem_admissibleSet hΩ (φ_seq n) (hu_seq n) (a_seq n) (b_seq n)).trans ?_
  have h1 : ‖a_seq n‖ + ‖φ_seq n‖ ≤ Ma + Mφ := add_le_add (hMa _ ⟨n, rfl⟩) (hMφ _ ⟨n, rfl⟩)
  have h2 : ‖b_seq n‖ + ‖φ_seq n‖ ≤ Mb + Mφ := add_le_add (hMb _ ⟨n, rfl⟩) (hMφ _ ⟨n, rfl⟩)
  have hsq : (‖a_seq n‖ + ‖φ_seq n‖) ^ 2 + (‖b_seq n‖ + ‖φ_seq n‖) ^ 2 ≤
      (Ma + Mφ) ^ 2 + (Mb + Mφ) ^ 2 := by
    nlinarith [norm_nonneg (a_seq n), norm_nonneg (b_seq n), norm_nonneg (φ_seq n)]
  gcongr

/-- Continuity of `φ ↦ 𝒟_φ(u, a, b)` along `L^∞(Ω)^K`-convergent sequences at fixed `(u, a, b)`
on a bounded open domain `Ω`. -/
theorem tendsto_dataFidelity_of_tendsto_lp_top (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {φ_seq : ℕ → Fin K → Lp ℝ ∞ (μ.restrict Ω)} {φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    (hφ : Tendsto φ_seq atTop (𝓝 φ)) (u : Fin K → BV μ Ω) (a b : Fin K → ℝ) :
    Tendsto (fun n ↦ dataFidelity (φ_seq n) u a b) atTop (𝓝 (dataFidelity φ u a b)) := by
  simp_rw [dataFidelity_def]
  refine tendsto_finset_sum_atTop Finset.univ fun k _ ↦ ?_
  have hφ_k : Tendsto (fun n ↦ φ_seq n k) atTop (𝓝 (φ k)) := tendsto_pi_nhds.mp hφ k
  have h1u_int : IntegrableOn (fun x ↦ 1 - (u k : E → ℝ) x) Ω μ :=
    (integrableOn_const (hs := hΩ.measure_lt_top.ne)).sub (u k).integrableOn
  have hsplit : ∀ ψ : Lp ℝ ∞ (μ.restrict Ω),
      channelFidelity μ Ω ψ (u k) (a k) (b k) =
        (∫ x in Ω, (a k - ψ x) ^ 2 * (u k : E → ℝ) x ∂μ) +
          ∫ x in Ω, (b k - ψ x) ^ 2 * (1 - (u k : E → ℝ) x) ∂μ := fun ψ ↦ by
    rw [channelFidelity_def, integral_add
      (integrableOn_sq_sub_mul_of_integrableOn ψ (u k).integrableOn (a k))
      (integrableOn_sq_sub_mul_of_integrableOn ψ h1u_int (b k))]
  simp_rw [hsplit]
  exact (tendsto_integral_sq_sub_mul_of_tendsto_lp_top hφ_k (u k).integrableOn (a k)).add
    (tendsto_integral_sq_sub_mul_of_tendsto_lp_top hφ_k h1u_int (b k))

end DataFidelityProperties

/-! ### Section 2.3: Theorem 2.4 (`\label{thm:existence}`, Existence) -/

section ExistenceAndStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [μ.IsAddHaarMeasure] in
private theorem ofReal_mul_tvRegularizer_le_liminf {K : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {u_seq : ℕ → Fin K → BV μ Ω} {u_lim : Fin K → BV μ Ω}
    (hL1 : Tendsto (fun n ↦ bvTupleL1Norm (u_seq n - u_lim)) atTop (𝓝 0)) :
    ENNReal.ofReal (lam * tvRegularizer u_lim) ≤
      liminf (fun n ↦ ENNReal.ofReal (lam * tvRegularizer (u_seq n))) atTop := by
  simp_rw [ENNReal.ofReal_mul hlam]
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  gcongr
  exact ofReal_tvRegularizer_le_liminf_of_tendsto_L1 hL1

/-- Existence of minimizers: for every `φ ∈ L^∞(Ω)^K` and `0 < lam` on a bounded open domain
`Ω`, the reduced segmentation functional `ℛ_{φ, λ}` admits at least one global minimizer. -/
theorem exists_minimizer_reducedEnergy (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) {lam : ℝ} (hlam : 0 < lam) :
    (argminENNReal (reducedEnergy φ lam)).Nonempty := by
  set I : ℝ≥0∞ := ⨅ u, reducedEnergy φ lam u
  have hI_lt : I < ∞ :=
    (iInf_le _ _).trans_lt ((reducedEnergy_lt_top_iff φ lam).mpr (uniform_mem_admissibleSet hΩ K))
  have hI_ne : I ≠ ∞ := hI_lt.ne
  have hex_seq : ∀ n : ℕ, ∃ u : Fin K → BV μ Ω,
      reducedEnergy φ lam u < I + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦
    iInf_lt_iff.mp (ENNReal.lt_add_right hI_ne (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  choose u_seq hu_lt using hex_seq
  have hu_le_one : ∀ n : ℕ, reducedEnergy φ lam (u_seq n) ≤ I + ENNReal.ofReal 1 := fun n ↦
    (hu_lt n).le.trans (by
      gcongr; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
  have hu_mem : ∀ n : ℕ, u_seq n ∈ admissibleSet μ Ω K := fun n ↦
    (reducedEnergy_lt_top_iff φ lam).mp ((hu_le_one n).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hI_lt, ENNReal.ofReal_lt_top⟩))
  set C : ℝ := (I.toReal + 1) / lam
  have hC_nn : 0 ≤ C := by positivity
  have htv_bdd : ∀ n : ℕ,
      admissibleIndicator (u_seq n) + ENNReal.ofReal (tvRegularizer (u_seq n)) ≤
        ENNReal.ofReal C := fun n ↦ by
    rw [admissibleIndicator_of_mem (hu_mem n), zero_add]
    have hmul_le : ENNReal.ofReal (lam * tvRegularizer (u_seq n)) ≤
        ENNReal.ofReal (I.toReal + 1) := by
      calc
        ENNReal.ofReal (lam * tvRegularizer (u_seq n))
            ≤ reducedEnergy φ lam (u_seq n) := by
              rw [reducedEnergy_of_mem φ lam (hu_mem n)]; exact le_self_add
        _ ≤ I + ENNReal.ofReal 1 := hu_le_one n
        _ = ENNReal.ofReal (I.toReal + 1) := by
              rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hI_ne]
    exact ENNReal.ofReal_le_ofReal
      ((le_div_iff₀' hlam).mpr ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmul_le))
  obtain ⟨τ₁, u_lim, hτ₁, hu_lim_mem, hL1_τ₁⟩ :=
    rellich_compactness_admissible hΩ hC_nn htv_bdd
  obtain ⟨τ₂, hτ₂, hae_τ₂⟩ := exists_subseq_ae_tendsto_of_tendsto_bvTupleL1Norm hL1_τ₁
  let p_seq : ℕ → (Fin K → ℝ) × (Fin K → ℝ) :=
    fun m ↦ boundedOptimalConstants φ (u_seq (τ₁ (τ₂ m)))
  have hp_bdd : ∀ m k, |(p_seq m).1 k| ≤ ‖φ‖ ∧ |(p_seq m).2 k| ≤ ‖φ‖ := fun m k ↦ by
    have hk := abs_boundedOptimalConstants_le hΩ φ (u := u_seq (τ₁ (τ₂ m))) k
    exact ⟨hk.1.trans (norm_le_pi_norm φ k), hk.2.trans (norm_le_pi_norm φ k)⟩
  obtain ⟨τ₃, a_lim, b_lim, hτ₃, -, ha_lim, hb_lim⟩ := exists_tendsto_subseq_of_abs_le hp_bdd
  let τ : ℕ → ℕ := fun r ↦ τ₁ (τ₂ (τ₃ r))
  have hτ : StrictMono τ := (hτ₁.comp hτ₂).comp hτ₃
  have hL1_τ : Tendsto (fun r ↦ bvTupleL1Norm (u_seq (τ r) - u_lim)) atTop (𝓝 0) :=
    hL1_τ₁.comp (hτ₂.comp hτ₃).tendsto_atTop
  have hae_τ : ∀ᵐ x ∂μ.restrict Ω, ∀ k,
      Tendsto (fun r ↦ (u_seq (τ r) k : E → ℝ) x) atTop (𝓝 ((u_lim k : E → ℝ) x)) :=
    hae_τ₂.mono fun _ hx k ↦ (hx k).comp hτ₃.tendsto_atTop
  have hseg_eq : ∀ r : ℕ,
      ENNReal.ofReal (lam * tvRegularizer (u_seq (τ r))) +
          ENNReal.ofReal (dataFidelity φ (u_seq (τ r)) (p_seq (τ₃ r)).1 (p_seq (τ₃ r)).2) =
        reducedEnergy φ lam (u_seq (τ r)) := fun r ↦ by
    have hopt := reducedEnergy_eq_segmentationEnergy_of_mem_optimalConstantsSet hΩ φ lam
      (hu_mem (τ r)) (boundedOptimalConstants_mem φ (u_seq (τ r)))
    rw [hopt, segmentationEnergy_def, admissibleIndicator_of_mem (hu_mem (τ r)), zero_add]
  have hlim_rhs : Tendsto (fun r : ℕ ↦ I + ENNReal.ofReal (1 / ((r : ℝ) + 1))) atTop (𝓝 I) := by
    have h0 : Tendsto (fun r : ℕ ↦ ENNReal.ofReal (1 / ((r : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  have hliminf_le_I : liminf (fun r ↦ reducedEnergy φ lam (u_seq (τ r))) atTop ≤ I := by
    have hle_r : ∀ r : ℕ,
        reducedEnergy φ lam (u_seq (τ r)) ≤ I + ENNReal.ofReal (1 / ((r : ℝ) + 1)) := fun r ↦
      (hu_lt (τ r)).le.trans (by gcongr; exact Nat.cast_le.mpr (hτ.id_le r))
    exact le_trans liminf_le_limsup
      ((limsup_le_limsup (Eventually.of_forall hle_r)).trans_eq hlim_rhs.limsup_eq)
  have hu_lim_le_I : reducedEnergy φ lam u_lim ≤ I := by
    calc
      reducedEnergy φ lam u_lim
          ≤ segmentationEnergy φ lam u_lim a_lim b_lim :=
            reducedEnergy_le_segmentationEnergy φ lam u_lim a_lim b_lim
      _ = ENNReal.ofReal (lam * tvRegularizer u_lim) +
            ENNReal.ofReal (dataFidelity φ u_lim a_lim b_lim) := by
            rw [segmentationEnergy_def, admissibleIndicator_of_mem hu_lim_mem, zero_add]
      _ ≤ liminf (fun r ↦ ENNReal.ofReal (lam * tvRegularizer (u_seq (τ r)))) atTop +
            liminf (fun r ↦ ENNReal.ofReal
              (dataFidelity φ (u_seq (τ r)) (p_seq (τ₃ r)).1 (p_seq (τ₃ r)).2)) atTop :=
            add_le_add (ofReal_mul_tvRegularizer_le_liminf hlam.le hL1_τ)
              (ofReal_dataFidelity_le_liminf_of_ae_tendsto hΩ tendsto_const_nhds
                (fun r ↦ hu_mem (τ r)) hu_lim_mem hae_τ ha_lim hb_lim)
      _ ≤ liminf (fun r ↦ ENNReal.ofReal (lam * tvRegularizer (u_seq (τ r))) +
            ENNReal.ofReal
              (dataFidelity φ (u_seq (τ r)) (p_seq (τ₃ r)).1 (p_seq (τ₃ r)).2)) atTop :=
            ENNReal.le_liminf_add _ _
      _ = liminf (fun r ↦ reducedEnergy φ lam (u_seq (τ r))) atTop := by simp_rw [hseg_eq]
      _ ≤ I := hliminf_le_I
  exact ⟨u_lim, mem_argminENNReal_iff.mpr
    ⟨(hu_lim_le_I.trans_lt hI_lt).ne, fun w ↦ hu_lim_le_I.trans (iInf_le _ w)⟩⟩

/-- Existence of joint minimizers: for every `φ ∈ L^∞(Ω)^K` and `0 < lam` on a bounded open
domain `Ω`, the full segmentation functional `ℰ_{φ; λ}` admits at least one global minimizer
`(u, a, b)`. -/
theorem exists_minimizer_segmentationEnergy (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) {lam : ℝ} (hlam : 0 < lam) :
    (argminENNReal fun q : (Fin K → BV μ Ω) × (Fin K → ℝ) × (Fin K → ℝ) ↦
      segmentationEnergy φ lam q.1 q.2.1 q.2.2).Nonempty :=
  (nonempty_argmin_segmentationEnergy_iff hΩ φ lam).mpr
    (exists_minimizer_reducedEnergy hΩ φ hlam)

/-- Existence of minimizers of the reduced segmentation functional `ℛ_{φ, λ}` specialized to a
bounded planar Lipschitz domain `S ⊆ ℝ²` for `φ ∈ L^∞(S)^K` and `0 < lam`. -/
theorem exists_minimizer_reducedEnergy_planar {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hLip : S.IsLipschitzDomain ℝ) (hS : Bornology.IsBounded S)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [μ.IsAddHaarMeasure] {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict (planarLipschitzOpens S hLip)))
    {lam : ℝ} (hlam : 0 < lam) :
    (argminENNReal (reducedEnergy φ lam)).Nonempty :=
  exists_minimizer_reducedEnergy (by simpa only [coe_planarLipschitzOpens] using hS) φ hlam

/-! ### Section 2.4: Theorem 2.5 (`\label{thm:stability}`, Stability) -/

private theorem stability_subseq_step (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)} {φ_seq : ℕ → Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    (hφ : Tendsto φ_seq atTop (𝓝 φ)) {lam : ℝ} (hlam : 0 < lam)
    {u_seq : ℕ → Fin K → BV μ Ω}
    (hu_min : ∀ n, u_seq n ∈ argminENNReal (reducedEnergy (φ_seq n) lam))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {u_lim : Fin K → BV μ Ω}
    (hL1_ψ : Tendsto (fun n ↦ bvTupleL1Norm (u_seq (ψ n) - u_lim)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      u_lim ∈ argminENNReal (reducedEnergy φ lam) ∧
      Tendsto (fun r ↦ tvRegularizer (u_seq (ψ (σ r)))) atTop (𝓝 (tvRegularizer u_lim)) := by
  have hu_mem : ∀ n, u_seq n ∈ admissibleSet μ Ω K := fun n ↦
    argmin_reducedEnergy_subset_admissibleSet (φ_seq n) lam (hu_min n)
  have hu_lim_mem : u_lim ∈ admissibleSet μ Ω K :=
    mem_admissibleSet_of_tendsto_L1 (fun n ↦ hu_mem (ψ n)) hL1_ψ
  obtain ⟨σ₁, hσ₁, hae_σ₁⟩ := exists_subseq_ae_tendsto_of_tendsto_bvTupleL1Norm hL1_ψ
  obtain ⟨Mφ, hMφ⟩ := (Metric.isBounded_range_of_tendsto φ_seq hφ).exists_norm_le
  let p_seq : ℕ → (Fin K → ℝ) × (Fin K → ℝ) :=
    fun m ↦ boundedOptimalConstants (φ_seq (ψ (σ₁ m))) (u_seq (ψ (σ₁ m)))
  have hp_bdd : ∀ m k, |(p_seq m).1 k| ≤ Mφ ∧ |(p_seq m).2 k| ≤ Mφ := fun m k ↦ by
    have hk := abs_boundedOptimalConstants_le hΩ (φ_seq (ψ (σ₁ m)))
      (u := u_seq (ψ (σ₁ m))) k
    have hm : ‖φ_seq (ψ (σ₁ m)) k‖ ≤ Mφ :=
      (norm_le_pi_norm (φ_seq (ψ (σ₁ m))) k).trans (hMφ _ ⟨ψ (σ₁ m), rfl⟩)
    exact ⟨hk.1.trans hm, hk.2.trans hm⟩
  obtain ⟨σ₂, a_lim, b_lim, hσ₂, -, ha_lim, hb_lim⟩ := exists_tendsto_subseq_of_abs_le hp_bdd
  let σ : ℕ → ℕ := σ₁ ∘ σ₂
  have hσ : StrictMono σ := hσ₁.comp hσ₂
  let κ : ℕ → ℕ := ψ ∘ σ
  have hφ_κ : Tendsto (fun r ↦ φ_seq (κ r)) atTop (𝓝 φ) := hφ.comp (hψ.comp hσ.tendsto_atTop)
  have hL1_κ : Tendsto (fun r ↦ bvTupleL1Norm (u_seq (κ r) - u_lim)) atTop (𝓝 0) :=
    hL1_ψ.comp hσ.tendsto_atTop
  have hae_κ : ∀ᵐ x ∂μ.restrict Ω, ∀ k,
      Tendsto (fun r ↦ (u_seq (κ r) k : E → ℝ) x) atTop (𝓝 ((u_lim k : E → ℝ) x)) :=
    hae_σ₁.mono fun _ hx k ↦ (hx k).comp hσ₂.tendsto_atTop
  have htv_lsc := ofReal_mul_tvRegularizer_le_liminf hlam.le hL1_κ
  have hdat_lsc := ofReal_dataFidelity_le_liminf_of_ae_tendsto hΩ hφ_κ
    (fun r ↦ hu_mem (κ r)) hu_lim_mem hae_κ ha_lim hb_lim
  have hreal_bound : ∀ (w : Fin K → BV μ Ω), w ∈ admissibleSet μ Ω K →
      ∀ (a b : Fin K → ℝ) (r : ℕ),
        lam * tvRegularizer (u_seq (κ r)) +
            dataFidelity (φ_seq (κ r)) (u_seq (κ r)) (p_seq (σ₂ r)).1 (p_seq (σ₂ r)).2 ≤
          lam * tvRegularizer w + dataFidelity (φ_seq (κ r)) w a b := by
    intro w hw a b r
    have hopt := reducedEnergy_eq_segmentationEnergy_of_mem_optimalConstantsSet hΩ
      (φ_seq (κ r)) lam (hu_mem (κ r)) (boundedOptimalConstants_mem (φ_seq (κ r)) (u_seq (κ r)))
    have hmin_w : reducedEnergy (φ_seq (κ r)) lam (u_seq (κ r)) ≤
        segmentationEnergy (φ_seq (κ r)) lam w a b :=
      ((mem_argminENNReal_iff.mp (hu_min (κ r))).2 w).trans
        (reducedEnergy_le_segmentationEnergy (φ_seq (κ r)) lam w a b)
    rw [hopt, segmentationEnergy_of_mem (φ_seq (κ r)) hlam.le (hu_mem (κ r)),
      segmentationEnergy_of_mem (φ_seq (κ r)) hlam.le hw] at hmin_w
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hlam.le (tvRegularizer_nonneg w))
      (dataFidelity_nonneg_of_mem_admissibleSet (φ_seq (κ r)) hw a b))).mp hmin_w
  have hseg_le : ∀ (w : Fin K → BV μ Ω) (a b : Fin K → ℝ),
      segmentationEnergy φ lam u_lim a_lim b_lim ≤ segmentationEnergy φ lam w a b := by
    intro w a b
    by_cases hw : w ∈ admissibleSet μ Ω K
    · have hlim_w : Tendsto (fun r ↦ ENNReal.ofReal
          (lam * tvRegularizer w + dataFidelity (φ_seq (κ r)) w a b)) atTop
          (𝓝 (segmentationEnergy φ lam w a b)) := by
        rw [segmentationEnergy_of_mem φ hlam.le hw]
        exact ENNReal.tendsto_ofReal (tendsto_const_nhds.add
          (tendsto_dataFidelity_of_tendsto_lp_top hΩ hφ_κ w a b))
      calc
        segmentationEnergy φ lam u_lim a_lim b_lim
            = ENNReal.ofReal (lam * tvRegularizer u_lim) +
                ENNReal.ofReal (dataFidelity φ u_lim a_lim b_lim) := by
              rw [segmentationEnergy_def, admissibleIndicator_of_mem hu_lim_mem, zero_add]
        _ ≤ liminf (fun r ↦ ENNReal.ofReal (lam * tvRegularizer (u_seq (κ r)))) atTop +
              liminf (fun r ↦ ENNReal.ofReal
                (dataFidelity (φ_seq (κ r)) (u_seq (κ r))
                  (p_seq (σ₂ r)).1 (p_seq (σ₂ r)).2)) atTop :=
              add_le_add htv_lsc hdat_lsc
        _ ≤ liminf (fun r ↦ ENNReal.ofReal (lam * tvRegularizer (u_seq (κ r)) +
              dataFidelity (φ_seq (κ r)) (u_seq (κ r))
                (p_seq (σ₂ r)).1 (p_seq (σ₂ r)).2)) atTop := by
              refine (ENNReal.le_liminf_add _ _).trans_eq (congr_arg (liminf · atTop) ?_)
              ext r
              exact (ENNReal.ofReal_add (mul_nonneg hlam.le (tvRegularizer_nonneg _))
                (dataFidelity_nonneg_of_mem_admissibleSet (φ_seq (κ r)) (hu_mem (κ r)) _ _)).symm
        _ ≤ limsup (fun r ↦ ENNReal.ofReal
              (lam * tvRegularizer w + dataFidelity (φ_seq (κ r)) w a b)) atTop :=
              le_trans liminf_le_limsup (limsup_le_limsup (Eventually.of_forall fun r ↦
                ENNReal.ofReal_le_ofReal (hreal_bound w hw a b r)))
        _ = segmentationEnergy φ lam w a b := hlim_w.limsup_eq
    · simp [segmentationEnergy_of_notMem φ lam hw]
  have hu_lim_min : u_lim ∈ argminENNReal (reducedEnergy φ lam) := by
    rw [mem_argminENNReal_iff]
    refine ⟨((reducedEnergy_lt_top_iff φ lam).mpr hu_lim_mem).ne, fun w ↦ ?_⟩
    rw [reducedEnergy_eq_iInf_segmentationEnergy φ lam w]
    exact le_iInf fun p ↦ (reducedEnergy_le_segmentationEnergy φ lam u_lim a_lim b_lim).trans
      (hseg_le w p.1 p.2)
  let p_lim := boundedOptimalConstants φ u_lim
  have hp_lim_le : dataFidelity φ u_lim p_lim.1 p_lim.2 ≤ dataFidelity φ u_lim a_lim b_lim := by
    have hp_mem : p_lim ∈ argminReal
        (fun q : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity φ u_lim q.1 q.2) := by
      rw [argmin_dataFidelity_eq_optimalConstantsSet hΩ φ hu_lim_mem]
      exact boundedOptimalConstants_mem φ u_lim
    exact mem_argminReal_iff.mp hp_mem (a_lim, b_lim)
  have hmul_tendsto : Tendsto (fun r ↦ lam * tvRegularizer (u_seq (κ r))) atTop
      (𝓝 (lam * tvRegularizer u_lim)) :=
    tendsto_of_ofReal_le_liminf_add_le
      (fun r ↦ mul_nonneg hlam.le (tvRegularizer_nonneg (u_seq (κ r))))
      (fun r ↦ dataFidelity_nonneg_of_mem_admissibleSet (φ_seq (κ r)) (hu_mem (κ r)) _ _)
      htv_lsc hdat_lsc (hreal_bound u_lim hu_lim_mem p_lim.1 p_lim.2)
      (tendsto_const_nhds.add
        (tendsto_dataFidelity_of_tendsto_lp_top hΩ hφ_κ u_lim p_lim.1 p_lim.2))
      (by linarith)
  exact ⟨σ, hσ, hu_lim_min, by
    simpa only [κ, Function.comp_apply, inv_mul_cancel_left₀ hlam.ne'] using
      hmul_tendsto.const_mul lam⁻¹⟩

/-- Stability of reduced-energy minimizers on a bounded open domain `Ω`: if `φ_n → φ` in
`L^∞(Ω)^K`, `0 < lam`, and `u_n ∈ argmin ℛ_{φ_n, λ}`, then `(u_n)` admits an `L¹(Ω)^K`-convergent
subsequence, and the limit `u_lim` of every `L¹(Ω)^K`-convergent subsequence `(u_seq (τ n))`
minimizes `ℛ_{φ, λ}` and satisfies `𝒬(u_seq (τ n)) → 𝒬(u_lim)`. -/
theorem stability_reducedEnergy (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)} {φ_seq : ℕ → Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    (hφ : Tendsto φ_seq atTop (𝓝 φ)) {lam : ℝ} (hlam : 0 < lam)
    {u_seq : ℕ → Fin K → BV μ Ω}
    (hu_min : ∀ n, u_seq n ∈ argminENNReal (reducedEnergy (φ_seq n) lam)) :
    (∃ (τ : ℕ → ℕ) (u_lim : Fin K → BV μ Ω),
        StrictMono τ ∧ Tendsto (fun n ↦ bvTupleL1Norm (u_seq (τ n) - u_lim)) atTop (𝓝 0)) ∧
      ∀ (τ : ℕ → ℕ) (u_lim : Fin K → BV μ Ω),
        StrictMono τ →
        Tendsto (fun n ↦ bvTupleL1Norm (u_seq (τ n) - u_lim)) atTop (𝓝 0) →
        u_lim ∈ argminENNReal (reducedEnergy φ lam) ∧
          Tendsto (fun n ↦ tvRegularizer (u_seq (τ n))) atTop (𝓝 (tvRegularizer u_lim)) := by
  constructor
  · obtain ⟨Mφ, hMφ⟩ := (Metric.isBounded_range_of_tendsto φ_seq hφ).exists_norm_le
    have hvol_nn : 0 ≤ ∫ _ in (Ω : Set E), (1 : ℝ) ∂μ := integral_nonneg fun _ ↦ zero_le_one
    set B : ℝ := K * ((2 * Mφ ^ 2) * ∫ _ in (Ω : Set E), (1 : ℝ) ∂μ)
    have hB_nn : 0 ≤ B := by positivity
    set C : ℝ := B / lam + 1
    refine rellich_compactness hΩ (by positivity : 0 < C) fun n ↦ ?_
    have hu_mem : u_seq n ∈ admissibleSet μ Ω K :=
      argmin_reducedEnergy_subset_admissibleSet (φ_seq n) lam (hu_min n)
    rw [admissibleIndicator_of_mem hu_mem, zero_add]
    have hdat_le : dataFidelity (φ_seq n) 0 0 0 ≤ B := by
      refine (dataFidelity_le_of_mem_admissibleSet hΩ (φ_seq n)
        (zero_mem_admissibleSet K) 0 0).trans ?_
      have hn : ‖φ_seq n‖ ≤ Mφ := hMφ _ ⟨n, rfl⟩
      have hsq : (‖(0 : Fin K → ℝ)‖ + ‖φ_seq n‖) ^ 2 + (‖(0 : Fin K → ℝ)‖ + ‖φ_seq n‖) ^ 2 ≤
          2 * Mφ ^ 2 := by simp only [norm_zero, zero_add]; nlinarith [norm_nonneg (φ_seq n)]
      dsimp only [B]; gcongr
    have hred_le : ENNReal.ofReal (lam * tvRegularizer (u_seq n)) ≤ ENNReal.ofReal B := by
      calc
        ENNReal.ofReal (lam * tvRegularizer (u_seq n))
            ≤ reducedEnergy (φ_seq n) lam (u_seq n) := by
              rw [reducedEnergy_of_mem (φ_seq n) lam hu_mem]; exact le_self_add
        _ ≤ segmentationEnergy (φ_seq n) lam 0 0 0 :=
              ((mem_argminENNReal_iff.mp (hu_min n)).2 0).trans
                (reducedEnergy_le_segmentationEnergy (φ_seq n) lam 0 0 0)
        _ = ENNReal.ofReal (dataFidelity (φ_seq n) 0 0 0) := by
              rw [segmentationEnergy_of_mem (φ_seq n) hlam.le (zero_mem_admissibleSet K),
                tvRegularizer_zero, mul_zero, zero_add]
        _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hdat_le
    have hdiv := (le_div_iff₀' hlam).mpr ((ENNReal.ofReal_le_ofReal_iff hB_nn).mp hred_le)
    exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)
  · intro τ u_lim hτ hL1_τ
    obtain ⟨_, _, hu_lim_min, _⟩ :=
      stability_subseq_step hΩ hφ hlam hu_min hτ.tendsto_atTop hL1_τ
    refine ⟨hu_lim_min, tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
    obtain ⟨σ, _, _, htv_σ⟩ := stability_subseq_step hΩ hφ hlam hu_min
      (hτ.tendsto_atTop.comp hns) (hL1_τ.comp hns)
    exact ⟨σ, htv_σ⟩

/-- Joint-minimizer stability on a bounded open domain `Ω`: if `φ_n → φ` in `L^∞(Ω)^K`, `0 < lam`,
and `(u_seq (τ n), a_seq (τ n), b_seq (τ n))` is a subsequence of minimizers of `ℰ_{φ_n; λ}`
with `u_seq (τ n) → u_lim` in `L¹(Ω)^K` and `(a_seq (τ n), b_seq (τ n)) → (a_lim, b_lim)`, then
`(u_lim, a_lim, b_lim)` minimizes `ℰ_{φ; λ}` and `𝒬(u_seq (τ n)) → 𝒬(u_lim)`. -/
theorem stability_segmentationEnergy (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)} {φ_seq : ℕ → Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    (hφ : Tendsto φ_seq atTop (𝓝 φ)) {lam : ℝ} (hlam : 0 < lam)
    {u_seq : ℕ → Fin K → BV μ Ω} {a_seq b_seq : ℕ → Fin K → ℝ}
    (hmin : ∀ n, (u_seq n, a_seq n, b_seq n) ∈ argminENNReal
      (fun q : (Fin K → BV μ Ω) × (Fin K → ℝ) × (Fin K → ℝ) ↦
        segmentationEnergy (φ_seq n) lam q.1 q.2.1 q.2.2))
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {u_lim : Fin K → BV μ Ω} {a_lim b_lim : Fin K → ℝ}
    (hL1 : Tendsto (fun n ↦ bvTupleL1Norm (u_seq (τ n) - u_lim)) atTop (𝓝 0))
    (ha : Tendsto (fun n ↦ a_seq (τ n)) atTop (𝓝 a_lim))
    (hb : Tendsto (fun n ↦ b_seq (τ n)) atTop (𝓝 b_lim)) :
    (u_lim, a_lim, b_lim) ∈ argminENNReal
      (fun q : (Fin K → BV μ Ω) × (Fin K → ℝ) × (Fin K → ℝ) ↦
        segmentationEnergy φ lam q.1 q.2.1 q.2.2) ∧
      Tendsto (fun n ↦ tvRegularizer (u_seq (τ n))) atTop (𝓝 (tvRegularizer u_lim)) := by
  have hu_min : ∀ n, u_seq n ∈ argminENNReal (reducedEnergy (φ_seq n) lam) := fun n ↦
    ((mem_argmin_segmentationEnergy_iff (φ_seq n) lam).mp (hmin n)).1
  have ⟨hu_lim_min, htv_lim⟩ := (stability_reducedEnergy hΩ hφ hlam hu_min).2 τ u_lim hτ hL1
  have hu_mem : ∀ n, u_seq n ∈ admissibleSet μ Ω K := fun n ↦
    argmin_reducedEnergy_subset_admissibleSet (φ_seq n) lam (hu_min n)
  have hu_lim_mem : u_lim ∈ admissibleSet μ Ω K :=
    argmin_reducedEnergy_subset_admissibleSet φ lam hu_lim_min
  obtain ⟨σ, hσ, hae_σ⟩ := exists_subseq_ae_tendsto_of_tendsto_bvTupleL1Norm hL1
  refine ⟨(mem_argmin_segmentationEnergy_iff φ lam).mpr ⟨hu_lim_min, ?_⟩, htv_lim⟩
  rw [mem_argminReal_iff]; intro q
  let κ : ℕ → ℕ := τ ∘ σ
  have hφ_κ : Tendsto (fun m ↦ φ_seq (κ m)) atTop (𝓝 φ) := hφ.comp (hτ.comp hσ).tendsto_atTop
  have htv_lsc := ofReal_mul_tvRegularizer_le_liminf hlam.le (hL1.comp hσ.tendsto_atTop)
  have hdat_lsc := ofReal_dataFidelity_le_liminf_of_ae_tendsto hΩ hφ_κ
    (fun m ↦ hu_mem (κ m)) hu_lim_mem hae_σ (ha.comp hσ.tendsto_atTop) (hb.comp hσ.tendsto_atTop)
  have hlim_q : Tendsto (fun m ↦ segmentationEnergy (φ_seq (κ m)) lam u_lim q.1 q.2) atTop
      (𝓝 (ENNReal.ofReal (lam * tvRegularizer u_lim) +
        ENNReal.ofReal (dataFidelity φ u_lim q.1 q.2))) := by
    simp_rw [segmentationEnergy_of_mem _ hlam.le hu_lim_mem]
    rw [← ENNReal.ofReal_add (mul_nonneg hlam.le (tvRegularizer_nonneg u_lim))
      (dataFidelity_nonneg_of_mem_admissibleSet φ hu_lim_mem q.1 q.2)]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.add
      (tendsto_dataFidelity_of_tendsto_lp_top hΩ hφ_κ u_lim q.1 q.2))
  have hseg_ineq : ENNReal.ofReal (lam * tvRegularizer u_lim) +
      ENNReal.ofReal (dataFidelity φ u_lim a_lim b_lim) ≤
      ENNReal.ofReal (lam * tvRegularizer u_lim) +
        ENNReal.ofReal (dataFidelity φ u_lim q.1 q.2) := by
    calc
      ENNReal.ofReal (lam * tvRegularizer u_lim) +
          ENNReal.ofReal (dataFidelity φ u_lim a_lim b_lim)
          ≤ liminf (fun m ↦ ENNReal.ofReal (lam * tvRegularizer (u_seq (κ m)))) atTop +
              liminf (fun m ↦ ENNReal.ofReal
                (dataFidelity (φ_seq (κ m)) (u_seq (κ m)) (a_seq (κ m)) (b_seq (κ m)))) atTop :=
            add_le_add htv_lsc hdat_lsc
      _ ≤ liminf (fun m ↦ segmentationEnergy (φ_seq (κ m)) lam
            (u_seq (κ m)) (a_seq (κ m)) (b_seq (κ m))) atTop := by
            refine (ENNReal.le_liminf_add _ _).trans_eq (congr_arg (liminf · atTop) ?_)
            ext m
            rw [segmentationEnergy_def, admissibleIndicator_of_mem (hu_mem (κ m)), zero_add]
      _ ≤ limsup (fun m ↦ segmentationEnergy (φ_seq (κ m)) lam u_lim q.1 q.2) atTop :=
            le_trans liminf_le_limsup (limsup_le_limsup (Eventually.of_forall fun m ↦
              (mem_argminENNReal_iff.mp (hmin (κ m))).2 (u_lim, q.1, q.2)))
      _ = ENNReal.ofReal (lam * tvRegularizer u_lim) +
            ENNReal.ofReal (dataFidelity φ u_lim q.1 q.2) := hlim_q.limsup_eq
  exact (ENNReal.ofReal_le_ofReal_iff
    (dataFidelity_nonneg_of_mem_admissibleSet φ hu_lim_mem q.1 q.2)).mp
    ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hseg_ineq)

/-- Stability of reduced-energy minimizers along `L^∞`-convergent features `φ_n → φ` for
`0 < lam`, specialized to a bounded planar Lipschitz domain `S ⊆ ℝ²`. -/
theorem stability_reducedEnergy_planar {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hLip : S.IsLipschitzDomain ℝ) (hS : Bornology.IsBounded S)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [μ.IsAddHaarMeasure] {K : ℕ}
    {φ : Fin K → Lp ℝ ∞ (μ.restrict (planarLipschitzOpens S hLip))}
    {φ_seq : ℕ → Fin K → Lp ℝ ∞ (μ.restrict (planarLipschitzOpens S hLip))}
    (hφ : Tendsto φ_seq atTop (𝓝 φ)) {lam : ℝ} (hlam : 0 < lam)
    {u_seq : ℕ → Fin K → BV μ (planarLipschitzOpens S hLip)}
    (hu_min : ∀ n, u_seq n ∈ argminENNReal (reducedEnergy (φ_seq n) lam)) :
    (∃ (τ : ℕ → ℕ) (u_lim : Fin K → BV μ (planarLipschitzOpens S hLip)),
        StrictMono τ ∧ Tendsto (fun n ↦ bvTupleL1Norm (u_seq (τ n) - u_lim)) atTop (𝓝 0)) ∧
      ∀ (τ : ℕ → ℕ) (u_lim : Fin K → BV μ (planarLipschitzOpens S hLip)),
        StrictMono τ →
        Tendsto (fun n ↦ bvTupleL1Norm (u_seq (τ n) - u_lim)) atTop (𝓝 0) →
        u_lim ∈ argminENNReal (reducedEnergy φ lam) ∧
          Tendsto (fun n ↦ tvRegularizer (u_seq (τ n))) atTop (𝓝 (tvRegularizer u_lim)) :=
  stability_reducedEnergy (by simpa only [coe_planarLipschitzOpens] using hS) hφ hlam hu_min

end ExistenceAndStability

end Papers.arxiv_2202_04680
