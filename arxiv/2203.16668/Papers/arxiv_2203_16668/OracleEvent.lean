module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gael Carranza, Sanath Kumar
   Krishnamurthy, Susan Athey, "Flexible and Efficient Contextual Bandits with Heterogeneous
   Treatment Effect Oracles", arXiv:2203.16668 (v1), https://arxiv.org/abs/2203.16668. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16668.TrajectoryProcess

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Tactic.Linarith

/-!
# High-Probability Good-Oracle Event (`Lemma 1`)

This module proves `Lemma 1` of Carranza, Krishnamurthy, and
Athey (`arXiv:2203.16668v1`), establishing that the high-probability good-oracle event
`eventReg` holds with probability at least $1 - \delta_{\mathrm{conf}} / 2$ (and hence at least
$1 - \delta_{\mathrm{conf}}$) under the canonical Ionescu-Tulcea trajectory probability measure
`hteigwTrajMeasure` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_16668.tsum_ofReal_div_two_sq_le_half`,
  `Papers.arxiv_2203_16668.tsum_ofReal_div_two_sq_le`: shifted Basel tail bounds
  $\sum_{m \ge 1} \frac{\delta}{2(m+1)^2} = \frac{\delta}{2}\big(\frac{\pi^2}{6} - 1\big) \le
  \frac{\delta}{2} \le \delta$.
- `Papers.arxiv_2203_16668.prob_compl_eventReg_le_half`,
  `Papers.arxiv_2203_16668.prob_eventReg_ge_one_sub_half`,
  `Papers.arxiv_2203_16668.prob_eventReg_ge` (`Lemma 1`): under the finite-sample $R$-loss
  oracle excess-risk bound (`Assumption 1`) and $0 < \delta_{\mathrm{conf}} \le 2$, the trajectory
  event `eventReg` holds with probability at least $1 - \delta_{\mathrm{conf}} / 2$ (and at least
  $1 - \delta_{\mathrm{conf}}$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v1`):
- Appendix B.4: `prob_compl_eventReg_le_half`,
  `prob_eventReg_ge_one_sub_half`, `prob_eventReg_ge`.

## Formalization Notes

- Appendix B.3 and Appendix B.4 write confidence $\delta' / m^2$ ($\sum_{m \ge 1}
  \frac{\delta/2}{m^2} =
  \frac{\pi^2}{12}\delta > \frac{\delta}{2}$), whereas `Algorithm 1` (line 267) calibrates
  $\hat{g}_{m+1}$ ($m \ge 1$) at confidence $\delta' / (m+1)^2$ ($\sum_{m \ge 1}
  \frac{\delta/2}{(m+1)^2} = \big(\frac{\pi^2}{6} - 1\big)\frac{\delta}{2} < \frac{\delta}{2}$).
  With $\delta_{\mathrm{conf}} = \delta$ and prefix-safe `safeThresholdEpoch`, `Lemma 1` yields
  $\mathbb{P}(\mathcal{E}_{\mathrm{reg}}) \ge 1 - \delta / 2$ directly without monotonicity of the
  epoch rate sequence.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Preorder
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2203_16668

section OracleHighProbEvent

/-! ### 1. Partial-Trajectory Safe Coupling and Conditional i.i.d. Batch Lemmas -/

private lemma lintegral_eq_lintegral_of_forall_measure_eq {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (G : Set α) (hGm : MeasurableSet G)
    {f : α → ℝ≥0∞} (hf0 : ∀ x, x ∉ G → f x = 0)
    (hμ : ∀ A : Set α, MeasurableSet A → A ⊆ G → μ₁ A = μ₂ A) :
    ∫⁻ x, f x ∂μ₁ = ∫⁻ x, f x ∂μ₂ := by
  have heq : μ₁.restrict G = μ₂.restrict G := by
    ext A hAm
    rw [Measure.restrict_apply hAm, Measure.restrict_apply hAm]
    exact hμ (A ∩ G) (hAm.inter hGm) Set.inter_subset_right
  have hsub : ∀ ν : Measure α, ∫⁻ x, f x ∂ν = ∫⁻ x, f x ∂(ν.restrict G) := fun ν ↦ by
    rw [← lintegral_indicator hGm]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ G
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hf0 x hx]
  rw [hsub μ₁, hsub μ₂, heq]

private lemma prod_mk_preimage_IicProdIoc_eq_empty {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {k : ℕ} {E : Set (Π i : Iic (k + 1), Ω i)} {G : Set (Π i : Iic k, Ω i)}
    (hGmono : ∀ h : Π i : Iic (k + 1), Ω i, h ∈ E → frestrictLe₂ k.le_succ h ∈ G)
    {h : Π i : Iic k, Ω i} (hh : h ∉ G) :
    Prod.mk h ⁻¹' (MeasurableEquiv.IicProdIoc (X := Ω) k.le_succ ⁻¹' E) = ∅ := by
  ext y
  simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hy
  have hfre :
      frestrictLe₂ k.le_succ (MeasurableEquiv.IicProdIoc (X := Ω) k.le_succ (h, y)) = h := by
    rw [MeasurableEquiv.coe_IicProdIoc, ← Function.comp_apply (f := frestrictLe₂ k.le_succ),
      frestrictLe₂_comp_IicProdIoc]
  have hmem : frestrictLe₂ k.le_succ (MeasurableEquiv.IicProdIoc (X := Ω) k.le_succ (h, y)) ∈ G :=
    hGmono _ hy
  rw [hfre] at hmem
  exact hh hmem

private lemma partialTraj_map_eq_of_safe {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (κ₁ κ₂ : (n : ℕ) → Kernel (Π i : Iic n, Ω i) (Ω (n + 1)))
    [∀ n, IsMarkovKernel (κ₁ n)] [∀ n, IsMarkovKernel (κ₂ n)]
    (G : ∀ n : ℕ, Set (Π i : Iic n, Ω i))
    (hGm : ∀ n, MeasurableSet (G n))
    (hGmono : ∀ n (h : Π i : Iic (n + 1), Ω i), h ∈ G (n + 1) → frestrictLe₂ n.le_succ h ∈ G n)
    {a b : ℕ} (hab : a ≤ b)
    (hκ : ∀ n, a ≤ n → n < b → ∀ h : Π i : Iic n, Ω i, h ∈ G n → κ₁ n h = κ₂ n h)
    (h₀ : Π i : Iic a, Ω i) {E : Set (Π i : Iic b, Ω i)} (hEm : MeasurableSet E) (hEG : E ⊆ G b) :
    Kernel.partialTraj κ₁ a b h₀ E = Kernel.partialTraj κ₂ a b h₀ E := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Kernel.partialTraj_self, Kernel.partialTraj_self]
  | succ k hak ih =>
    let S : Set ((Π i : Iic k, Ω i) × (Π i : Ioc k (k + 1), Ω i)) :=
      (_root_.IicProdIoc (X := Ω) k (k + 1)) ⁻¹' E
    have hSm : MeasurableSet S := measurable_IicProdIoc hEm
    have hstep : ∀ (κ : (n : ℕ) → Kernel (Π i : Iic n, Ω i) (Ω (n + 1)))
        [∀ n, IsMarkovKernel (κ n)],
        Kernel.partialTraj κ a (k + 1) h₀ E =
          ∫⁻ h : Π i : Iic k, Ω i,
            ((κ k).map (MeasurableEquiv.piSingleton k)) h (Prod.mk h ⁻¹' S)
            ∂(Kernel.partialTraj κ a k h₀) := by
      intro κ _
      rw [Kernel.partialTraj_succ_eq_comp hak, Kernel.partialTraj_succ_self,
        Kernel.comp_apply' _ _ _ hEm]
      refine lintegral_congr fun h ↦ ?_
      rw [Kernel.map_apply' _ measurable_IicProdIoc _ hEm, Kernel.id_prod_apply' _ _ hSm]
    rw [hstep κ₁, hstep κ₂]
    have hemp_of : ∀ {h : Π i : Iic k, Ω i}, h ∉ G k → Prod.mk h ⁻¹' S = ∅ :=
      fun hh ↦ prod_mk_preimage_IicProdIoc_eq_empty (fun h' hh' ↦ hGmono k h' (hEG hh')) hh
    have hkern_eq : ∀ h : Π i : Iic k, Ω i,
        ((κ₁ k).map (MeasurableEquiv.piSingleton k)) h (Prod.mk h ⁻¹' S) =
          ((κ₂ k).map (MeasurableEquiv.piSingleton k)) h (Prod.mk h ⁻¹' S) := by
      intro h
      by_cases hh : h ∈ G k
      · rw [Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop),
          hκ k hak (Nat.lt_succ_self k) h hh]
      · rw [hemp_of hh, measure_empty, measure_empty]
    simp_rw [hkern_eq]
    let f : (Π i : Iic k, Ω i) → ℝ≥0∞ :=
      fun h ↦ ((κ₂ k).map (MeasurableEquiv.piSingleton k)) h (Prod.mk h ⁻¹' S)
    have hsplit : ∀ ν : Measure (Π i : Iic k, Ω i),
        ∫⁻ h, f h ∂ν = ∫⁻ h, (G k).indicator f h ∂ν := fun ν ↦ by
      refine lintegral_congr fun h ↦ ?_
      by_cases hh : h ∈ G k
      · simp [Set.indicator_of_mem hh]
      · simp [Set.indicator_of_notMem hh, f, hemp_of hh]
    rw [hsplit (Kernel.partialTraj κ₁ a k h₀), hsplit (Kernel.partialTraj κ₂ a k h₀)]
    exact lintegral_eq_lintegral_of_forall_measure_eq (G k) (hGm k)
      (fun h hh ↦ by simp [Set.indicator_of_notMem hh])
      (fun A hAm hAG ↦ ih (fun n hn1 hn2 ↦ hκ n hn1 (hn2.trans (Nat.lt_succ_self k))) hAm hAG)

private def fixPrefix {Ω : ℕ → Type*} (a n : ℕ) (h₀ : Π i : Iic a, Ω i) (h : Π i : Iic n, Ω i) :
    Π i : Iic n, Ω i :=
  _root_.IicProdIoc a n (h₀, restrict₂ (Ioc_subset_Iic_self : Ioc a n ⊆ Iic n) h)

@[fun_prop]
private lemma measurable_fixPrefix {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (a n : ℕ) (h₀ : Π i : Iic a, Ω i) :
    Measurable (fixPrefix (Ω := Ω) a n h₀) :=
  measurable_IicProdIoc.comp (measurable_const.prodMk (measurable_restrict₂ _))

private lemma frestrictLe₂_fixPrefix {Ω : ℕ → Type*} {a n : ℕ} (han : a ≤ n)
    (h₀ : Π i : Iic a, Ω i) (h : Π i : Iic n, Ω i) :
    frestrictLe₂ han (fixPrefix a n h₀ h) = h₀ := by
  ext ⟨i, hi⟩
  simp [fixPrefix, _root_.IicProdIoc, frestrictLe₂_apply, mem_Iic.1 hi]

private lemma fixPrefix_IicProdIoc {Ω : ℕ → Type*} (a b : ℕ) (h₀ : Π i : Iic a, Ω i)
    (y : Π i : Ioc a b, Ω i) :
    fixPrefix a b h₀ (_root_.IicProdIoc (X := Ω) a b (h₀, y)) =
      _root_.IicProdIoc (X := Ω) a b (h₀, y) := by
  ext ⟨i, hi⟩
  by_cases hia : i ≤ a
  · simp [fixPrefix, _root_.IicProdIoc_def, hia]
  · simp [fixPrefix, _root_.IicProdIoc_def, restrict₂, hia]

private lemma lintegral_partialTraj_congr_fixPrefix {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, Ω i) (Ω (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (a b : ℕ) (h₀ : Π i : Iic a, Ω i)
    {f g : (Π i : Iic b, Ω i) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ h : Π i : Iic b, Ω i, f (fixPrefix a b h₀ h) = g (fixPrefix a b h₀ h)) :
    ∫⁻ h, f h ∂(Kernel.partialTraj κ a b h₀) = ∫⁻ h, g h ∂(Kernel.partialTraj κ a b h₀) := by
  let resMap : (Π i : Iic b, Ω i) → (Π i : Ioc a b, Ω i) :=
    restrict₂ (Ioc_subset_Iic_self : Ioc a b ⊆ Iic b)
  have hres_meas : Measurable resMap := measurable_restrict₂ _
  let ν : Measure (Π i : Ioc a b, Ω i) := (Kernel.partialTraj κ a b h₀).map resMap
  have hmarkov_map : IsMarkovKernel ((Kernel.partialTraj κ a b).map resMap) :=
    Kernel.IsMarkovKernel.map _ hres_meas
  have hsfin : SFinite ν := by
    change SFinite ((Kernel.partialTraj κ a b h₀).map resMap)
    rw [← Kernel.map_apply _ hres_meas]
    infer_instance
  have hpt_eq : Kernel.partialTraj κ a b h₀ =
      ((Measure.dirac h₀).prod ν).map (_root_.IicProdIoc (X := Ω) a b) := by
    have hprod := Kernel.partialTraj_eq_prod (κ := κ) a b
    nth_rw 1 [hprod]
    rw [Kernel.map_apply _ measurable_IicProdIoc, Kernel.prod_apply, Kernel.id_apply,
      Kernel.map_apply _ hres_meas]
  have heval : ∀ {φ : (Π i : Iic b, Ω i) → ℝ≥0∞} (hφ : Measurable φ),
      ∫⁻ h, φ h ∂(Kernel.partialTraj κ a b h₀) =
        ∫⁻ y, φ (_root_.IicProdIoc (X := Ω) a b (h₀, y)) ∂ν := by
    intro φ hφ
    have hφ_comp : Measurable (fun q ↦ φ (_root_.IicProdIoc (X := Ω) a b q)) :=
      hφ.comp measurable_IicProdIoc
    rw [hpt_eq, lintegral_map hφ measurable_IicProdIoc,
      MeasureTheory.lintegral_prod _ hφ_comp.aemeasurable,
      lintegral_dirac' _ hφ_comp.lintegral_prod_right']
  rw [heval hf, heval hg]
  refine lintegral_congr fun y ↦ ?_
  have h1 := hfg (_root_.IicProdIoc (X := Ω) a b (h₀, y))
  rwa [fixPrefix_IicProdIoc a b h₀ y] at h1

private lemma partialTraj_map_fixPrefix_eq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, Ω i) (Ω (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    {a b : ℕ} (h₀ : Π i : Iic a, Ω i) {E : Set (Π i : Iic b, Ω i)}
    (hEm : MeasurableSet E) :
    Kernel.partialTraj κ a b h₀ (fixPrefix a b h₀ ⁻¹' E) = Kernel.partialTraj κ a b h₀ E := by
  have hEm_fix : MeasurableSet (fixPrefix a b h₀ ⁻¹' E) :=
    hEm.preimage (measurable_fixPrefix a b h₀)
  rw [← lintegral_indicator_one hEm_fix, ← lintegral_indicator_one hEm]
  refine lintegral_partialTraj_congr_fixPrefix κ a b h₀
    (measurable_const.indicator hEm_fix) (measurable_const.indicator hEm) fun h ↦ ?_
  have hidem : fixPrefix a b h₀ (fixPrefix a b h₀ h) = fixPrefix a b h₀ h :=
    fixPrefix_IicProdIoc a b h₀ (restrict₂ (Ioc_subset_Iic_self : Ioc a b ⊆ Iic b) h)
  by_cases hh : fixPrefix a b h₀ h ∈ E
  · have hh' : fixPrefix a b h₀ h ∈ fixPrefix a b h₀ ⁻¹' E := by simp [hidem, hh]
    simp [Set.indicator_of_mem hh, Set.indicator_of_mem hh']
  · have hh' : fixPrefix a b h₀ h ∉ fixPrefix a b h₀ ⁻¹' E := by simp [hidem, hh]
    simp [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh']

private lemma partialTraj_comap_fixPrefix_eq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, Ω i) (Ω (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (a b : ℕ) (hab : a ≤ b) (h₀ : Π i : Iic a, Ω i) :
    Kernel.partialTraj κ a b h₀ =
      Kernel.partialTraj
        (fun n ↦ (κ n).comap (fixPrefix a n h₀) (measurable_fixPrefix a n h₀)) a b h₀ := by
  let κ' : (n : ℕ) → Kernel (Π i : Iic n, Ω i) (Ω (n + 1)) :=
    fun n ↦ (κ n).comap (fixPrefix a n h₀) (measurable_fixPrefix a n h₀)
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Kernel.partialTraj_self, Kernel.partialTraj_self]
  | succ k hak ih =>
    ext E hEm
    let S : Set ((Π i : Iic k, Ω i) × (Π i : Ioc k (k + 1), Ω i)) :=
      (_root_.IicProdIoc (X := Ω) k (k + 1)) ⁻¹' E
    have hSm : MeasurableSet S := measurable_IicProdIoc hEm
    have hstep : ∀ (η : (n : ℕ) → Kernel (Π i : Iic n, Ω i) (Ω (n + 1)))
        [∀ n, IsMarkovKernel (η n)],
        Kernel.partialTraj η a (k + 1) h₀ E =
          ∫⁻ h : Π i : Iic k, Ω i,
            ((η k).map (MeasurableEquiv.piSingleton k)) h (Prod.mk h ⁻¹' S)
            ∂(Kernel.partialTraj η a k h₀) := by
      intro η _
      rw [Kernel.partialTraj_succ_eq_comp hak, Kernel.partialTraj_succ_self,
        Kernel.comp_apply' _ _ _ hEm]
      refine lintegral_congr fun h ↦ ?_
      rw [Kernel.map_apply' _ measurable_IicProdIoc _ hEm, Kernel.id_prod_apply' _ _ hSm]
    rw [hstep κ, hstep κ', ← ih]
    let f : (Π i : Iic k, Ω i) → ℝ≥0∞ :=
      fun h ↦ ((κ k).map (MeasurableEquiv.piSingleton k)) h (Prod.mk h ⁻¹' S)
    let g : (Π i : Iic k, Ω i) → ℝ≥0∞ :=
      fun h ↦ ((κ' k).map (MeasurableEquiv.piSingleton k)) h (Prod.mk h ⁻¹' S)
    have hf : Measurable f := Kernel.measurable_kernel_prodMk_left hSm
    have hg : Measurable g := Kernel.measurable_kernel_prodMk_left hSm
    refine lintegral_partialTraj_congr_fixPrefix κ a k h₀ hf hg fun h ↦ ?_
    dsimp only [f, g, κ']
    have hidem : fixPrefix a k h₀ (fixPrefix a k h₀ h) = fixPrefix a k h₀ h :=
      fixPrefix_IicProdIoc a k h₀ (restrict₂ (Ioc_subset_Iic_self : Ioc a k ⊆ Iic k) h)
    rw [Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop),
      Kernel.comap_apply, hidem]

private lemma histBatchObs_fixPrefix {X A : Type*} (a b : ℕ)
    (h₀ : Π i : Iic a, TrajState X A i) (h : Π i : Iic b, TrajState X A i) :
    histBatchObs a b (fixPrefix a b h₀ h) = histBatchObs a b h := by
  funext j
  have hj := j.isLt
  have hnot : ¬ (a + j.1 + 1 ≤ a) := by omega
  simp only [histBatchObs_def, histObs_succ, fixPrefix, _root_.IicProdIoc_def, restrict₂, hnot,
    ↓reduceDIte]
  rfl

private lemma partialTraj_const_map_histBatchObs {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, TrajState X A i) (TrajState X A (n + 1)))
    [∀ n, IsMarkovKernel (κ n)]
    (μ : Measure (RoundObs X A)) [IsProbabilityMeasure μ]
    (a k : ℕ)
    (hκ : ∀ n, a ≤ n → n < a + k → ∀ h : Π i : Iic n, TrajState X A i,
      (κ n h : Measure (RoundObs X A)) = μ)
    (h₀ : Π i : Iic a, TrajState X A i) :
    ((Kernel.partialTraj κ a (a + k) h₀).map (histBatchObs a (a + k))).map
        (fun w : Fin (a + k - a) → RoundObs X A ↦
          fun j : Fin k ↦ w ⟨j.1, by have := j.isLt; omega⟩) =
      Measure.pi (fun _ : Fin k ↦ μ) := by
  let reindex : ∀ r : ℕ, (Fin (a + r - a) → RoundObs X A) → (Fin r → RoundObs X A) :=
    fun r w j ↦ w ⟨j.1, by have := j.isLt; omega⟩
  have hreindex_meas : ∀ r : ℕ, Measurable (reindex r) :=
    fun r ↦ Measurable.of_eval fun j ↦ measurable_pi_apply _
  induction k with
  | zero =>
    symm
    refine Measure.pi_eq fun s _ ↦ ?_
    have huniv : Set.univ.pi s = Set.univ := by
      ext x
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, iff_true]
      intro i
      exact Fin.elim0 i
    rw [huniv, Fintype.prod_empty, Measure.map_apply (hreindex_meas 0) MeasurableSet.univ,
      Set.preimage_univ, Measure.map_apply (measurable_histBatchObs a (a + 0)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  | succ k ih =>
    let m := a + k
    have hm_ge : a ≤ m := Nat.le_add_right a k
    have hm_lt : m < a + (k + 1) := by omega
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    let reindexSucc : (Fin (m + 1 - a) → RoundObs X A) → (Fin (k + 1) → RoundObs X A) :=
      fun w j ↦ w ⟨j.1, by have := j.isLt; omega⟩
    have hreindexSucc_meas : Measurable reindexSucc :=
      Measurable.of_eval fun j ↦ measurable_pi_apply _
    have hcomp_meas : Measurable (reindexSucc ∘ histBatchObs (X := X) (A := A) a (m + 1)) :=
      hreindexSucc_meas.comp (measurable_histBatchObs a (m + 1))
    have hmap_comp_eq :
        (((Kernel.partialTraj κ a (a + (k + 1)) h₀).map (histBatchObs a (a + (k + 1)))).map
          (reindex (k + 1))) =
        (Kernel.partialTraj κ a (m + 1) h₀).map (reindexSucc ∘ histBatchObs a (m + 1)) := by
      have hgen : ∀ {c : ℕ} (hc : c = m + 1),
          (((Kernel.partialTraj κ a c h₀).map (histBatchObs a c)).map
            (fun w : Fin (c - a) → RoundObs X A ↦
              fun j : Fin (k + 1) ↦ w ⟨j.1, by have := j.isLt; omega⟩)) =
          (Kernel.partialTraj κ a (m + 1) h₀).map (reindexSucc ∘ histBatchObs a (m + 1)) := by
        intro c hc
        subst hc
        exact Measure.map_map hreindexSucc_meas (measurable_histBatchObs a (m + 1))
      exact hgen (by ring)
    rw [hmap_comp_eq, Measure.map_apply hcomp_meas (MeasurableSet.univ_pi hs)]
    let Aset : Set (Π i : Iic m, TrajState X A i) :=
      (reindex k ∘ histBatchObs (X := X) (A := A) a m) ⁻¹'
        (Set.univ.pi fun j : Fin k ↦ s j.castSucc)
    let Bset : Set (TrajState X A (m + 1)) := s (Fin.last k)
    have hAm : MeasurableSet Aset :=
      ((hreindex_meas k).comp (measurable_histBatchObs a m))
        (MeasurableSet.univ_pi fun j ↦ hs j.castSucc)
    have hBm : MeasurableSet Bset := hs (Fin.last k)
    let evalLast : (Π i : Iic (m + 1), TrajState X A i) → TrajState X A (m + 1) :=
      fun h ↦ h ⟨m + 1, mem_Iic.2 le_rfl⟩
    have hevalLast_meas : Measurable evalLast := measurable_pi_apply _
    have hpre_eq : (reindexSucc ∘ histBatchObs (X := X) (A := A) a (m + 1)) ⁻¹'
        (Set.univ.pi s) =
        (frestrictLe₂ m.le_succ ⁻¹' Aset) ∩ (evalLast ⁻¹' Bset) := by
      ext h
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_inter_iff, Aset, reindex, reindexSucc]
      refine ⟨fun h1 ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ j ↦ ?_⟩
      · have hj := j.isLt
        have h' := h1 j.castSucc
        simpa [histBatchObs_def, histObs_succ, frestrictLe₂_apply] using h'
      · have h' := h1 (Fin.last k)
        dsimp only [Fin.last] at h'
        rw [histBatchObs_def] at h'
        exact h'
      · have hj := j.isLt
        rcases eq_or_lt_of_le (by omega : j.1 ≤ k) with hjk_eq | hjk
        · have hj_last : j = Fin.last k := Fin.ext hjk_eq
          rw [hj_last, histBatchObs_def]
          exact h2
        · have hj_cs : j = (⟨j.1, hjk⟩ : Fin k).castSucc := Fin.ext rfl
          rw [hj_cs]
          simpa [histBatchObs_def, histObs_succ, frestrictLe₂_apply] using h1 ⟨j.1, hjk⟩
    rw [hpre_eq]
    let S : Set ((Π i : Iic m, TrajState X A i) × (Π i : Ioc m (m + 1), TrajState X A i)) :=
      Aset ×ˢ ((MeasurableEquiv.piSingleton m).symm ⁻¹' Bset)
    have hSm : MeasurableSet S := hAm.prod ((MeasurableEquiv.piSingleton m).symm.measurable hBm)
    have he_pre : (_root_.IicProdIoc (X := TrajState X A) m (m + 1)) ⁻¹'
        ((frestrictLe₂ m.le_succ ⁻¹' Aset) ∩ (evalLast ⁻¹' Bset)) = S := by
      ext ⟨h₁, h₂⟩
      simp only [S, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, evalLast]
      have h1 : frestrictLe₂ m.le_succ
          (_root_.IicProdIoc (X := TrajState X A) m (m + 1) (h₁, h₂)) = h₁ := by
        change (frestrictLe₂ m.le_succ ∘ _root_.IicProdIoc m (m + 1)) (h₁, h₂) = h₁
        rw [frestrictLe₂_comp_IicProdIoc]
      have h2 : (_root_.IicProdIoc (X := TrajState X A) m (m + 1) (h₁, h₂))
          ⟨m + 1, mem_Iic.2 le_rfl⟩ = (MeasurableEquiv.piSingleton m).symm h₂ := by
        simp [_root_.IicProdIoc_def, MeasurableEquiv.piSingleton]
      rw [h1, h2]
    have hinter_meas : MeasurableSet ((frestrictLe₂ m.le_succ ⁻¹' Aset) ∩ (evalLast ⁻¹' Bset)) :=
      (hAm.preimage (measurable_frestrictLe₂ m.le_succ)).inter (hBm.preimage hevalLast_meas)
    rw [Kernel.partialTraj_succ_eq_comp hm_ge, Kernel.partialTraj_succ_self,
      Kernel.comp_apply' _ _ _ hinter_meas]
    have hfiber : ∀ h : Π i : Iic m, TrajState X A i,
        (((Kernel.id ×ₖ (κ m).map (MeasurableEquiv.piSingleton m)).map
          (_root_.IicProdIoc m (m + 1))) h)
          ((frestrictLe₂ m.le_succ ⁻¹' Aset) ∩ (evalLast ⁻¹' Bset)) =
        Aset.indicator (fun _ ↦ μ (s (Fin.last k))) h := by
      intro h
      rw [Kernel.map_apply' _ measurable_IicProdIoc _ hinter_meas, he_pre,
        Kernel.id_prod_apply' _ _ hSm]
      by_cases hh : h ∈ Aset
      · have hslice : Prod.mk h ⁻¹' S = (MeasurableEquiv.piSingleton m).symm ⁻¹' Bset := by
          ext y; simp [S, hh]
        have hκ_eq : (κ m h : Measure (RoundObs X A)) = μ := hκ m hm_ge hm_lt h
        rw [hslice, Set.indicator_of_mem hh,
          Kernel.map_apply' _ (MeasurableEquiv.piSingleton m).measurable h
            ((MeasurableEquiv.piSingleton m).symm.measurable hBm)]
        have hpre_id : (MeasurableEquiv.piSingleton m) ⁻¹'
            ((MeasurableEquiv.piSingleton m).symm ⁻¹' Bset) = Bset := by
          ext z; simp
        rw [hpre_id]
        exact congrArg (fun ν : Measure (RoundObs X A) ↦ ν (s (Fin.last k))) hκ_eq
      · have hslice : Prod.mk h ⁻¹' S = ∅ := by
          ext y; simp [S, hh]
        rw [hslice, measure_empty, Set.indicator_of_notMem hh]
    simp_rw [hfiber]
    rw [lintegral_indicator_const hAm, mul_comm]
    have hA_eq : Kernel.partialTraj κ a m h₀ Aset =
        ∏ j : Fin k, μ (s j.castSucc) := by
      have h1 : Kernel.partialTraj κ a m h₀ Aset =
          (((Kernel.partialTraj κ a m h₀).map (histBatchObs a m)).map (reindex k))
            (Set.univ.pi fun j : Fin k ↦ s j.castSucc) := by
        rw [Measure.map_map (hreindex_meas k) (measurable_histBatchObs a m),
          Measure.map_apply ((hreindex_meas k).comp (measurable_histBatchObs a m))
            (MeasurableSet.univ_pi fun j ↦ hs j.castSucc)]
      rw [h1, ih (fun n hn1 hn2 ↦ hκ n hn1 (hn2.trans hm_lt)), Measure.pi_pi]
    rw [hA_eq, Fin.prod_univ_castSucc]

private lemma hteigwStepKernel_eq_of_safe {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ)
    {m : ℕ} (hm : 1 ≤ m)
    (h₀ : Π i : Iic (τ (m - 1)), TrajState X A i)
    {n : ℕ} (hn1 : τ (m - 1) ≤ n) (hn2 : n < τ m)
    (h : Π i : Iic n, TrajState X A i)
    (hprefix : frestrictLe₂ hn1 h = h₀)
    (hsafe : histSafeThrough safetyCheck h) :
    hteigwStepKernel D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf n h =
      roundObsMeasure D
        (hteigwKernel
          (if hm2 : 2 ≤ m then
            oracle (τ (m - 1) - τ (m - 2)) (histPrevBatch τ hτ h₀ hm2 le_rfl)
          else 0)
          (fun a ↦ by
            split_ifs with hm2
            · exact (hOracleMeas _ a).comp (measurable_const.prodMk measurable_id)
            · exact measurable_const)
          (igwLearningRate (Fintype.card A) ξ δConf τ m)
          (igwLearningRate_nonneg _ _ _ _ _)) := by
  let gSafe : X → A → ℝ :=
    if hm2 : 2 ≤ m then
      oracle (τ (m - 1) - τ (m - 2)) (histPrevBatch τ hτ h₀ hm2 le_rfl)
    else 0
  have hepoch : histActiveEpoch τ hτ safetyCheck h = m := by
    rw [histActiveEpoch_eq_of_safe τ hτ safetyCheck hsafe,
      epochOfRound_eq_iff τ hτ0 hτ (by omega) hm]
    exact ⟨by omega, by omega⟩
  rw [hteigwStepKernel_apply_eq]
  congr 1
  rw [trajActiveKernel_def]
  have hmodel_eq : histActiveModel τ hτ0 hτ oracle safetyCheck h = gSafe := by
    by_cases hm2 : 2 ≤ m
    · rw [histActiveModel_of_eq_of_two_le τ hτ0 hτ oracle safetyCheck h hepoch hm2 hn1]
      dsimp only [gSafe]
      simp only [hm2, ↓reduceDIte]
      rw [← hprefix, histPrevBatch_frestrictLe₂ τ hτ hn1 h hm2 le_rfl]
    · have hm2' : ¬ 2 ≤ histActiveEpoch τ hτ safetyCheck h := by rwa [hepoch]
      rw [histActiveModel_of_lt_two τ hτ0 hτ oracle safetyCheck h hm2']
      dsimp only [gSafe]
      simp only [hm2, ↓reduceDIte]
  have hγ_eq : igwLearningRate (Fintype.card A) ξ δConf τ (histActiveEpoch τ hτ safetyCheck h) =
      igwLearningRate (Fintype.card A) ξ δConf τ m := by rw [hepoch]
  have hk_congr : ∀ {g₁ g₂ : X → A → ℝ} (hg : g₁ = g₂)
      (hg₁ : ∀ a, Measurable (fun x ↦ g₁ x a)) (hg₂ : ∀ a, Measurable (fun x ↦ g₂ x a))
      {γ₁ γ₂ : ℝ} (hγ : γ₁ = γ₂) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂),
      hteigwKernel g₁ hg₁ γ₁ hγ₁ = hteigwKernel g₂ hg₂ γ₂ hγ₂ := by
    intro g₁ g₂ hg _ _ γ₁ γ₂ hγ _ _
    subst hg hγ; rfl
  exact hk_congr hmodel_eq _ _ hγ_eq _ _

/-! ### 2. Shifted Basel Series Tail Bounds -/

/-- Tight shifted Basel tail bound:
$\sum_{m \ge 1} \frac{\delta}{2(m+1)^2} = \frac{\delta}{2}\big(\frac{\pi^2}{6} - 1\big) \le
\frac{\delta}{2}$ for $\delta \ge 0$. -/
theorem tsum_ofReal_div_two_sq_le_half {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ∑' m : ℕ, ENNReal.ofReal (if 1 ≤ m then δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) else 0) ≤
      ENNReal.ofReal (δ / 2) := by
  have hhas : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) :=
    hasSum_zeta_two
  have hshift1 : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    rw [← hasSum_nat_add_iff' 1] at hhas
    simpa [Finset.sum_range_one] using hhas
  have hshift2 : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    rw [← hasSum_nat_add_iff' 1] at hshift1
    simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_pow, div_one] at hshift1
    exact hshift1.congr_fun fun k ↦ by push_cast; ring
  have hshift2' : HasSum (fun k : ℕ ↦ (δ / 2) * ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2))
      ((δ / 2) * (Real.pi ^ 2 / 6 - 1)) :=
    hshift2.mul_left (δ / 2)
  have hhas_f : HasSum (fun m : ℕ ↦ if 1 ≤ m then δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) else 0)
      ((δ / 2) * (Real.pi ^ 2 / 6 - 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, show ¬(1 ≤ 0) by omega, ↓reduceIte, sub_zero]
    refine hshift2'.congr_fun fun k ↦ ?_
    have hk1 : 1 ≤ k + 1 := by omega
    simp only [hk1, ↓reduceIte]
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by norm_cast
    rw [hcast]
    ring
  have hsummable : Summable (fun m : ℕ ↦
      if 1 ≤ m then δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) else 0) :=
    hhas_f.summable
  have hsum_eq : ∑' m : ℕ, (if 1 ≤ m then δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) else 0) =
      (δ / 2) * (Real.pi ^ 2 / 6 - 1) :=
    hhas_f.tsum_eq
  have hpi_le : (δ / 2) * (Real.pi ^ 2 / 6 - 1) ≤ δ / 2 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 ≤ Real.pi := Real.pi_nonneg
    have hsq : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
    have hfac : Real.pi ^ 2 / 6 - 1 ≤ 1 := by linarith
    calc
      (δ / 2) * (Real.pi ^ 2 / 6 - 1) ≤ (δ / 2) * 1 :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = δ / 2 := mul_one _
  have hofReal_tsum :
      (∑' m : ℕ, ENNReal.ofReal (if 1 ≤ m then δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) else 0)) =
        ENNReal.ofReal (∑' m : ℕ, if 1 ≤ m then δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) else 0) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by split_ifs <;> positivity) hsummable).symm
  rw [hofReal_tsum, hsum_eq]
  exact ENNReal.ofReal_le_ofReal hpi_le

/-- Shifted Basel tail bound $\sum_{m \ge 1} \frac{\delta}{2(m+1)^2} \le \delta$ for
$\delta \ge 0$. -/
theorem tsum_ofReal_div_two_sq_le {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ∑' m : ℕ, ENNReal.ofReal (if 1 ≤ m then δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) else 0) ≤
      ENNReal.ofReal δ :=
  (tsum_ofReal_div_two_sq_le_half hδ0).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-! ### 3. Proof of Lemma 1 (`prob_eventReg_ge`) -/

/-- Complement probability bound for `eventReg` (`Lemma 1`): under the finite-sample $R$-loss
oracle excess-risk rate (`Assumption 1`) and $0 < \delta_{\mathrm{conf}} \le 2$, the outer measure
of `(eventReg ...)ᶜ` under `hteigwTrajMeasure` is at most $\delta_{\mathrm{conf}} / 2$. -/
theorem prob_compl_eventReg_le_half {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ))
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (C₀ δConf : ℝ)
    (hδConf_pos : 0 < δConf) (hδConf_le : δConf ≤ 2)
    (horacle_rate : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
        1 - ENNReal.ofReal ζ ≤
          (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
            {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
              ξ n ζ + C₀ * rLossMisspecification D 𝒢}) :
    hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
        (eventReg D 𝒢 τ oracle hOracleMeas safetyCheck ξ δConf C₀)ᶜ ≤
      ENNReal.ofReal (δConf / 2) := by
  classical
  let P := hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
  let B := rLossMisspecification D 𝒢
  let mStar := safeThresholdEpoch ξ δConf τ C₀ B
  let badEpoch : ℕ → Set (Π k : ℕ, TrajState X A k) := fun m ↦
    {ω | 1 ≤ m ∧
      (m : WithTop ℕ) ≤ min mStar (lastSafeEpoch τ safetyCheck ω) ∧
      ¬ (rLossExcessRiskCanonical D (trajEpochKernel τ oracle hOracleMeas ξ δConf ω m)
          (trajModel τ oracle ω (m + 1)) ≤
        2 * ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))}
  have hcompl_sub : (eventReg D 𝒢 τ oracle hOracleMeas safetyCheck ξ δConf C₀)ᶜ ⊆
      ⋃ m : ℕ, badEpoch m := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_eventReg_iff, not_forall] at hω
    obtain ⟨m, hm1, hmle, hnot⟩ := hω
    exact Set.mem_iUnion.mpr ⟨m, hm1, hmle, hnot⟩
  have hbad_bound : ∀ m : ℕ,
      P (badEpoch m) ≤
        ENNReal.ofReal (if 1 ≤ m then δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) else 0) := by
    intro m
    by_cases hm : 1 ≤ m
    · simp only [hm, ↓reduceIte]
      by_cases hmStar : (m : WithTop ℕ) ≤ mStar
      · let a := τ (m - 1)
        let b := τ m
        have hab : a < b := hτ (by omega : m - 1 < m)
        let κ := hteigwStepKernel D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
        let gOf : (Π i : Iic a, TrajState X A i) → X → A → ℝ := fun h₀ ↦
          if hm2 : 2 ≤ m then
            oracle (τ (m - 1) - τ (m - 2)) (histPrevBatch τ hτ h₀ hm2 le_rfl)
          else 0
        have hgOf_meas : ∀ h₀ a', Measurable (fun x ↦ gOf h₀ x a') := fun h₀ a' ↦ by
          dsimp only [gOf]
          split_ifs with hm2
          · exact (hOracleMeas _ a').comp (measurable_const.prodMk measurable_id)
          · exact measurable_const
        let pOf : (Π i : Iic a, TrajState X A i) → Kernel X A := fun h₀ ↦
          hteigwKernel (gOf h₀) (hgOf_meas h₀)
            (igwLearningRate (Fintype.card A) ξ δConf τ m)
            (igwLearningRate_nonneg _ _ _ _ _)
        let batchOf : (Π i : Iic b, TrajState X A i) → Fin (b - a) → X × A × unitInterval :=
          fun h j ↦ obsToData (histBatchObs a b h j)
        have hbatchOf_meas : Measurable batchOf :=
          Measurable.of_eval fun j ↦
            measurable_obsToData.comp ((measurable_pi_apply j).comp (measurable_histBatchObs a b))
        let fStar := condMeanReward D
        let gPrevEval : (Π i : Iic b, TrajState X A i) → X → A → ℝ :=
          fun h x a' ↦ gOf (frestrictLe₂ hab.le h) x a'
        have hgPrev_meas : ∀ a' : A,
            Measurable (fun q : (Π i : Iic b, TrajState X A i) × X ↦ gPrevEval q.1 q.2 a') :=
          fun a' ↦ by
            dsimp only [gPrevEval, gOf]
            split_ifs with hm2
            · have hle_prev : τ (m - 1) ≤ b := hab.le
              have heq_prev : (fun q : (Π i : Iic b, TrajState X A i) × X ↦
                  oracle (τ (m - 1) - τ (m - 2))
                    (histPrevBatch τ hτ (frestrictLe₂ hab.le q.1) hm2 le_rfl) q.2 a') =
                  fun q ↦ oracle (τ (m - 1) - τ (m - 2))
                    (histPrevBatch τ hτ q.1 hm2 hle_prev) q.2 a' := by
                ext ⟨h, x⟩
                rw [histPrevBatch_frestrictLe₂ τ hτ hab.le h hm2 le_rfl]
              rw [heq_prev]
              exact (hOracleMeas _ a').comp
                ((measurable_histPrevBatch τ hτ b m hm2 hle_prev).prodMap measurable_id)
            · exact measurable_const
        let integrand : (Π i : Iic b, TrajState X A i) × (X × A × unitInterval) → ℝ :=
          fun ⟨h, z⟩ ↦
            let g := oracle (b - a) (batchOf h)
            ((g z.1 z.2.1 - fStar z.1 z.2.1) -
              ∑ a' : A, hteigwWeight (gPrevEval h)
                (igwLearningRate (Fintype.card A) ξ δConf τ m)
                z.1 a' * (g z.1 a' - fStar z.1 a')) ^ 2
        have hintegrand_meas : Measurable integrand := by
          have hw_meas : ∀ a' : A, Measurable (fun q : (Π i : Iic b, TrajState X A i) × X ↦
              hteigwWeight (gPrevEval q.1)
                (igwLearningRate (Fintype.card A) ξ δConf τ m) q.2 a') := fun a' ↦ by
            simpa [hteigwParamWeight_def] using
              measurable_hteigwParamWeight gPrevEval hgPrev_meas
                (fun _ ↦ igwLearningRate (Fintype.card A) ξ δConf τ m) measurable_const a'
          have hgCurr_meas : ∀ a' : A, Measurable (fun q : (Π i : Iic b, TrajState X A i) × X ↦
              oracle (b - a) (batchOf q.1) q.2 a') := fun a' ↦
            (hOracleMeas (b - a) a').comp (hbatchOf_meas.prodMap measurable_id)
          have hfStar_meas : ∀ a' : A, Measurable (fun q : (Π i : Iic b, TrajState X A i) × X ↦
              fStar q.2 a') := fun a' ↦
            (measurable_condMeanReward D a').comp measurable_snd
          let hx : (Π i : Iic b, TrajState X A i) × (X × A × unitInterval) →
              (Π i : Iic b, TrajState X A i) × X :=
            fun q ↦ (q.1, q.2.1)
          have hhx : Measurable hx := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
          have hg_act : Measurable
              (fun q : (Π i : Iic b, TrajState X A i) × (X × A × unitInterval) ↦
                oracle (b - a) (batchOf q.1) q.2.1 q.2.2.1) := by
            have heq : (fun q : (Π i : Iic b, TrajState X A i) × (X × A × unitInterval) ↦
                oracle (b - a) (batchOf q.1) q.2.1 q.2.2.1) =
                fun q ↦ ∑ a' : A, if q.2.2.1 = a' then
                  oracle (b - a) (batchOf q.1) q.2.1 a' else 0 := by
              ext q; simp
            rw [heq]
            exact Finset.measurable_sum Finset.univ fun a' _ ↦ Measurable.ite
              (((measurable_fst.comp measurable_snd).comp measurable_snd)
                (measurableSet_singleton a'))
              ((hgCurr_meas a').comp hhx) measurable_const
          have hf_act : Measurable
              (fun q : (Π i : Iic b, TrajState X A i) × (X × A × unitInterval) ↦
                fStar q.2.1 q.2.2.1) := by
            have heq : (fun q : (Π i : Iic b, TrajState X A i) × (X × A × unitInterval) ↦
                fStar q.2.1 q.2.2.1) =
                fun q ↦ ∑ a' : A, if q.2.2.1 = a' then fStar q.2.1 a' else 0 := by
              ext q; simp
            rw [heq]
            exact Finset.measurable_sum Finset.univ fun a' _ ↦ Measurable.ite
              (((measurable_fst.comp measurable_snd).comp measurable_snd)
                (measurableSet_singleton a'))
              ((hfStar_meas a').comp hhx) measurable_const
          have hsum_meas : Measurable
              (fun q : (Π i : Iic b, TrajState X A i) × (X × A × unitInterval) ↦
                ∑ a' : A, hteigwWeight (gPrevEval q.1)
                  (igwLearningRate (Fintype.card A) ξ δConf τ m) q.2.1 a' *
                  (oracle (b - a) (batchOf q.1) q.2.1 a' - fStar q.2.1 a')) :=
            Finset.measurable_sum Finset.univ fun a' _ ↦
              ((hw_meas a').comp hhx).mul
                (((hgCurr_meas a').comp hhx).sub ((hfStar_meas a').comp hhx))
          exact ((hg_act.sub hf_act).sub hsum_meas).pow_const 2
        let actKernB : Kernel ((Π i : Iic b, TrajState X A i) × X) A :=
          hteigwParamKernel gPrevEval hgPrev_meas
            (fun _ ↦ igwLearningRate (Fintype.card A) ξ δConf τ m) measurable_const
            (fun _ ↦ igwLearningRate_nonneg _ _ _ _ _)
        let dataKernB : Kernel (Π i : Iic b, TrajState X A i) (X × A × unitInterval) :=
          (roundObsKernel D actKernB).map obsToData
        have hdataKernB_sfinite : IsSFiniteKernel dataKernB :=
          Kernel.IsSFiniteKernel.map _ obsToData
        have hdataKernB_apply : ∀ h : Π i : Iic b, TrajState X A i,
            dataKernB h = inducedDataDist D (pOf (frestrictLe₂ hab.le h)) := by
          intro h
          rw [Kernel.map_apply _ measurable_obsToData, roundObsKernel_apply]
          have hcomap : actKernB.comap (Prod.mk h) measurable_prodMk_left =
              pOf (frestrictLe₂ hab.le h) := by
            ext x s hs
            rw [Kernel.comap_apply, hteigwParamKernel_apply]
          rw [hcomap, map_obsToData_roundObsMeasure]
        let riskFn : (Π i : Iic b, TrajState X A i) → ℝ :=
          fun h ↦ rLossExcessRiskCanonical D (pOf (frestrictLe₂ hab.le h))
            (oracle (b - a) (batchOf h))
        have hriskFn_eq_lintegral : riskFn = fun h ↦
            (∫⁻ z, ENNReal.ofReal (integrand (h, z)) ∂(dataKernB h)).toReal := by
          ext h
          dsimp only [riskFn]
          have hint_eq : ∀ z : X × A × unitInterval,
              (centeredModel (pOf (frestrictLe₂ hab.le h))
                (oracle (b - a) (batchOf h) - fStar) z.1 z.2.1) ^ 2 = integrand (h, z) := by
            intro z
            rw [centeredModel_apply]
            have hsub1 : (oracle (b - a) (batchOf h) - fStar) z.1 z.2.1 =
                oracle (b - a) (batchOf h) z.1 z.2.1 - fStar z.1 z.2.1 := rfl
            have hsum_eq :
                (∑ a' : A, (pOf (frestrictLe₂ hab.le h) z.1).real {a'} *
                  (oracle (b - a) (batchOf h) - fStar) z.1 a') =
                ∑ a' : A, hteigwWeight (gPrevEval h)
                  (igwLearningRate (Fintype.card A) ξ δConf τ m) z.1 a' *
                  (oracle (b - a) (batchOf h) z.1 a' - fStar z.1 a') := by
              refine Finset.sum_congr rfl fun a' _ ↦ ?_
              dsimp only [pOf]
              rw [hteigwKernel_real_singleton]
              rfl
            rw [hsub1, hsum_eq]
          have hmeas_z : Measurable (fun z ↦ integrand (h, z)) :=
            hintegrand_meas.comp measurable_prodMk_left
          rw [rLossExcessRiskCanonical_def,
            integral_congr_ae (Eventually.of_forall hint_eq),
            integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
              hmeas_z.aestronglyMeasurable, hdataKernB_apply h]
        have hriskFn_meas : Measurable riskFn := by
          rw [hriskFn_eq_lintegral]
          exact ((hintegrand_meas.ennreal_ofReal).lintegral_kernel_prod_right').ennreal_toReal
        let thresh : ℝ := 2 * ξ (b - a) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))
        let badPrefix : Set (Π i : Iic b, TrajState X A i) :=
          {h | histSafeThrough safetyCheck h ∧ ¬ (riskFn h ≤ thresh)}
        have hbadPrefix_meas : MeasurableSet badPrefix :=
          (measurableSet_histSafeThrough safetyCheck hSafetyMeas b).inter
            (measurableSet_Iic.compl.preimage hriskFn_meas)
        have hgOf_eq_trajModel : ∀ ω : Π k : ℕ, TrajState X A k,
            gOf (frestrictLe₂ hab.le (frestrictLe b ω)) = trajModel τ oracle ω m := by
          intro ω
          have hfre_eq : frestrictLe₂ hab.le (frestrictLe b ω) = frestrictLe a ω := by
            rw [← Function.comp_apply (f := frestrictLe₂ hab.le), frestrictLe₂_comp_frestrictLe]
          rw [hfre_eq]
          by_cases hm2 : 2 ≤ m
          · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
            have hmod_succ := trajModel_succ τ oracle ω (by omega : 1 ≤ k + 1)
            have hprev := histPrevBatch_frestrictLe τ hτ ω hm2
              (le_rfl : τ ((k + 2) - 1) ≤ τ ((k + 2) - 1))
            dsimp only [gOf, a]
            simp only [hm2, ↓reduceDIte]
            rw [hprev]
            exact hmod_succ.symm
          · have hm1 : m = 1 := by omega
            subst hm1
            dsimp only [gOf]
            simp only [show ¬(2 ≤ 1) by omega, ↓reduceDIte, trajModel_one]
        have hbadEpoch_eq : badEpoch m = frestrictLe b ⁻¹' badPrefix := by
          ext ω
          simp only [badEpoch, badPrefix, Set.mem_ofPred_eq, Set.mem_preimage, le_min_iff]
          have hp_eq : pOf (frestrictLe₂ hab.le (frestrictLe b ω)) =
              trajEpochKernel τ oracle hOracleMeas ξ δConf ω m := by
            rw [trajEpochKernel_def]
            have hmod := hgOf_eq_trajModel ω
            have hk_congr : ∀ {g₁ g₂ : X → A → ℝ} (hg : g₁ = g₂)
                (hg₁ : ∀ a', Measurable (fun x ↦ g₁ x a'))
                (hg₂ : ∀ a', Measurable (fun x ↦ g₂ x a')),
                hteigwKernel g₁ hg₁ (igwLearningRate (Fintype.card A) ξ δConf τ m)
                  (igwLearningRate_nonneg _ _ _ _ _) =
                hteigwKernel g₂ hg₂ (igwLearningRate (Fintype.card A) ξ δConf τ m)
                  (igwLearningRate_nonneg _ _ _ _ _) := by
              intro g₁ g₂ hg _ _; subst hg; rfl
            exact hk_congr hmod _ _
          have hmod_succ : oracle (b - a) (batchOf (frestrictLe b ω)) =
              trajModel τ oracle ω (m + 1) := by
            rw [trajModel_succ τ oracle ω hm, epochBatch_eq_obsToData_histBatchObs τ hτ ω hm]
          constructor
          · rintro ⟨_, ⟨_, hsafe_m⟩, hnot⟩
            have hsafe_ω : isSafeThrough safetyCheck ω b :=
              (coe_le_lastSafeEpoch_iff τ hτ safetyCheck ω hm).mp hsafe_m
            have hsafe_b : histSafeThrough safetyCheck (frestrictLe b ω) :=
              (histSafeThrough_frestrictLe_iff safetyCheck ω b).mpr hsafe_ω
            refine ⟨hsafe_b, ?_⟩
            dsimp only [riskFn]
            rw [hp_eq, hmod_succ]
            exact hnot
          · rintro ⟨hsafe_b, hnot⟩
            have hsafe_ω : isSafeThrough safetyCheck ω b :=
              (histSafeThrough_frestrictLe_iff safetyCheck ω b).mp hsafe_b
            have hsafe_m : (m : WithTop ℕ) ≤ lastSafeEpoch τ safetyCheck ω :=
              (coe_le_lastSafeEpoch_iff τ hτ safetyCheck ω hm).mpr hsafe_ω
            refine ⟨hm, ⟨hmStar, hsafe_m⟩, ?_⟩
            dsimp only [riskFn] at hnot
            rwa [hp_eq, hmod_succ] at hnot
        -- Conditional probability bound given any prefix `h₀` at round `a = τ(m - 1)`
        let δm : ℝ := δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)
        have hδm_pos : 0 < δm := by
          dsimp only [δm]; positivity
        have hδm_lt_one : δm < 1 := by
          dsimp only [δm]
          have hden : (8 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
            have hm1 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
            nlinarith
          rw [div_lt_one (by positivity)]
          linarith
        have hcond_le : ∀ h₀ : Π i : Iic a, TrajState X A i,
            Kernel.partialTraj κ a b h₀ badPrefix ≤ ENNReal.ofReal δm := by
          intro h₀
          -- Step 1: Replace `κ` with `κ'` fixing prefix to `h₀`
          let κ' : (n : ℕ) → Kernel (Π i : Iic n, TrajState X A i) (TrajState X A (n + 1)) :=
            fun n ↦ (κ n).comap (fixPrefix a n h₀) (measurable_fixPrefix a n h₀)
          let κConst : (n : ℕ) → Kernel (Π i : Iic n, TrajState X A i) (TrajState X A (n + 1)) :=
            fun n ↦ Kernel.const _ (by
              cases n with
              | zero => exact (roundObsMeasure D (pOf h₀) : Measure (TrajState X A 1))
              | succ k => exact (roundObsMeasure D (pOf h₀) : Measure (TrajState X A (k + 2))))
          have hmk_const : ∀ n, IsMarkovKernel (κConst n) := fun n ↦ by
            cases n <;>
              exact @Kernel.const.instIsMarkovKernel _ _ _ _
                (roundObsMeasure D (pOf h₀)) inferInstance
          let G : ∀ n : ℕ, Set (Π i : Iic n, TrajState X A i) := fun n ↦
            {h | histSafeThrough safetyCheck (fixPrefix a n h₀ h)}
          have hGm : ∀ n, MeasurableSet (G n) := fun n ↦
            (measurableSet_histSafeThrough safetyCheck hSafetyMeas n).preimage
              (measurable_fixPrefix a n h₀)
          have hGmono : ∀ n (h : Π i : Iic (n + 1), TrajState X A i),
              h ∈ G (n + 1) → frestrictLe₂ n.le_succ h ∈ G n := by
            intro n h hh
            dsimp only [G, Set.mem_ofPred_eq] at hh ⊢
            have hfre_eq : fixPrefix a n h₀ (frestrictLe₂ n.le_succ h) =
                frestrictLe₂ n.le_succ (fixPrefix a (n + 1) h₀ h) := by
              ext ⟨i, hi⟩
              by_cases hia : i ≤ a
              · simp [fixPrefix, _root_.IicProdIoc_def, frestrictLe₂_apply, restrict₂, hia]
              · simp [fixPrefix, _root_.IicProdIoc_def, frestrictLe₂_apply, restrict₂, hia]
            rw [hfre_eq]
            exact histSafeThrough_mono safetyCheck n.le_succ hh
          have hκ_eq : ∀ n, a ≤ n → n < b → ∀ h : Π i : Iic n, TrajState X A i,
              h ∈ G n → κ' n h = κConst n h := by
            intro n han hnb h hh
            rw [Kernel.comap_apply]
            have hstep_eq := hteigwStepKernel_eq_of_safe D τ hτ0 hτ oracle hOracleMeas
              safetyCheck hSafetyMeas ξ δConf hm h₀ han hnb (fixPrefix a n h₀ h)
              (frestrictLe₂_fixPrefix han h₀ h) hh
            cases n with
            | zero =>
              rw [Kernel.const_apply]
              exact hstep_eq
            | succ k =>
              rw [Kernel.const_apply]
              exact hstep_eq
          let Efix : Set (Π i : Iic b, TrajState X A i) := fixPrefix a b h₀ ⁻¹' badPrefix
          have hEfix_meas : MeasurableSet Efix :=
            hbadPrefix_meas.preimage (measurable_fixPrefix a b h₀)
          have hEfix_sub : Efix ⊆ G b := fun h hh ↦ hh.1
          have hpt_eq : Kernel.partialTraj κ a b h₀ badPrefix =
              Kernel.partialTraj κConst a b h₀ Efix := by
            rw [← partialTraj_map_fixPrefix_eq κ h₀ hbadPrefix_meas,
              partialTraj_comap_fixPrefix_eq κ a b hab.le h₀]
            exact @partialTraj_map_eq_of_safe (TrajState X A) _ κ' κConst _ hmk_const
              G hGm hGmono a b hab.le hκ_eq h₀ Efix hEfix_meas hEfix_sub
          rw [hpt_eq]
          -- Step 2: Bound `Efix` by batch risk event
          let badBatch : Set (Fin (b - a) → X × A × unitInterval) :=
            {d | ¬ (rLossExcessRiskCanonical D (pOf h₀) (oracle (b - a) d) ≤ thresh)}
          have hEfix_le : Efix ⊆ (fun h ↦ batchOf h) ⁻¹' badBatch := by
            intro h hh
            simp only [Efix, badPrefix, Set.mem_preimage, Set.mem_ofPred_eq] at hh
            simp only [badBatch, Set.mem_preimage, Set.mem_ofPred_eq]
            have hbatch_fix : batchOf (fixPrefix a b h₀ h) = batchOf h := by
              funext j
              dsimp only [batchOf]
              rw [histBatchObs_fixPrefix]
            have hfre_fix : frestrictLe₂ hab.le (fixPrefix a b h₀ h) = h₀ :=
              frestrictLe₂_fixPrefix hab.le h₀ h
            dsimp only [riskFn] at hh
            rw [hfre_fix, hbatch_fix] at hh
            exact hh.2
          -- Measurability of `badBatch`
          let batchIntegrand : (Fin (b - a) → X × A × unitInterval) × (X × A × unitInterval) → ℝ :=
            fun ⟨d, z⟩ ↦
              ((oracle (b - a) d z.1 z.2.1 - fStar z.1 z.2.1) -
                ∑ a' : A, hteigwWeight (gOf h₀)
                  (igwLearningRate (Fintype.card A) ξ δConf τ m) z.1 a' *
                  (oracle (b - a) d z.1 a' - fStar z.1 a')) ^ 2
          have hbi_meas : Measurable batchIntegrand := by
            let hx : (Fin (b - a) → X × A × unitInterval) × (X × A × unitInterval) →
                (Fin (b - a) → X × A × unitInterval) × X := fun q ↦ (q.1, q.2.1)
            have hhx : Measurable hx := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
            have hg_act : Measurable
                (fun q : (Fin (b - a) → X × A × unitInterval) × (X × A × unitInterval) ↦
                  oracle (b - a) q.1 q.2.1 q.2.2.1) := by
              have heq : (fun q : (Fin (b - a) → X × A × unitInterval) × (X × A × unitInterval) ↦
                  oracle (b - a) q.1 q.2.1 q.2.2.1) =
                  fun q ↦ ∑ a' : A, if q.2.2.1 = a' then oracle (b - a) q.1 q.2.1 a' else 0 := by
                ext q; simp
              rw [heq]
              exact Finset.measurable_sum Finset.univ fun a' _ ↦ Measurable.ite
                (((measurable_fst.comp measurable_snd).comp measurable_snd)
                  (measurableSet_singleton a'))
                ((hOracleMeas (b - a) a').comp hhx) measurable_const
            have hf_act : Measurable
                (fun q : (Fin (b - a) → X × A × unitInterval) × (X × A × unitInterval) ↦
                  fStar q.2.1 q.2.2.1) := by
              have heq : (fun q : (Fin (b - a) → X × A × unitInterval) × (X × A × unitInterval) ↦
                  fStar q.2.1 q.2.2.1) =
                  fun q ↦ ∑ a' : A, if q.2.2.1 = a' then fStar q.2.1 a' else 0 := by
                ext q; simp
              rw [heq]
              exact Finset.measurable_sum Finset.univ fun a' _ ↦ Measurable.ite
                (((measurable_fst.comp measurable_snd).comp measurable_snd)
                  (measurableSet_singleton a'))
                (((measurable_condMeanReward D a').comp measurable_snd).comp hhx) measurable_const
            have hsum : Measurable
                (fun q : (Fin (b - a) → X × A × unitInterval) × (X × A × unitInterval) ↦
                  ∑ a' : A, hteigwWeight (gOf h₀)
                    (igwLearningRate (Fintype.card A) ξ δConf τ m) q.2.1 a' *
                    (oracle (b - a) q.1 q.2.1 a' - fStar q.2.1 a')) :=
              Finset.measurable_sum Finset.univ fun a' _ ↦
                (((measurable_hteigwWeight (gOf h₀) (hgOf_meas h₀) _ a').comp measurable_snd).comp
                  hhx).mul (((hOracleMeas (b - a) a').comp hhx).sub
                  (((measurable_condMeanReward D a').comp measurable_snd).comp hhx))
            exact ((hg_act.sub hf_act).sub hsum).pow_const 2
          have hbatchRisk_meas : Measurable
              (fun d : Fin (b - a) → X × A × unitInterval ↦
                rLossExcessRiskCanonical D (pOf h₀) (oracle (b - a) d)) := by
            have heq : (fun d : Fin (b - a) → X × A × unitInterval ↦
                rLossExcessRiskCanonical D (pOf h₀) (oracle (b - a) d)) =
                fun d ↦ (∫⁻ z, ENNReal.ofReal (batchIntegrand (d, z))
                  ∂(Kernel.const (Fin (b - a) → X × A × unitInterval)
                    (inducedDataDist D (pOf h₀)) d)).toReal := by
              ext d
              rw [Kernel.const_apply, rLossExcessRiskCanonical_def]
              have hint_eq : ∀ z : X × A × unitInterval,
                  (centeredModel (pOf h₀) (oracle (b - a) d - fStar) z.1 z.2.1) ^ 2 =
                    batchIntegrand (d, z) := by
                intro z
                rw [centeredModel_apply]
                have hsub1 : (oracle (b - a) d - fStar) z.1 z.2.1 =
                    oracle (b - a) d z.1 z.2.1 - fStar z.1 z.2.1 := rfl
                have hsum_eq :
                    (∑ a' : A, (pOf h₀ z.1).real {a'} * (oracle (b - a) d - fStar) z.1 a') =
                    ∑ a' : A, hteigwWeight (gOf h₀)
                      (igwLearningRate (Fintype.card A) ξ δConf τ m) z.1 a' *
                      (oracle (b - a) d z.1 a' - fStar z.1 a') := by
                  refine Finset.sum_congr rfl fun a' _ ↦ ?_
                  dsimp only [pOf]
                  rw [hteigwKernel_real_singleton]
                  rfl
                rw [hsub1, hsum_eq]
              rw [integral_congr_ae (Eventually.of_forall hint_eq)]
              exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
                (hbi_meas.comp measurable_prodMk_left).aestronglyMeasurable
            rw [heq]
            exact ((hbi_meas.ennreal_ofReal).lintegral_kernel_prod_right').ennreal_toReal
          have hbadBatch_meas : MeasurableSet badBatch :=
            measurableSet_Iic.compl.preimage hbatchRisk_meas
          -- Pushforward under `batchOf` is i.i.d. `inducedDataDist D (pOf h₀)`
          have hconst_apply : ∀ n, a ≤ n → n < a + (b - a) →
              ∀ h : Π i : Iic n, TrajState X A i,
                (κConst n h : Measure (RoundObs X A)) = roundObsMeasure D (pOf h₀) := by
            intro n _ _ h
            cases n <;> exact Kernel.const_apply _ _
          have hb_eq : a + (b - a) = b := Nat.add_sub_of_le hab.le
          have hmap_obs : (Kernel.partialTraj κConst a b h₀).map (histBatchObs a b) =
              Measure.pi (fun _ : Fin (b - a) ↦ roundObsMeasure D (pOf h₀)) := by
            have h1 := @partialTraj_const_map_histBatchObs X A _ _ κConst hmk_const
              (roundObsMeasure D (pOf h₀)) _ a (b - a) hconst_apply h₀
            have hcongr_lhs :
                (((Kernel.partialTraj κConst a (a + (b - a)) h₀).map
                  (histBatchObs a (a + (b - a)))).map
                    (fun w j ↦ w ⟨j.1, by have := j.isLt; omega⟩)) =
                (Kernel.partialTraj κConst a b h₀).map (histBatchObs a b) := by
              have hfun_eq : ∀ {c : ℕ} (hc : c = b),
                  (((Kernel.partialTraj κConst a c h₀).map (histBatchObs a c)).map
                    (fun w : Fin (c - a) → RoundObs X A ↦
                      fun j : Fin (b - a) ↦ w ⟨j.1, by have := j.isLt; omega⟩)) =
                  (Kernel.partialTraj κConst a b h₀).map (histBatchObs a b) := by
                intro c hc
                subst hc
                exact Measure.map_id
              exact hfun_eq hb_eq
            rwa [hcongr_lhs] at h1
          let projPi : (Fin (b - a) → RoundObs X A) → (Fin (b - a) → X × A × unitInterval) :=
            fun w j ↦ obsToData (w j)
          have hprojPi_meas : Measurable projPi :=
            Measurable.of_eval fun j ↦ measurable_obsToData.comp (measurable_pi_apply j)
          have hbatchOf_comp : batchOf = projPi ∘ histBatchObs a b := rfl
          have hmap_data : (Kernel.partialTraj κConst a b h₀).map batchOf =
              Measure.pi (fun _ : Fin (b - a) ↦ inducedDataDist D (pOf h₀)) := by
            rw [hbatchOf_comp, ← Measure.map_map hprojPi_meas (measurable_histBatchObs a b),
              hmap_obs]
            symm
            refine Measure.pi_eq fun s hs ↦ ?_
            rw [Measure.map_apply hprojPi_meas (MeasurableSet.univ_pi hs)]
            have hpre_pi : projPi ⁻¹' Set.univ.pi s =
                Set.univ.pi (fun j ↦ obsToData ⁻¹' s j) := by
              ext w; simp [projPi]
            rw [hpre_pi, Measure.pi_pi]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← map_obsToData_roundObsMeasure D (pOf h₀),
              Measure.map_apply measurable_obsToData (hs j)]
          -- Apply finite-sample oracle excess-risk rate bound (`Assumption 1`)
          have hC₀B_le_ξm : C₀ * B ≤ ξ (b - a) δm :=
            mul_le_rate_of_le_safeThresholdEpoch hm hmStar
          have hgood_sub :
              {d : Fin (b - a) → X × A × unitInterval |
                rLossExcessRiskCanonical D (pOf h₀) (oracle (b - a) d) ≤
                  ξ (b - a) δm + C₀ * B} ⊆ badBatchᶜ := by
            intro d hd
            simp only [badBatch, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
            simp only [Set.mem_ofPred_eq] at hd
            dsimp only [thresh]
            linarith
          have horacle_prob :=
            horacle_rate (pOf h₀) (b - a) (by omega : 1 ≤ b - a) δm ⟨hδm_pos, hδm_lt_one⟩
          let μPi := Measure.pi (fun _ : Fin (b - a) ↦ inducedDataDist D (pOf h₀))
          have hμPi_prob : IsProbabilityMeasure μPi := inferInstance
          have hcompl_prob : μPi badBatch ≤ ENNReal.ofReal δm := by
            have hge : 1 - ENNReal.ofReal δm ≤ μPi (badBatchᶜ) :=
              horacle_prob.trans (measure_mono hgood_sub)
            have huniv : μPi badBatch + μPi (badBatchᶜ) = 1 := by
              rw [measure_add_measure_compl hbadBatch_meas, measure_univ]
            have hle1 : ENNReal.ofReal δm ≤ 1 := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal hδm_lt_one.le
            have hsum_le : 1 ≤ ENNReal.ofReal δm + μPi (badBatchᶜ) := by
              calc
                (1 : ℝ≥0∞) = ENNReal.ofReal δm + (1 - ENNReal.ofReal δm) :=
                  (add_tsub_cancel_of_le hle1).symm
                _ ≤ ENNReal.ofReal δm + μPi (badBatchᶜ) := by gcongr
            rw [← huniv] at hsum_le
            exact (ENNReal.add_le_add_iff_right (measure_ne_top μPi _)).mp hsum_le
          calc
            Kernel.partialTraj κConst a b h₀ Efix
              ≤ Kernel.partialTraj κConst a b h₀ (batchOf ⁻¹' badBatch) := measure_mono hEfix_le
            _ = ((Kernel.partialTraj κConst a b h₀).map batchOf) badBatch :=
                (Measure.map_apply hbatchOf_meas hbadBatch_meas).symm
            _ = μPi badBatch := by rw [hmap_data]
            _ ≤ ENNReal.ofReal δm := hcompl_prob
        -- Integrate `hcond_le` against `P.map (frestrictLe a)`
        let μ₀ : Measure (Π i : Iic 0, TrajState X A i) :=
          (Measure.dirac (PUnit.unit : TrajState X A 0)).map
            (MeasurableEquiv.piUnique fun i : Iic 0 ↦ TrajState X A i).symm
        have hP_eq : P = (Kernel.traj κ 0) ∘ₘ μ₀ := by
          dsimp only [P, μ₀, κ]
          rw [hteigwTrajMeasure_def]
          rfl
        have hP_bad : P (badEpoch m) =
            ∫⁻ h₀ : Π i : Iic a, TrajState X A i,
              Kernel.partialTraj κ a b h₀ badPrefix ∂(P.map (frestrictLe a)) := by
          have hmap_eq : P.map (frestrictLe a) = (Kernel.partialTraj κ 0 a) ∘ₘ μ₀ := by
            rw [hP_eq, Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe]
          rw [hmap_eq, hbadEpoch_eq, hP_eq,
            Measure.bind_apply (hbadPrefix_meas.preimage (measurable_frestrictLe b)) (by fun_prop),
            Measure.lintegral_bind (Kernel.partialTraj κ 0 a).aemeasurable
              (Kernel.measurable_coe _ hbadPrefix_meas).aemeasurable]
          refine lintegral_congr fun x₀ ↦ ?_
          have htraj_b : Kernel.traj κ 0 x₀ (frestrictLe b ⁻¹' badPrefix) =
              Kernel.partialTraj κ 0 b x₀ badPrefix := by
            rw [← Measure.map_apply (measurable_frestrictLe b) hbadPrefix_meas,
              ← Kernel.map_apply _ (measurable_frestrictLe b), Kernel.traj_map_frestrictLe]
          rw [htraj_b, ← Kernel.partialTraj_comp_partialTraj (κ := κ) (Nat.zero_le a) hab.le,
            Kernel.comp_apply' _ _ _ hbadPrefix_meas]
        have hPa_prob : IsProbabilityMeasure (P.map (frestrictLe a)) :=
          Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe a).aemeasurable |>.mpr
            inferInstance
        rw [hP_bad]
        calc
          ∫⁻ h₀, Kernel.partialTraj κ a b h₀ badPrefix ∂(P.map (frestrictLe a))
            ≤ ∫⁻ _, ENNReal.ofReal δm ∂(P.map (frestrictLe a)) := lintegral_mono hcond_le
          _ = ENNReal.ofReal δm := by simp
      · have hemp : badEpoch m = ∅ := by
          ext ω
          simp only [badEpoch, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hle, _⟩
          exact hmStar (hle.trans (min_le_left _ _))
        rw [hemp, measure_empty]
        exact bot_le
    · have hemp : badEpoch m = ∅ := by
        ext ω
        simp only [badEpoch, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hm1, _⟩
        exact hm hm1
      simp [hm, hemp]
  calc
    P (eventReg D 𝒢 τ oracle hOracleMeas safetyCheck ξ δConf C₀)ᶜ
      ≤ P (⋃ m : ℕ, badEpoch m) := measure_mono hcompl_sub
    _ ≤ ∑' m : ℕ, P (badEpoch m) := measure_iUnion_le badEpoch
    _ ≤ ∑' m : ℕ, ENNReal.ofReal
          (if 1 ≤ m then δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) else 0) :=
        tsum_le_tsum hbad_bound
    _ ≤ ENNReal.ofReal (δConf / 2) := tsum_ofReal_div_two_sq_le_half hδConf_pos.le

/-- Tight high-probability good-oracle guarantee (`Lemma 1`, ):
under the finite-sample $R$-loss oracle excess-risk rate (`Assumption 1`) and
$0 < \delta_{\mathrm{conf}} \le 2$, the event `eventReg` holds under `hteigwTrajMeasure` with
probability at least $1 - \delta_{\mathrm{conf}} / 2$. -/
theorem prob_eventReg_ge_one_sub_half {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ))
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (C₀ δConf : ℝ)
    (hδConf_pos : 0 < δConf) (hδConf_le : δConf ≤ 2)
    (horacle_rate : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
        1 - ENNReal.ofReal ζ ≤
          (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
            {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
              ξ n ζ + C₀ * rLossMisspecification D 𝒢}) :
    1 - ENNReal.ofReal (δConf / 2) ≤
      hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
        (eventReg D 𝒢 τ oracle hOracleMeas safetyCheck ξ δConf C₀) := by
  let P := hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
  let E := eventReg D 𝒢 τ oracle hOracleMeas safetyCheck ξ δConf C₀
  have hcompl_le := prob_compl_eventReg_le_half D 𝒢 τ hτ0 hτ oracle hOracleMeas safetyCheck
    hSafetyMeas ξ C₀ δConf hδConf_pos hδConf_le horacle_rate
  have huniv_le : (1 : ℝ≥0∞) ≤ P E + P Eᶜ := by
    calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (E ∪ Eᶜ) := by rw [Set.union_compl_self]
      _ ≤ P E + P Eᶜ := measure_union_le E Eᶜ
  exact tsub_le_iff_right.mpr (huniv_le.trans (add_le_add_right hcompl_le (P E)))

/-- High-probability good-oracle guarantee (`Lemma 1`, ):
under the hypotheses of `prob_eventReg_ge_one_sub_half`, `eventReg` holds with probability at least
$1 - \delta_{\mathrm{conf}}$. -/
theorem prob_eventReg_ge {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ))
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (C₀ δConf : ℝ)
    (hδConf_pos : 0 < δConf) (hδConf_le : δConf ≤ 2)
    (horacle_rate : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
        1 - ENNReal.ofReal ζ ≤
          (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
            {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
              ξ n ζ + C₀ * rLossMisspecification D 𝒢}) :
    1 - ENNReal.ofReal δConf ≤
      hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
        (eventReg D 𝒢 τ oracle hOracleMeas safetyCheck ξ δConf C₀) := by
  have hle : 1 - ENNReal.ofReal δConf ≤ 1 - ENNReal.ofReal (δConf / 2) :=
    tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (by linarith)) 1
  exact hle.trans (prob_eventReg_ge_one_sub_half D 𝒢 τ hτ0 hτ oracle hOracleMeas safetyCheck
    hSafetyMeas ξ C₀ δConf hδConf_pos hδConf_le horacle_rate)

end OracleHighProbEvent

end Papers.arxiv_2203_16668
