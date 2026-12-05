module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Ziegel, David Ginsbourger, Lutz
   Dümbgen, "Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures",
   arXiv:2206.07588 (v1), https://arxiv.org/abs/2206.07588. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07588.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.TietzeExtension

/-!
# Weak Continuity of Kernel Mean Embeddings on Polish Spaces

Formalizes Simon-Gabriel & Schölkopf (2018, Lemma 10) as used in Theorem 5.1 of Ziegel,
Ginsbourger, and Dümbgen (`arXiv:2206.07588v1`): for a bounded continuous positive-semidefinite
kernel $k_1$ on a Polish space $X$, the kernel mean embedding
$\Phi_{k_1} : \mathcal{M}_1(X) \to H_{k_1}$ and $\Phi_{k_1} : \mathcal{M}_+(X) \to H_{k_1}$ are
continuous with respect to weak convergence of measures.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction

namespace Papers.arxiv_2206_07588

private lemma exists_separated_approx_on_compact
    {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    {K : Set X} (hK : IsCompact K)
    {k : X → X → ℝ} (hk_cont : Continuous (Function.uncurry k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a b : Fin m → X →ᵇ ℝ),
      ∀ x ∈ K, ∀ y ∈ K, |k x y - ∑ i : Fin m, a i x * b i y| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let fK : C(K × K, ℝ) :=
    ⟨fun p : K × K ↦ k p.1.1 p.2.1,
      hk_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  let gen : Set C(K × K, ℝ) :=
    Set.range (fun a : C(K, ℝ) ↦ a.comp ContinuousMap.fst) ∪
    Set.range (fun b : C(K, ℝ) ↦ b.comp ContinuousMap.snd)
  let A : Subalgebra ℝ C(K × K, ℝ) := Algebra.adjoin ℝ gen
  have hsep : A.SeparatesPoints := by
    intro p q hpq
    by_cases h1 : p.1 ≠ q.1
    · obtain ⟨u, hu0, hu1, _⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := p.1)) (isClosed_singleton (x := q.1))
        (Set.disjoint_singleton.mpr h1)
      let a : C(K, ℝ) := ⟨u, by fun_prop⟩
      refine ⟨a.comp ContinuousMap.fst, ⟨a.comp ContinuousMap.fst,
        Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩), rfl⟩, ?_⟩
      simp [a, hu0 (Set.mem_singleton p.1), hu1 (Set.mem_singleton q.1)]
    · push Not at h1
      have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      obtain ⟨u, hu0, hu1, _⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := p.2)) (isClosed_singleton (x := q.2))
        (Set.disjoint_singleton.mpr h2)
      let b : C(K, ℝ) := ⟨u, by fun_prop⟩
      refine ⟨b.comp ContinuousMap.snd, ⟨b.comp ContinuousMap.snd,
        Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩), rfl⟩, ?_⟩
      simp [b, hu0 (Set.mem_singleton p.2), hu1 (Set.mem_singleton q.2)]
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hfK_mem : fK ∈ (A.topologicalClosure : Set C(K × K, ℝ)) := by
    rw [htop]
    exact Set.mem_univ fK
  obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hfK_mem ε hε
  have hgood : ∀ g ∈ A, ∃ (m : ℕ) (a b : Fin m → X →ᵇ ℝ),
      ∀ (u v : K), g (u, v) = ∑ i : Fin m, a i u.1 * b i v.1 := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · obtain ⟨aExt, _, haExt_eq⟩ :=
          (BoundedContinuousFunction.mkOfCompact a).exists_extension_norm_eq_of_isClosedEmbedding
            hK.isClosed.isClosedEmbedding_subtypeVal
        refine ⟨1, fun _ ↦ aExt, fun _ ↦ 1, fun u v ↦ ?_⟩
        have hu := congr_fun haExt_eq u
        simp only [Function.comp_apply, BoundedContinuousFunction.mkOfCompact_apply] at hu
        simp [hu]
      · obtain ⟨bExt, _, hbExt_eq⟩ :=
          (BoundedContinuousFunction.mkOfCompact b).exists_extension_norm_eq_of_isClosedEmbedding
            hK.isClosed.isClosedEmbedding_subtypeVal
        refine ⟨1, fun _ ↦ 1, fun _ ↦ bExt, fun u v ↦ ?_⟩
        have hv := congr_fun hbExt_eq v
        simp only [Function.comp_apply, BoundedContinuousFunction.mkOfCompact_apply] at hv
        simp [hv]
    | algebraMap r =>
      refine ⟨1, fun _ ↦ BoundedContinuousFunction.const X r, fun _ ↦ 1, fun u v ↦ ?_⟩
      simp
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      obtain ⟨m₁, a₁, b₁, hg₁⟩ := ih₁
      obtain ⟨m₂, a₂, b₂, hg₂⟩ := ih₂
      refine ⟨m₁ + m₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, fun u v ↦ ?_⟩
      rw [ContinuousMap.add_apply, hg₁ u v, hg₂ u v, Fin.sum_univ_add]
      simp
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      obtain ⟨m₁, a₁, b₁, hg₁⟩ := ih₁
      obtain ⟨m₂, a₂, b₂, hg₂⟩ := ih₂
      let e : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂) := finProdFinEquiv
      refine ⟨m₁ * m₂,
        fun idx ↦ a₁ (e.symm idx).1 * a₂ (e.symm idx).2,
        fun idx ↦ b₁ (e.symm idx).1 * b₂ (e.symm idx).2,
        fun u v ↦ ?_⟩
      rw [ContinuousMap.mul_apply, hg₁ u v, hg₂ u v, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
      rw [Equiv.sum_comp e.symm (fun p : Fin m₁ × Fin m₂ ↦
        (a₁ p.1 * a₂ p.2) u.1 * (b₁ p.1 * b₂ p.2) v.1)]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp only [mul_apply]
      ring
  obtain ⟨m, a, b, hg_eq⟩ := hgood g hgA
  refine ⟨m, a, b, fun x hx y hy ↦ ?_⟩
  have h2 := (ContinuousMap.dist_apply_le_dist (⟨x, hx⟩, ⟨y, hy⟩)).trans_lt hdist
  rw [Real.dist_eq] at h2
  have hfK_xy : fK (⟨x, hx⟩, ⟨y, hy⟩) = k x y := rfl
  rw [hfK_xy, hg_eq ⟨x, hx⟩ ⟨y, hy⟩] at h2
  exact h2

/-- Continuity of the kernel mean embedding $\Phi_{k_1} : \mathcal{M}_1(X) \to H_{k_1}$ with
respect to weak convergence of probability measures on a Polish space $X$
(Simon-Gabriel & Schölkopf 2018, Lemma 10). -/
theorem continuous_kernelMeanEmbedding_prob
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_cont : Continuous (Function.uncurry k₁))
    {C : ℝ} (hk₁_bd : ∀ x x' : X, |k₁ x x'| ≤ C) :
    Continuous (fun μ : ProbabilityMeasure X ↦ hk₁_psd.kernelMeanEmbedding (μ : Measure X)) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have : SecondCountableTopology X := PolishSpace.toSecondCountableTopology
  have : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  let C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right _ _
  have hk₁_bd₀ (x y : X) : |k₁ x y| ≤ C₀ := (hk₁_bd x y).trans (le_max_left _ _)
  have hdiag (m : Measure X) [IsFiniteMeasure m] :
      Integrable (fun x : X ↦ Real.sqrt (k₁ x x)) m :=
    Integrable.of_bound
      (Real.continuous_sqrt.comp
        (hk₁_cont.comp (continuous_id.prodMk continuous_id))).aestronglyMeasurable
      (Real.sqrt C₀)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hk₁_bd₀ x x)))
  have hfeat (m : Measure X) [IsFiniteMeasure m] : Integrable hk₁_psd.kolmogorovFeature m := by
    refine Integrable.mono' (hdiag m)
      (hk₁_psd.continuous_kolmogorovFeature hk₁_cont).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hsq : ‖hk₁_psd.kolmogorovFeature x‖ ^ 2 = k₁ x x := by simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hk₁_in (m : Measure X) [IsFiniteMeasure m] (x : X) :
      Integrable (fun y : X ↦ k₁ x y) m :=
    Integrable.of_bound
      (hk₁_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      C₀ (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ x y)
  have hk₁_out (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
      Integrable (fun x : X ↦ ∫ y : X, k₁ x y ∂m₂) m₁ := by
    refine Integrable.of_bound ?_ (C₀ * m₂.real Set.univ) (ae_of_all _ fun x ↦ ?_)
    · refine (continuous_iff_seqContinuous.mpr fun u x hu ↦ ?_).aestronglyMeasurable
      exact tendsto_integral_of_dominated_convergence (fun _ : X ↦ C₀)
        (fun n ↦ (hk₁_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ (u n) y)
        (ae_of_all _ fun y ↦
          (hk₁_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu)
    · exact (norm_integral_le_of_norm_le_const (C := C₀)
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ x y)).trans_eq (by ring)
  rw [continuous_iff_seqContinuous]
  intro μs μ₀ hlim
  have hmass_one (m : Measure X) [IsProbabilityMeasure m] : m.real Set.univ = 1 := by
    simp [Measure.real]
  have h_cross : Tendsto (fun n ↦ ∫ x : X, ∫ y : X, k₁ x y ∂(μ₀ : Measure X) ∂(μs n : Measure X))
      atTop (𝓝 (∫ x : X, ∫ y : X, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))) := by
    let f₀ : X →ᵇ ℝ :=
      { toFun := fun x ↦ ∫ y : X, k₁ x y ∂(μ₀ : Measure X)
        continuous_toFun := continuous_iff_seqContinuous.mpr fun u x hu ↦
          tendsto_integral_of_dominated_convergence (fun _ : X ↦ C₀)
            (fun n ↦ (hk₁_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (integrable_const _)
            (fun n ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ (u n) y)
            (ae_of_all _ fun y ↦
              (hk₁_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu)
        map_bounded' := ⟨2 * C₀, fun x y ↦ by
          rw [Real.dist_eq]
          have hb (z : X) : |∫ w : X, k₁ z w ∂(μ₀ : Measure X)| ≤ C₀ := by
            rw [← Real.norm_eq_abs]
            calc ‖∫ w : X, k₁ z w ∂(μ₀ : Measure X)‖
              _ ≤ C₀ * (μ₀ : Measure X).real Set.univ :=
                (norm_integral_le_of_norm_le_const (C := C₀)
                  (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ z w)).trans_eq
                  (by ring)
              _ = C₀ := by rw [hmass_one, mul_one]
          calc |(∫ w, k₁ x w ∂(μ₀ : Measure X)) - ∫ w, k₁ y w ∂(μ₀ : Measure X)|
            _ ≤ |∫ w, k₁ x w ∂(μ₀ : Measure X)| + |∫ w, k₁ y w ∂(μ₀ : Measure X)| := abs_sub _ _
            _ ≤ 2 * C₀ := by linarith [hb x, hb y]⟩ }
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f₀
  have h_diag : Tendsto (fun n ↦ ∫ x : X, ∫ y : X, k₁ x y ∂(μs n : Measure X) ∂(μs n : Measure X))
      atTop (𝓝 (∫ x : X, ∫ y : X, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcomp_cl : IsCompact (closure (Set.range μs)) := by
      have hcomp_ins : IsCompact (insert μ₀ (Set.range μs)) := hlim.isCompact_insert_range
      have hcl_sub : closure (Set.range μs) ⊆ insert μ₀ (Set.range μs) :=
        hcomp_ins.isClosed.closure_subset_iff.mpr (Set.subset_insert _ _)
      exact hcomp_ins.of_isClosed_subset isClosed_closure hcl_sub
    have htight := isTightMeasureSet_of_isCompact_closure hcomp_cl
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
    let δ : ℝ := ε / (64 * (C₀ + 2))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨K, hK, hK_compl⟩ := htight (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
    have hμn_Kc_enn (n : ℕ) : (μs n : Measure X) Kᶜ ≤ ENNReal.ofReal δ :=
      hK_compl (μs n : Measure X) ⟨μs n, Set.mem_range_self n, rfl⟩
    have hμn_Kc (n : ℕ) : (μs n : Measure X).real Kᶜ ≤ δ := by
      calc (μs n : Measure X).real Kᶜ
        _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hμn_Kc_enn n)
        _ = δ := ENNReal.toReal_ofReal hδ_pos.le
    have hμ₀_Kc : (μ₀ : Measure X).real Kᶜ ≤ δ := by
      have h_open : IsOpen Kᶜ := hK.isClosed.isOpen_compl
      have h_liminf : (μ₀ : Measure X) Kᶜ ≤ liminf (fun n ↦ (μs n : Measure X) Kᶜ) atTop :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim h_open
      have h_le_enn : (μ₀ : Measure X) Kᶜ ≤ ENNReal.ofReal δ :=
        h_liminf.trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
          obtain ⟨n, hn⟩ := (hb.and (Eventually.of_forall hμn_Kc_enn)).exists
          exact hn.1.trans hn.2)
      calc (μ₀ : Measure X).real Kᶜ
        _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le_enn
        _ = δ := ENNReal.toReal_ofReal hδ_pos.le
    let η : ℝ := min 1 (ε / 32)
    have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
    have hη_le_one : η ≤ 1 := min_le_left _ _
    have hη_le_eps : η ≤ ε / 32 := min_le_right _ _
    obtain ⟨m, a, b, hab⟩ := exists_separated_approx_on_compact hK hk₁_cont hη_pos
    let G0 : X → X → ℝ := fun x y ↦ ∑ i : Fin m, a i x * b i y
    have hG0_cont : Continuous (Function.uncurry G0) := by
      unfold G0 Function.uncurry
      fun_prop
    let W : Set (X × X) := {p : X × X | |G0 p.1 p.2| < C₀ + 1}
    have hW_open : IsOpen W := isOpen_lt (continuous_abs.comp hG0_cont) continuous_const
    have hKW : K ×ˢ K ⊆ W := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      change |G0 x y| < C₀ + 1
      have h1 : |G0 x y - k₁ x y| < η := by
        rw [abs_sub_comm]
        exact hab x hx y hy
      have h2 : |G0 x y| ≤ |G0 x y - k₁ x y| + |k₁ x y| := by
        simpa using abs_add_le (G0 x y - k₁ x y) (k₁ x y)
      linarith [hk₁_bd₀ x y]
    obtain ⟨U, V, hU_open, hV_open, hKU, hKV, hUV_sub⟩ :=
      generalized_tube_lemma hK hK hW_open hKW
    let UV : Set X := U ∩ V
    have hUV_open : IsOpen UV := hU_open.inter hV_open
    have hK_UV : K ⊆ UV := Set.subset_inter hKU hKV
    have hdisj : Disjoint UVᶜ K := (Set.disjoint_compl_right_iff_subset.mpr hK_UV).symm
    obtain ⟨χ_fn, hχ_zero, hχ_one, hχ_mem⟩ :=
      exists_continuous_zero_one_of_isClosed hUV_open.isClosed_compl hK.isClosed hdisj
    let χ : X →ᵇ ℝ :=
      { toFun := χ_fn
        continuous_toFun := by fun_prop
        map_bounded' := ⟨1, fun x y ↦ by
          rw [Real.dist_eq]
          have hx := hχ_mem x
          have hy := hχ_mem y
          rw [abs_le]
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]⟩ }
    let G : X → X → ℝ := fun x y ↦ ∑ i : Fin m, (χ * a i) x * (χ * b i) y
    have hG_eq_G0 (x y : X) : G x y = χ x * χ y * G0 x y := by
      dsimp only [G, G0]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_apply]
      ring
    have hG_on_K (x : X) (hx : x ∈ K) (y : X) (hy : y ∈ K) : G x y = G0 x y := by
      rw [hG_eq_G0]
      change χ_fn x * χ_fn y * G0 x y = G0 x y
      simp [hχ_one hx, hχ_one hy]
    have hG_bd (x y : X) : |G x y| ≤ C₀ + 1 := by
      rw [hG_eq_G0, abs_mul, abs_mul]
      by_cases hxU : x ∈ UV
      · by_cases hyU : y ∈ UV
        · have hp : (x, y) ∈ W := hUV_sub ⟨hxU.1, hyU.2⟩
          change |G0 x y| < C₀ + 1 at hp
          have hχx : |χ x| ≤ 1 := by
            change |χ_fn x| ≤ 1
            rw [abs_of_nonneg (hχ_mem x).1]; exact (hχ_mem x).2
          have hχy : |χ y| ≤ 1 := by
            change |χ_fn y| ≤ 1
            rw [abs_of_nonneg (hχ_mem y).1]; exact (hχ_mem y).2
          have h1 : |χ x| * |χ y| ≤ 1 := by nlinarith [abs_nonneg (χ x), abs_nonneg (χ y)]
          have h2 : |χ x| * |χ y| * |G0 x y| ≤ 1 * |G0 x y| := by gcongr
          linarith
        · have h0 : χ y = 0 := hχ_zero hyU
          simp [h0]
          linarith
      · have h0 : χ x = 0 := hχ_zero hxU
        simp [h0]
        linarith
    have h_trunc_err (μ : Measure X) [IsProbabilityMeasure μ] (hμ_Kc : μ.real Kᶜ ≤ δ)
        (h : X → X → ℝ) (hh_cont : Continuous (Function.uncurry h))
        {Ch : ℝ} (hCh : 0 ≤ Ch) (hh_bd : ∀ x y, |h x y| ≤ Ch) :
        |(∫ x, ∫ y, h x y ∂μ ∂μ) - ∫ x in K, ∫ y in K, h x y ∂μ ∂μ| ≤ 4 * Ch * δ := by
      have hh_in (x : X) : Integrable (fun y : X ↦ h x y) μ :=
        Integrable.of_bound
          (hh_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          Ch (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bd x y)
      have hh_out : Integrable (fun x : X ↦ ∫ y : X, h x y ∂μ) μ := by
        refine Integrable.of_bound ?_ (Ch * μ.real Set.univ) (ae_of_all _ fun x ↦ ?_)
        · refine (continuous_iff_seqContinuous.mpr fun u x hu ↦ ?_).aestronglyMeasurable
          exact tendsto_integral_of_dominated_convergence (fun _ : X ↦ Ch)
            (fun n ↦ (hh_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (integrable_const _)
            (fun n ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bd (u n) y)
            (ae_of_all _ fun y ↦
              (hh_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu)
        · exact (norm_integral_le_of_norm_le_const (C := Ch)
            (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bd x y)).trans_eq (by ring)
      have h1 := (integral_add_compl hK.measurableSet hh_out).symm
      have h2 (x : X) := (integral_add_compl hK.measurableSet (hh_in x)).symm
      have h3 : (∫ x in K, ∫ y : X, h x y ∂μ ∂μ) =
          (∫ x in K, ∫ y in K, h x y ∂μ ∂μ) + (∫ x in K, ∫ y in Kᶜ, h x y ∂μ ∂μ) := by
        simp_rw [h2]
        refine integral_add ?_ ?_
        · refine Integrable.of_bound ?_ (Ch * μ.real K) (ae_of_all _ fun x ↦ ?_)
          · refine (continuous_iff_seqContinuous.mpr fun u x hu ↦ ?_).aestronglyMeasurable
            exact tendsto_integral_of_dominated_convergence (fun _ : X ↦ Ch)
              (fun n ↦ (hh_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
              (integrable_const _)
              (fun n ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bd (u n) y)
              (ae_of_all _ fun y ↦
                (hh_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu)
          · exact (norm_integral_le_of_norm_le_const (C := Ch)
              (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bd x y)).trans_eq
              (by rw [Measure.real, Measure.real, Measure.restrict_apply_univ])
        · refine Integrable.of_bound ?_ (Ch * μ.real Kᶜ) (ae_of_all _ fun x ↦ ?_)
          · refine (continuous_iff_seqContinuous.mpr fun u x hu ↦ ?_).aestronglyMeasurable
            exact tendsto_integral_of_dominated_convergence (fun _ : X ↦ Ch)
              (fun n ↦ (hh_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
              (integrable_const _)
              (fun n ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bd (u n) y)
              (ae_of_all _ fun y ↦
                (hh_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu)
          · exact (norm_integral_le_of_norm_le_const (C := Ch)
              (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bd x y)).trans_eq
              (by rw [Measure.real, Measure.real, Measure.restrict_apply_univ])
      rw [h1, h3]
      have hdiff : (∫ x in K, ∫ y in K, h x y ∂μ ∂μ) + (∫ x in K, ∫ y in Kᶜ, h x y ∂μ ∂μ) +
          (∫ x in Kᶜ, ∫ y : X, h x y ∂μ ∂μ) - (∫ x in K, ∫ y in K, h x y ∂μ ∂μ) =
          (∫ x in Kᶜ, ∫ y : X, h x y ∂μ ∂μ) + (∫ x in K, ∫ y in Kᶜ, h x y ∂μ ∂μ) := by ring
      rw [hdiff]
      calc |(∫ x in Kᶜ, ∫ y : X, h x y ∂μ ∂μ) + (∫ x in K, ∫ y in Kᶜ, h x y ∂μ ∂μ)|
        _ ≤ |∫ x in Kᶜ, ∫ y : X, h x y ∂μ ∂μ| + |∫ x in K, ∫ y in Kᶜ, h x y ∂μ ∂μ| :=
          abs_add_le _ _
        _ ≤ (Ch * μ.real Set.univ) * μ.real Kᶜ + (Ch * μ.real Kᶜ) * μ.real K := by
          gcongr
          · rw [← Real.norm_eq_abs]
            exact norm_setIntegral_le_of_norm_le_const (measure_lt_top μ Kᶜ) fun x _ ↦
              (norm_integral_le_of_norm_le_const (C := Ch)
                (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bd x y)).trans_eq
                (by ring)
          · rw [← Real.norm_eq_abs]
            exact norm_setIntegral_le_of_norm_le_const (measure_lt_top μ K) fun x _ ↦
              (norm_integral_le_of_norm_le_const (C := Ch)
                (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bd x y)).trans_eq
                (by rw [Measure.real, Measure.real, Measure.restrict_apply_univ])
        _ ≤ (Ch * 2) * δ + (Ch * δ) * 2 := by
          have hK_le : μ.real K ≤ 2 := by
            have h1 : μ.real K ≤ μ.real Set.univ := by
              rw [Measure.real, Measure.real]
              exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ K))
            rw [hmass_one] at h1
            linarith
          have hu_le : μ.real Set.univ ≤ 2 := by rw [hmass_one]; norm_num
          gcongr
        _ = 4 * Ch * δ := by ring
    have hG_cont : Continuous (Function.uncurry G) := by
      unfold G Function.uncurry
      fun_prop
    have h_compact_diff (μ : Measure X) [IsProbabilityMeasure μ] :
        |(∫ x in K, ∫ y in K, k₁ x y ∂μ ∂μ) - ∫ x in K, ∫ y in K, G x y ∂μ ∂μ| ≤ 4 * η := by
      have hint1 : Integrable (fun x : X ↦ ∫ y in K, k₁ x y ∂μ) (μ.restrict K) := by
        refine Integrable.of_bound ?_ (C₀ * μ.real K) (ae_of_all _ fun x ↦ ?_)
        · refine (continuous_iff_seqContinuous.mpr fun u x hu ↦ ?_).aestronglyMeasurable
          exact tendsto_integral_of_dominated_convergence (fun _ : X ↦ C₀)
            (fun n ↦ (hk₁_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (integrable_const _)
            (fun n ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ (u n) y)
            (ae_of_all _ fun y ↦
              (hk₁_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu)
        · exact (norm_integral_le_of_norm_le_const (C := C₀)
            (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ x y)).trans_eq
            (by rw [Measure.real, Measure.real, Measure.restrict_apply_univ])
      have hint2 : Integrable (fun x : X ↦ ∫ y in K, G x y ∂μ) (μ.restrict K) := by
        refine Integrable.of_bound ?_ ((C₀ + 1) * μ.real K) (ae_of_all _ fun x ↦ ?_)
        · refine (continuous_iff_seqContinuous.mpr fun u x hu ↦ ?_).aestronglyMeasurable
          exact tendsto_integral_of_dominated_convergence (fun _ : X ↦ C₀ + 1)
            (fun n ↦ (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (integrable_const _)
            (fun n ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hG_bd (u n) y)
            (ae_of_all _ fun y ↦
              (hG_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu)
        · exact (norm_integral_le_of_norm_le_const (C := C₀ + 1)
            (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hG_bd x y)).trans_eq
            (by rw [Measure.real, Measure.real, Measure.restrict_apply_univ])
      rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
      calc ‖∫ x in K, (∫ y in K, k₁ x y ∂μ) - ∫ y in K, G x y ∂μ ∂μ‖
        _ ≤ (η * μ.real K) * μ.real K := by
          refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ K) fun x hx ↦ ?_
          have hk_in : Integrable (fun y : X ↦ k₁ x y) (μ.restrict K) :=
            Integrable.of_bound
              (hk₁_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
              C₀ (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ x y)
          have hG_in : Integrable (fun y : X ↦ G x y) (μ.restrict K) :=
            Integrable.of_bound
              (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
              (C₀ + 1) (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hG_bd x y)
          rw [← integral_sub hk_in hG_in]
          exact norm_setIntegral_le_of_norm_le_const (measure_lt_top μ K) fun y hy ↦ by
            rw [Real.norm_eq_abs, hG_on_K x hx y hy]
            exact (hab x hx y hy).le
        _ ≤ 4 * η := by
          have hK_le : μ.real K ≤ 2 := by
            have h1 : μ.real K ≤ μ.real Set.univ := by
              rw [Measure.real, Measure.real]
              exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ K))
            rw [hmass_one] at h1
            linarith
          have hK_nn : 0 ≤ μ.real K := ENNReal.toReal_nonneg
          have hstep : η * μ.real K ≤ 2 * η := by nlinarith
          nlinarith
    have hG_lim : Tendsto (fun n ↦ ∫ x, ∫ y, G x y ∂(μs n : Measure X) ∂(μs n : Measure X))
        atTop (𝓝 (∫ x, ∫ y, G x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))) := by
      have hG_factor (μ : Measure X) [IsFiniteMeasure μ] :
          (∫ x : X, ∫ y : X, G x y ∂μ ∂μ) =
            ∑ i : Fin m, (∫ x : X, (χ * a i) x ∂μ) * (∫ y : X, (χ * b i) y ∂μ) := by
        have h_in (x : X) :
            (∫ y : X, G x y ∂μ) = ∑ i : Fin m, (χ * a i) x * ∫ y : X, (χ * b i) y ∂μ := by
          dsimp only [G]
          rw [integral_finsetSum _ fun i _ ↦ ((χ * b i).integrable μ).const_mul _]
          refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
        simp_rw [h_in]
        rw [integral_finsetSum _ fun i _ ↦ ((χ * a i).integrable μ).mul_const _]
        refine Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _
      simp_rw [hG_factor]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ Tendsto.mul ?_ ?_
      · exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim (χ * a i)
      · exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim (χ * b i)
    filter_upwards [Metric.tendsto_nhds.mp hG_lim (ε / 8) (by positivity)] with n hn
    rw [Real.dist_eq] at hn ⊢
    have e1 := h_trunc_err (μs n : Measure X) (hμn_Kc n) k₁ hk₁_cont hC₀_nonneg hk₁_bd₀
    have e2 := h_compact_diff (μs n : Measure X)
    have e3 := h_trunc_err (μs n : Measure X) (hμn_Kc n) G hG_cont (by positivity) hG_bd
    have e4 := h_trunc_err (μ₀ : Measure X) hμ₀_Kc G hG_cont (by positivity) hG_bd
    have e5 := h_compact_diff (μ₀ : Measure X)
    have e6 := h_trunc_err (μ₀ : Measure X) hμ₀_Kc k₁ hk₁_cont hC₀_nonneg hk₁_bd₀
    have h_c0_d : 4 * C₀ * δ < ε / 8 := by
      dsimp only [δ]
      have hpos1 : 0 < 64 * (C₀ + 2) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos1]
      nlinarith
    have h_c1_d : 4 * (C₀ + 1) * δ < ε / 8 := by
      dsimp only [δ]
      have hpos1 : 0 < 64 * (C₀ + 2) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos1]
      nlinarith
    have h_e2 : 4 * η ≤ ε / 8 := by linarith
    have e3' : |(∫ x in K, ∫ y in K, G x y ∂(μs n : Measure X) ∂(μs n : Measure X)) -
        ∫ x, ∫ y, G x y ∂(μs n : Measure X) ∂(μs n : Measure X)| ≤ 4 * (C₀ + 1) * δ := by
      rw [abs_sub_comm]; exact e3
    have e5' : |(∫ x in K, ∫ y in K, G x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)) -
        ∫ x in K, ∫ y in K, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)| ≤ 4 * η := by
      rw [abs_sub_comm]; exact e5
    have e6' : |(∫ x in K, ∫ y in K, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)) -
        ∫ x, ∫ y, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)| ≤ 4 * C₀ * δ := by
      rw [abs_sub_comm]; exact e6
    calc |(∫ x, ∫ y, k₁ x y ∂(μs n : Measure X) ∂(μs n : Measure X)) -
          ∫ x, ∫ y, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)|
      _ ≤ |(∫ x, ∫ y, k₁ x y ∂(μs n : Measure X) ∂(μs n : Measure X)) -
            ∫ x in K, ∫ y in K, k₁ x y ∂(μs n : Measure X) ∂(μs n : Measure X)| +
          |(∫ x in K, ∫ y in K, k₁ x y ∂(μs n : Measure X) ∂(μs n : Measure X)) -
            ∫ x in K, ∫ y in K, G x y ∂(μs n : Measure X) ∂(μs n : Measure X)| +
          |(∫ x in K, ∫ y in K, G x y ∂(μs n : Measure X) ∂(μs n : Measure X)) -
            ∫ x, ∫ y, G x y ∂(μs n : Measure X) ∂(μs n : Measure X)| +
          |(∫ x, ∫ y, G x y ∂(μs n : Measure X) ∂(μs n : Measure X)) -
            ∫ x, ∫ y, G x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)| +
          |(∫ x, ∫ y, G x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)) -
            ∫ x in K, ∫ y in K, G x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)| +
          |(∫ x in K, ∫ y in K, G x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)) -
            ∫ x in K, ∫ y in K, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)| +
          |(∫ x in K, ∫ y in K, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)) -
            ∫ x, ∫ y, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)| := by
        have t1 := abs_sub_le
          (∫ x, ∫ y, k₁ x y ∂(μs n : Measure X) ∂(μs n : Measure X))
          (∫ x in K, ∫ y in K, k₁ x y ∂(μs n : Measure X) ∂(μs n : Measure X))
          (∫ x, ∫ y, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))
        have t2 := abs_sub_le
          (∫ x in K, ∫ y in K, k₁ x y ∂(μs n : Measure X) ∂(μs n : Measure X))
          (∫ x in K, ∫ y in K, G x y ∂(μs n : Measure X) ∂(μs n : Measure X))
          (∫ x, ∫ y, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))
        have t3 := abs_sub_le
          (∫ x in K, ∫ y in K, G x y ∂(μs n : Measure X) ∂(μs n : Measure X))
          (∫ x, ∫ y, G x y ∂(μs n : Measure X) ∂(μs n : Measure X))
          (∫ x, ∫ y, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))
        have t4 := abs_sub_le
          (∫ x, ∫ y, G x y ∂(μs n : Measure X) ∂(μs n : Measure X))
          (∫ x, ∫ y, G x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))
          (∫ x, ∫ y, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))
        have t5 := abs_sub_le
          (∫ x, ∫ y, G x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))
          (∫ x in K, ∫ y in K, G x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))
          (∫ x, ∫ y, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))
        have t6 := abs_sub_le
          (∫ x in K, ∫ y in K, G x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))
          (∫ x in K, ∫ y in K, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))
          (∫ x, ∫ y, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))
        linarith
      _ ≤ 4 * C₀ * δ + 4 * η + 4 * (C₀ + 1) * δ + ε / 8 +
            4 * (C₀ + 1) * δ + 4 * η + 4 * C₀ * δ := by
        gcongr
      _ < ε := by linarith
  have hnorm_sq : Tendsto (fun n ↦
      ‖hk₁_psd.kernelMeanEmbedding (μs n : Measure X) -
        hk₁_psd.kernelMeanEmbedding (μ₀ : Measure X)‖ ^ 2) atTop (𝓝 0) := by
    have hrew (n : ℕ) :
        ‖hk₁_psd.kernelMeanEmbedding (μs n : Measure X) -
          hk₁_psd.kernelMeanEmbedding (μ₀ : Measure X)‖ ^ 2 =
          (∫ x : X, ∫ y : X, k₁ x y ∂(μs n : Measure X) ∂(μs n : Measure X)) -
          2 * (∫ x : X, ∫ y : X, k₁ x y ∂(μ₀ : Measure X) ∂(μs n : Measure X)) +
          (∫ x : X, ∫ y : X, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X)) := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hk₁_psd.inner_kernelMeanEmbedding (hfeat _) (hfeat _),
        hk₁_psd.inner_kernelMeanEmbedding (hfeat _) (hfeat _),
        hk₁_psd.inner_kernelMeanEmbedding (hfeat _) (hfeat _)]
      have hsymm (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
          (∫ y : X, ∫ x : X, k₁ x y ∂m₁ ∂m₂) = ∫ x : X, ∫ y : X, k₁ x y ∂m₂ ∂m₁ := by
        rw [integral_integral_swap]
        exact Integrable.of_bound
          (hk₁_cont.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable
          C₀ (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ p.2 p.1)
      rw [hsymm (μs n : Measure X) (μs n : Measure X),
        hsymm (μs n : Measure X) (μ₀ : Measure X),
        hsymm (μ₀ : Measure X) (μ₀ : Measure X)]
    simp_rw [hrew]
    have htot := (h_diag.sub (h_cross.const_mul 2)).add_const
      (∫ x : X, ∫ y : X, k₁ x y ∂(μ₀ : Measure X) ∂(μ₀ : Measure X))
    convert htot using 2
    ring
  have hnorm : Tendsto (fun n ↦
      ‖hk₁_psd.kernelMeanEmbedding (μs n : Measure X) -
        hk₁_psd.kernelMeanEmbedding (μ₀ : Measure X)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Continuity of the kernel mean embedding $\Phi_{k_1} : \mathcal{M}_+(X) \to H_{k_1}$ with
respect to weak convergence of finite measures on a Polish space $X$
(Simon-Gabriel & Schölkopf 2018, Lemma 10). -/
theorem continuous_kernelMeanEmbedding_finite
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_cont : Continuous (Function.uncurry k₁))
    {C : ℝ} (hk₁_bd : ∀ x x' : X, |k₁ x x'| ≤ C) :
    Continuous (fun μ : FiniteMeasure X ↦ hk₁_psd.kernelMeanEmbedding (μ : Measure X)) := by
  have : SecondCountableTopology X := PolishSpace.toSecondCountableTopology
  let C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right _ _
  have hk₁_bd₀ (x y : X) : |k₁ x y| ≤ C₀ := (hk₁_bd x y).trans (le_max_left _ _)
  have hdiag (m : Measure X) [IsFiniteMeasure m] :
      Integrable (fun x : X ↦ Real.sqrt (k₁ x x)) m :=
    Integrable.of_bound
      (Real.continuous_sqrt.comp
        (hk₁_cont.comp (continuous_id.prodMk continuous_id))).aestronglyMeasurable
      (Real.sqrt C₀)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hk₁_bd₀ x x)))
  have hfeat (m : Measure X) [IsFiniteMeasure m] : Integrable hk₁_psd.kolmogorovFeature m := by
    refine Integrable.mono' (hdiag m)
      (hk₁_psd.continuous_kolmogorovFeature hk₁_cont).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hsq : ‖hk₁_psd.kolmogorovFeature x‖ ^ 2 = k₁ x x := by simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hk₁_in (m : Measure X) [IsFiniteMeasure m] (x : X) :
      Integrable (fun y : X ↦ k₁ x y) m :=
    Integrable.of_bound
      (hk₁_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      C₀ (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ x y)
  have hprob_cont := continuous_kernelMeanEmbedding_prob hk₁_psd hk₁_cont hk₁_bd
  rw [continuous_iff_continuousAt]
  intro μ₀
  have hmass_lim : Tendsto (fun μ : FiniteMeasure X ↦ (μ : Measure X).real Set.univ) (𝓝 μ₀)
      (𝓝 ((μ₀ : Measure X).real Set.univ)) := by
    have h1 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_id (x := 𝓝 μ₀)))
      (1 : X →ᵇ ℝ)
    simpa [Measure.real] using h1
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (μ₀ : Measure X).real Set.univ) with h0 | hpos
  · have hμ₀_zero : (μ₀ : Measure X) = 0 := by
      have h0' : ((μ₀ : Measure X) Set.univ).toReal = 0 := h0.symm
      rw [ENNReal.toReal_eq_zero_iff] at h0'
      rcases h0' with h0' | htop
      · exact Measure.measure_univ_eq_zero.mp h0'
      · exact absurd htop (measure_ne_top _ _)
    have hlim0 : Tendsto (fun μ : FiniteMeasure X ↦ (μ : Measure X).real Set.univ) (𝓝 μ₀) (𝓝 0) :=
      h0 ▸ hmass_lim
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < Real.sqrt (ε ^ 2 / (C₀ + 1)) := by positivity
    filter_upwards [Metric.tendsto_nhds.mp hlim0 (Real.sqrt (ε ^ 2 / (C₀ + 1))) hδ] with μ hμ
    have hμ_nn : 0 ≤ (μ : Measure X).real Set.univ := ENNReal.toReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hμ_nn] at hμ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hμ₀_zero]
    simp only [hk₁_psd.kernelMeanEmbedding_def, integral_zero_measure, sub_zero]
    have hnorm_sq : ‖∫ x : X, hk₁_psd.kolmogorovFeature x ∂(μ : Measure X)‖ ^ 2 ≤
        C₀ * ((μ : Measure X).real Set.univ) ^ 2 := by
      rw [← hk₁_psd.kernelMeanEmbedding_def, ← real_inner_self_eq_norm_sq,
        hk₁_psd.inner_kernelMeanEmbedding (hfeat _) (hfeat _)]
      calc ∫ y : X, ∫ x : X, k₁ x y ∂(μ : Measure X) ∂(μ : Measure X)
        _ ≤ ‖∫ y : X, ∫ x : X, k₁ x y ∂(μ : Measure X) ∂(μ : Measure X)‖ := Real.le_norm_self _
        _ ≤ (C₀ * (μ : Measure X).real Set.univ) * (μ : Measure X).real Set.univ :=
          (norm_integral_le_of_norm_le_const (C := C₀ * (μ : Measure X).real Set.univ)
            (ae_of_all _ fun y ↦ (norm_integral_le_of_norm_le_const (C := C₀)
              (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ x y)).trans_eq
              (by ring))).trans_eq (by ring)
        _ = C₀ * ((μ : Measure X).real Set.univ) ^ 2 := by ring
    have hsq_lt : ‖∫ x : X, hk₁_psd.kolmogorovFeature x ∂(μ : Measure X)‖ ^ 2 < ε ^ 2 := by
      have hm_sq : ((μ : Measure X).real Set.univ) ^ 2 < ε ^ 2 / (C₀ + 1) := by
        calc ((μ : Measure X).real Set.univ) ^ 2
          _ < (Real.sqrt (ε ^ 2 / (C₀ + 1))) ^ 2 := sq_lt_sq.mpr (by
            rwa [abs_of_nonneg hμ_nn, abs_of_pos hδ])
          _ = ε ^ 2 / (C₀ + 1) := Real.sq_sqrt (by positivity)
      calc ‖∫ x : X, hk₁_psd.kolmogorovFeature x ∂(μ : Measure X)‖ ^ 2
        _ ≤ C₀ * ((μ : Measure X).real Set.univ) ^ 2 := hnorm_sq
        _ ≤ (C₀ + 1) * ((μ : Measure X).real Set.univ) ^ 2 := by gcongr; linarith
        _ < (C₀ + 1) * (ε ^ 2 / (C₀ + 1)) := by gcongr
        _ = ε ^ 2 := mul_div_cancel₀ _ (by positivity)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  · let c₀ : ℝ := (μ₀ : Measure X).real Set.univ
    have hc₀_pos : 0 < c₀ := hpos
    let P₀ : ProbabilityMeasure X :=
      ⟨(ENNReal.ofReal c₀⁻¹) • (μ₀ : Measure X), ⟨by
        rw [smul_apply, smul_eq_mul,
          ← ENNReal.ofReal_toReal (measure_ne_top (μ₀ : Measure X) Set.univ),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀_pos.le)]
        dsimp only [c₀, Measure.real]
        rw [inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]⟩⟩
    let normMeas (μ : FiniteMeasure X) : Measure X :=
      if 0 < ((μ : Measure X) Set.univ).toReal then
        (ENNReal.ofReal ((μ : Measure X) Set.univ).toReal⁻¹) • (μ : Measure X)
      else (P₀ : Measure X)
    have hnormMeas (μ : FiniteMeasure X) : IsProbabilityMeasure (normMeas μ) := by
      dsimp only [normMeas]
      split_ifs with h
      · exact ⟨by
          rw [smul_apply, smul_eq_mul,
            ← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure X) Set.univ),
            ENNReal.toReal_ofReal h.le,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr h.le),
            inv_mul_cancel₀ h.ne', ENNReal.ofReal_one]⟩
      · infer_instance
    let normProb (μ : FiniteMeasure X) : ProbabilityMeasure X := ⟨normMeas μ, hnormMeas μ⟩
    have hnormProb_coe (μ : FiniteMeasure X) (hμ_pos : 0 < (μ : Measure X).real Set.univ) :
        ((normProb μ : ProbabilityMeasure X) : Measure X) =
          (ENNReal.ofReal ((μ : Measure X).real Set.univ)⁻¹) • (μ : Measure X) := by
      have hμ_pos' : 0 < ((μ : Measure X) Set.univ).toReal := hμ_pos
      change normMeas μ = _
      dsimp only [normMeas, Measure.real]
      split_ifs
      rfl
    have hev_pos : ∀ᶠ (μ : FiniteMeasure X) in 𝓝 μ₀, c₀ / 2 < (μ : Measure X).real Set.univ :=
      (Metric.tendsto_nhds.mp hmass_lim (c₀ / 2) (by positivity)).mono
        fun (μ : FiniteMeasure X) hμ ↦ by
        rw [Real.dist_eq] at hμ
        have hneg := neg_abs_le ((μ : Measure X).real Set.univ - c₀)
        linarith
    have hnormProb_lim : Tendsto normProb (𝓝 μ₀) (𝓝 P₀) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have hf_lim : Tendsto (fun μ : FiniteMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) (𝓝 μ₀)
          (𝓝 (∫ x, f x ∂(μ₀ : Measure X))) :=
        (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_id (x := 𝓝 μ₀))) f
      have hm_lim : Tendsto (fun μ : FiniteMeasure X ↦ ((μ : Measure X).real Set.univ)⁻¹) (𝓝 μ₀)
          (𝓝 c₀⁻¹) :=
        hmass_lim.inv₀ hc₀_pos.ne'
      have hmul : Tendsto (fun μ : FiniteMeasure X ↦
          ((μ : Measure X).real Set.univ)⁻¹ * ∫ x, f x ∂(μ : Measure X)) (𝓝 μ₀)
          (𝓝 (∫ x, f x ∂(P₀ : Measure X))) := by
        convert hm_lim.mul hf_lim using 2
        rw [ProbabilityMeasure.coe_mk, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hc₀_pos.le), smul_eq_mul]
      refine hmul.congr' (hev_pos.mono fun (μ : FiniteMeasure X) hμ ↦ ?_)
      have hμ_pos : 0 < (μ : Measure X).real Set.univ := lt_trans (by positivity) hμ
      dsimp only
      rw [hnormProb_coe μ hμ_pos, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hμ_pos.le), smul_eq_mul]
    have h_smul_lim : Tendsto (fun μ : FiniteMeasure X ↦
        (μ : Measure X).real Set.univ • hk₁_psd.kernelMeanEmbedding (normProb μ : Measure X))
        (𝓝 μ₀) (𝓝 (c₀ • hk₁_psd.kernelMeanEmbedding (P₀ : Measure X))) :=
      hmass_lim.smul ((hprob_cont.tendsto P₀).comp hnormProb_lim)
    have h_eq_on (μ : FiniteMeasure X) (hμ_pos : 0 < (μ : Measure X).real Set.univ) :
        (μ : Measure X).real Set.univ • hk₁_psd.kernelMeanEmbedding (normProb μ : Measure X) =
          hk₁_psd.kernelMeanEmbedding (μ : Measure X) := by
      rw [hnormProb_coe μ hμ_pos,
        hk₁_psd.kernelMeanEmbedding_def, hk₁_psd.kernelMeanEmbedding_def, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hμ_pos.le), smul_smul,
        mul_inv_cancel₀ hμ_pos.ne', one_smul]
    have h_eq_₀ : c₀ • hk₁_psd.kernelMeanEmbedding (P₀ : Measure X) =
        hk₁_psd.kernelMeanEmbedding (μ₀ : Measure X) := by
      dsimp only [P₀]
      rw [ProbabilityMeasure.coe_mk, hk₁_psd.kernelMeanEmbedding_def,
        hk₁_psd.kernelMeanEmbedding_def, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hc₀_pos.le), smul_smul,
        mul_inv_cancel₀ hc₀_pos.ne', one_smul]
    rw [ContinuousAt, ← h_eq_₀]
    exact h_smul_lim.congr'
      (hev_pos.mono fun (μ : FiniteMeasure X) hμ ↦ h_eq_on μ (lt_trans (by positivity) hμ))

end Papers.arxiv_2206_07588
