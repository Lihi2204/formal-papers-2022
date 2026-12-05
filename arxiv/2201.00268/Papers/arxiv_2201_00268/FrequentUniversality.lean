module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Konidas, "Double algebraic genericity
   of universal harmonic functions on trees", arXiv:2201.00268,
   https://arxiv.org/abs/2201.00268. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00268.DyadicBlocks
public import Papers.arxiv_2201_00268.TreeExtension

/-!
# Algebraic Genericity of Frequently Universal and Universal Harmonic Functions

This module proves algebraic genericity for the class $U_{FM}(T, E)$ of frequently universal
harmonic functions and for the class $U(T, E)$ of universal harmonic functions on a locally finite
rooted tree $(T, x_0)$ with uniform branching $\lvert S(x) \rvert \ge 2$, positive transition
weights $q(x, y) > 0$ ($\sum_{y \in S(x)} q(x, y) = 1$), and nonzero complex harmonic weights
$w(x, y) \in \mathbb{C} \setminus \{0\}$ ($\sum_{y \in S(x)} w(x, y) = 1$):

1. **Level-freezing one-step extension (`copyNextLevel`)**: copies a prescribed harmonic
   function $\varphi$ onto level $N + 1$ while preserving values elsewhere
   (`copyNextLevel_eq_of_dist_ne`) and maintaining the weighted harmonic sum at level $N$ whenever
   $u$ agrees with $\varphi$ on level $N$ (`isHarmonicAt_copyNextLevel`).
2. **Coordinatewise dyadic-block construction**: starting from a dense sequence
   $\{\varphi_j\}_{j \in \mathbb{N}}$ in $H(T, E)$ and a dense level-constant sequence
   $\{\psi_m\}_{m \in \mathbb{N}}$ in $L^0(\partial T, E)$, constructs a sequence
   $\{f_j\}_{j \in \mathbb{N}} \subseteq H(T, E)$ by freezing $f_j = \varphi_j$ on a large root
   ball $B(x_0, M_0(j))$ and steering $\omega_n(f_s)$ toward $\psi_m$ while steering
   $\omega_n(f_j)$ ($j < s$) toward $0$ on buffered active dyadic blocks
   `dyadicTaskSet t M₀_blk k` of strictly positive lower asymptotic density.
3. **Algebraic genericity theorems**: every nonzero finite linear combination of
   $\{f_j\}_{j \in \mathbb{N}}$ lies in $U_{FM}(T, E)$, yielding a dense $\mathbb{C}$-vector
   subspace of $H(T, E)$ contained in $U_{FM}(T, E) \cup \{0\}$ for separable metrizable complex
   topological vector spaces (`exists_dense_submodule_frequentlyUniversal_of_tvs`) and complex
   normed spaces (`exists_dense_submodule_frequentlyUniversal`), and hence a dense
   $\mathbb{C}$-vector subspace contained in $U(T, E) \cup \{0\}$
   (`exists_dense_submodule_universal`).

## Main declarations

- `copyNextLevel`, `copyNextLevel_def`, `copyNextLevel_eq_of_dist_ne`,
  `isHarmonicAt_copyNextLevel`.
- `exists_dense_submodule_frequentlyUniversal_of_tvs`: dense $\mathbb{C}$-submodule in
  $U_{FM}(T, E) \cup \{0\}$ for any separable metrizable complex topological vector space $E$.
- `exists_dense_submodule_frequentlyUniversal`: dense $\mathbb{C}$-submodule in
  $U_{FM}(T, E) \cup \{0\}$ for any separable complex normed space $E$.
- `exists_dense_submodule_universal`: dense $\mathbb{C}$-submodule in $U(T, E) \cup \{0\}$ for
  any separable metrizable complex topological vector space $E$.

## Source correspondence

Corresponds to `article.tex`:
- Section 2 (algebraic genericity of $U(T, E)$ for separable metrizable complex topological vector
  spaces): `exists_dense_submodule_universal`.
- Section 3 (, algebraic genericity of $U_{FM}(T, E)$):
  `exists_dense_submodule_frequentlyUniversal_of_tvs` and
  `exists_dense_submodule_frequentlyUniversal`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal

namespace Papers.arxiv_2201_00268

/-! ### 1. Level-Freezing One-Step Extension -/

section CopyNextLevel

/-- Level-freezing extension at level `N`: sets values at distance `N + 1` from `x₀` to `φ` while
leaving all other vertices at `u`. -/
noncomputable def copyNextLevel {V : Type*} (T : SimpleGraph V) (x₀ : V) {E : Type*}
    (φ u : V → E) (N : ℕ) (y : V) : E :=
  if T.dist x₀ y = N + 1 then φ y else u y

/-- Definitional unfolding of `copyNextLevel`. -/
theorem copyNextLevel_def {V : Type*} (T : SimpleGraph V) (x₀ : V) {E : Type*}
    (φ u : V → E) (N : ℕ) (y : V) :
    copyNextLevel T x₀ φ u N y = if T.dist x₀ y = N + 1 then φ y else u y :=
  rfl

/-- Outside level `N + 1`, `copyNextLevel` leaves `u` unchanged. -/
theorem copyNextLevel_eq_of_dist_ne {V : Type*} (T : SimpleGraph V) (x₀ : V) {E : Type*}
    (φ u : V → E) {N : ℕ} {y : V} (hy : T.dist x₀ y ≠ N + 1) :
    copyNextLevel T x₀ φ u N y = u y :=
  ite_eq_right hy

/-- At every vertex `x` of level `N`, if `φ` is generalized harmonic and `u` agrees with `φ` on
level `N`, then `copyNextLevel` preserves the weighted harmonic sum `u x`. -/
theorem isHarmonicAt_copyNextLevel {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    {φ u : V → E} (hφ : IsHarmonic T hT x₀ w φ) {N : ℕ}
    (hu : ∀ x ∈ hT.levelFinset x₀ N, u x = φ x)
    {x : V} (hx : x ∈ hT.levelFinset x₀ N) :
    ∑ y ∈ hT.childrenFinset x₀ x, w x y • copyNextLevel T x₀ φ u N y = u x := by
  have hx_dist : T.dist x₀ x = N := hT.mem_levelFinset_iff.mp hx
  have hsum :
      (∑ y ∈ hT.childrenFinset x₀ x, w x y • copyNextLevel T x₀ φ u N y) =
        ∑ y ∈ hT.childrenFinset x₀ x, w x y • φ y := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy : hT.IsChild x₀ x y := hT.mem_childrenFinset_iff.mp hy
    have hdy : T.dist x₀ y = N + 1 :=
      (hT.isChild_iff_adj_and_dist_eq.mp hxy).2.trans (by rw [hx_dist])
    rw [copyNextLevel_def, ite_eq_left hdy]
  rw [hsum, ← hφ x, hu x hx]

end CopyNextLevel

/-! ### 2. Continuity of Finite Linear Combinations in `L^0` and Tree Iteration Helpers -/

section Helpers

private lemma continuousAdd_L0Prob_of_tvs {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [MetricSpace E] [AddCommGroup E] [ContinuousAdd E] :
    Continuous (fun p : L0Prob α E μ × L0Prob α E μ ↦ p.1 + p.2) := by
  refine continuous_iff_seqContinuous.mpr fun p ⟨φ, ψ⟩ hp ↦ ?_
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hp1 : TendstoInMeasure μ (fun k : ℕ ↦ ((p (ns k)).1 : α → E)) atTop φ :=
    tendsto_L0Prob_iff_tendstoInMeasure.mp
      (continuous_fst.continuousAt.tendsto.comp (hp.comp hns))
  obtain ⟨ms₁, hms₁, hae₁⟩ := hp1.exists_seq_tendsto_ae
  have hp2 : TendstoInMeasure μ (fun k : ℕ ↦ ((p (ns (ms₁ k))).2 : α → E)) atTop ψ :=
    tendsto_L0Prob_iff_tendstoInMeasure.mp
      (continuous_snd.continuousAt.tendsto.comp (hp.comp (hns.comp hms₁.tendsto_atTop)))
  obtain ⟨ms₂, hms₂, hae₂⟩ := hp2.exists_seq_tendsto_ae
  let ms : ℕ → ℕ := ms₁ ∘ ms₂
  refine ⟨ms, ?_⟩
  rw [tendsto_L0Prob_iff_tendstoInMeasure]
  refine tendstoInMeasure_of_tendsto_ae
    (fun k ↦ ((p (ns (ms k))).1 + (p (ns (ms k))).2).aestronglyMeasurable) ?_
  have hadd_ae : ∀ k,
      (((p (ns (ms k))).1 + (p (ns (ms k))).2 : L0Prob α E μ) : α → E) =ᵐ[μ]
        fun e ↦ (p (ns (ms k))).1 e + (p (ns (ms k))).2 e :=
    fun k ↦ L0Prob.coeFn_add _ _
  filter_upwards [hae₁, hae₂, ae_all_iff.mpr hadd_ae, L0Prob.coeFn_add φ ψ]
    with e h1 h2 h3 h4
  have hlim : Tendsto
      (fun k ↦ (p (ns (ms k))).1 e + (p (ns (ms k))).2 e)
      atTop (𝓝 (φ e + ψ e)) :=
    (h1.comp hms₂.tendsto_atTop).add h2
  rw [h4]
  exact hlim.congr fun k ↦ (h3 k).symm

private lemma continuousConstSMul_L0Prob_of_tvs {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [MetricSpace E] [AddCommGroup E] [Module ℂ E]
    [ContinuousSMul ℂ E] (c : ℂ) :
    Continuous (fun φ : L0Prob α E μ ↦ c • φ) := by
  refine continuous_iff_seqContinuous.mpr fun φ φ₀ hφ ↦ ?_
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hp : TendstoInMeasure μ (fun k : ℕ ↦ (φ (ns k) : α → E)) atTop φ₀ :=
    tendsto_L0Prob_iff_tendstoInMeasure.mp (hφ.comp hns)
  obtain ⟨ms, hms, hae⟩ := hp.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  rw [tendsto_L0Prob_iff_tendstoInMeasure]
  refine tendstoInMeasure_of_tendsto_ae (fun k ↦ (c • φ (ns (ms k))).aestronglyMeasurable) ?_
  have hsmul_ae : ∀ k, ((c • φ (ns (ms k)) : L0Prob α E μ) : α → E) =ᵐ[μ]
      fun e ↦ c • φ (ns (ms k)) e :=
    fun k ↦ L0Prob.coeFn_smul c _
  filter_upwards [hae, ae_all_iff.mpr hsmul_ae, L0Prob.coeFn_smul c φ₀] with e h1 h2 h3
  rw [h3]
  exact (h1.const_smul c).congr fun k ↦ (h2 k).symm

private lemma continuous_linearComb_L0Prob {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [MetricSpace E] [AddCommGroup E] [Module ℂ E]
    [ContinuousAdd E] [ContinuousSMul ℂ E] {ι : Type*} (I : Finset ι) (a : ι → ℂ) :
    Continuous (fun Φ : ι → L0Prob α E μ ↦ ∑ j ∈ I, a j • Φ j) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using continuous_const
  | @insert j I hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact continuousAdd_L0Prob_of_tvs.comp
      (((continuousConstSMul_L0Prob_of_tvs (a j)).comp (continuous_apply j)).prodMk ih)

private lemma exists_nhds_linearComb_L0Boundary {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} [MetricSpace E] [AddCommGroup E] [Module ℂ E]
    [ContinuousAdd E] [ContinuousSMul ℂ E]
    {U : Set (L0Boundary T hT x₀ q hq_pos hq_sum E)} (hU_open : IsOpen U)
    {u₀ : L0Boundary T hT x₀ q hq_pos hq_sum E} (hu₀ : u₀ ∈ U)
    (a : ℕ → ℂ) {s : ℕ} (has : a s ≠ 0) :
    ∃ δ > 0, ∀ Φ : Fin (s + 1) → L0Boundary T hT x₀ q hq_pos hq_sum E,
      dist (Φ (Fin.last s)) ((a s)⁻¹ • u₀) < δ →
      (∀ j : Fin (s + 1), j ≠ Fin.last s → dist (Φ j) 0 < δ) →
      (∑ j : Fin (s + 1), a j • Φ j) ∈ U := by
  let G : (Fin (s + 1) → L0Boundary T hT x₀ q hq_pos hq_sum E) →
      L0Boundary T hT x₀ q hq_pos hq_sum E :=
    fun Φ ↦ ∑ j : Fin (s + 1), a j • Φ j
  have hG_cont : Continuous G :=
    continuous_linearComb_L0Prob Finset.univ (fun j : Fin (s + 1) ↦ a j)
  let Φ₀ : Fin (s + 1) → L0Boundary T hT x₀ q hq_pos hq_sum E :=
    fun j ↦ if j = Fin.last s then (a s)⁻¹ • u₀ else 0
  have hG₀ : G Φ₀ = u₀ := by
    have hsingle : (∑ j : Fin (s + 1), a j • Φ₀ j) = a (Fin.last s) • Φ₀ (Fin.last s) := by
      refine Finset.sum_eq_single (Fin.last s) (fun j _ hj ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      simp [Φ₀, hj]
    change (∑ j : Fin (s + 1), a j • Φ₀ j) = u₀
    rw [hsingle]
    simp [Φ₀, smul_smul, mul_inv_cancel₀ has]
  have hpre : G ⁻¹' U ∈ 𝓝 Φ₀ :=
    hG_cont.continuousAt.preimage_mem_nhds (by rw [hG₀]; exact hU_open.mem_nhds hu₀)
  rw [nhds_pi, Filter.mem_pi] at hpre
  obtain ⟨I, _, t, ht_nhds, ht_sub⟩ := hpre
  choose δj hδj_pos hball_j using fun j ↦ Metric.mem_nhds_iff.mp (ht_nhds j)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δj,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδj_pos j, fun Φ hlast hother ↦ ?_⟩
  refine ht_sub fun j _ ↦ hball_j j (Metric.mem_ball.mpr ?_)
  have hle : Finset.univ.inf' Finset.univ_nonempty δj ≤ δj j :=
    Finset.inf'_le δj (Finset.mem_univ j)
  by_cases hj : j = Fin.last s
  · subst hj
    simpa [Φ₀] using hlast.trans_le hle
  · simpa [Φ₀, hj] using (hother j hj).trans_le hle

private lemma isHarmonic_treeLimit_of_iter {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f₀ : V → E) (step : ℕ → (V → E) → (V → E))
    (hstep_harm : ∀ N, ∀ x ∈ hT.levelFinset x₀ N,
      ∑ y ∈ hT.childrenFinset x₀ x,
        w x y • step N (treeIter T hT x₀ f₀ step N) y =
        treeIter T hT x₀ f₀ step N x) :
    IsHarmonic T hT x₀ w (treeLimit T hT x₀ f₀ step) := by
  intro x
  let N := T.dist x₀ x
  have hx : x ∈ hT.levelFinset x₀ N := hT.mem_levelFinset_iff.mpr rfl
  have hsum : (∑ y ∈ hT.childrenFinset x₀ x, w x y • treeLimit T hT x₀ f₀ step y) =
      ∑ y ∈ hT.childrenFinset x₀ x, w x y • step N (treeIter T hT x₀ f₀ step N) y := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hdy : T.dist x₀ y = N + 1 :=
      (hT.isChild_iff_adj_and_dist_eq.mp (hT.mem_childrenFinset_iff.mp hy)).2
    rw [treeLimit_def, hdy, treeIter_succ]
  rw [hsum, hstep_harm N x hx, treeLimit_def]

private lemma treeIter_copyNextLevel_eq {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (x₀ : V) {E : Type*} (φ : V → E) (step : ℕ → (V → E) → (V → E))
    {M : ℕ} (hcopy : ∀ N < M, ∀ u, step N u = copyNextLevel T x₀ φ u N)
    {k : ℕ} (hk : k ≤ M) {x : V} (hx : T.dist x₀ x ≤ k) :
    treeIter T hT x₀ φ step k x = φ x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [treeIter_succ, hcopy k (by omega)]
    rcases eq_or_lt_of_le hx with h_eq | h_lt
    · exact ite_eq_left h_eq
    · rw [copyNextLevel_eq_of_dist_ne T x₀ φ _ (by omega)]
      exact ih (by omega) (Nat.lt_succ_iff.mp h_lt)

private lemma treeIter_eq_on_interval {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (x₀ : V) {E : Type*} (f₁ f₂ : V → E) (step₁ step₂ : ℕ → (V → E) → (V → E))
    {M n : ℕ} (hMn : M ≤ n)
    (hstart : treeIter T hT x₀ f₁ step₁ M = treeIter T hT x₀ f₂ step₂ M)
    (hstep : ∀ N, M ≤ N → N < n → ∀ u, step₁ N u = step₂ N u) :
    treeIter T hT x₀ f₁ step₁ n = treeIter T hT x₀ f₂ step₂ n := by
  suffices h : ∀ d : ℕ, M + d ≤ n →
      treeIter T hT x₀ f₁ step₁ (M + d) = treeIter T hT x₀ f₂ step₂ (M + d) by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMn
    exact h d le_rfl
  intro d hd
  induction d with
  | zero => simpa using hstart
  | succ d ih =>
    rw [← add_assoc, treeIter_succ, treeIter_succ,
      hstep (M + d) (by omega) (by omega), ih (by omega)]

private lemma treeIter_concentrateExtend_eq_start {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f₀ target : V → E) (M : ℕ) :
    treeIter T hT x₀ f₀
      (fun N u ↦ if M ≤ N then oneStepExtend T hT x₀ hBranch q w u target N else u) M =
      f₀ := by
  suffices h : ∀ k ≤ M,
      treeIter T hT x₀ f₀
        (fun N u ↦ if M ≤ N then oneStepExtend T hT x₀ hBranch q w u target N else u) k =
        f₀ from h M le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => rw [treeIter_succ, ite_eq_right (by omega), ih (by omega)]

private lemma denseRange_of_dist_lt_denseSeq {α : Type*} [MetricSpace α]
    (hnoiso : ∀ x : α, ∀ ε > 0, ∃ y ≠ x, dist y x < ε)
    {φ f : ℕ → α} (hφ : DenseRange φ)
    (hclose : ∀ j : ℕ, dist (f j) (φ j) < 1 / ((j + 1 : ℕ) : ℝ)) :
    DenseRange f := by
  classical
  rw [Metric.denseRange_iff]
  intro u ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
  have hN' : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) < ε / 3 := by simpa using hN
  let S : Finset α := (Finset.range N).image φ
  have hv_ex : ∃ v ∉ S, dist v u < ε / 3 := by
    by_cases hS' : (S.erase u).Nonempty
    · set m : ℝ := (S.erase u).inf' hS' (fun w ↦ dist w u)
      have hm_pos : 0 < m :=
        (Finset.lt_inf'_iff hS').mpr fun w hw ↦ dist_pos.mpr (Finset.mem_erase.mp hw).1
      obtain ⟨v, hvu, hv_dist⟩ := hnoiso u (min (ε / 3) m) (lt_min (by positivity) hm_pos)
      refine ⟨v, fun hvS ↦ ?_, hv_dist.trans_le (min_le_left _ _)⟩
      have hle : m ≤ dist v u :=
        Finset.inf'_le (fun w ↦ dist w u) (Finset.mem_erase.mpr ⟨hvu, hvS⟩)
      have hlt : dist v u < m := hv_dist.trans_le (min_le_right _ _)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      obtain ⟨v, hvu, hv_dist⟩ := hnoiso u (ε / 3) (by positivity)
      refine ⟨v, fun hvS ↦ ?_, hv_dist⟩
      have hmem : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hvu, hvS⟩
      rw [hS'] at hmem
      exact Finset.notMem_empty v hmem
  obtain ⟨v, hvS, hv_dist⟩ := hv_ex
  have hr_ex : ∃ r > 0, ∀ w ∈ S, r ≤ dist w v := by
    by_cases hS : S.Nonempty
    · refine ⟨S.inf' hS (fun w ↦ dist w v),
        (Finset.lt_inf'_iff hS).mpr fun w hw ↦ dist_pos.mpr fun heq ↦ hvS (heq ▸ hw),
        fun w hw ↦ Finset.inf'_le (fun z ↦ dist z v) hw⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      exact ⟨1, zero_lt_one, fun w hw ↦ absurd (hS ▸ hw) (Finset.notMem_empty w)⟩
  obtain ⟨r, hr_pos, hr_le⟩ := hr_ex
  obtain ⟨j, hj_dist⟩ :=
    Metric.denseRange_iff.mp hφ v (min (ε / 3) r) (lt_min (by positivity) hr_pos)
  rw [dist_comm] at hj_dist
  have hNj : N ≤ j := by
    by_contra! hjN
    have hmem : φ j ∈ S := Finset.mem_image_of_mem φ (Finset.mem_range.mpr hjN)
    have h1 : r ≤ dist (φ j) v := hr_le (φ j) hmem
    have h2 : dist (φ j) v < r := hj_dist.trans_le (min_le_right _ _)
    linarith
  have hfj_dist : dist (f j) (φ j) < ε / 3 := by
    have hmono : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hNj)
    exact (hclose j).trans (hmono.trans_lt hN')
  refine ⟨j, ?_⟩
  rw [dist_comm]
  calc dist (f j) u
      ≤ dist (f j) (φ j) + dist (φ j) u := dist_triangle _ _ _
    _ ≤ dist (f j) (φ j) + (dist (φ j) v + dist v u) :=
        add_le_add le_rfl (dist_triangle (φ j) v u)
    _ < ε / 3 + (ε / 3 + ε / 3) :=
        add_lt_add hfj_dist (add_lt_add (hj_dist.trans_le (min_le_left _ _)) hv_dist)
    _ = ε := by ring

end Helpers

/-! ### 3. Coordinatewise Dyadic-Block Construction and Algebraic Genericity -/

section CoordinateConstruction

private noncomputable def coordStep {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (φ_fn : ℕ → V → E) (M₀ tBuf M₀_blk taskS : ℕ → ℕ)
    (targetOf : ℕ → V → E) (zeroTarget : V → E) (j N : ℕ) (u : V → E) : V → E := by
  classical
  exact if N < M₀ j then
    copyNextLevel T x₀ (φ_fn j) u N
  else if hblk : ∃ p : ℕ × ℕ, p.2 < p.1 ∧ N + 1 ∈ dyadicBlock p.1 p.2 then
    if IsActiveDyadicBlock tBuf M₀_blk (Classical.choose hblk).1 (Classical.choose hblk).2 ∧
        j ≤ taskS (Classical.choose hblk).2 then
      if j = taskS (Classical.choose hblk).2 then
        oneStepExtend T hT x₀ hBranch q w u (targetOf (Classical.choose hblk).2) N
      else
        oneStepExtend T hT x₀ hBranch q w u zeroTarget N
    else
      constChildExtend T hT x₀ u N
  else
    constChildExtend T hT x₀ u N

private lemma coordStep_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (φ_fn : ℕ → V → E) (M₀ tBuf M₀_blk taskS : ℕ → ℕ)
    (targetOf : ℕ → V → E) (zeroTarget : V → E) (j N : ℕ) (u : V → E) :
    coordStep T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j N u =
      (by
        classical
        exact if N < M₀ j then
          copyNextLevel T x₀ (φ_fn j) u N
        else if hblk : ∃ p : ℕ × ℕ, p.2 < p.1 ∧ N + 1 ∈ dyadicBlock p.1 p.2 then
          if IsActiveDyadicBlock tBuf M₀_blk (Classical.choose hblk).1
              (Classical.choose hblk).2 ∧ j ≤ taskS (Classical.choose hblk).2 then
            if j = taskS (Classical.choose hblk).2 then
              oneStepExtend T hT x₀ hBranch q w u (targetOf (Classical.choose hblk).2) N
            else
              oneStepExtend T hT x₀ hBranch q w u zeroTarget N
          else
            constChildExtend T hT x₀ u N
        else
          constChildExtend T hT x₀ u N) :=
  rfl

private lemma coordStep_eq_of_dist_ne {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (φ_fn : ℕ → V → E) (M₀ tBuf M₀_blk taskS : ℕ → ℕ)
    (targetOf : ℕ → V → E) (zeroTarget : V → E) (j N : ℕ) (u : V → E) {y : V}
    (hy : T.dist x₀ y ≠ N + 1) :
    coordStep T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j N u y = u y := by
  classical
  rw [coordStep_def]
  split_ifs
  all_goals first
    | exact copyNextLevel_eq_of_dist_ne T x₀ (φ_fn j) u hy
    | exact oneStepExtend_eq_of_dist_ne T hT x₀ hBranch q w u _ hy
    | exact constChildExtend_eq_of_dist_ne T hT x₀ u hy

private lemma coordStep_of_lt {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (φ_fn : ℕ → V → E) (M₀ tBuf M₀_blk taskS : ℕ → ℕ)
    (targetOf : ℕ → V → E) (zeroTarget : V → E) {j N : ℕ} (hN : N < M₀ j) (u : V → E) :
    coordStep T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j N u =
      copyNextLevel T x₀ (φ_fn j) u N := by
  classical
  rw [coordStep_def, ite_eq_left hN]

private lemma coordStep_of_mem_active_block {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (φ_fn : ℕ → V → E) (M₀ tBuf M₀_blk taskS : ℕ → ℕ)
    (targetOf : ℕ → V → E) (zeroTarget : V → E) {j N m k : ℕ}
    (hMN : M₀ j ≤ N) (hm : IsActiveDyadicBlock tBuf M₀_blk m k)
    (hmem : N + 1 ∈ dyadicBlock m k) (hj : j ≤ taskS k) (u : V → E) :
    coordStep T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j N u =
      if j = taskS k then
        oneStepExtend T hT x₀ hBranch q w u (targetOf k) N
      else
        oneStepExtend T hT x₀ hBranch q w u zeroTarget N := by
  classical
  have hnot : ¬ N < M₀ j := by omega
  have hk_lt : k < m := by have := hm.1; omega
  have hblk : ∃ p : ℕ × ℕ, p.2 < p.1 ∧ N + 1 ∈ dyadicBlock p.1 p.2 := ⟨(m, k), hk_lt, hmem⟩
  rw [coordStep_def, ite_eq_right hnot, dite_eq_left hblk]
  obtain ⟨hp_lt, hp_mem⟩ := Classical.choose_spec hblk
  obtain ⟨hm_eq, hk_eq⟩ := eq_of_mem_dyadicBlock hp_lt hk_lt hp_mem hmem
  have hcond : IsActiveDyadicBlock tBuf M₀_blk (Classical.choose hblk).1
      (Classical.choose hblk).2 ∧ j ≤ taskS (Classical.choose hblk).2 := by
    rw [hm_eq, hk_eq]
    exact ⟨hm, hj⟩
  rw [ite_eq_left hcond, hk_eq]

private lemma isHarmonic_coordLimit {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ)
    (hw_ne : ∀ x y, y ∈ hT.childrenFinset x₀ x → w x y ≠ 0)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (φ_fn : ℕ → V → E) (hφ : ∀ j, IsHarmonic T hT x₀ w (φ_fn j))
    (M₀ tBuf M₀_blk taskS : ℕ → ℕ) (targetOf : ℕ → V → E) (zeroTarget : V → E) (j : ℕ) :
    IsHarmonic T hT x₀ w
      (treeLimit T hT x₀ (φ_fn j)
        (coordStep T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j)) := by
  classical
  let step := coordStep T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j
  refine isHarmonic_treeLimit_of_iter T hT x₀ w (φ_fn j) step fun N x hx ↦ ?_
  by_cases hN : N < M₀ j
  · have hstep_eq : step N (treeIter T hT x₀ (φ_fn j) step N) =
        copyNextLevel T x₀ (φ_fn j) (treeIter T hT x₀ (φ_fn j) step N) N :=
      coordStep_of_lt T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget hN _
    rw [hstep_eq]
    refine isHarmonicAt_copyNextLevel T hT x₀ w (hφ j) (fun z hz ↦ ?_) hx
    exact treeIter_copyNextLevel_eq T hT x₀ (φ_fn j) step
      (fun m hm u ↦ coordStep_of_lt
        T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget hm u)
      hN.le (hT.mem_levelFinset_iff.mp hz).le
  · have hw_abs : ∀ z, w z (absorbingChild T hT x₀ hBranch q z) ≠ 0 :=
      fun z ↦ hw_ne z _ (absorbingChild_mem T hT x₀ hBranch q z)
    change ∑ y ∈ hT.childrenFinset x₀ x, w x y •
      coordStep T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j N
        (treeIter T hT x₀ (φ_fn j) step N) y =
      treeIter T hT x₀ (φ_fn j) step N x
    rw [coordStep_def, ite_eq_right hN]
    split_ifs
    all_goals first
      | exact isHarmonicAt_oneStepExtend T hT x₀ hBranch q w _ _ hx (hw_abs x)
      | exact isHarmonicAt_constChildExtend T hT x₀ w hw_sum _ hx

private lemma dist_levelEval_coordLimit_le {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    (w : V → V → ℂ) (hw_ne : ∀ x y, y ∈ hT.childrenFinset x₀ x → w x y ≠ 0)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [MetricSpace E] [AddCommGroup E] [Module ℂ E]
    (φ_fn : ℕ → V → E) (M₀ tBuf M₀_blk taskS : ℕ → ℕ)
    (targetOf : ℕ → V → E) (zeroTarget : V → E)
    {k n j : ℕ} (hn : n ∈ dyadicTaskSet tBuf M₀_blk k)
    (hMj : M₀ j ≤ M₀_blk k) (hj : j ≤ taskS k)
    {K₀ : ℕ} {h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E}
    (hlc : IsLevelConstant T hT x₀ q hq_pos hq_sum K₀ h)
    (hh : AEStronglyMeasurable h (boundaryProb T hT x₀ q hq_pos hq_sum))
    (hK : K₀ ≤ M₀_blk k)
    (htarget : (if j = taskS k then targetOf k else zeroTarget) =
      sectorVal T hT x₀ q hq_pos hq_sum h) :
    dist (levelEval T hT x₀ q hq_pos hq_sum n
        (treeLimit T hT x₀ (φ_fn j)
          (coordStep T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j)))
      (L0Prob.mk h hh) ≤ (1 / 2 : ℝ) ^ (tBuf k + 1) := by
  obtain ⟨m, hm, hstart, hend⟩ := hn
  have hk_lt : k < m := by have := hm.1; omega
  have hMblk_le : M₀_blk k ≤ m := by have := hm.1; omega
  have hpow_le : 2 ^ m ≤ dyadicBlockStart m k := two_pow_le_dyadicBlockStart hk_lt
  have hm_lt_pow : m < 2 ^ m := Nat.lt_two_pow_self
  let M_start : ℕ := dyadicBlockStart m k - 1
  have hMstart_succ : M_start + 1 = dyadicBlockStart m k := by omega
  have hm_le_start : m ≤ M_start := by omega
  have hMn : M_start + (tBuf k + 1) ≤ n := by omega
  have hK_start : K₀ ≤ M_start := by omega
  have hMj_start : M₀ j ≤ M_start := by omega
  let step := coordStep T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j
  let target := sectorVal T hT x₀ q hq_pos hq_sum h
  let f₀_j := treeIter T hT x₀ (φ_fn j) step M_start
  let concStep : ℕ → (V → E) → (V → E) :=
    fun N u ↦ if M_start ≤ N then oneStepExtend T hT x₀ hBranch q w u target N else u
  have hiter_eq : treeIter T hT x₀ (φ_fn j) step n = treeIter T hT x₀ f₀_j concStep n := by
    refine treeIter_eq_on_interval T hT x₀ (φ_fn j) f₀_j step concStep (by omega)
      (treeIter_concentrateExtend_eq_start T hT x₀ hBranch q w f₀_j target M_start).symm
      fun N hMN hNn u ↦ ?_
    have hmem : N + 1 ∈ dyadicBlock m k := mem_dyadicBlock_iff.mpr ⟨by omega, by omega⟩
    have hcoord := coordStep_of_mem_active_block T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS
      targetOf zeroTarget (by omega : M₀ j ≤ N) hm hmem hj u
    have hif_arg : (if j = taskS k then targetOf k else zeroTarget) = target := htarget
    have hif :
        (if j = taskS k then oneStepExtend T hT x₀ hBranch q w u (targetOf k) N
          else oneStepExtend T hT x₀ hBranch q w u zeroTarget N) =
          oneStepExtend T hT x₀ hBranch q w u target N := by
      by_cases hjs : j = taskS k
      · rw [ite_eq_left hjs, ← hif_arg, ite_eq_left hjs]
      · rw [ite_eq_right hjs, ← hif_arg, ite_eq_right hjs]
    change coordStep T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j N u =
      concStep N u
    rw [hcoord, hif]
    exact (ite_eq_left (by omega : M_start ≤ N)).symm
  have heval_eq :
      levelEval T hT x₀ q hq_pos hq_sum n (treeLimit T hT x₀ (φ_fn j) step) =
        levelEval T hT x₀ q hq_pos hq_sum n
          (concentrateExtend T hT x₀ hBranch q w f₀_j target M_start) := by
    rw [levelEval_def, levelEval_def, L0Prob.mk_eq_mk]
    refine Eventually.of_forall fun e ↦ ?_
    have hdist : T.dist x₀ ((e : hT.Boundary x₀).1 n) = n := by
      simpa using (e : hT.Boundary x₀).2.dist_root n
    rw [levelEvalFun_def, levelEvalFun_def]
    rw [treeLimit_eq_treeIter T hT x₀ (φ_fn j) step
      (fun N u y hy ↦ coordStep_eq_of_dist_ne
        T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j N u hy) hdist.le]
    rw [concentrateExtend_def, treeLimit_eq_treeIter T hT x₀ f₀_j concStep
      (fun N u y hy ↦ by
        dsimp only [concStep]
        split_ifs
        · exact oneStepExtend_eq_of_dist_ne T hT x₀ hBranch q w u target hy
        · rfl) hdist.le, hiter_eq]
  have hw_abs : ∀ z, w z (absorbingChild T hT x₀ hBranch q z) ≠ 0 :=
    fun z ↦ hw_ne z _ (absorbingChild_mem T hT x₀ hBranch q z)
  rw [heval_eq]
  exact dist_levelEval_concentrateExtend_le T hT x₀ hBranch q hq_pos hq_sum w hw_abs hw_sum
    f₀_j hlc hh hK_start hMn

/-- Algebraic genericity for the set $U_{FM}(T, E)$ of frequently universal harmonic functions
when $E$ is a separable metrizable complex topological vector space: $U_{FM}(T, E) \cup \{0\}$
contains a dense $\mathbb{C}$-vector subspace of $H(T, E)$. -/
theorem exists_dense_submodule_frequentlyUniversal_of_tvs
    {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    (w : V → V → ℂ) (hw_ne : ∀ x y, y ∈ hT.childrenFinset x₀ x → w x y ≠ 0)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [MetricSpace E] [AddCommGroup E] [Module ℂ E]
    [ContinuousAdd E] [ContinuousSMul ℂ E] [SeparableSpace E] :
    ∃ F : Submodule ℂ (harmonicSubmodule T hT x₀ w E),
      Dense (F : Set (harmonicSubmodule T hT x₀ w E)) ∧
        ∀ f ∈ F, (f : V → E) = 0 ∨
          IsFrequentlyUniversal T hT x₀ q hq_pos hq_sum (f : V → E) := by
  let _ := vertexProdMetricSpaceScoped T hT x₀ hBranch E
  let _ := harmonicSubmoduleMetricSpace T hT x₀ hBranch w E
  by_cases hnt : Nontrivial E
  · let _ : SeparableSpace (harmonicSubmodule T hT x₀ w E) :=
      separableSpace_harmonicSubmodule T hT x₀ w
    let φ := TopologicalSpace.denseSeq (harmonicSubmodule T hT x₀ w E)
    have hφ_dense : DenseRange φ :=
      TopologicalSpace.denseRange_denseSeq (harmonicSubmodule T hT x₀ w E)
    let enum := vertexEnum T hT x₀ hBranch
    choose J hJ using fun j : ℕ ↦
      exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / ((j + 1 : ℕ) : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)
    let M₀ : ℕ → ℕ := fun j ↦ (Finset.range (J j)).sup (fun i ↦ T.dist x₀ (enum i))
    obtain ⟨K_d, h_d, hK_d, hdense_L0⟩ :=
      exists_dense_seq_L0Boundary T hT x₀ q hq_pos hq_sum (E := E)
    let ψ : ℕ → L0Boundary T hT x₀ q hq_pos hq_sum E :=
      fun m ↦ L0Prob.mk (h_d m) (hK_d m).aestronglyMeasurable
    obtain ⟨task, htask_surj⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
    let taskS : ℕ → ℕ := fun k ↦ (task k).1
    let taskM : ℕ → ℕ := fun k ↦ (task k).2.1
    let taskR : ℕ → ℕ := fun k ↦ (task k).2.2
    let tBuf : ℕ → ℕ := taskR
    let M₀_blk : ℕ → ℕ := fun k ↦ max (K_d (taskM k)) ((Finset.range (taskS k + 1)).sup M₀)
    let targetOf : ℕ → V → E := fun k ↦ sectorVal T hT x₀ q hq_pos hq_sum (h_d (taskM k))
    let zeroTarget : V → E :=
      sectorVal T hT x₀ q hq_pos hq_sum (0 : CompletedBoundary T hT x₀ q hq_pos hq_sum → E)
    let φ_fn : ℕ → V → E := fun j ↦ (φ j : V → E)
    let f_raw : ℕ → V → E := fun j ↦
      treeLimit T hT x₀ (φ_fn j)
        (coordStep T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j)
    have hf_harm : ∀ j, IsHarmonic T hT x₀ w (f_raw j) := fun j ↦
      isHarmonic_coordLimit T hT x₀ hBranch q w hw_ne hw_sum φ_fn
        (fun i ↦ (φ i).2) M₀ tBuf M₀_blk taskS targetOf zeroTarget j
    let f_sub : ℕ → harmonicSubmodule T hT x₀ w E := fun j ↦ ⟨f_raw j, hf_harm j⟩
    have hf_close : ∀ j : ℕ, dist (f_sub j) (φ j) < 1 / ((j + 1 : ℕ) : ℝ) := by
      intro j
      change vertexProdDist enum (f_raw j) (φ_fn j) < 1 / ((j + 1 : ℕ) : ℝ)
      refine vertexProdDist_lt_of_eqOn enum (fun i hi ↦ ?_) (hJ j)
      have hdist_le : T.dist x₀ (enum i) ≤ M₀ j :=
        Finset.le_sup (f := fun i ↦ T.dist x₀ (enum i)) (Finset.mem_range.mpr hi)
      let step := coordStep T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j
      change treeLimit T hT x₀ (φ_fn j) step (enum i) = φ_fn j (enum i)
      rw [treeLimit_eq_treeIter T hT x₀ (φ_fn j) step
        (fun N u y hy ↦ coordStep_eq_of_dist_ne
          T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget j N u hy) hdist_le]
      exact treeIter_copyNextLevel_eq T hT x₀ (φ_fn j) step
        (fun N hN u ↦ coordStep_of_lt
          T hT x₀ hBranch q w φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget hN u)
        le_rfl hdist_le
    have hf_dense : DenseRange f_sub :=
      denseRange_of_dist_lt_denseSeq
        (exists_ne_dist_lt_harmonicSubmodule T hT x₀ hBranch w hw_sum) hφ_dense hf_close
    refine ⟨Submodule.span ℂ (Set.range f_sub),
      hf_dense.mono (Set.range_subset_iff.mpr fun j ↦ Submodule.subset_span ⟨j, rfl⟩),
      fun g hg ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
    by_cases hc : c = 0
    · subst hc
      exact Or.inl rfl
    · right
      let s : ℕ := c.support.max' (Finsupp.support_nonempty_iff.mpr hc)
      have has : c s ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
      have hsub_range : c.support ⊆ Finset.range (s + 1) := fun j hj ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ j hj))
      have hsum_sub :
          (c.sum fun j a ↦ a • f_sub j) = ∑ j ∈ Finset.range (s + 1), c j • f_sub j := by
        rw [Finsupp.sum]
        refine Finset.sum_subset hsub_range fun j _ hj ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
      have hsum_val :
          ((c.sum fun j a ↦ a • f_sub j : harmonicSubmodule T hT x₀ w E) : V → E) =
            ∑ j ∈ Finset.range (s + 1), c j • f_raw j := by
        rw [hsum_sub]
        exact map_sum (harmonicSubmodule T hT x₀ w E).subtype
          (fun j ↦ c j • f_sub j) (Finset.range (s + 1))
      intro U hUne hUopen
      obtain ⟨u₀, hu₀⟩ := hUne
      obtain ⟨δ, hδ_pos, hδ_U⟩ :=
        exists_nhds_linearComb_L0Boundary T hT x₀ q hq_pos hq_sum hUopen hu₀ c has
      obtain ⟨m, hm_dist⟩ :=
        Metric.denseRange_iff.mp hdense_L0 ((c s)⁻¹ • u₀) (δ / 2) (half_pos hδ_pos)
      rw [dist_comm] at hm_dist
      obtain ⟨r, hr_pow⟩ :=
        exists_pow_lt_of_lt_one (half_pos hδ_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨k, hk_eq⟩ := htask_surj (s, m, r)
      have hkS : taskS k = s := by simp [taskS, hk_eq]
      have hkM : taskM k = m := by simp [taskM, hk_eq]
      have hkR : taskR k = r := by simp [taskR, hk_eq]
      have htask_sub :
          dyadicTaskSet tBuf M₀_blk k ⊆
            {n : ℕ | 0 < n ∧
              levelEval T hT x₀ q hq_pos hq_sum n
                ((c.sum fun j a ↦ a • f_sub j : harmonicSubmodule T hT x₀ w E) : V → E) ∈ U} := by
        intro n hn
        have ⟨m_blk, hm_blk, hstart_blk, _⟩ := hn
        have hk_lt_m : k < m_blk := by have := hm_blk.1; omega
        have hpos_n : 0 < n := by
          have h2 : 2 ≤ 2 ^ m_blk :=
            (show 2 ^ 1 ≤ 2 ^ m_blk from Nat.pow_le_pow_right (by omega) (by omega))
          have hstart_ge := two_pow_le_dyadicBlockStart hk_lt_m
          omega
        refine ⟨hpos_n, ?_⟩
        have heval_sum :
            levelEval T hT x₀ q hq_pos hq_sum n
              ((c.sum fun j a ↦ a • f_sub j : harmonicSubmodule T hT x₀ w E) : V → E) =
              ∑ j : Fin (s + 1), c j • levelEval T hT x₀ q hq_pos hq_sum n (f_raw j) := by
          rw [hsum_val]
          have hlin : levelEval T hT x₀ q hq_pos hq_sum n
              (∑ j ∈ Finset.range (s + 1), c j • f_raw j) =
              ∑ j ∈ Finset.range (s + 1), c j • levelEval T hT x₀ q hq_pos hq_sum n (f_raw j) := by
            simp_rw [← levelEvalLinear_apply T hT x₀ q hq_pos hq_sum n, map_sum, map_smul]
          rw [hlin, ← Fin.sum_univ_eq_sum_range
            (fun j ↦ c j • levelEval T hT x₀ q hq_pos hq_sum n (f_raw j))]
        rw [heval_sum]
        refine hδ_U (fun j ↦ levelEval T hT x₀ q hq_pos hq_sum n (f_raw j)) ?_ fun j hj_ne ↦ ?_
        · have hMj : M₀ s ≤ M₀_blk k :=
            (Finset.le_sup (Finset.mem_range.mpr (by omega : s < taskS k + 1))).trans
              (le_max_right _ _)
          have hK_le : K_d m ≤ M₀_blk k := by
            rw [← hkM]
            exact le_max_left _ _
          have hconc_s := dist_levelEval_coordLimit_le T hT x₀ hBranch q hq_pos hq_sum
            w hw_ne hw_sum φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget hn hMj
            (by omega : s ≤ taskS k) (hK_d m) (hK_d m).aestronglyMeasurable hK_le
            (by simp [targetOf, hkS, hkM])
          have hpow_lt : (1 / 2 : ℝ) ^ (tBuf k + 1) < δ / 2 := by
            rw [show tBuf k + 1 = r + 1 from congrArg Nat.succ hkR]
            exact (pow_le_pow_of_le_one (by positivity) (by norm_num)
              (by omega : r ≤ r + 1)).trans_lt hr_pow
          calc dist (levelEval T hT x₀ q hq_pos hq_sum n (f_raw (Fin.last s))) ((c s)⁻¹ • u₀)
              ≤ dist (levelEval T hT x₀ q hq_pos hq_sum n (f_raw s)) (ψ m) +
                  dist (ψ m) ((c s)⁻¹ • u₀) := by
                simpa using dist_triangle _ (ψ m) _
            _ < δ / 2 + δ / 2 := add_lt_add (hconc_s.trans_lt hpow_lt) hm_dist
            _ = δ := add_halves δ
        · have hj_lt : (j : ℕ) < s := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
            (fun h ↦ hj_ne (Fin.ext h))
          have hMj : M₀ j ≤ M₀_blk k :=
            (Finset.le_sup (Finset.mem_range.mpr (by omega : (j : ℕ) < taskS k + 1))).trans
              (le_max_right _ _)
          have hlc0 : IsLevelConstant T hT x₀ q hq_pos hq_sum 0
              (0 : CompletedBoundary T hT x₀ q hq_pos hq_sum → E) :=
            fun x _ ↦ ⟨0, fun _ _ ↦ rfl⟩
          have hconc_j := dist_levelEval_coordLimit_le T hT x₀ hBranch q hq_pos hq_sum
            w hw_ne hw_sum φ_fn M₀ tBuf M₀_blk taskS targetOf zeroTarget hn hMj
            (by omega : (j : ℕ) ≤ taskS k) hlc0 aestronglyMeasurable_const (Nat.zero_le _)
            (by simp [zeroTarget, show (j : ℕ) ≠ taskS k by omega])
          have hpow_lt : (1 / 2 : ℝ) ^ (tBuf k + 1) < δ := by
            rw [show tBuf k + 1 = r + 1 from congrArg Nat.succ hkR]
            exact (pow_le_pow_of_le_one (by positivity) (by norm_num)
              (by omega : r ≤ r + 1)).trans_lt (hr_pow.trans (half_lt_self hδ_pos))
          simpa [L0Prob.mk_zero] using hconc_j.trans_lt hpow_lt
      exact (lowerAsymptoticDensity_dyadicTaskSet_pos tBuf M₀_blk k).trans_le
        (ProbabilityTheory.lowerAsymptoticDensity_mono htask_sub)
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨(⊥ : Submodule ℂ (harmonicSubmodule T hT x₀ w E)), ?_,
      fun f _ ↦ Or.inl (Subsingleton.elim _ _)⟩
    rw [Metric.dense_iff]
    intro f r hr
    refine ⟨0, Metric.mem_ball.mpr ?_, Submodule.zero_mem _⟩
    rw [Subsingleton.elim f 0, dist_self]
    exact hr

/-- Algebraic genericity for the set $U_{FM}(T, E)$ of frequently universal harmonic functions
when $E$ is a separable complex normed space: $U_{FM}(T, E) \cup \{0\}$ contains a dense
$\mathbb{C}$-vector subspace of $H(T, E)$. -/
theorem exists_dense_submodule_frequentlyUniversal
    {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    (w : V → V → ℂ) (hw_ne : ∀ x y, y ∈ hT.childrenFinset x₀ x → w x y ≠ 0)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SeparableSpace E] :
    ∃ F : Submodule ℂ (harmonicSubmodule T hT x₀ w E),
      Dense (F : Set (harmonicSubmodule T hT x₀ w E)) ∧
        ∀ f ∈ F, (f : V → E) = 0 ∨
          IsFrequentlyUniversal T hT x₀ q hq_pos hq_sum (f : V → E) :=
  exists_dense_submodule_frequentlyUniversal_of_tvs
    T hT x₀ hBranch q hq_pos hq_sum w hw_ne hw_sum

/-- Algebraic genericity for the set $U(T, E)$ of universal harmonic functions when $E$ is a
separable metrizable complex topological vector space: $U(T, E) \cup \{0\}$ contains a dense
$\mathbb{C}$-vector subspace of $H(T, E)$. -/
theorem exists_dense_submodule_universal
    {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    (w : V → V → ℂ) (hw_ne : ∀ x y, y ∈ hT.childrenFinset x₀ x → w x y ≠ 0)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [MetricSpace E] [AddCommGroup E] [Module ℂ E]
    [ContinuousAdd E] [ContinuousSMul ℂ E] [SeparableSpace E] :
    ∃ F : Submodule ℂ (harmonicSubmodule T hT x₀ w E),
      Dense (F : Set (harmonicSubmodule T hT x₀ w E)) ∧
        ∀ f ∈ F, (f : V → E) = 0 ∨
          IsUniversal T hT x₀ q hq_pos hq_sum (f : V → E) := by
  obtain ⟨F, hF_dense, hF_univ⟩ :=
    exists_dense_submodule_frequentlyUniversal_of_tvs
      T hT x₀ hBranch q hq_pos hq_sum w hw_ne hw_sum (E := E)
  refine ⟨F, hF_dense, fun f hf ↦ ?_⟩
  rcases hF_univ f hf with h0 | hfu
  · exact Or.inl h0
  · exact Or.inr hfu.isUniversal

end CoordinateConstruction

end Papers.arxiv_2201_00268
