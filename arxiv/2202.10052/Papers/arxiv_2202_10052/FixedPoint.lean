module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Ching-pei Lee,
   "Global convergence and acceleration of projection methods for feasibility problems involving
   union convex sets", arXiv:2202.10052, https://arxiv.org/abs/2202.10052. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LyapunovIteration
public import PaperLib.Optimization.VariationalAnalysis.MinConvexProx

/-!
# Preliminaries and Fixed-Point Iterations for Union Upper Semicontinuous Operators

Formalizes Sections 3 and 4 of Jan Harold Alcantara and Ching-pei Lee, *Global convergence and
acceleration of projection methods for feasibility problems involving union convex sets*
(`arXiv:2202.10052v1`, `pm-lcp.tex`, lines 1427–2058), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10052.usc_bounded_and_cluster_mem`.
- `Papers.arxiv_2202_10052.moreauYosidaResolvent_charIndicator_eq_proj`,
  `Papers.arxiv_2202_10052.moreauYosida_min_decomp`,
  `Papers.arxiv_2202_10052.moreauYosidaResolvent_min_decomp`.
- `Papers.arxiv_2202_10052.accelFixedPtSeq_cluster_mem_fixedPoints_of_isClosed_dom`,
  `Papers.arxiv_2202_10052.fixedPtSeq_cluster_mem_fixedPoints_of_isClosed_dom`,
  `Papers.arxiv_2202_10052.accelFixedPtSeq_cluster_mem_fixedPoints_of_ne_top`,
  `Papers.arxiv_2202_10052.bounded_and_exists_fixedPoint_cluster_of_coercive`,
  `Papers.arxiv_2202_10052.exists_counterexample_thm_global_acce_without_closed_dom`.
- `Papers.arxiv_2202_10052.example_not_fixed_without_lyapunov`.
- `Papers.arxiv_2202_10052.exists_ball_activeIndices_subset_iUnion`,
  `Papers.arxiv_2202_10052.tendsto_fullSequence_of_isCalmAtWithin`.
- `Papers.arxiv_2202_10052.finite_visits_of_isClosed_disjoint_fixedPoints`,
  `Papers.arxiv_2202_10052.nonempty_inter_fixedPoints_of_infinite_visits`,
  `Papers.arxiv_2202_10052.mem_fixedPoints_of_component_fixedPoint`,
  `Papers.arxiv_2202_10052.eventually_active_component_fixes_limit`.
- `Papers.arxiv_2202_10052.oscComponent₁`, `Papers.arxiv_2202_10052.oscComponent₁_def`,
  `Papers.arxiv_2202_10052.oscComponent₂`, `Papers.arxiv_2202_10052.oscComponent₂_def`,
  `Papers.arxiv_2202_10052.oscUnionOp`, `Papers.arxiv_2202_10052.oscPotential`,
  `Papers.arxiv_2202_10052.oscSeq`, `Papers.arxiv_2202_10052.example_oscillating_fixedPoints`.

## Source correspondence

- Section 3 (`pm-lcp.tex` lines 1501–1504, 1556, 1574–1590):
  - Remark : `usc_bounded_and_cluster_mem`.
  - Indicator proximal specialization (`pm-lcp.tex` line 1556):
    `moreauYosidaResolvent_charIndicator_eq_proj`.
  - Lemma  (a)–(b): `moreauYosida_min_decomp`,
    `moreauYosidaResolvent_min_decomp`.
- Section 4 (`pm-lcp.tex` lines 1609–2058):
  - Definition , Algorithm , Theorem
    : `accelFixedPtSeq_cluster_mem_fixedPoints_of_isClosed_dom`,
    `fixedPtSeq_cluster_mem_fixedPoints_of_isClosed_dom`,
    `accelFixedPtSeq_cluster_mem_fixedPoints_of_ne_top`,
    `bounded_and_exists_fixedPoint_cluster_of_coercive`,
    `exists_counterexample_thm_global_acce_without_closed_dom`.
  - Example : `example_not_fixed_without_lyapunov`.
  - Lemma : `exists_ball_activeIndices_subset_iUnion`.
  - Theorem : `tendsto_fullSequence_of_isCalmAtWithin`.
  - Remark : `finite_visits_of_isClosed_disjoint_fixedPoints`,
    `nonempty_inter_fixedPoints_of_infinite_visits`, `mem_fixedPoints_of_component_fixedPoint`,
    `eventually_active_component_fixes_limit`.
  - Example 4.7 (`pm-lcp.tex` lines 2044–2058): `example_oscillating_fixedPoints`.

## Source notes

In Definition  and Theorem  (`arXiv:2202.10052v1`,
`pm-lcp.tex` lines 1609–1737), continuity of $V$ on its effective domain $\mathrm{dom}(V)$ without
closedness of $\mathrm{dom}(V)$ (or lower semicontinuity of $V$) does not prevent an accumulation
point $w^* \notin \mathrm{dom}(V)$ from failing to belong to $\mathrm{Fix}(T)$, witnessed on
$\mathbb{R}^2$ by `exists_counterexample_thm_global_acce_without_closed_dom`. Adding
`IsClosed {x | V x ≠ ⊤}` (or assuming `V wStar ≠ ⊤`) repairs Theorem  and
Theorem  unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10052

open Filter Set Topology Optimization SetValuedMap
open scoped ENNReal NNReal

section Preliminaries

/-- **Remark 3.1**: if $T$ is upper semicontinuous at $w$ within
$X$ with compact $T(w)$, $w_k \in X$ converges to $w$, and $z_k \in T(w_k)$ for all $k$, then
$(z_k)$ is bounded and every cluster point of $(z_k)$ belongs to $T(w)$. -/
theorem usc_bounded_and_cluster_mem {E : Type*} [NormedAddCommGroup E] {T : E → Set E}
    {X : Set E} {w : E} (hT : SetValuedMap.IsUscWithin T X w) (hcomp : IsCompact (T w))
    {wSeq zSeq : ℕ → E} (hw_mem : ∀ k, wSeq k ∈ X) (hw_lim : Tendsto wSeq atTop (𝓝 w))
    (hz_mem : ∀ k, zSeq k ∈ T (wSeq k)) :
    Bornology.IsBounded (Set.range zSeq) ∧ ∀ zStar, MapClusterPt zStar atTop zSeq → zStar ∈ T w :=
  hT.bounded_and_tendsto_mem hcomp hw_mem hw_lim hz_mem

/-- Indicator specialization of the proximal mapping (`pm-lcp.tex` line 1556): for a nonempty set
$S$ and $\lambda > 0$, $\mathrm{prox}_{\lambda \delta_S}(w) = P_S(w)$. -/
theorem moreauYosidaResolvent_charIndicator_eq_proj {E : Type*} [NormedAddCommGroup E]
    {S : Set E} (hne : S.Nonempty) {lam : ℝ≥0} (hlam : 0 < lam) (w : E) :
    TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator S) lam w =
      Metric.metricProjSet S w :=
  Optimization.moreauYosidaResolvent_charIndicator_eq_metricProjSet hne hlam w

/-- **Lemma 3.3(a)**: the Moreau envelope of a pointwise infimum
$g = \inf_{j \in J} g_j$ equals the pointwise infimum of the individual Moreau envelopes. -/
theorem moreauYosida_min_decomp {E ι : Type*} [PseudoMetricSpace E]
    (gⱼ : ι → E → EReal) {lam : ℝ≥0} (hlam : 0 < lam) (w : E) :
    TauCeti.moreauYosida (fun x ↦ ⨅ j, gⱼ j x) lam w = ⨅ j, TauCeti.moreauYosida (gⱼ j) lam w :=
  Optimization.moreauYosida_iInf gⱼ hlam w

/-- **Lemma 3.3(b)**: for a finite nonempty family $g_j$, the
proximal resolvent of $g = \inf_{j \in J} g_j$ at $w$ is the union of the resolvents of those
pieces achieving $M_g^\lambda(w) = M_{g_j}^\lambda(w)$. -/
theorem moreauYosidaResolvent_min_decomp {E ι : Type*} [PseudoEMetricSpace E]
    [Finite ι] [Nonempty ι] (gⱼ : ι → E → EReal) (lam : ℝ≥0) (w : E) :
    TauCeti.moreauYosidaResolvent (fun x ↦ ⨅ j, gⱼ j x) lam w =
      ⋃ (j : ι) (_ : TauCeti.moreauYosida (fun x ↦ ⨅ k, gⱼ k x) lam w =
        TauCeti.moreauYosida (gⱼ j) lam w), TauCeti.moreauYosidaResolvent (gⱼ j) lam w :=
  Optimization.moreauYosidaResolvent_iInf gⱼ lam w

end Preliminaries

section SubsequentialConvergence

/-- **Theorem 4.2** (, accelerated case with closed effective domain):
for a union upper semicontinuous operator $T$ and a Lyapunov function $V$ with closed effective
domain, every cluster point of an accelerated fixed-point iteration starting in $\mathrm{dom}(V)$
is a fixed point of $T$. -/
theorem accelFixedPtSeq_cluster_mem_fixedPoints_of_isClosed_dom {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Set E} {V : E → EReal} {σ : ℝ}
    {w z : ℕ → E} {t : ℕ → ℝ} {wStar : E} (hT : SetValuedMap.IsUnionUsc T)
    (hV : SetValuedMap.IsLyapunovFun T V) (hdom : IsClosed {x | V x ≠ ⊤})
    (hacc : SetValuedMap.IsAccelFixedPtSeq T V σ w z t) (hw0 : V (w 0) ≠ ⊤)
    (hwStar : MapClusterPt wStar atTop w) : wStar ∈ SetValuedMap.fixedPoints T :=
  SetValuedMap.isAccelFixedPtSeq_cluster_mem_fixedPoints hT hV
    (SetValuedMap.lowerSemicontinuous_of_isClosed_dom hV.ne_bot hV.continuousOn hdom)
    hacc hw0 hwStar

/-- **Theorem 4.2** (, plain fixed-point iteration $t_k \equiv 0$ with
closed effective domain): for a union upper semicontinuous operator $T$ and a Lyapunov function
$V$ with closed effective domain, every cluster point of `(FPI)` belongs to $\mathrm{Fix}(T)$. -/
theorem fixedPtSeq_cluster_mem_fixedPoints_of_isClosed_dom {E : Type*} [TopologicalSpace E]
    [T2Space E] [FirstCountableTopology E] {T : E → Set E} {V : E → EReal} {w : ℕ → E}
    {wStar : E} (hT : SetValuedMap.IsUnionUsc T) (hV : SetValuedMap.IsLyapunovFun T V)
    (hdom : IsClosed {x | V x ≠ ⊤}) (hw : SetValuedMap.IsFixedPtSeq T w)
    (hwStar : MapClusterPt wStar atTop w) : wStar ∈ SetValuedMap.fixedPoints T :=
  SetValuedMap.isFixedPtSeq_cluster_mem_fixedPoints hT hV
    (SetValuedMap.lowerSemicontinuous_of_isClosed_dom hV.ne_bot hV.continuousOn hdom)
    hw hwStar

/-- **Theorem 4.2** (, finite-value variant): when $V(w_0) \ne \top$ and
$V(w^*) \ne \top$, any cluster point $w^*$ of an accelerated fixed-point iteration lies in
$\mathrm{Fix}(T)$ without assuming closedness of $\mathrm{dom}(V)$. -/
theorem accelFixedPtSeq_cluster_mem_fixedPoints_of_ne_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Set E} {V : E → EReal} {σ : ℝ}
    {w z : ℕ → E} {t : ℕ → ℝ} {wStar : E} (hT : SetValuedMap.IsUnionUsc T)
    (hV : SetValuedMap.IsLyapunovFun T V) (hacc : SetValuedMap.IsAccelFixedPtSeq T V σ w z t)
    (hw0 : V (w 0) ≠ ⊤) (hwStar_top : V wStar ≠ ⊤) (hwStar : MapClusterPt wStar atTop w) :
    wStar ∈ SetValuedMap.fixedPoints T :=
  SetValuedMap.isAccelFixedPtSeq_cluster_mem_fixedPoints_of_ne_top hT hV hacc hw0 hwStar_top hwStar

private lemma accelFixedPtSeq_lyapunov_le_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E → Set E} {V : E → EReal} {σ : ℝ} {w z : ℕ → E} {t : ℕ → ℝ}
    (hV : SetValuedMap.IsLyapunovFun T V) (hacc : SetValuedMap.IsAccelFixedPtSeq T V σ w z t)
    (k : ℕ) : V (w k) ≤ V (w 0) := by
  obtain ⟨hσ, _, hz0, _, hV_dec, hstep⟩ := SetValuedMap.isAccelFixedPtSeq_iff.mp hacc
  induction k with
  | zero => exact le_rfl
  | succ m ih =>
    have hzk : V (z m) ≤ V (w m) := by
      cases m with
      | zero => rw [hz0]
      | succ n =>
        exact (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity))).trans
          (hV_dec (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
    exact ((hV.le_of_mem (hstep m)).trans hzk).trans ih

/-- **Coercivity corollary to Theorem 4.2** (`pm-lcp.tex` lines 1635–1636): if $V$ is a coercive
Lyapunov function with closed effective domain for a union upper semicontinuous operator $T$ and
$V(w_0) \ne \top$, then any accelerated fixed-point sequence $(w_k)$ is bounded and admits at least
one cluster point in $\mathrm{Fix}(T)$. -/
theorem bounded_and_exists_fixedPoint_cluster_of_coercive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E → Set E} {V : E → EReal} {σ : ℝ} {w z : ℕ → E} {t : ℕ → ℝ}
    (hT : SetValuedMap.IsUnionUsc T) (hV : SetValuedMap.IsLyapunovFun T V)
    (hdom : IsClosed {x | V x ≠ ⊤}) (hcoerc : Tendsto V (cocompact E) (𝓝 ⊤))
    (hacc : SetValuedMap.IsAccelFixedPtSeq T V σ w z t) (hw0 : V (w 0) ≠ ⊤) :
    Bornology.IsBounded (Set.range w) ∧
      ∃ wStar, MapClusterPt wStar atTop w ∧ wStar ∈ SetValuedMap.fixedPoints T := by
  let M : ℝ := (V (w 0)).toReal
  have hM_eq : (M : EReal) = V (w 0) := EReal.coe_toReal hw0 (hV.ne_bot (w 0))
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    Filter.mem_cocompact.mp ((EReal.tendsto_nhds_top_iff_real.mp hcoerc) M)
  have hwK : ∀ k, w k ∈ K := fun k ↦ by
    by_contra hnot
    exact not_lt_of_ge (accelFixedPtSeq_lyapunov_le_zero hV hacc k) (hM_eq ▸ hK_sub hnot)
  have hbdd : Bornology.IsBounded (Set.range w) :=
    hK_comp.isBounded.subset fun _ ⟨k, hk⟩ ↦ hk ▸ hwK k
  obtain ⟨wStar, _, hwStar_cl⟩ := hK_comp (f := map w atTop)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hwK)))
  exact ⟨hbdd, wStar, hwStar_cl,
    accelFixedPtSeq_cluster_mem_fixedPoints_of_isClosed_dom hT hV hdom hacc hw0 hwStar_cl⟩

/-- **Counterexample for literal Definition 4.1 + Theorem 4.2** (`arXiv:2202.10052v1`,
`pm-lcp.tex` lines 1609–1737): without closedness of $\mathrm{dom}(V)$ (or lower semicontinuity
of $V$), there exist a union upper semicontinuous operator $T$ on $\mathbb{R}^2$, a Lyapunov
function $V$ satisfying literal Definition 4.1, and a fixed-point sequence $(w_k)$ with
$V(w_0) \ne \top$ having a cluster point $w^* \notin \mathrm{Fix}(T)$. -/
theorem exists_counterexample_thm_global_acce_without_closed_dom :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (V : EuclideanSpace ℝ (Fin 2) → EReal) (w : ℕ → EuclideanSpace ℝ (Fin 2))
      (wStar : EuclideanSpace ℝ (Fin 2)),
      SetValuedMap.IsUnionUsc T ∧ SetValuedMap.IsLyapunovFun T V ∧ SetValuedMap.IsFixedPtSeq T w ∧
        V (w 0) ≠ ⊤ ∧ MapClusterPt wStar atTop w ∧ wStar ∉ SetValuedMap.fixedPoints T :=
  SetValuedMap.not_forall_isFixedPtSeq_cluster_mem_fixedPoints_without_lsc

/-- **Example 4.3** (, `pm-lcp.tex` lines 1741–1751): the union upper
semicontinuous operator $T(w) = [-2w, 2w]$ ($w > 0$), $T(w) = [w / 2, -2w]$ ($w \le 0$) admits no
Lyapunov function, while $w_k = (-1)^k$ satisfies `(FPI)` with cluster points $-1 \notin
\mathrm{Fix}(T)$ and $1 \in \mathrm{Fix}(T)$. -/
theorem example_not_fixed_without_lyapunov :
    SetValuedMap.IsUnionUsc SetValuedMap.notFixedWitnessMap ∧
      (¬ ∃ V : ℝ → EReal, SetValuedMap.IsLyapunovFun SetValuedMap.notFixedWitnessMap V) ∧
      SetValuedMap.IsFixedPtSeq SetValuedMap.notFixedWitnessMap (fun k : ℕ ↦ (-1 : ℝ) ^ k) ∧
      MapClusterPt (-1 : ℝ) atTop (fun k : ℕ ↦ (-1 : ℝ) ^ k) ∧
      MapClusterPt (1 : ℝ) atTop (fun k : ℕ ↦ (-1 : ℝ) ^ k) ∧
      (-1 : ℝ) ∉ SetValuedMap.fixedPoints SetValuedMap.notFixedWitnessMap ∧
      (1 : ℝ) ∈ SetValuedMap.fixedPoints SetValuedMap.notFixedWitnessMap := by
  refine ⟨SetValuedMap.isUnionUsc_notFixedWitnessMap,
    SetValuedMap.not_exists_isLyapunovFun_notFixedWitnessMap,
    SetValuedMap.isFixedPtSeq_notFixedWitnessMap_negOnePow,
    SetValuedMap.mapClusterPt_neg_one_negOnePow, ?_,
    SetValuedMap.neg_one_notMem_fixedPoints_notFixedWitnessMap, ?_⟩
  · rw [mapClusterPt_iff_frequently]; intro U hU
    rw [Filter.frequently_atTop]; intro N
    refine ⟨2 * N, by omega, ?_⟩
    have hpow : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
    rw [hpow]; exact mem_of_mem_nhds hU
  · rw [SetValuedMap.mem_fixedPoints_iff, SetValuedMap.notFixedWitnessMap_def]
    split_ifs <;> norm_num at *

end SubsequentialConvergence

section FullSequenceAndComponents

/-- **Lemma 4.5** (, `pm-lcp.tex` lines 1923–1960): for any finite
collection $\{D_i\}_{i \in I}$ of closed sets and any $w^*$, there exists $\delta > 0$ such that
$\phi_{\mathcal{D}}(w) \subseteq \phi_{\mathcal{D}}(w^*)$ for all
$w \in B(w^*, \delta) \cap \bigcup_{i \in I} D_i$. -/
theorem exists_ball_activeIndices_subset_iUnion {E ι : Type*} [PseudoMetricSpace E] [Finite ι]
    {D : ι → Set E} (hclosed : ∀ i, IsClosed (D i)) (wStar : E) :
    ∃ δ > 0, ∀ w ∈ Metric.ball wStar δ ∩ ⋃ i, D i,
      SetValuedMap.activeIndices D w ⊆ SetValuedMap.activeIndices D wStar := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := SetValuedMap.exists_ball_activeIndices_subset hclosed wStar
  exact ⟨δ, hδ_pos, fun w hw ↦ hδ_sub w hw.1⟩

/-- **Theorem 4.4** (, `pm-lcp.tex` lines 1898–1920): if $T$ is a
union upper semicontinuous operator with a Lyapunov function $V$ having closed effective domain,
$(w_k)$ is a fixed-point sequence with cluster point $w^*$ where $T(w^*)$ is single-valued, and
every active component $T_i$ ($i \in \phi_{\mathcal{D}}(w^*)$) is calm at $w^*$ within $D_i$ with
constant $\kappa_i \in [0, 1]$, then $w_k \to w^*$, eventually $\phi_{\mathcal{D}}(w_k) \subseteq
\phi_{\mathcal{D}}(w^*)$, and if every $\kappa_i < 1$ then convergence is locally $Q$-linear. -/
theorem tendsto_fullSequence_of_isCalmAtWithin {E ι : Type*} [NormedAddCommGroup E]
    {T : E → Set E} {D : ι → Set E} {Tᵢ : ι → E → Set E} {V : E → EReal}
    {w : ℕ → E} {wStar : E} (hdecomp : SetValuedMap.IsUnionUscDecomp T D Tᵢ)
    (hV : SetValuedMap.IsLyapunovFun T V) (hdom : IsClosed {x | V x ≠ ⊤})
    (hw : SetValuedMap.IsFixedPtSeq T w) (hwStar : MapClusterPt wStar atTop w)
    (hsingle : (T wStar).Subsingleton)
    (hcalm : ∀ i ∈ SetValuedMap.activeIndices D wStar,
      ∃ κᵢ ∈ Set.Icc (0 : ℝ) 1, SetValuedMap.IsCalmAtWithin (Tᵢ i) (D i) κᵢ wStar) :
    Tendsto w atTop (𝓝 wStar) ∧
      (∃ N, ∀ k ≥ N, SetValuedMap.activeIndices D (w k) ⊆ SetValuedMap.activeIndices D wStar) ∧
      ((∀ i ∈ SetValuedMap.activeIndices D wStar,
        ∃ κᵢ ∈ Set.Ico (0 : ℝ) 1, SetValuedMap.IsCalmAtWithin (Tᵢ i) (D i) κᵢ wStar) →
        ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1, ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) :=
  SetValuedMap.tendsto_of_isFixedPtSeq_of_isCalmAtWithin hdecomp hV
    (SetValuedMap.lowerSemicontinuous_of_isClosed_dom hV.ne_bot hV.continuousOn hdom)
    hw hwStar hsingle hcalm

/-- **Remark 4.6 (first part)** (, `pm-lcp.tex` lines 2018–2024): any
closed set $D$ disjoint from $\mathrm{Fix}(T)$ contains at most finitely many iterates of a
bounded `(FPI)` sequence when $T$ is union upper semicontinuous with a closed-domain Lyapunov
function $V$. -/
theorem finite_visits_of_isClosed_disjoint_fixedPoints {E : Type*} [MetricSpace E] [ProperSpace E]
    {T : E → Set E} {V : E → EReal} {w : ℕ → E} (hT : SetValuedMap.IsUnionUsc T)
    (hV : SetValuedMap.IsLyapunovFun T V) (hdom : IsClosed {x | V x ≠ ⊤})
    (hw : SetValuedMap.IsFixedPtSeq T w) (hbdd : Bornology.IsBounded (Set.range w))
    {D : Set E} (hD : IsClosed D) (hdisj : Disjoint D (SetValuedMap.fixedPoints T)) :
    {k : ℕ | w k ∈ D}.Finite :=
  SetValuedMap.finite_mem_of_isClosed_disjoint_fixedPoints hbdd
    (fun _ hwStar ↦ fixedPtSeq_cluster_mem_fixedPoints_of_isClosed_dom hT hV hdom hw hwStar)
    hD hdisj

/-- **Remark 4.6 (infinitely visited component)** (, `pm-lcp.tex` lines
2024–2027): any closed set $D$ (in particular any component domain $D_i$) visited infinitely often
by a bounded `(FPI)` sequence must contain a fixed point of $T$. -/
theorem nonempty_inter_fixedPoints_of_infinite_visits {E : Type*} [MetricSpace E] [ProperSpace E]
    {T : E → Set E} {V : E → EReal} {w : ℕ → E} (hT : SetValuedMap.IsUnionUsc T)
    (hV : SetValuedMap.IsLyapunovFun T V) (hdom : IsClosed {x | V x ≠ ⊤})
    (hw : SetValuedMap.IsFixedPtSeq T w) (hbdd : Bornology.IsBounded (Set.range w))
    {D : Set E} (hD : IsClosed D) (hinf : {k : ℕ | w k ∈ D}.Infinite) :
    (D ∩ SetValuedMap.fixedPoints T).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  exact hinf (finite_visits_of_isClosed_disjoint_fixedPoints hT hV hdom hw hbdd hD
    (Set.disjoint_iff_inter_eq_empty.mpr hempty))

/-- **Remark 4.6 (component fixed point)** (, `pm-lcp.tex` lines
2032–2035): any fixed point $z \in T_i(z)$ of an active component $i \in \phi_{\mathcal{D}}(z)$ is
a fixed point of $T$. -/
theorem mem_fixedPoints_of_component_fixedPoint {E ι : Type*} [TopologicalSpace E]
    {T : E → Set E} {D : ι → Set E} {Tᵢ : ι → E → Set E}
    (hdecomp : SetValuedMap.IsUnionUscDecomp T D Tᵢ) {i : ι} {z : E}
    (hi : i ∈ SetValuedMap.activeIndices D z) (hz : z ∈ Tᵢ i z) :
    z ∈ SetValuedMap.fixedPoints T := by
  rw [SetValuedMap.mem_fixedPoints_iff, hdecomp.apply_eq z]
  exact Set.mem_biUnion hi hz

/-- **Remark 4.6 (eventual component identification)** (, `pm-lcp.tex`
lines 2027–2036): under the hypotheses of Theorem 4.4, for all sufficiently large $k$ and every
active index $i \in \phi_{\mathcal{D}}(w_k)$, the limit $w^*$ belongs to $D_i$ and is a fixed
point of the component operator $T_i$. -/
theorem eventually_active_component_fixes_limit {E ι : Type*} [NormedAddCommGroup E]
    {T : E → Set E} {D : ι → Set E} {Tᵢ : ι → E → Set E} {V : E → EReal}
    {w : ℕ → E} {wStar : E} (hdecomp : SetValuedMap.IsUnionUscDecomp T D Tᵢ)
    (hV : SetValuedMap.IsLyapunovFun T V) (hdom : IsClosed {x | V x ≠ ⊤})
    (hw : SetValuedMap.IsFixedPtSeq T w) (hwStar : MapClusterPt wStar atTop w)
    (hsingle : (T wStar).Subsingleton)
    (hcalm : ∀ i ∈ SetValuedMap.activeIndices D wStar,
      ∃ κᵢ ∈ Set.Icc (0 : ℝ) 1, SetValuedMap.IsCalmAtWithin (Tᵢ i) (D i) κᵢ wStar) :
    ∃ N, ∀ k ≥ N, ∀ i ∈ SetValuedMap.activeIndices D (w k), wStar ∈ D i ∧ wStar ∈ Tᵢ i wStar := by
  have hwStar_fix : wStar ∈ SetValuedMap.fixedPoints T :=
    fixedPtSeq_cluster_mem_fixedPoints_of_isClosed_dom hdecomp.isUnionUsc hV hdom hw hwStar
  have hTwStar : T wStar = {wStar} :=
    hsingle.eq_singleton_of_mem (SetValuedMap.mem_fixedPoints_iff.mp hwStar_fix)
  obtain ⟨_, ⟨N, hact⟩, _⟩ :=
    tendsto_fullSequence_of_isCalmAtWithin hdecomp hV hdom hw hwStar hsingle hcalm
  refine ⟨N, fun k hk i hi ↦ ?_⟩
  have hiStar : i ∈ SetValuedMap.activeIndices D wStar := hact k hk hi
  have hwStar_Di : wStar ∈ D i := SetValuedMap.mem_activeIndices_iff.mp hiStar
  obtain ⟨y, hy⟩ := (hdecomp.isUscWithin hwStar_Di).nonempty
  have hy_T : y ∈ T wStar := by
    rw [hdecomp.apply_eq wStar]; exact Set.mem_biUnion hiStar hy
  rw [hTwStar, Set.mem_singleton_iff] at hy_T
  exact ⟨hwStar_Di, hy_T ▸ hy⟩

/-- First component operator $T_1(x, y) = (-1, y)$ of Example 4.7 (`pm-lcp.tex` line 2046). -/
def oscComponent₁ (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(-1 : ℝ), p 1]

/-- Definitional unfolding of `oscComponent₁`. -/
theorem oscComponent₁_def (p : EuclideanSpace ℝ (Fin 2)) :
    oscComponent₁ p = WithLp.toLp 2 ![(-1 : ℝ), p 1] := by rfl

@[simp, grind =]
theorem oscComponent₁_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    oscComponent₁ p 0 = -1 := by rfl

@[simp, grind =]
theorem oscComponent₁_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    oscComponent₁ p 1 = p 1 := by rfl

/-- Second component operator $T_2(x, y) = (1, y)$ of Example 4.7 (`pm-lcp.tex` line 2046). -/
def oscComponent₂ (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), p 1]

/-- Definitional unfolding of `oscComponent₂`. -/
theorem oscComponent₂_def (p : EuclideanSpace ℝ (Fin 2)) :
    oscComponent₂ p = WithLp.toLp 2 ![(1 : ℝ), p 1] := by rfl

@[simp, grind =]
theorem oscComponent₂_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    oscComponent₂ p 0 = 1 := by rfl

@[simp, grind =]
theorem oscComponent₂_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    oscComponent₂ p 1 = p 1 := by rfl

/-- Union operator $T = T_1 \cup T_2$ of Example 4.7 (`pm-lcp.tex` line 2046). -/
def oscUnionOp (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {oscComponent₁ p, oscComponent₂ p}

/-- Definitional unfolding of `oscUnionOp`. -/
theorem oscUnionOp_def (p : EuclideanSpace ℝ (Fin 2)) :
    oscUnionOp p = {oscComponent₁ p, oscComponent₂ p} := by rfl

@[simp, grind =]
theorem mem_oscUnionOp_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ oscUnionOp p ↔ q = oscComponent₁ p ∨ q = oscComponent₂ p := by
  rw [oscUnionOp_def]; exact Set.mem_insert_iff

/-- Lyapunov function $V(x, y) = x^2 + \delta_{\{|x| = 1\}}(x, y)$ of Example 4.7
(`pm-lcp.tex` line 2048). -/
def oscPotential (p : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((p 0 ^ 2 : ℝ) : EReal) + VariationalAnalysis.charIndicator {q | |q 0| = 1} p

/-- Definitional unfolding of `oscPotential`. -/
theorem oscPotential_def (p : EuclideanSpace ℝ (Fin 2)) :
    oscPotential p =
      ((p 0 ^ 2 : ℝ) : EReal) + VariationalAnalysis.charIndicator {q | |q 0| = 1} p := by rfl

/-- Oscillating fixed-point iteration initialized at any $w_0 \in \mathbb{R}^2$ (`pm-lcp.tex`
lines 2051–2055): $w_0$ at $k = 0$ and $((-1)^k, (w_0)_1)$ for $k \ge 1$. -/
def oscSeq (w₀ : EuclideanSpace ℝ (Fin 2)) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => w₀
  | k + 1 => WithLp.toLp 2 ![(-1 : ℝ) ^ (k + 1), w₀ 1]

@[simp, grind =]
theorem oscSeq_zero (w₀ : EuclideanSpace ℝ (Fin 2)) : oscSeq w₀ 0 = w₀ := by rfl

@[simp, grind =]
theorem oscSeq_succ (w₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    oscSeq w₀ (k + 1) = WithLp.toLp 2 ![(-1 : ℝ) ^ (k + 1), w₀ 1] := by rfl

private lemma lipschitzWith_one_oscPoint (c : ℝ) :
    LipschitzWith 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![c, p 1]) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have h1 : ‖WithLp.toLp 2 ![c, p 1] - WithLp.toLp 2 ![c, q 1]‖ = |p 1 - q 1| := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rw [h1]
    have h2 : |p 1 - q 1| = ‖(p - q) 1‖ := by simp [Real.norm_eq_abs]
    rw [h2]; exact PiLp.norm_apply_le (p - q) 1

private lemma oscPotential_of_abs_eq_one {p : EuclideanSpace ℝ (Fin 2)} (hp : |p 0| = 1) :
    oscPotential p = 1 := by
  have hsq : p 0 ^ 2 = 1 := by rcases (abs_eq zero_le_one).mp hp with h | h <;> simp [h]
  rw [oscPotential_def, VariationalAnalysis.charIndicator_of_mem hp, add_zero, hsq]; rfl

private lemma oscPotential_of_abs_ne_one {p : EuclideanSpace ℝ (Fin 2)} (hp : |p 0| ≠ 1) :
    oscPotential p = ⊤ := by
  rw [oscPotential_def, VariationalAnalysis.charIndicator_of_notMem hp, EReal.coe_add_top]

/-- **Example 4.7** (`pm-lcp.tex` lines 2044–2058): on $\mathbb{R}^2$, the union operator
$T = T_1 \cup T_2$ with nonexpansive components $T_i(x, y) = ((-1)^i, y)$ is union upper
semicontinuous, has lower semicontinuous Lyapunov function $V(x, y) = x^2 + \delta_{\{|x| = 1\}}$
with closed effective domain and $\mathrm{Fix}(T) = \{(x, y) : |x| = 1\}$, is nowhere
single-valued, and from any initialization $w_0 = (x^0, y^0)$ admits an oscillating fixed-point
iteration between $(-1, y^0)$ and $(1, y^0)$ that does not converge. -/
theorem example_oscillating_fixedPoints :
    LipschitzWith 1 oscComponent₁ ∧
      LipschitzWith 1 oscComponent₂ ∧
      SetValuedMap.IsUnionUsc oscUnionOp ∧
      SetValuedMap.IsLyapunovFun oscUnionOp oscPotential ∧
      LowerSemicontinuous oscPotential ∧
      IsClosed {p : EuclideanSpace ℝ (Fin 2) | oscPotential p ≠ ⊤} ∧
      SetValuedMap.fixedPoints oscUnionOp =
        {p : EuclideanSpace ℝ (Fin 2) | |p 0| = 1} ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), (oscUnionOp p).Nontrivial) ∧
      (∀ w₀ : EuclideanSpace ℝ (Fin 2), SetValuedMap.IsFixedPtSeq oscUnionOp (oscSeq w₀) ∧
        MapClusterPt (WithLp.toLp 2 ![(-1 : ℝ), w₀ 1]) atTop (oscSeq w₀) ∧
        MapClusterPt (WithLp.toLp 2 ![(1 : ℝ), w₀ 1]) atTop (oscSeq w₀) ∧
        ¬ ∃ l : EuclideanSpace ℝ (Fin 2), Tendsto (oscSeq w₀) atTop (𝓝 l)) := by
  have hlip1 : LipschitzWith 1 oscComponent₁ := by
    simpa only [funext oscComponent₁_def] using lipschitzWith_one_oscPoint (-1)
  have hlip2 : LipschitzWith 1 oscComponent₂ := by
    simpa only [funext oscComponent₂_def] using lipschitzWith_one_oscPoint 1
  have husc : SetValuedMap.IsUnionUsc oscUnionOp := by
    rw [SetValuedMap.isUnionUsc_iff]
    refine ⟨2, fun _ ↦ Set.univ, fun i p ↦ if i = 0 then {oscComponent₁ p} else {oscComponent₂ p},
      ?_⟩
    rw [SetValuedMap.isUnionUscDecomp_iff]
    refine ⟨inferInstance, fun _ ↦ ⟨isClosed_univ, Set.univ_nonempty⟩, by ext p; simp, ?_, ?_⟩
    · intro i w _
      fin_cases i
      · exact ⟨SetValuedMap.isUscWithin_singleton_iff.mpr
          ⟨Set.mem_univ w, hlip1.continuous.continuousWithinAt⟩, isCompact_singleton⟩
      · exact ⟨SetValuedMap.isUscWithin_singleton_iff.mpr
          ⟨Set.mem_univ w, hlip2.continuous.continuousWithinAt⟩, isCompact_singleton⟩
    · intro p; ext q
      simp only [mem_oscUnionOp_iff, Set.mem_iUnion, SetValuedMap.mem_activeIndices_iff,
        Set.mem_univ, exists_true_left, Fin.exists_fin_two, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, Set.mem_singleton_iff]
  have hdom_eq : {p : EuclideanSpace ℝ (Fin 2) | oscPotential p ≠ ⊤} = {p | |p 0| = 1} := by
    ext p; simp only [Set.mem_ofPred_eq]
    by_cases hp : |p 0| = 1
    · rw [oscPotential_of_abs_eq_one hp]; simpa [hp] using EReal.coe_ne_top 1
    · rw [oscPotential_of_abs_ne_one hp]; simp [hp]
  have hdom_closed : IsClosed {p : EuclideanSpace ℝ (Fin 2) | oscPotential p ≠ ⊤} := by
    rw [hdom_eq]
    exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs continuous_const
  have hne_bot : ∀ p, oscPotential p ≠ ⊥ := fun p ↦ by
    by_cases hp : |p 0| = 1
    · rw [oscPotential_of_abs_eq_one hp]; exact EReal.coe_ne_bot 1
    · rw [oscPotential_of_abs_ne_one hp]; simp
  have hcont : ContinuousOn (fun p ↦ (oscPotential p).toReal) {p | oscPotential p ≠ ⊤} := by
    rw [hdom_eq]
    exact (continuousOn_const (c := (1 : ℝ))).congr fun p hp ↦ by
      rw [oscPotential_of_abs_eq_one hp]; norm_num
  have hfix : SetValuedMap.fixedPoints oscUnionOp = {p | |p 0| = 1} := by
    ext p; simp only [SetValuedMap.mem_fixedPoints_iff, mem_oscUnionOp_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · have h0 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
        rw [oscComponent₁_apply_zero] at h0; rw [h0]; norm_num
      · have h0 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
        rw [oscComponent₂_apply_zero] at h0; rw [h0]; norm_num
    · intro hp
      rcases (abs_eq zero_le_one).mp hp with hpos | hneg
      · right; ext i; fin_cases i
        · simpa [oscComponent₂_apply_zero] using hpos
        · exact (oscComponent₂_apply_one p).symm
      · left; ext i; fin_cases i
        · simpa [oscComponent₁_apply_zero] using hneg
        · exact (oscComponent₁_apply_one p).symm
  have hlyap : SetValuedMap.IsLyapunovFun oscUnionOp oscPotential := by
    rw [SetValuedMap.isLyapunovFun_iff]
    refine ⟨hne_bot, hcont, ⟨0, fun p ↦ ?_⟩, fun p q hq ↦ ?_, fun p heq ↦ ?_⟩
    · by_cases hp : |p 0| = 1
      · rw [oscPotential_of_abs_eq_one hp]; exact zero_le_one
      · rw [oscPotential_of_abs_ne_one hp]; exact le_top
    · have hq_abs : |q 0| = 1 := by
        rcases mem_oscUnionOp_iff.mp hq with rfl | rfl <;> simp
      rw [oscPotential_of_abs_eq_one hq_abs]
      by_cases hp : |p 0| = 1
      · rw [oscPotential_of_abs_eq_one hp]
      · rw [oscPotential_of_abs_ne_one hp]; exact le_top
    · rw [hfix]; change |p 0| = 1
      by_contra hne
      have hsup_le : (⨆ q ∈ oscUnionOp p, oscPotential q) ≤ 1 := by
        refine iSup₂_le fun q hq ↦ ?_
        have hq_abs : |q 0| = 1 := by
          rcases mem_oscUnionOp_iff.mp hq with rfl | rfl <;> simp
        rw [oscPotential_of_abs_eq_one hq_abs]
      rw [heq, oscPotential_of_abs_ne_one hne] at hsup_le
      exact absurd hsup_le (not_le_of_gt (EReal.coe_lt_top 1))
  have hlsc : LowerSemicontinuous oscPotential :=
    SetValuedMap.lowerSemicontinuous_of_isClosed_dom hne_bot hcont hdom_closed
  refine ⟨hlip1, hlip2, husc, hlyap, hlsc, hdom_closed, hfix, fun p ↦ ?_, fun w₀ ↦ ?_⟩
  · refine ⟨oscComponent₁ p, mem_oscUnionOp_iff.mpr (Or.inl rfl),
      oscComponent₂ p, mem_oscUnionOp_iff.mpr (Or.inr rfl), fun heq ↦ ?_⟩
    have h0 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
    rw [oscComponent₁_apply_zero, oscComponent₂_apply_zero] at h0; norm_num at h0
  · have hseq1 : ∀ k, oscSeq w₀ k 1 = w₀ 1 := fun k ↦ by
      cases k with
      | zero => rfl
      | succ n => rfl
    have hfp : SetValuedMap.IsFixedPtSeq oscUnionOp (oscSeq w₀) := by
      rw [SetValuedMap.isFixedPtSeq_iff]; intro k
      rw [mem_oscUnionOp_iff]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; ext i; fin_cases i
        · simp only [oscSeq_succ]
          change (-1 : ℝ) ^ (m + m + 1) = -1
          rw [← two_mul, pow_succ, pow_mul]; norm_num
        · simp [oscSeq_succ, oscComponent₁_apply_one, hseq1]
      · right; ext i; fin_cases i
        · simp only [oscSeq_succ]
          change (-1 : ℝ) ^ (2 * m + 1 + 1) = 1
          rw [pow_succ, pow_succ, pow_mul]; norm_num
        · simp [oscSeq_succ, oscComponent₂_apply_one]
    have hcl_neg : MapClusterPt (WithLp.toLp 2 ![(-1 : ℝ), w₀ 1]) atTop (oscSeq w₀) := by
      rw [mapClusterPt_iff_frequently]; intro U hU
      rw [Filter.frequently_atTop]; intro N
      refine ⟨2 * N + 1, by omega, ?_⟩
      have heq : oscSeq w₀ (2 * N + 1) = WithLp.toLp 2 ![(-1 : ℝ), w₀ 1] := by
        rw [oscSeq_succ]; congr 1; ext i; fin_cases i
        · simp [pow_succ, pow_mul]
        · rfl
      rw [heq]; exact mem_of_mem_nhds hU
    have hcl_pos : MapClusterPt (WithLp.toLp 2 ![(1 : ℝ), w₀ 1]) atTop (oscSeq w₀) := by
      rw [mapClusterPt_iff_frequently]; intro U hU
      rw [Filter.frequently_atTop]; intro N
      refine ⟨2 * (N + 1), by omega, ?_⟩
      have heq : oscSeq w₀ (2 * (N + 1)) = WithLp.toLp 2 ![(1 : ℝ), w₀ 1] := by
        have hsucc : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
        rw [hsucc, oscSeq_succ]; congr 1; ext i; fin_cases i
        · simp [← hsucc, pow_mul]
        · rfl
      rw [heq]; exact mem_of_mem_nhds hU
    refine ⟨hfp, hcl_neg, hcl_pos, ?_⟩
    rintro ⟨l, hl⟩
    have hneg_eq : l = WithLp.toLp 2 ![(-1 : ℝ), w₀ 1] := by
      obtain ⟨φ, hφ, hlim⟩ := hcl_neg.tendsto_subseq
      exact tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hlim
    have hpos_eq : l = WithLp.toLp 2 ![(1 : ℝ), w₀ 1] := by
      obtain ⟨φ, hφ, hlim⟩ := hcl_pos.tendsto_subseq
      exact tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hlim
    have h0 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) (hneg_eq.symm.trans hpos_eq)
    norm_num at h0

end FullSequenceAndComponents

end Papers.arxiv_2202_10052

end
