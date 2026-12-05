module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Topology.Hyperspace.CompactLimits
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2204_04632.CadlagPaths

/-!
# Left-Limit Set Mappings, Left-Oscillation Exclusion, and the Oscillatory Example

This module formalizes the left-limit correspondence $\vec{\Gamma}$ (with $\vec{\Gamma}_0 = \{0\}$
and $\vec{\Gamma}_t = \bigcap_{s_n \uparrow t} \liminf_{n \to \infty} \Gamma(s_n)$ for $t > 0$),
proves open-preimage left-interval persistence (Lemma 1), defines the left-oscillation exclusion
condition `IsNonOscillatingFromLeft` (Assumption 1) and its closure-preimage consequence, and
constructs the oscillatory example showing that $\tau_r$-inner-semicontinuity alone does not imply
existence of càdlàg selections (Example 1).

## Main declarations

- `Papers.arxiv_2204_04632.leftLimitSetMap`,
  `Papers.arxiv_2204_04632.cadlagLeftLim_mem_leftLimitSetMap`,
  `Papers.arxiv_2204_04632.hasFullDomain_leftLimitSetMap_of_hasCadlagRepresentation`: the
  left-limit mapping $\vec{\Gamma}$ and its containment of selection left limits.
- `Papers.arxiv_2204_04632.exists_Ioo_subset_preimage_of_mem_leftLimitSetMap`: open-preimage
  left-interval persistence at $t \in \vec{\Gamma}^{-1}(O) \cap (0, T]$.
- `Papers.arxiv_2204_04632.IsNonOscillatingFromLeft`,
  `Papers.arxiv_2204_04632.mem_preimage_leftLimitSetMap_closure_of_isNonOscillatingFromLeft`: the
  left-oscillation exclusion condition and its closure-preimage consequence.
- `Papers.arxiv_2204_04632.euclideanDim1Equiv`, `Papers.arxiv_2204_04632.exampleOnePhi`,
  `Papers.arxiv_2204_04632.isTauRIsc_exampleOnePhi`,
  `Papers.arxiv_2204_04632.cadlagSelections_exampleOnePhi_eq_empty`,
  `Papers.arxiv_2204_04632.not_hasCadlagRepresentation_exampleOnePhi`: isometric identification of
  $\mathbb{R}$ with `EuclideanSpace ℝ (Fin 1)` and the oscillatory counterexample on $[0, \pi]$.

## Source correspondence

- Source file: `MichaelSelections_11feb2022.tex`
  (`arXiv:2204.04632v1`)
- Section 2:
  - Example 1: `Papers.arxiv_2204_04632.exampleOnePhi`,
    `Papers.arxiv_2204_04632.hasFullDomain_exampleOnePhi`,
    `Papers.arxiv_2204_04632.convex_isClosed_exampleOnePhi`,
    `Papers.arxiv_2204_04632.isTauRIsc_exampleOnePhi`,
    `Papers.arxiv_2204_04632.cadlagSelections_exampleOnePhi_eq_empty`,
    `Papers.arxiv_2204_04632.not_hasCadlagRepresentation_exampleOnePhi`.
  - Left-limit mapping: `Papers.arxiv_2204_04632.leftLimitSetMap`,
    `Papers.arxiv_2204_04632.cadlagLeftLim_mem_leftLimitSetMap`.
  - Lemma 1:
    `Papers.arxiv_2204_04632.exists_Ioo_subset_preimage_of_mem_leftLimitSetMap`.
  - Assumption 1: `Papers.arxiv_2204_04632.IsNonOscillatingFromLeft`,
    `Papers.arxiv_2204_04632.isNonOscillatingFromLeft_def`.
  - Closure-preimage consequence in Remark 1:
    `Papers.arxiv_2204_04632.mem_preimage_leftLimitSetMap_closure_of_isNonOscillatingFromLeft`.
- Section 3:
  - Full domain of $\vec{\Gamma}$ under càdlàg representation:
    `Papers.arxiv_2204_04632.hasFullDomain_leftLimitSetMap_of_hasCadlagRepresentation`.

## Formalization Notes

- In Section 3,
  `Papers.arxiv_2204_04632.hasFullDomain_leftLimitSetMap_of_hasCadlagRepresentation` takes full
  domain of $\Gamma$ explicitly (matching the standing hypothesis of Theorem 2).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2204_04632

/-! ### Left-limit set mapping and left-oscillation exclusion -/

section LeftLimits

/-- Left-limit set mapping $\vec{\Gamma} : [0, T] \rightrightarrows \mathbb{R}^d$, defined by
$\vec{\Gamma}_0 = \{0\}$ and, for $t > 0$, the intersection of Kuratowski lower limits
$\liminf_{n \to \infty} \Gamma(s_n)$ over all strictly increasing sequences $s_n \to t$ in
$[0, T]$. -/
noncomputable def leftLimitSetMap {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d)))
    (t : Set.Icc (0 : ℝ) T) : Set (EuclideanSpace ℝ (Fin d)) :=
  if t.1 = 0 then {0}
  else ⋂ (s : ℕ → Set.Icc (0 : ℝ) T) (_ : StrictMono s)
    (_ : Filter.Tendsto s Filter.atTop (𝓝 t)),
      TopologicalSpace.seqSetLiminf (fun n ↦ Γ (s n))

lemma leftLimitSetMap_def {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d)))
    (t : Set.Icc (0 : ℝ) T) :
    leftLimitSetMap Γ t =
      if t.1 = 0 then {0}
      else ⋂ (s : ℕ → Set.Icc (0 : ℝ) T) (_ : StrictMono s)
        (_ : Filter.Tendsto s Filter.atTop (𝓝 t)),
          TopologicalSpace.seqSetLiminf (fun n ↦ Γ (s n)) := rfl

@[simp]
lemma leftLimitSetMap_zero {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d)))
    {t : Set.Icc (0 : ℝ) T} (ht : t.1 = 0) :
    leftLimitSetMap Γ t = {0} := by
  rw [leftLimitSetMap_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

@[simp, grind =]
lemma mem_leftLimitSetMap_iff_of_pos {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ leftLimitSetMap Γ t ↔
      ∀ s : ℕ → Set.Icc (0 : ℝ) T, StrictMono s → Tendsto s atTop (𝓝 t) →
        v ∈ TopologicalSpace.seqSetLiminf (fun n ↦ Γ (s n)) := by
  rw [leftLimitSetMap_def, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt ht)]
  simp

lemma isClosed_leftLimitSetMap {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d)))
    (t : Set.Icc (0 : ℝ) T) :
    IsClosed (leftLimitSetMap Γ t) := by
  rw [leftLimitSetMap_def]
  split_ifs
  · exact isClosed_singleton
  · exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      TopologicalSpace.isClosed_seqSetLiminf _

lemma convex_seqSetLiminf {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    [AddCommMonoid E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {S : ℕ → Set E} (hS : ∀ n, Convex ℝ (S n)) :
    Convex ℝ (TopologicalSpace.seqSetLiminf S) := by
  intro x hx y hy a b ha hb hab
  rcases TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hx with ⟨u, hu, huS⟩
  rcases TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hy with ⟨v, hv, hvS⟩
  refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
    ⟨fun n ↦ a • u n + b • v n, (hu.const_smul a).add (hv.const_smul b), ?_⟩
  filter_upwards [huS, hvS] with n hun hvn
  exact hS n hun hvn ha hb hab

lemma convex_leftLimitSetMap {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ t, Convex ℝ (Γ t)) (t : Set.Icc (0 : ℝ) T) :
    Convex ℝ (leftLimitSetMap Γ t) := by
  rw [leftLimitSetMap_def]
  split_ifs
  · exact convex_singleton 0
  · exact convex_iInter fun s ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦
      convex_seqSetLiminf fun n ↦ hconv (s n)

lemma leftLimitSetMap_mono {d : ℕ} {T : ℝ}
    {Γ₁ Γ₂ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    {t : Set.Icc (0 : ℝ) T} (hsub : ∀ s : Set.Icc (0 : ℝ) T, s.1 < t.1 → Γ₁ s ⊆ Γ₂ s) :
    leftLimitSetMap Γ₁ t ⊆ leftLimitSetMap Γ₂ t := by
  by_cases ht : t.1 = 0
  · rw [leftLimitSetMap_zero _ ht, leftLimitSetMap_zero _ ht]
  · have hpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    intro v hv
    rw [mem_leftLimitSetMap_iff_of_pos hpos] at hv ⊢
    intro s hs_mono hs_lim
    refine TopologicalSpace.seqSetLiminf_mono ?_ (hv s hs_mono hs_lim)
    exact Eventually.of_forall fun n ↦
      hsub (s n) (Subtype.coe_lt_coe.mpr (strictMono_lt_of_tendsto hs_mono hs_lim n))

lemma leftLimitSetMap_congr_nhdsLT {d : ℕ} {T : ℝ}
    {Γ₁ Γ₂ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    {t : Set.Icc (0 : ℝ) T} {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 → Γ₁ s = Γ₂ s) :
    leftLimitSetMap Γ₁ t = leftLimitSetMap Γ₂ t := by
  by_cases ht : t.1 = 0
  · rw [leftLimitSetMap_zero _ ht, leftLimitSetMap_zero _ ht]
  · have hpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    ext v
    simp only [mem_leftLimitSetMap_iff_of_pos hpos]
    refine forall_congr' fun s ↦ forall_congr' fun hs_mono ↦ forall_congr' fun hs_lim ↦ ?_
    have hev : ∀ᶠ n in atTop, t.1 - δ < (s n).1 := by
      have h_val : Tendsto (fun n ↦ (s n).1) atTop (𝓝 t.1) :=
        (continuous_subtype_val.tendsto t).comp hs_lim
      exact h_val.eventually (Ioi_mem_nhds (by linarith))
    have hlt := fun n ↦ Subtype.coe_lt_coe.mpr (strictMono_lt_of_tendsto hs_mono hs_lim n)
    refine ⟨fun hv ↦ TopologicalSpace.seqSetLiminf_mono (hev.mono fun n hn ↦
        (heq (s n) hn (hlt n)).subset) hv,
      fun hv ↦ TopologicalSpace.seqSetLiminf_mono (hev.mono fun n hn ↦
        (heq (s n) hn (hlt n)).symm.subset) hv⟩

/-- For every càdlàg selection $y \in \mathsf{D}(\Gamma)$ and every $t \in [0, T]$, the left limit
$y(t-)$ belongs to $\vec{\Gamma}_t$. -/
theorem cadlagLeftLim_mem_leftLimitSetMap {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    {y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)} (hy : y ∈ cadlagSelections Γ)
    (t : Set.Icc (0 : ℝ) T) :
    cadlagLeftLim y t ∈ leftLimitSetMap Γ t := by
  by_cases ht : t.1 = 0
  · rw [cadlagLeftLim_zero y ht, leftLimitSetMap_zero Γ ht]
    exact Set.mem_singleton 0
  · have hpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    rw [mem_leftLimitSetMap_iff_of_pos hpos]
    intro s hs_mono hs_lim
    exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
      ⟨fun n ↦ y (s n), tendsto_seq_cadlagLeftLim hy.1 hpos hs_mono hs_lim,
        Eventually.of_forall fun n ↦ hy.2 (s n)⟩

/-- If $\Gamma$ has full domain and admits a càdlàg representation, then $\vec{\Gamma}$ also has
full domain. -/
theorem hasFullDomain_leftLimitSetMap_of_hasCadlagRepresentation {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hrep : HasCadlagRepresentation Γ) (hfull : HasFullDomain Γ) :
    HasFullDomain (leftLimitSetMap Γ) := by
  rw [hasFullDomain_iff]
  intro t
  have hne : (Γ t).Nonempty := hfull.nonempty t
  rw [hrep t, closure_nonempty_iff] at hne
  rcases hne with ⟨_, y, hy, _⟩
  exact ⟨cadlagLeftLim y t, cadlagLeftLim_mem_leftLimitSetMap hy t⟩

/-- Let $O \subseteq \mathbb{R}^d$ be open and $t \in (0, T]$ satisfy
$t \in \vec{\Gamma}^{-1}(O)$. Then there exists $\delta \in (0, t]$ such that every
$s \in (t - \delta, t) \cap [0, T]$ belongs to $\Gamma^{-1}(O)$. (This sharpens the source
statement by omitting the unused global hypothesis $\mathrm{dom}\,\vec{\Gamma} = [0, T]$.) -/
theorem exists_Ioo_subset_preimage_of_mem_leftLimitSetMap {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1)
    (hmem : t ∈ SetValuedMap.preimage (leftLimitSetMap Γ) O) :
    ∃ δ > 0, δ ≤ t.1 ∧ ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 →
      s ∈ SetValuedMap.preimage Γ O := by
  by_contra! hnot
  have h0 : ∃ s : Set.Icc (0 : ℝ) T,
      t.1 - t.1 < s.1 ∧ s.1 < t.1 ∧ s ∉ SetValuedMap.preimage Γ O :=
    hnot t.1 ht le_rfl
  have hstep : ∀ (k : ℕ) (x : Set.Icc (0 : ℝ) T), x.1 < t.1 →
      ∃ s : Set.Icc (0 : ℝ) T,
        max x.1 (t.1 - t.1 / ((k : ℝ) + 2)) < s.1 ∧
          s.1 < t.1 ∧ s ∉ SetValuedMap.preimage Γ O := by
    intro k x hxt
    let δ : ℝ := min ((t.1 - x.1) / 2) (t.1 / ((k : ℝ) + 2))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos ht (by positivity))
    have hδ_le : δ ≤ t.1 := (min_le_right _ _).trans
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
    rcases hnot δ hδ_pos hδ_le with ⟨s, hs1, hs2, hs3⟩
    refine ⟨s, max_lt ?_ ?_, hs2, hs3⟩
    · have hle : δ ≤ (t.1 - x.1) / 2 := min_le_left _ _
      linarith
    · have hle : δ ≤ t.1 / ((k : ℝ) + 2) := min_le_right _ _
      linarith
  let seq : ℕ → {x : Set.Icc (0 : ℝ) T // x.1 < t.1 ∧ x ∉ SetValuedMap.preimage Γ O} :=
    Nat.rec ⟨h0.choose, h0.choose_spec.2.1, h0.choose_spec.2.2⟩ fun k prev ↦
      ⟨(hstep k prev.1 prev.2.1).choose,
        (hstep k prev.1 prev.2.1).choose_spec.2.1,
        (hstep k prev.1 prev.2.1).choose_spec.2.2⟩
  let s : ℕ → Set.Icc (0 : ℝ) T := fun n ↦ (seq n).1
  have hs_step : ∀ n, s n < s (n + 1) := by
    intro n
    rw [← Subtype.coe_lt_coe]
    exact lt_of_le_of_lt (le_max_left _ _)
      (hstep n (seq n).1 (seq n).2.1).choose_spec.1
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ hs_step
  have hs_lim : Tendsto s atTop (𝓝 t) := by
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (t.1 / ε) with ⟨N, hN⟩
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hkN : N ≤ k := by omega
    have hgt : t.1 - t.1 / ((k : ℝ) + 2) < (s (k + 1)).1 :=
      lt_of_le_of_lt (le_max_right _ _) (hstep k (seq k).1 (seq k).2.1).choose_spec.1
    have hlt : (s (k + 1)).1 < t.1 := (seq (k + 1)).2.1
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub]
    have hdiv : t.1 / ((k : ℝ) + 2) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' : t.1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have hk' : (N : ℝ) < (k : ℝ) + 2 := by
        have hle : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
        linarith
      nlinarith
    linarith
  rcases SetValuedMap.mem_preimage_iff.mp hmem with ⟨v, hvL, hvO⟩
  have hv_lim : v ∈ TopologicalSpace.seqSetLiminf (fun n ↦ Γ (s n)) :=
    (mem_leftLimitSetMap_iff_of_pos ht).mp hvL s hs_mono hs_lim
  rcases eventually_atTop.mp (TopologicalSpace.mem_seqSetLiminf_iff.mp hv_lim O (hO.mem_nhds hvO))
    with ⟨N, hN⟩
  rcases hN N le_rfl with ⟨w, hwO, hwΓ⟩
  exact (seq N).2.2 ⟨w, hwΓ, hwO⟩

/-- The left-oscillation exclusion condition on $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$:
for every $t \in (0, T]$ and every bounded open set $O \subseteq \mathbb{R}^d$, if
$(t - \delta, t) \cap [0, T] \subseteq \Gamma^{-1}(O)$ for some $\delta > 0$, then
$\overrightarrow{\Gamma \cap O}_t \neq \emptyset$. -/
def IsNonOscillatingFromLeft {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T, 0 < t.1 → ∀ O : Set (EuclideanSpace ℝ (Fin d)),
    IsOpen O → Bornology.IsBounded O →
    (∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 →
      s ∈ SetValuedMap.preimage Γ O) →
    (leftLimitSetMap (fun s ↦ Γ s ∩ O) t).Nonempty

lemma isNonOscillatingFromLeft_def {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) :
    IsNonOscillatingFromLeft Γ =
      (∀ t : Set.Icc (0 : ℝ) T, 0 < t.1 → ∀ O : Set (EuclideanSpace ℝ (Fin d)),
        IsOpen O → Bornology.IsBounded O →
        (∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 →
          s ∈ SetValuedMap.preimage Γ O) →
        (leftLimitSetMap (fun s ↦ Γ s ∩ O) t).Nonempty) := rfl

/-- Under `IsNonOscillatingFromLeft Γ`, if $(t - \delta, t) \cap [0, T] \subseteq \Gamma^{-1}(O)$
for a bounded open set $O$ and $t > 0$, then $t \in \vec{\Gamma}^{-1}(\overline{O})$. -/
theorem mem_preimage_leftLimitSetMap_closure_of_isNonOscillatingFromLeft {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hass : IsNonOscillatingFromLeft Γ) {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O)
    (hpre : ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 →
      s ∈ SetValuedMap.preimage Γ O) :
    t ∈ SetValuedMap.preimage (leftLimitSetMap Γ) (closure O) := by
  rcases hass t ht O hO_open hO_bdd hpre with ⟨v, hv⟩
  have hvΓ : v ∈ leftLimitSetMap Γ t :=
    leftLimitSetMap_mono (fun _ _ ↦ Set.inter_subset_left) hv
  have hvO : v ∈ leftLimitSetMap (fun _ ↦ O) t :=
    leftLimitSetMap_mono (fun _ _ ↦ Set.inter_subset_right) hv
  rcases exists_strictMono_tendsto_of_pos ht with ⟨s, hs_mono, hs_lim⟩
  have hv_cl : v ∈ closure O := by
    have hmem := (mem_leftLimitSetMap_iff_of_pos ht).mp hvO s hs_mono hs_lim
    rwa [TopologicalSpace.seqSetLiminf_const] at hmem
  exact ⟨v, hvΓ, hv_cl⟩

end LeftLimits

/-! ### Dimension-1 coordinate equivalence and oscillatory example -/

section ExampleOne

/-- Canonical linear isometric equivalence between $\mathbb{R}$ and `EuclideanSpace ℝ (Fin 1)`. -/
def euclideanDim1Equiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ x)
  invFun v := v 0
  map_add' _ _ := by ext i; fin_cases i; rfl
  map_smul' _ _ := by ext i; fin_cases i; rfl
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  norm_map' x := by simp [PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]

@[simp]
lemma euclideanDim1Equiv_apply_zero (x : ℝ) : euclideanDim1Equiv x 0 = x := rfl

@[simp]
lemma euclideanDim1Equiv_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    euclideanDim1Equiv.symm v = v 0 := rfl

lemma euclideanDim1Equiv_eq_toLp (x : ℝ) :
    euclideanDim1Equiv x = (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ x) := rfl

/-- Oscillatory mapping $\phi : [0, \pi] \rightrightarrows \mathbb{R}$ (`EuclideanSpace ℝ (Fin 1)`)
defined by $\phi(t) = \{\sin(1 / (\pi - t))\}$ for $t < \pi$ and $\phi(\pi) = \{2\}$. -/
noncomputable def exampleOnePhi (t : Set.Icc (0 : ℝ) Real.pi) : Set (EuclideanSpace ℝ (Fin 1)) :=
  if t.1 < Real.pi then
    {(WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ Real.sin (1 / (Real.pi - t.1))}
  else
    {(WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2}

lemma exampleOnePhi_def (t : Set.Icc (0 : ℝ) Real.pi) :
    exampleOnePhi t =
      if t.1 < Real.pi then
        {(WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ Real.sin (1 / (Real.pi - t.1))}
      else
        {(WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2} := rfl

/-- `exampleOnePhi` has full domain on $[0, \pi]$. -/
theorem hasFullDomain_exampleOnePhi : HasFullDomain exampleOnePhi := by
  rw [hasFullDomain_iff]
  intro t
  rw [exampleOnePhi_def]
  split_ifs <;> exact Set.singleton_nonempty _

/-- Every fiber of `exampleOnePhi` is convex and closed. -/
theorem convex_isClosed_exampleOnePhi (t : Set.Icc (0 : ℝ) Real.pi) :
    Convex ℝ (exampleOnePhi t) ∧ IsClosed (exampleOnePhi t) := by
  rw [exampleOnePhi_def]
  split_ifs <;> exact ⟨convex_singleton _, isClosed_singleton⟩

/-- `exampleOnePhi` is $\tau_r$-inner-semicontinuous on $[0, \pi]$. -/
theorem isTauRIsc_exampleOnePhi : IsTauRIsc exampleOnePhi := by
  classical
  intro O hO
  let f : Set.Icc (0 : ℝ) Real.pi → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ euclideanDim1Equiv (Real.sin (1 / (Real.pi - t.1)))
  let topPt : Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi, Real.pi_pos.le, le_rfl⟩
  have hopen_lt : IsOpen ({t : Set.Icc (0 : ℝ) Real.pi | t.1 < Real.pi ∧ f t ∈ O}) := by
    have hcont_on : ContinuousOn f {t : Set.Icc (0 : ℝ) Real.pi | t.1 < Real.pi} := by
      refine euclideanDim1Equiv.continuous.comp_continuousOn ?_
      refine Real.continuous_sin.comp_continuousOn ?_
      exact continuousOn_const.div (continuousOn_const.sub continuous_subtype_val.continuousOn)
        fun t ht ↦ sub_ne_zero.mpr (ne_of_gt ht)
    have hlt_open : IsOpen {t : Set.Icc (0 : ℝ) Real.pi | t.1 < Real.pi} :=
      isOpen_Iio.preimage continuous_subtype_val
    exact hcont_on.isOpen_inter_preimage hlt_open hO
  have h_eq : SetValuedMap.preimage exampleOnePhi O =
      {t : Set.Icc (0 : ℝ) Real.pi | t.1 < Real.pi ∧ f t ∈ O} ∪
        (if euclideanDim1Equiv 2 ∈ O then {topPt} else ∅) := by
    ext t
    rw [SetValuedMap.mem_preimage_iff, exampleOnePhi_def, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hlt : t.1 < Real.pi
    · have hne : t ≠ topPt := fun h ↦ (ne_of_lt hlt) (congrArg Subtype.val h)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Set.singleton_inter_nonempty]
      change f t ∈ O ↔
        (t.1 < Real.pi ∧ f t ∈ O) ∨ t ∈ (if euclideanDim1Equiv 2 ∈ O then {topPt} else ∅)
      split_ifs <;> simp [hlt, hne]
    · have heq : t = topPt := Subtype.ext (le_antisymm t.2.2 (not_lt.mp hlt))
      subst heq
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, Set.singleton_inter_nonempty]
      change euclideanDim1Equiv 2 ∈ O ↔
        (topPt.1 < Real.pi ∧ f topPt ∈ O) ∨
          topPt ∈ (if euclideanDim1Equiv 2 ∈ O then {topPt} else ∅)
      split_ifs with h2 <;> simp [hlt, h2]
  rw [h_eq]
  refine isTauROpen_union (isTauROpen_of_isOpen hopen_lt) ?_
  split_ifs
  · exact isTauROpen_singleton_top Real.pi_pos.le
  · exact isTauROpen_empty _

/-- `exampleOnePhi` admits no càdlàg selections (`cadlagSelections exampleOnePhi = ∅`). -/
theorem cadlagSelections_exampleOnePhi_eq_empty :
    cadlagSelections exampleOnePhi = ∅ := by
  ext y
  simp only [mem_cadlagSelections_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hy_cad, hy_sel⟩
  let topPt : Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi, Real.pi_pos.le, le_rfl⟩
  have hpi_ge_two : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  let s₀ : ℕ → Set.Icc (0 : ℝ) Real.pi := fun n ↦
    ⟨Real.pi - 1 / (((n : ℝ) + 1) * Real.pi), by
      have hd : (1 : ℝ) < ((n : ℝ) + 1) * Real.pi := by
        have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      have hdiv_lt : 1 / (((n : ℝ) + 1) * Real.pi) < 1 := (div_lt_one (by positivity)).mpr hd
      have hdiv_pos : 0 < 1 / (((n : ℝ) + 1) * Real.pi) := by positivity
      exact ⟨by linarith, by linarith⟩⟩
  let s₁ : ℕ → Set.Icc (0 : ℝ) Real.pi := fun n ↦
    ⟨Real.pi - 1 / ((2 * ((n : ℝ) + 1) + 1 / 2) * Real.pi), by
      have hd : (1 : ℝ) < (2 * ((n : ℝ) + 1) + 1 / 2) * Real.pi := by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hdiv_lt : 1 / ((2 * ((n : ℝ) + 1) + 1 / 2) * Real.pi) < 1 :=
        (div_lt_one (by positivity)).mpr hd
      have hdiv_pos : 0 < 1 / ((2 * ((n : ℝ) + 1) + 1 / 2) * Real.pi) := by positivity
      exact ⟨by linarith, by linarith⟩⟩
  have hs₀_mono : StrictMono s₀ := by
    intro m n hmn
    rw [← Subtype.coe_lt_coe]
    dsimp [s₀]
    have hlt : 1 / (((n : ℝ) + 1) * Real.pi) < 1 / (((m : ℝ) + 1) * Real.pi) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity)
        (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hmn 1) Real.pi_pos)
    linarith
  have hs₁_mono : StrictMono s₁ := by
    intro m n hmn
    rw [← Subtype.coe_lt_coe]
    dsimp [s₁]
    have hmn' : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    have hlt :
        1 / ((2 * ((n : ℝ) + 1) + 1 / 2) * Real.pi) <
          1 / ((2 * ((m : ℝ) + 1) + 1 / 2) * Real.pi) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity)
        (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos)
    linarith
  have hs₀_lim : Tendsto s₀ atTop (𝓝 topPt) := by
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (1 / (ε * Real.pi)) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    dsimp [s₀, topPt]
    have hpos : 0 < 1 / (((n : ℝ) + 1) * Real.pi) := by positivity
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hpos,
      div_lt_iff₀ (by positivity)]
    have hN' : 1 < (N : ℝ) * (ε * Real.pi) := (div_lt_iff₀ (by positivity)).mp hN
    have hn' : (N : ℝ) < (n : ℝ) + 1 := by
      have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    nlinarith [Real.pi_pos]
  have hs₁_lim : Tendsto s₁ atTop (𝓝 topPt) := by
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (1 / (ε * Real.pi)) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    dsimp [s₁, topPt]
    have hpos : 0 < 1 / ((2 * ((n : ℝ) + 1) + 1 / 2) * Real.pi) := by positivity
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hpos,
      div_lt_iff₀ (by positivity)]
    have hN' : 1 < (N : ℝ) * (ε * Real.pi) := (div_lt_iff₀ (by positivity)).mp hN
    have hn' : (N : ℝ) < 2 * ((n : ℝ) + 1) + 1 / 2 := by
      have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    nlinarith [Real.pi_pos]
  have hlim₀ := tendsto_seq_cadlagLeftLim hy_cad (t := topPt) Real.pi_pos hs₀_mono hs₀_lim
  have hlim₁ := tendsto_seq_cadlagLeftLim hy_cad (t := topPt) Real.pi_pos hs₁_mono hs₁_lim
  have hy₀ : ∀ n, y (s₀ n) = euclideanDim1Equiv 0 := by
    intro n
    have hlt : (s₀ n).1 < Real.pi := by
      dsimp [s₀]
      have hp : 0 < 1 / (((n : ℝ) + 1) * Real.pi) := by positivity
      linarith
    have hmem := hy_sel (s₀ n)
    rw [exampleOnePhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Set.mem_singleton_iff] at hmem
    rw [hmem]
    change euclideanDim1Equiv _ = euclideanDim1Equiv 0
    congr 1
    have harg : 1 / (Real.pi - (s₀ n).1) = ((n + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [s₀]
      push_cast
      field_simp [Real.pi_ne_zero]
      ring
    rw [harg, Real.sin_nat_mul_pi]
  have hy₁ : ∀ n, y (s₁ n) = euclideanDim1Equiv 1 := by
    intro n
    have hlt : (s₁ n).1 < Real.pi := by
      dsimp [s₁]
      have hp : 0 < 1 / ((2 * ((n : ℝ) + 1) + 1 / 2) * Real.pi) := by positivity
      linarith
    have hmem := hy_sel (s₁ n)
    rw [exampleOnePhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Set.mem_singleton_iff] at hmem
    rw [hmem]
    change euclideanDim1Equiv _ = euclideanDim1Equiv 1
    congr 1
    have harg : 1 / (Real.pi - (s₁ n).1) = Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [s₁]
      have hne : 2 * ((n : ℝ) + 1) + 1 / 2 ≠ 0 := by positivity
      push_cast
      field_simp [Real.pi_ne_zero, hne]
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  simp_rw [hy₀] at hlim₀
  simp_rw [hy₁] at hlim₁
  have hc0 : cadlagLeftLim y topPt = euclideanDim1Equiv 0 :=
    tendsto_nhds_unique hlim₀ tendsto_const_nhds
  have hc1 : cadlagLeftLim y topPt = euclideanDim1Equiv 1 :=
    tendsto_nhds_unique hlim₁ tendsto_const_nhds
  have h01 : (0 : ℝ) = 1 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hc0.symm.trans hc1)
  norm_num at h01

/-- `exampleOnePhi` does not admit a càdlàg representation on $[0, \pi]$. -/
theorem not_hasCadlagRepresentation_exampleOnePhi :
    ¬ HasCadlagRepresentation exampleOnePhi := by
  intro hrep
  have hne := hasFullDomain_exampleOnePhi.nonempty ⟨Real.pi, Real.pi_pos.le, le_rfl⟩
  rw [hrep _, cadlagSelections_exampleOnePhi_eq_empty] at hne
  simp at hne

end ExampleOne

end Papers.arxiv_2204_04632
