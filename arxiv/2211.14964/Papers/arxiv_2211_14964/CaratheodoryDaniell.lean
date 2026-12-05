module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriaan de Clercq, "The Daniell Integral:
   Integration without measure", arXiv:2211.14964v1, https://arxiv.org/abs/2211.14964. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14964.Measure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Carathéodory's Extension Theorem via Daniell–Stone

This module formalizes Lemma 4.7 and Carathéodory's Extension Theorem (Theorem 4.8) from Section 4
of Adriaan de Clercq, *The Daniell Integral: Integration without measure* (`arXiv:2211.14964v1`),
under standard Lean axioms:

* Lifting `ringSimpleIntegral` to the extended-real lattice `ringSimpleERealSet R μ`
  (`ringSimpleERealIntegral`) and proving that `(ringSimpleERealSet R μ, ringSimpleERealIntegral)`
  is an extended vector lattice equipped with an `I`-integral via the paper's elementary
  pre-measure superlevel-set tail argument (`isIIntegral_ringSimpleERealIntegral`,
  `ringSimple_isExtendedVectorLattice_and_isIIntegral`).
* Verifying Stone's condition (`erealIndicator_univ_inf_mem_ringSimpleERealSet`) and Equation
  `\label{eqn:T_land}` (`inf_erealIndicator_mem_ringSimpleERealSet`) for every `E ∈ R`, including
  sets of infinite pre-measure `μ E = ⊤`.
* Showing that `R ⊆ daniellMeasurableSets (ringSimpleERealIntegral hR hμ)` and that the induced
  Daniell measure agrees with `μ` on all sets in `R`
  (`daniellMeasure_ringSimple_eq_top_of_eq_top`, `daniellMeasure_ringSimple_eq`), yielding
  Carathéodory's Extension Theorem on `MeasurableSpace.generateFrom R`
  (`daniellCaratheodoryExtension`, `caratheodory_extension_via_daniell_stone`, and uniqueness
  under `σ`-finiteness `daniellCaratheodoryExtension_eq_caratheodoryExtension`).

## Main declarations

* `Papers.arxiv_2211_14964.ringSimpleERealIntegral`
* `Papers.arxiv_2211_14964.isIIntegral_ringSimpleERealIntegral`,
  `Papers.arxiv_2211_14964.ringSimple_isExtendedVectorLattice_and_isIIntegral`
* `Papers.arxiv_2211_14964.erealIndicator_univ_inf_mem_ringSimpleERealSet`,
  `Papers.arxiv_2211_14964.inf_erealIndicator_mem_ringSimpleERealSet`
* `Papers.arxiv_2211_14964.subset_daniellMeasurableSets_ringSimple`,
  `Papers.arxiv_2211_14964.daniellMeasure_ringSimple_eq_top_of_eq_top`,
  `Papers.arxiv_2211_14964.daniellMeasure_ringSimple_eq`
* `Papers.arxiv_2211_14964.daniellCaratheodoryExtension`,
  `Papers.arxiv_2211_14964.caratheodory_extension_via_daniell_stone`,
  `Papers.arxiv_2211_14964.daniellCaratheodoryExtension_eq_caratheodoryExtension`

## Source correspondence

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 2045–2275):
  `\label{lemma:simple}`, `\label{eqn:mu_sum}`, `\label{thm:caratheodory}`, `\label{eqn:T_land}`.

-/

public section

noncomputable section

namespace Papers.arxiv_2211_14964

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

section CaratheodoryDaniell
variable {X : Type*} {R : Set (Set X)} {μ : Set X → ENNReal}

/-! ### Extended-real lifting of `ringSimpleIntegral` -/

private theorem toReal_comp_mem_ringSimpleSpan {g : X → EReal}
    (hg : g ∈ ringSimpleERealSet R μ) : (fun t ↦ (g t).toReal) ∈ ringSimpleSpan R μ := by
  obtain ⟨f, hf, rfl⟩ := mem_ringSimpleERealSet_iff.mp hg
  simpa [realToERealFn_apply, EReal.toReal_coe] using hf

private theorem realToERealFn_toReal_eq {g : X → EReal} (hg : g ∈ ringSimpleERealSet R μ) :
    realToERealFn (fun t ↦ (g t).toReal) = g := by
  obtain ⟨f, _, rfl⟩ := mem_ringSimpleERealSet_iff.mp hg
  ext t; simp [realToERealFn_apply]

/-- Canonical extraction of the real-valued function in `ringSimpleSpan R μ` underlying an element
of `ringSimpleERealSet R μ`. -/
def ringSimpleERealToSpan (g : ringSimpleERealSet R μ) : ringSimpleSpan R μ :=
  ⟨fun t ↦ (g.1 t).toReal, toReal_comp_mem_ringSimpleSpan g.2⟩

@[simp] theorem ringSimpleERealToSpan_apply (g : ringSimpleERealSet R μ) (t : X) :
    (ringSimpleERealToSpan g : X → ℝ) t = (g.1 t).toReal := by rfl

/-- Lift of `ringSimpleIntegral` from `ringSimpleSpan R μ` to `ringSimpleERealSet R μ`. -/
def ringSimpleERealIntegral (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    (g : ringSimpleERealSet R μ) : ℝ :=
  ringSimpleIntegral hR hμ (ringSimpleERealToSpan g)

/-- Definitional unfolding of `ringSimpleERealIntegral` via `ringSimpleERealToSpan`. -/
theorem ringSimpleERealIntegral_def (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    (g : ringSimpleERealSet R μ) :
    ringSimpleERealIntegral hR hμ g = ringSimpleIntegral hR hμ (ringSimpleERealToSpan g) := by
  rfl

private theorem ringSimpleERealIntegral_apply (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    (g : ringSimpleERealSet R μ) (hg : (fun t ↦ (g.1 t).toReal) ∈ ringSimpleSpan R μ) :
    ringSimpleERealIntegral hR hμ g = ringSimpleIntegral hR hμ ⟨fun t ↦ (g.1 t).toReal, hg⟩ := by
  rfl

@[simp] theorem ringSimpleERealIntegral_realToERealFn (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {f : X → ℝ} (hf : f ∈ ringSimpleSpan R μ) :
    ringSimpleERealIntegral hR hμ ⟨realToERealFn f, mem_ringSimpleERealSet_iff.mpr ⟨f, hf, rfl⟩⟩ =
      ringSimpleIntegral hR hμ ⟨f, hf⟩ := by
  rw [ringSimpleERealIntegral_apply hR hμ _ (by
    simpa [realToERealFn_apply, EReal.toReal_coe] using hf)]
  congr 1; apply Subtype.ext; ext t; simp [realToERealFn_apply]

theorem ringSimpleERealIntegral_erealIndicator (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {E : Set X} (hE : E ∈ R) (hfin : μ E < ⊤) :
    ringSimpleERealIntegral hR hμ ⟨erealIndicator E, mem_ringSimpleERealSet_iff.mpr
      ⟨E.indicator 1, indicator_mem_ringSimpleSpan hE hfin, (erealIndicator_def E).symm⟩⟩ =
      (μ E).toReal := by
  have hmem : (fun t ↦ (erealIndicator E t).toReal) ∈ ringSimpleSpan R μ := by
    simpa [erealIndicator_apply] using indicator_mem_ringSimpleSpan hE hfin
  rw [ringSimpleERealIntegral_apply hR hμ _ hmem, show (⟨fun t ↦ (erealIndicator E t).toReal,
      hmem⟩ : ringSimpleSpan R μ) = ⟨E.indicator 1, indicator_mem_ringSimpleSpan hE hfin⟩ from
      Subtype.ext (funext fun t ↦ by simp [erealIndicator_apply]),
    ringSimpleIntegral_indicator hR hμ hE hfin]

theorem ringSimpleERealIntegral_sum_erealIndicator {ι : Type*} (hR : IsSetRing R)
    (hμ : IsPreMeasure R μ) (s : Finset ι) (c : ι → ℝ) (E : ι → Set X)
    (hE : ∀ i ∈ s, E i ∈ R ∧ μ (E i) < ⊤) :
    ringSimpleERealIntegral hR hμ ⟨realToERealFn (∑ i ∈ s, c i • (E i).indicator (1 : X → ℝ)),
        mem_ringSimpleERealSet_iff.mpr
          ⟨_, sum_smul_indicator_mem_ringSimpleSpan s c E hE, rfl⟩⟩ =
      ∑ i ∈ s, c i * (μ (E i)).toReal := by
  rw [ringSimpleERealIntegral_realToERealFn hR hμ
      (sum_smul_indicator_mem_ringSimpleSpan s c E hE),
    ringSimpleIntegral_sum_indicator hR hμ s c E hE]

/-! ### Elementary proof of the `I`-integral property for `ringSimpleERealIntegral` -/

private theorem mem_ringSimpleERealSet_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (E : ι → Set X) (hE : ∀ i ∈ s, E i ∈ R ∧ μ (E i) < ⊤) :
    realToERealFn (∑ i ∈ s, c i • (E i).indicator (1 : X → ℝ)) ∈ ringSimpleERealSet R μ :=
  mem_ringSimpleERealSet_iff.mpr ⟨_, sum_smul_indicator_mem_ringSimpleSpan s c E hE, rfl⟩

private theorem sum_disjoint_eval {l : ℕ} {b : ℕ → ℝ} {B : ℕ → Set X}
    (hB : Pairwise (Disjoint on B)) {k₀ : ℕ} (hk₀ : k₀ < l) {t : X} (ht : t ∈ B k₀) :
    (∑ k ∈ Finset.range l, b k • (B k).indicator (1 : X → ℝ)) t = b k₀ := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k₀
    (fun k _ hk ↦ by simp [indicator_of_notMem (fun htk ↦ Set.disjoint_left.mp (hB hk) htk ht)])
    (fun h ↦ absurd (Finset.mem_range.mpr hk₀) h)]; simp [ht]

private theorem sum_disjoint_eval_zero {l : ℕ} {b : ℕ → ℝ} {B : ℕ → Set X}
    {t : X} (ht : ∀ k < l, t ∉ B k) :
    (∑ k ∈ Finset.range l, b k • (B k).indicator (1 : X → ℝ)) t = 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun k hk ↦ by
    simp [indicator_of_notMem (ht k (Finset.mem_range.mp hk))]

private theorem ringSimpleERealIntegral_nonneg_elem (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    (x : ringSimpleERealSet R μ) (hx : 0 ≤ x.1) : 0 ≤ ringSimpleERealIntegral hR hμ x := by
  let f : X → ℝ := fun t ↦ (x.1 t).toReal
  have hf_mem : f ∈ ringSimpleSpan R μ := toReal_comp_mem_ringSimpleSpan x.2
  obtain ⟨l, b, B, hB_disj, hB_mem, hf_rep⟩ :=
    exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ hf_mem
  have hsub : (⟨f, hf_mem⟩ : ringSimpleSpan R μ) =
      ⟨∑ k ∈ Finset.range l, b k • (B k).indicator 1,
        sum_smul_indicator_mem_ringSimpleSpan (Finset.range l) b B fun k _ ↦ hB_mem k⟩ :=
    Subtype.ext hf_rep
  rw [ringSimpleERealIntegral_apply hR hμ x hf_mem, hsub,
    ringSimpleIntegral_sum_indicator hR hμ (Finset.range l) b B fun k _ ↦ hB_mem k]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  by_cases hne : (B k).Nonempty
  · obtain ⟨t, ht⟩ := hne
    have hbk : 0 ≤ b k := by
      have hval : f t = b k := by
        rw [hf_rep]; exact sum_disjoint_eval hB_disj (Finset.mem_range.mp hk) ht
      exact hval ▸ EReal.toReal_nonneg (hx t)
    exact mul_nonneg hbk ENNReal.toReal_nonneg
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, hμ.empty, ENNReal.toReal_zero, mul_zero]

private theorem ringSimpleERealIntegral_tendsto_zero_of_dec (hR : IsSetRing R)
    (hμ : IsPreMeasure R μ) (u : ℕ → ringSimpleERealSet R μ)
    (hu : TendstoDec (fun n ↦ (u n).1) 0) :
    Tendsto (fun n ↦ ringSimpleERealIntegral hR hμ (u n)) atTop (𝓝 0) := by
  let f : ℕ → X → ℝ := fun n t ↦ ((u n).1 t).toReal
  have hf_mem : ∀ n, f n ∈ ringSimpleSpan R μ := fun n ↦ toReal_comp_mem_ringSimpleSpan (u n).2
  have hf_eq : ∀ n, realToERealFn (f n) = (u n).1 := fun n ↦ realToERealFn_toReal_eq (u n).2
  have hf_anti : Antitone f := fun m n hmn ↦
    realToERealFn_le_iff.mp (by simpa [hf_eq] using hu.1 hmn)
  have hf_nonneg : ∀ n t, 0 ≤ f n t := fun n t ↦ EReal.toReal_nonneg (hu.limit_le n t)
  have hf_lim : ∀ t, Tendsto (fun n ↦ f n t) atTop (𝓝 0) := fun t ↦ EReal.tendsto_coe.mp (by
    simpa [← hf_eq, realToERealFn_apply] using hu.2 t)
  obtain ⟨l₀, b₀, B₀, hB₀_disj, hB₀_mem, hf0_rep⟩ :=
    exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ (hf_mem 0)
  let A : Set X := ⋃ k ∈ Finset.range l₀, B₀ k
  have hAR : A ∈ R := hR.biUnion_mem (Finset.range l₀) fun k _ ↦ (hB₀_mem k).1
  have hAfin : μ A < ⊤ := (hμ.biUnion_le hR fun k _ ↦ (hB₀_mem k).1).trans_lt
    (ENNReal.sum_lt_top.mpr fun k _ ↦ (hB₀_mem k).2)
  have hzero_out : ∀ n t, t ∉ A → f n t = 0 := fun n t htA ↦ by
    have hf0t : f 0 t = 0 := hf0_rep ▸
      sum_disjoint_eval_zero fun k hk htk ↦ htA (mem_biUnion (Finset.mem_range.mpr hk) htk)
    linarith [hf_nonneg n t, hf_anti (Nat.zero_le n) t]
  let M : ℝ := ∑ k ∈ Finset.range l₀, |b₀ k|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hle_M : ∀ n t, f n t ≤ M := fun n t ↦ by
    refine (hf_anti (Nat.zero_le n) t).trans ?_
    rw [hf0_rep]
    by_cases ht : ∃ k ∈ Finset.range l₀, t ∈ B₀ k
    · obtain ⟨k₀, hk₀, htk₀⟩ := ht
      rw [sum_disjoint_eval hB₀_disj (Finset.mem_range.mp hk₀) htk₀]
      exact (le_abs_self (b₀ k₀)).trans
        (Finset.single_le_sum (fun k _ ↦ abs_nonneg (b₀ k)) hk₀)
    · push Not at ht
      rw [sum_disjoint_eval_zero fun k hk ↦ ht k (Finset.mem_range.mpr hk)]
      exact hM_nonneg
  have hI_nonneg : ∀ n, 0 ≤ ringSimpleERealIntegral hR hμ (u n) := fun n ↦
    ringSimpleERealIntegral_nonneg_elem hR hμ (u n) (hu.limit_le n)
  have hI_le_M : ∀ n, ringSimpleERealIntegral hR hμ (u n) ≤ M * (μ A).toReal := fun n ↦ by
    rw [ringSimpleERealIntegral_apply hR hμ (u n) (hf_mem n)]
    calc ringSimpleIntegral hR hμ ⟨f n, hf_mem n⟩
        ≤ ringSimpleIntegral hR hμ ⟨M • A.indicator 1,
            smul_indicator_mem_ringSimpleSpan M hAR hAfin⟩ := by
          refine ringSimpleIntegral_mono hR hμ fun t ↦ ?_
          by_cases htA : t ∈ A
          · simpa [htA] using hle_M n t
          · simp [hzero_out n t htA, indicator_of_notMem htA]
      _ = M * (μ A).toReal := ringSimpleIntegral_smul_indicator hR hμ M hAR hAfin
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hA0 : μ A = 0
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hI0 : ringSimpleERealIntegral hR hμ (u n) = 0 := by
      have h1 := hI_le_M n; rw [hA0, ENNReal.toReal_zero, mul_zero] at h1
      linarith [hI_nonneg n]
    simpa [Real.dist_eq, hI0] using hε
  · by_cases hM0 : M = 0
    · refine ⟨0, fun n _ ↦ ?_⟩
      have hI0 : ringSimpleERealIntegral hR hμ (u n) = 0 := by
        have h1 := hI_le_M n; rw [hM0, zero_mul] at h1; linarith [hI_nonneg n]
      simpa [Real.dist_eq, hI0] using hε
    · have hA_pos : 0 < (μ A).toReal := ENNReal.toReal_pos hA0 hAfin.ne
      have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
      let δ : ℝ := ε / (2 * (μ A).toReal)
      have hδ_pos : 0 < δ := by positivity
      let Aseq : ℕ → Set X := fun n ↦ {t | δ < f n t}
      have hAseq_sub_A : ∀ n, Aseq n ⊆ A := fun n t ht ↦ by
        by_contra htA; linarith [show δ < f n t from ht, hzero_out n t htA]
      have hAseq_R : ∀ n, Aseq n ∈ R := fun n ↦ by
        obtain ⟨ln, bn, Bn, hBn_disj, hBn_mem, hfn_rep⟩ :=
          exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ (hf_mem n)
        let S : Finset ℕ := (Finset.range ln).filter fun k ↦ δ < bn k
        have hEq : Aseq n = ⋃ k ∈ S, Bn k := by
          ext t; simp only [Aseq, mem_ofPred_eq, mem_iUnion, Finset.mem_filter,
            Finset.mem_range, S]
          constructor
          · intro ht
            by_cases hB : ∃ k < ln, t ∈ Bn k
            · obtain ⟨k, hkl, htk⟩ := hB
              have hval : f n t = bn k := hfn_rep ▸ sum_disjoint_eval hBn_disj hkl htk
              exact ⟨k, ⟨hkl, hval ▸ ht⟩, htk⟩
            · push Not at hB
              linarith [show f n t = 0 from hfn_rep ▸ sum_disjoint_eval_zero hB]
          · rintro ⟨k, ⟨hkl, hbk⟩, htk⟩
            linarith [show f n t = bn k from hfn_rep ▸ sum_disjoint_eval hBn_disj hkl htk]
        exact hEq ▸ hR.biUnion_mem S fun k _ ↦ (hBn_mem k).1
      have hAseq_anti : Antitone Aseq := fun m n hmn t ht ↦ lt_of_lt_of_le ht (hf_anti hmn t)
      have hAseq_iInter : (⋂ n, Aseq n) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦
        not_le_of_gt hδ_pos (ge_of_tendsto (hf_lim t)
          (Eventually.of_forall fun n ↦ (mem_iInter.mp ht n).le))
      let D : ℕ → Set X := fun n ↦ Aseq n \ Aseq (n + 1)
      have hDR : ∀ n, D n ∈ R := fun n ↦ hR.sdiff_mem (hAseq_R n) (hAseq_R (n + 1))
      have hD_disj : Pairwise (Disjoint on D) := fun i j hij ↦ by
        rcases hij.lt_or_gt with hlt | hgt
        · exact Set.disjoint_left.mpr fun t hti htj ↦ hti.2 (hAseq_anti (by omega) htj.1)
        · exact Set.disjoint_left.mpr fun t hti htj ↦ htj.2 (hAseq_anti (by omega) hti.1)
      have hAseq_tail_eq : ∀ N : ℕ, Aseq N = ⋃ m : ℕ, D (N + m) := fun N ↦ by
        ext t; simp only [mem_iUnion, D, Set.mem_sdiff]; constructor
        · intro htN
          have hnot_all : ¬∀ m, t ∈ Aseq (N + m) := fun hall ↦ by
            have hmem : t ∈ ⋂ n, Aseq n := mem_iInter.mpr fun n ↦ by
              rcases le_or_gt N n with hNn | hnN
              · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNn; exact hall m
              · exact hAseq_anti (by omega) htN
            rw [hAseq_iInter] at hmem; exact hmem
          push Not at hnot_all
          let k : ℕ := Nat.find hnot_all
          have hk_not : t ∉ Aseq (N + k) := Nat.find_spec hnot_all
          have hk_pos : 0 < k := by
            by_contra hk0
            have h0 : k = 0 := by omega
            rw [h0] at hk_not; exact hk_not htN
          refine ⟨k - 1, ?_, by simpa [show N + (k - 1) + 1 = N + k by omega] using hk_not⟩
          by_cases hk1 : k - 1 = 0
          · simpa [hk1] using htN
          · exact not_not.mp (Nat.find_min hnot_all (by omega : k - 1 < k))
        · rintro ⟨m, htm, _⟩; exact hAseq_anti (Nat.le_add_right N m) htm
      have hμAseq_eq : ∀ N : ℕ, μ (Aseq N) = ∑' m : ℕ, μ (D (N + m)) := fun N ↦ by
        have hU_eq : (⋃ m, D (N + m)) = Aseq N := (hAseq_tail_eq N).symm
        rw [← hU_eq]
        exact hμ.iUnion (fun m ↦ hDR (N + m)) (fun i j hij ↦ hD_disj (by omega))
          (hU_eq ▸ hAseq_R N)
      have htsum_fin : (∑' n : ℕ, μ (D n)) ≠ ⊤ := by
        have h0 := hμAseq_eq 0
        simp only [zero_add] at h0
        exact h0 ▸ ((hμ.mono hR (hAseq_R 0) hAR (hAseq_sub_A 0)).trans_lt hAfin).ne
      have htend_toReal : Tendsto (fun N ↦ (μ (Aseq N)).toReal) atTop (𝓝 0) := by
        have hne_top : ∀ n, μ (D n) ≠ ⊤ := fun n ↦
          ne_top_of_le_ne_top htsum_fin (le_tsum (fun k ↦ μ (D k)) n)
        have hsumm : Summable fun n : ℕ ↦ (μ (D n)).toReal :=
          summable_of_sum_range_le (c := (∑' n, μ (D n)).toReal)
            (fun _ ↦ ENNReal.toReal_nonneg) fun N ↦ by
              rw [← ENNReal.toReal_sum fun k _ ↦ hne_top k]
              exact ENNReal.toReal_mono htsum_fin (sum_le_tsum (Finset.range N))
        have hsub : (fun N ↦ (μ (Aseq N)).toReal) = fun N ↦
            (∑' n : ℕ, (μ (D n)).toReal) - ∑ n ∈ Finset.range N, (μ (D n)).toReal := by
          ext N
          have hN := hsumm.sum_add_tsum_nat_add N
          simp_rw [add_comm _ N] at hN
          rw [hμAseq_eq N, ENNReal.tsum_toReal_eq fun m ↦ hne_top (N + m)]; linarith
        rw [hsub, ← sub_self (∑' n : ℕ, (μ (D n)).toReal)]
        exact tendsto_const_nhds.sub hsumm.hasSum.tendsto_sum_nat
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_toReal (ε / (2 * M)) (by positivity)
      have hμN_lt : (μ (Aseq N)).toReal < ε / (2 * M) := by
        have h := hN N le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨ln, bn, Bn, hBn_disj, hBn_mem, hfn_rep⟩ :=
        exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ (hf_mem n)
      let Bn1 : ℕ → Set X := fun k ↦ Bn k \ Aseq n
      let Bn2 : ℕ → Set X := fun k ↦ Bn k ∩ Aseq n
      have hBn1_mem : ∀ k, Bn1 k ∈ R ∧ μ (Bn1 k) < ⊤ := fun k ↦
        let hkR := hR.sdiff_mem (hBn_mem k).1 (hAseq_R n)
        ⟨hkR, (hμ.mono hR hkR (hBn_mem k).1 sdiff_subset).trans_lt (hBn_mem k).2⟩
      have hBn2_mem : ∀ k, Bn2 k ∈ R ∧ μ (Bn2 k) < ⊤ := fun k ↦
        let hkR := hR.inter_mem (hBn_mem k).1 (hAseq_R n)
        ⟨hkR, (hμ.mono hR hkR (hBn_mem k).1 inter_subset_left).trans_lt (hBn_mem k).2⟩
      have hfn_split : f n =
          (∑ k ∈ Finset.range ln, bn k • (Bn1 k).indicator (1 : X → ℝ)) +
            ∑ k ∈ Finset.range ln, bn k • (Bn2 k).indicator (1 : X → ℝ) := by
        rw [hfn_rep]; ext t
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h1 : t ∈ Bn k <;> by_cases h2 : t ∈ Aseq n <;> simp [Bn1, Bn2, h1, h2]
      have hInt_split : ringSimpleERealIntegral hR hμ (u n) =
          (∑ k ∈ Finset.range ln, bn k * (μ (Bn1 k)).toReal) +
            ∑ k ∈ Finset.range ln, bn k * (μ (Bn2 k)).toReal := by
        rw [ringSimpleERealIntegral_apply hR hμ (u n) (hf_mem n)]
        let g1 : ringSimpleSpan R μ :=
          ⟨_, sum_smul_indicator_mem_ringSimpleSpan (Finset.range ln) bn Bn1 fun k _ ↦ hBn1_mem k⟩
        let g2 : ringSimpleSpan R μ :=
          ⟨_, sum_smul_indicator_mem_ringSimpleSpan (Finset.range ln) bn Bn2 fun k _ ↦ hBn2_mem k⟩
        change ringSimpleIntegral hR hμ ⟨f n, hf_mem n⟩ = _
        rw [show (⟨f n, hf_mem n⟩ : ringSimpleSpan R μ) = g1 + g2 from Subtype.ext hfn_split,
          map_add,
          ringSimpleIntegral_sum_indicator hR hμ (Finset.range ln) bn Bn1 fun k _ ↦ hBn1_mem k,
          ringSimpleIntegral_sum_indicator hR hμ (Finset.range ln) bn Bn2 fun k _ ↦ hBn2_mem k]
      let Spos : Finset ℕ := (Finset.range ln).filter fun k ↦ 0 < bn k
      have hsum1_le :
          (∑ k ∈ Finset.range ln, bn k * (μ (Bn1 k)).toReal) ≤ δ * (μ A).toReal := by
        have hle_pos : (∑ k ∈ Finset.range ln, bn k * (μ (Bn1 k)).toReal) ≤
            ∑ k ∈ Spos, bn k * (μ (Bn1 k)).toReal := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range ln) (fun k ↦ 0 < bn k)]
          have hnonpos : (∑ k ∈ (Finset.range ln).filter (fun k ↦ ¬0 < bn k),
              bn k * (μ (Bn1 k)).toReal) ≤ 0 := Finset.sum_nonpos fun k hk ↦
            mul_nonpos_of_nonpos_of_nonneg (not_lt.mp (Finset.mem_filter.mp hk).2)
              ENNReal.toReal_nonneg
          linarith
        have hpos_δ : (∑ k ∈ Spos, bn k * (μ (Bn1 k)).toReal) ≤
            ∑ k ∈ Spos, δ * (μ (Bn1 k)).toReal := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          by_cases hne : (Bn1 k).Nonempty
          · obtain ⟨t, ht⟩ := hne
            have hval : f n t = bn k := hfn_rep ▸ sum_disjoint_eval hBn_disj
              (Finset.mem_range.mp (Finset.mem_filter.mp hk).1) ht.1
            exact mul_le_mul_of_nonneg_right (by have hnot : ¬δ < f n t := ht.2; linarith)
              ENNReal.toReal_nonneg
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, hμ.empty, ENNReal.toReal_zero, mul_zero,
              mul_zero]
        have hU1_sub : (⋃ k ∈ Spos, Bn1 k) ⊆ A := fun t ht ↦ by
          obtain ⟨k, hk, htk⟩ := mem_iUnion₂.mp ht
          have hbk : 0 < bn k := (Finset.mem_filter.mp hk).2
          have hval : f n t = bn k := hfn_rep ▸ sum_disjoint_eval hBn_disj
            (Finset.mem_range.mp (Finset.mem_filter.mp hk).1) htk.1
          by_contra htA; linarith [hzero_out n t htA]
        have hsum_μ1 : (∑ k ∈ Spos, μ (Bn1 k)) ≤ μ A := by
          rw [← hμ.biUnion hR (fun k _ ↦ (hBn1_mem k).1) fun i _ j _ hij ↦
            Set.disjoint_left.mpr fun t hti htj ↦ Set.disjoint_left.mp (hBn_disj hij) hti.1 htj.1]
          exact hμ.mono hR (hR.biUnion_mem Spos fun k _ ↦ (hBn1_mem k).1) hAR hU1_sub
        have hsum_toReal1 : (∑ k ∈ Spos, (μ (Bn1 k)).toReal) ≤ (μ A).toReal := by
          rw [← ENNReal.toReal_sum fun k _ ↦ (hBn1_mem k).2.ne]
          exact ENNReal.toReal_mono hAfin.ne hsum_μ1
        calc (∑ k ∈ Finset.range ln, bn k * (μ (Bn1 k)).toReal)
            ≤ ∑ k ∈ Spos, bn k * (μ (Bn1 k)).toReal := hle_pos
          _ ≤ ∑ k ∈ Spos, δ * (μ (Bn1 k)).toReal := hpos_δ
          _ = δ * ∑ k ∈ Spos, (μ (Bn1 k)).toReal := (Finset.mul_sum _ _ _).symm
          _ ≤ δ * (μ A).toReal := mul_le_mul_of_nonneg_left hsum_toReal1 hδ_pos.le
      have hsum2_le :
          (∑ k ∈ Finset.range ln, bn k * (μ (Bn2 k)).toReal) ≤ M * (μ (Aseq N)).toReal := by
        have hterm : ∀ k ∈ Finset.range ln,
            bn k * (μ (Bn2 k)).toReal ≤ M * (μ (Bn2 k)).toReal := fun k hk ↦ by
          by_cases hne : (Bn2 k).Nonempty
          · obtain ⟨t, ht⟩ := hne
            have hval : f n t = bn k := hfn_rep ▸
              sum_disjoint_eval hBn_disj (Finset.mem_range.mp hk) ht.1
            exact mul_le_mul_of_nonneg_right (hval ▸ hle_M n t) ENNReal.toReal_nonneg
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, hμ.empty, ENNReal.toReal_zero, mul_zero,
              mul_zero]
        have hAN_fin : μ (Aseq N) ≠ ⊤ :=
          ((hμ.mono hR (hAseq_R N) hAR (hAseq_sub_A N)).trans_lt hAfin).ne
        have hsum_μ2 : (∑ k ∈ Finset.range ln, μ (Bn2 k)) ≤ μ (Aseq N) := by
          rw [← hμ.biUnion hR (fun k _ ↦ (hBn2_mem k).1) fun i _ j _ hij ↦
            Set.disjoint_left.mpr fun t hti htj ↦ Set.disjoint_left.mp (hBn_disj hij) hti.1 htj.1]
          exact hμ.mono hR (hR.biUnion_mem (Finset.range ln) fun k _ ↦ (hBn2_mem k).1)
            (hAseq_R N) fun t ht ↦ let ⟨_, _, htk⟩ := mem_iUnion₂.mp ht; hAseq_anti hn htk.2
        have hsum_toReal2 :
            (∑ k ∈ Finset.range ln, (μ (Bn2 k)).toReal) ≤ (μ (Aseq N)).toReal := by
          rw [← ENNReal.toReal_sum fun k _ ↦ (hBn2_mem k).2.ne]
          exact ENNReal.toReal_mono hAN_fin hsum_μ2
        calc (∑ k ∈ Finset.range ln, bn k * (μ (Bn2 k)).toReal)
            ≤ ∑ k ∈ Finset.range ln, M * (μ (Bn2 k)).toReal := Finset.sum_le_sum hterm
          _ = M * ∑ k ∈ Finset.range ln, (μ (Bn2 k)).toReal := (Finset.mul_sum _ _ _).symm
          _ ≤ M * (μ (Aseq N)).toReal := mul_le_mul_of_nonneg_left hsum_toReal2 hM_nonneg
      have hδA : δ * (μ A).toReal = ε / 2 := by dsimp only [δ]; field_simp [hA_pos.ne']
      have hMN : M * (μ (Aseq N)).toReal < ε / 2 := by
        calc M * (μ (Aseq N)).toReal < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hμN_lt hM_pos
          _ = ε / 2 := by field_simp [hM_pos.ne']
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hI_nonneg n), hInt_split]; linarith

/-- The lifted functional `ringSimpleERealIntegral hR hμ` is an `I`-integral on
`ringSimpleERealSet R μ`. -/
theorem isIIntegral_ringSimpleERealIntegral (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    IsIIntegral (ringSimpleERealSet R μ) (ringSimpleERealIntegral hR hμ) where
  map_linComb α β x y h := by
    let fx : X → ℝ := fun t ↦ (x.1 t).toReal
    let fy : X → ℝ := fun t ↦ (y.1 t).toReal
    have hfx_mem : fx ∈ ringSimpleSpan R μ := toReal_comp_mem_ringSimpleSpan x.2
    have hfy_mem : fy ∈ ringSimpleSpan R μ := toReal_comp_mem_ringSimpleSpan y.2
    have hfx_eq : realToERealFn fx = x.1 := realToERealFn_toReal_eq x.2
    have hfy_eq : realToERealFn fy = y.1 := realToERealFn_toReal_eq y.2
    have hcomb_eq : fnAdd (fnSMul α x.1) (fnSMul β y.1) = realToERealFn (α • fx + β • fy) := by
      rw [← hfx_eq, ← hfy_eq, realToERealFn_smul, realToERealFn_smul, realToERealFn_add]
    have hcomb_mem : α • fx + β • fy ∈ ringSimpleSpan R μ :=
      (ringSimpleSpan R μ).add_mem ((ringSimpleSpan R μ).smul_mem α hfx_mem)
        ((ringSimpleSpan R μ).smul_mem β hfy_mem)
    rw [show (⟨fnAdd (fnSMul α x.1) (fnSMul β y.1), h⟩ : ringSimpleERealSet R μ) =
        ⟨realToERealFn (α • fx + β • fy), mem_ringSimpleERealSet_iff.mpr ⟨_, hcomb_mem, rfl⟩⟩
        from Subtype.ext hcomb_eq,
      ringSimpleERealIntegral_realToERealFn hR hμ hcomb_mem]
    conv_rhs =>
      rw [show x = ⟨realToERealFn fx, mem_ringSimpleERealSet_iff.mpr ⟨_, hfx_mem, rfl⟩⟩
          from Subtype.ext hfx_eq.symm,
        show y = ⟨realToERealFn fy, mem_ringSimpleERealSet_iff.mpr ⟨_, hfy_mem, rfl⟩⟩
          from Subtype.ext hfy_eq.symm,
        ringSimpleERealIntegral_realToERealFn hR hμ hfx_mem,
        ringSimpleERealIntegral_realToERealFn hR hμ hfy_mem]
    have hlin : (⟨α • fx + β • fy, hcomb_mem⟩ : ringSimpleSpan R μ) =
        α • ⟨fx, hfx_mem⟩ + β • ⟨fy, hfy_mem⟩ := rfl
    rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  tendsto_zero_of_dec := ringSimpleERealIntegral_tendsto_zero_of_dec hR hμ
  nonneg := ringSimpleERealIntegral_nonneg_elem hR hμ

/-- For any set ring `R` and pre-measure `μ`, `ringSimpleERealSet R μ` is an extended vector
lattice and `ringSimpleERealIntegral hR hμ` is an `I`-integral on it. -/
theorem ringSimple_isExtendedVectorLattice_and_isIIntegral
    (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    IsExtendedVectorLattice (ringSimpleERealSet R μ) ∧
      IsIIntegral (ringSimpleERealSet R μ) (ringSimpleERealIntegral hR hμ) :=
  ⟨isExtendedVectorLattice_ringSimpleERealSet hR hμ, isIIntegral_ringSimpleERealIntegral hR hμ⟩

/-! ### Stone's condition and Carathéodory's Extension Theorem -/

/-- Stone's condition for `ringSimpleERealSet R μ`: `χ_X ⊓ φ ∈ ringSimpleERealSet R μ` for all
`φ ∈ ringSimpleERealSet R μ`. -/
theorem erealIndicator_univ_inf_mem_ringSimpleERealSet (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {φ : X → EReal} (hφ : φ ∈ ringSimpleERealSet R μ) :
    erealIndicator univ ⊓ φ ∈ ringSimpleERealSet R μ := by
  obtain ⟨f, hf, rfl⟩ := mem_ringSimpleERealSet_iff.mp hφ
  obtain ⟨l, b, B, hB_disj, hB_mem, hf_rep⟩ :=
    exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ hf
  have heq : erealIndicator univ ⊓ realToERealFn f =
      realToERealFn (∑ k ∈ Finset.range l, min 1 (b k) • (B k).indicator (1 : X → ℝ)) := by
    ext t
    rw [Pi.inf_apply, erealIndicator_univ, Pi.one_apply, realToERealFn_apply,
      realToERealFn_apply, ← EReal.coe_one, ← ereal_coe_min]
    congr 1
    by_cases ht : ∃ k < l, t ∈ B k
    · obtain ⟨k₀, hk₀, htk₀⟩ := ht
      rw [show f t = b k₀ from hf_rep ▸ sum_disjoint_eval hB_disj hk₀ htk₀,
        sum_disjoint_eval hB_disj hk₀ htk₀]
    · push Not at ht
      rw [show f t = 0 from hf_rep ▸ sum_disjoint_eval_zero ht,
        sum_disjoint_eval_zero ht, min_eq_right zero_le_one]
  exact heq ▸ mem_ringSimpleERealSet_sum_smul (Finset.range l) (fun k ↦ min 1 (b k)) B
    fun k _ ↦ hB_mem k

/-- Lattice truncation against indicators of sets in `R`: for any `E ∈ R` (including `μ E = ⊤`)
and `φ ∈ ringSimpleERealSet R μ`, `φ ⊓ erealIndicator E ∈ ringSimpleERealSet R μ`. -/
theorem inf_erealIndicator_mem_ringSimpleERealSet (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {E : Set X} (hE : E ∈ R) {φ : X → EReal} (hφ : φ ∈ ringSimpleERealSet R μ) :
    φ ⊓ erealIndicator E ∈ ringSimpleERealSet R μ := by
  obtain ⟨f, hf, rfl⟩ := mem_ringSimpleERealSet_iff.mp hφ
  obtain ⟨l, b, B, hB_disj, hB_mem, hf_rep⟩ :=
    exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ hf
  let Sneg : Finset ℕ := (Finset.range l).filter fun k ↦ b k < 0
  let Snonneg : Finset ℕ := (Finset.range l).filter fun k ↦ 0 ≤ b k
  let g1 : X → ℝ := ∑ k ∈ Sneg, b k • (B k).indicator (1 : X → ℝ)
  let g2 : X → ℝ := ∑ k ∈ Snonneg, min (b k) 1 • (B k ∩ E).indicator (1 : X → ℝ)
  have hg1_mem : g1 ∈ ringSimpleSpan R μ :=
    sum_smul_indicator_mem_ringSimpleSpan Sneg b B fun k _ ↦ hB_mem k
  have hg2_mem : g2 ∈ ringSimpleSpan R μ :=
    sum_smul_indicator_mem_ringSimpleSpan Snonneg (fun k ↦ min (b k) 1) (fun k ↦ B k ∩ E)
      fun k _ ↦ ⟨hR.inter_mem (hB_mem k).1 hE,
        (hμ.mono hR (hR.inter_mem (hB_mem k).1 hE) (hB_mem k).1 inter_subset_left).trans_lt
          (hB_mem k).2⟩
  have heq : realToERealFn f ⊓ erealIndicator E = realToERealFn (g1 + g2) := by
    ext t
    rw [Pi.inf_apply, realToERealFn_apply, realToERealFn_apply, erealIndicator_apply,
      ← ereal_coe_min, Pi.add_apply]
    congr 1
    by_cases ht : ∃ k < l, t ∈ B k
    · obtain ⟨k₀, hk₀, htk₀⟩ := ht
      have hft : f t = b k₀ := hf_rep ▸ sum_disjoint_eval hB_disj hk₀ htk₀
      have hdisj_inter : Pairwise (Disjoint on fun k ↦ B k ∩ E) := fun i j hij ↦
        Set.disjoint_left.mpr fun s hsi hsj ↦ Set.disjoint_left.mp (hB_disj hij) hsi.1 hsj.1
      rw [hft]
      by_cases hb : b k₀ < 0
      · have hk₀_neg : k₀ ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₀, hb⟩
        have hg1t : g1 t = b k₀ := by
          dsimp only [g1]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by
              simp [indicator_of_notMem (fun htk ↦ Set.disjoint_left.mp (hB_disj hk) htk htk₀)])
            (fun h ↦ absurd hk₀_neg h)]
          simp [htk₀]
        have hg2t : g2 t = 0 := by
          dsimp only [g2]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkne : k ≠ k₀ := fun h ↦ by
            subst h; exact not_le_of_gt hb (Finset.mem_filter.mp hk).2
          simp [indicator_of_notMem
            (fun htk : t ∈ B k ∩ E ↦ Set.disjoint_left.mp (hB_disj hkne) htk.1 htk₀)]
        rw [hg1t, hg2t, add_zero]
        by_cases htE : t ∈ E
        · simp [htE, hb.le.trans zero_le_one]
        · simp [htE, hb.le]
      · have hb0 : 0 ≤ b k₀ := not_lt.mp hb
        have hk₀_nn : k₀ ∈ Snonneg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₀, hb0⟩
        have hg1t : g1 t = 0 := by
          dsimp only [g1]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkne : k ≠ k₀ := fun h ↦ by
            subst h; exact not_lt_of_ge hb0 (Finset.mem_filter.mp hk).2
          simp [indicator_of_notMem
            (fun htk ↦ Set.disjoint_left.mp (hB_disj hkne) htk htk₀)]
        rw [hg1t, zero_add]
        by_cases htE : t ∈ E
        · have hg2t : g2 t = min (b k₀) 1 := by
            dsimp only [g2]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by
                have hnot : t ∉ B k ∩ E :=
                  fun htk ↦ Set.disjoint_left.mp (hdisj_inter hk) htk ⟨htk₀, htE⟩
                simp [indicator_of_notMem hnot]) (fun h ↦ absurd hk₀_nn h)]
            simp [htk₀, htE]
          rw [hg2t, indicator_of_mem htE, Pi.one_apply]
        · have hg2t : g2 t = 0 := by
            dsimp only [g2]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact Finset.sum_eq_zero fun k _ ↦ by
              simp [indicator_of_notMem (fun htk : t ∈ B k ∩ E ↦ htE htk.2)]
          rw [hg2t, indicator_of_notMem htE, min_eq_right hb0]
    · push Not at ht
      have hft : f t = 0 := hf_rep ▸ sum_disjoint_eval_zero ht
      have hg1t : g1 t = 0 := by
        dsimp only [g1]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun k hk ↦ by
          simp [indicator_of_notMem (ht k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))]
      have hg2t : g2 t = 0 := by
        dsimp only [g2]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun k hk ↦ by
          have hklt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          simp [indicator_of_notMem (fun htk : t ∈ B k ∩ E ↦ ht k hklt htk.1)]
      rw [hft, hg1t, hg2t, add_zero,
        min_eq_left (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t (f := 1))]
  exact heq ▸ mem_ringSimpleERealSet_iff.mpr
    ⟨g1 + g2, (ringSimpleSpan R μ).add_mem hg1_mem hg2_mem, rfl⟩

/-- Daniell measurability of `χ_X` for `ringSimpleERealIntegral hR hμ`. -/
theorem isDaniellMeasurableFn_univ_ringSimple (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    IsDaniellMeasurableFn (ringSimpleERealIntegral hR hμ) (erealIndicator univ) :=
  isDaniellMeasurableFn_univ_of_forall_mem (isExtendedVectorLattice_ringSimpleERealSet hR hμ)
    (isIIntegral_ringSimpleERealIntegral hR hμ)
    fun _ hφ ↦ erealIndicator_univ_inf_mem_ringSimpleERealSet hR hμ hφ

/-- Every set in the ring `R` is Daniell measurable for `ringSimpleERealIntegral hR hμ`. -/
theorem subset_daniellMeasurableSets_ringSimple (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    R ⊆ daniellMeasurableSets (ringSimpleERealIntegral hR hμ) := by
  intro E hE
  rw [mem_daniellMeasurableSets_iff, isDaniellMeasurableSet_iff,
    isDaniellMeasurableFn_iff_forall_mem (isExtendedVectorLattice_ringSimpleERealSet hR hμ)
      (isIIntegral_ringSimpleERealIntegral hR hμ) (erealIndicator_nonneg E)]
  intro φ hφ
  exact subset_integrableClass (isExtendedVectorLattice_ringSimpleERealSet hR hμ)
    (isIIntegral_ringSimpleERealIntegral hR hμ)
    (inf_erealIndicator_mem_ringSimpleERealSet hR hμ hE hφ)

/-- Infinite pre-measure agreement: if `E ∈ R` and `μ E = ⊤`, then the induced Daniell measure
assigns `⊤` to `E`. -/
theorem daniellMeasure_ringSimple_eq_top_of_eq_top (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    (hX : IsDaniellMeasurableFn (ringSimpleERealIntegral hR hμ) (erealIndicator univ))
    {E : Set X} (hE : E ∈ R) (hEtop : μ E = ⊤) :
    daniellMeasure (isExtendedVectorLattice_ringSimpleERealSet hR hμ)
      (isIIntegral_ringSimpleERealIntegral hR hμ) hX E = ⊤ := by
  let T₀ := ringSimpleERealSet R μ
  let I := ringSimpleERealIntegral hR hμ
  let hT₀ := isExtendedVectorLattice_ringSimpleERealSet hR hμ
  let hI := isIIntegral_ringSimpleERealIntegral hR hμ
  by_contra hntop
  have hlt : daniellMeasure hT₀ hI hX E < ⊤ := lt_top_iff_ne_top.mpr hntop
  have hE_int : erealIndicator E ∈ integrableClass I :=
    (erealIndicator_mem_integrableClass_iff_measure_lt_top hT₀ hI hX
      (subset_daniellMeasurableSets_ringSimple hR hμ hE)).mpr hlt
  set C : ℝ := daniellIntegral I ⟨erealIndicator E, hE_int⟩
  have hU_lt : upperIntegral I (erealIndicator E) < ((C + 1 : ℝ) : EReal) := by
    rw [← coe_daniellIntegral_eq_upperIntegral I ⟨erealIndicator E, hE_int⟩,
      EReal.coe_lt_coe_iff]
    linarith
  rw [upperIntegral_def, sInf_lt_iff] at hU_lt
  obtain ⟨_, ⟨φ, hφ_ge, rfl⟩, _⟩ := hU_lt
  let u := (mem_seqIncClass_iff.mp φ.2).choose
  have hu : TendstoInc (fun n ↦ (u n).1) φ.1 := (mem_seqIncClass_iff.mp φ.2).choose_spec
  let ψ : ℕ → X → EReal := fun n ↦ (u n).1 ⊓ erealIndicator E
  have hψ_inc : TendstoInc ψ (erealIndicator E) := by
    simpa [ψ, inf_eq_right.mpr hφ_ge] using hu.inf (tendstoInc_const (erealIndicator E))
  have hψ_mem : ∀ n, ψ n ∈ T₀ := fun n ↦
    inf_erealIndicator_mem_ringSimpleERealSet hR hμ hE (u n).2
  let En : ℕ → Set X := fun n ↦ {t ∈ E | (0 : EReal) < ψ n t}
  have hEn_sub : ∀ n, En n ⊆ E := fun n _ ht ↦ ht.1
  have hEn_mono : Monotone En := fun m n hmn t ht ↦
    ⟨ht.1, lt_of_lt_of_le ht.2 (hψ_inc.1 hmn t)⟩
  have hEn_R_fin : ∀ n, En n ∈ R ∧ μ (En n) < ⊤ := fun n ↦ by
    let fn : X → ℝ := fun t ↦ (ψ n t).toReal
    have hfn_mem : fn ∈ ringSimpleSpan R μ := toReal_comp_mem_ringSimpleSpan (hψ_mem n)
    have hfn_eq : realToERealFn fn = ψ n := realToERealFn_toReal_eq (hψ_mem n)
    obtain ⟨ln, bn, Bn, hBn_disj, hBn_mem, hfn_rep⟩ :=
      exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ hfn_mem
    let S : Finset ℕ := (Finset.range ln).filter fun k ↦ 0 < bn k
    have hEn_eq : En n = ⋃ k ∈ S, (Bn k ∩ E) := by
      ext t; simp only [En, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range,
        mem_inter_iff, S]
      constructor
      · rintro ⟨htE, hpos⟩
        have hfn_pos : 0 < fn t := EReal.coe_lt_coe_iff.mp (by
          simpa [show ((fn t : ℝ) : EReal) = ψ n t by rw [← realToERealFn_apply, hfn_eq]]
            using hpos)
        by_cases hB : ∃ k < ln, t ∈ Bn k
        · obtain ⟨k, hkl, htk⟩ := hB
          have hval : fn t = bn k := hfn_rep ▸ sum_disjoint_eval hBn_disj hkl htk
          exact ⟨k, ⟨hkl, hval ▸ hfn_pos⟩, htk, htE⟩
        · push Not at hB
          linarith [show fn t = 0 from hfn_rep ▸ sum_disjoint_eval_zero hB]
      · rintro ⟨k, ⟨hkl, hbk⟩, htk, htE⟩
        have hval : fn t = bn k := hfn_rep ▸ sum_disjoint_eval hBn_disj hkl htk
        refine ⟨htE, ?_⟩
        rw [← hfn_eq, realToERealFn_apply, hval]
        exact EReal.coe_pos.mpr hbk
    rw [hEn_eq]
    have hBi_mem : ∀ k ∈ S, Bn k ∩ E ∈ R ∧ μ (Bn k ∩ E) < ⊤ := fun k _ ↦
      let hkR := hR.inter_mem (hBn_mem k).1 hE
      ⟨hkR, (hμ.mono hR hkR (hBn_mem k).1 inter_subset_left).trans_lt (hBn_mem k).2⟩
    exact ⟨hR.biUnion_mem S fun k hk ↦ (hBi_mem k hk).1,
      (hμ.biUnion_le hR fun k hk ↦ (hBi_mem k hk).1).trans_lt
        (ENNReal.sum_lt_top.mpr fun k hk ↦ (hBi_mem k hk).2)⟩
  have hEn_union : (⋃ n, En n) = E := Set.Subset.antisymm (Set.iUnion_subset hEn_sub) fun t htE ↦
    let ⟨N, hN⟩ := eventually_atTop.mp ((by simpa [erealIndicator_of_mem htE] using hψ_inc.2 t :
      Tendsto (fun n ↦ ψ n t) atTop (𝓝 (1 : EReal))).eventually
      (isOpen_Ioi.mem_nhds (EReal.coe_lt_coe_iff.mpr zero_lt_one)))
    mem_iUnion.mpr ⟨N, htE, hN N le_rfl⟩
  let D := disjointed En
  have hD_mem : ∀ n, D n ∈ R := fun n ↦ hR.disjointed_mem (fun k ↦ (hEn_R_fin k).1) n
  have hD_disj : Pairwise (Disjoint on D) := disjoint_disjointed En
  have hD_union : (⋃ n, D n) = E := (iUnion_disjointed).trans hEn_union
  have hμE_tsum : μ E = ∑' n, μ (D n) :=
    hD_union ▸ hμ.iUnion hD_mem hD_disj (hD_union.symm ▸ hE)
  have hμEn_sum : ∀ N : ℕ, μ (En N) = ∑ k ∈ Finset.range (N + 1), μ (D k) := fun N ↦ by
    have hU : (⋃ k ∈ Finset.range (N + 1), D k) = En N := by
      rw [biUnion_range_succ_disjointed, hEn_mono.partialSups_eq]
    rw [← hU]
    exact hμ.biUnion hR (fun k _ ↦ hD_mem k) fun _ _ _ _ hij ↦ hD_disj hij
  have hμE_iSup : μ E = ⨆ N : ℕ, μ (En N) := by
    rw [hμE_tsum, ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)]
    exact iSup_congr fun N ↦ (hμEn_sum N).symm
  have hμEn_le : ∀ N : ℕ, μ (En N) ≤ ENNReal.ofReal C := fun N ↦ by
    have hEN_mem : erealIndicator (En N) ∈ T₀ := mem_ringSimpleERealSet_iff.mpr
      ⟨(En N).indicator 1, indicator_mem_ringSimpleSpan (hEn_R_fin N).1 (hEn_R_fin N).2,
        (erealIndicator_def (En N)).symm⟩
    have hEN_int : erealIndicator (En N) ∈ integrableClass I :=
      subset_integrableClass hT₀ hI hEN_mem
    have hI_eq : daniellIntegral I ⟨erealIndicator (En N), hEN_int⟩ = (μ (En N)).toReal := by
      have hsub : (⟨erealIndicator (En N), hEN_int⟩ : integrableClass I) =
          ⟨(⟨erealIndicator (En N), hEN_mem⟩ : T₀).1, subset_integrableClass hT₀ hI hEN_mem⟩ :=
        rfl
      rw [hsub, daniellIntegral_of_mem hT₀ hI ⟨erealIndicator (En N), hEN_mem⟩]
      exact ringSimpleERealIntegral_erealIndicator hR hμ (hEn_R_fin N).1 (hEn_R_fin N).2
    rw [← ENNReal.ofReal_toReal (hEn_R_fin N).2.ne]
    exact ENNReal.ofReal_le_ofReal
      (hI_eq ▸ daniellIntegral_mono (erealIndicator_mono (hEn_sub N)))
  exact ((hμE_iSup ▸ iSup_le hμEn_le).trans_lt ENNReal.ofReal_lt_top).ne hEtop

/-- For every `E ∈ R`, the induced Daniell measure agrees with the pre-measure `μ` on `E`. -/
theorem daniellMeasure_ringSimple_eq (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    (hX : IsDaniellMeasurableFn (ringSimpleERealIntegral hR hμ) (erealIndicator univ))
    {E : Set X} (hE : E ∈ R) :
    daniellMeasure (isExtendedVectorLattice_ringSimpleERealSet hR hμ)
      (isIIntegral_ringSimpleERealIntegral hR hμ) hX E = μ E := by
  let T₀ := ringSimpleERealSet R μ
  let I := ringSimpleERealIntegral hR hμ
  let hT₀ := isExtendedVectorLattice_ringSimpleERealSet hR hμ
  let hI := isIIntegral_ringSimpleERealIntegral hR hμ
  by_cases hfin : μ E < ⊤
  · have hE_mem : erealIndicator E ∈ T₀ := mem_ringSimpleERealSet_iff.mpr
      ⟨E.indicator 1, indicator_mem_ringSimpleSpan hE hfin, (erealIndicator_def E).symm⟩
    have hE_int : erealIndicator E ∈ integrableClass I := subset_integrableClass hT₀ hI hE_mem
    rw [daniellMeasure_apply_of_integrable hT₀ hI hX hE_int,
      show (⟨erealIndicator E, hE_int⟩ : integrableClass I) =
        ⟨(⟨erealIndicator E, hE_mem⟩ : T₀).1, subset_integrableClass hT₀ hI hE_mem⟩ from rfl,
      daniellIntegral_of_mem hT₀ hI ⟨erealIndicator E, hE_mem⟩,
      ringSimpleERealIntegral_erealIndicator hR hμ hE hfin, ENNReal.ofReal_toReal hfin.ne]
  · have htop : μ E = ⊤ := eq_top_iff.mpr (not_lt.mp hfin)
    rw [htop]
    exact daniellMeasure_ringSimple_eq_top_of_eq_top hR hμ hX hE htop

/-- The `σ`-algebra generated by `R` is contained in the Daniell `σ`-algebra associated to
`ringSimpleERealIntegral hR hμ`. -/
theorem generateFrom_le_daniellMeasurableSpace_ringSimple (hR : IsSetRing R)
    (hμ : IsPreMeasure R μ)
    (hX : IsDaniellMeasurableFn (ringSimpleERealIntegral hR hμ) (erealIndicator univ)) :
    MeasurableSpace.generateFrom R ≤
      daniellMeasurableSpace (isExtendedVectorLattice_ringSimpleERealSet hR hμ)
        (isIIntegral_ringSimpleERealIntegral hR hμ) hX :=
  MeasurableSpace.generateFrom_le fun _ hE ↦
    (measurableSet_daniellMeasurableSpace_iff _ _ _).mpr
      (subset_daniellMeasurableSets_ringSimple hR hμ hE)

/-- The Carathéodory extension measure on `MeasurableSpace.generateFrom R` obtained by trimming
the Daniell–Stone measure `daniellMeasure` of `ringSimpleERealIntegral hR hμ`. -/
def daniellCaratheodoryExtension (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    @Measure X (MeasurableSpace.generateFrom R) :=
  (daniellMeasure (isExtendedVectorLattice_ringSimpleERealSet hR hμ)
      (isIIntegral_ringSimpleERealIntegral hR hμ)
      (isDaniellMeasurableFn_univ_ringSimple hR hμ)).trim
    (generateFrom_le_daniellMeasurableSpace_ringSimple hR hμ
      (isDaniellMeasurableFn_univ_ringSimple hR hμ))

/-- Definitional unfolding of `daniellCaratheodoryExtension` as the trimmed Daniell measure. -/
theorem daniellCaratheodoryExtension_def (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    daniellCaratheodoryExtension hR hμ =
      (daniellMeasure (isExtendedVectorLattice_ringSimpleERealSet hR hμ)
          (isIIntegral_ringSimpleERealIntegral hR hμ)
          (isDaniellMeasurableFn_univ_ringSimple hR hμ)).trim
        (generateFrom_le_daniellMeasurableSpace_ringSimple hR hμ
          (isDaniellMeasurableFn_univ_ringSimple hR hμ)) := by rfl

@[simp] theorem daniellCaratheodoryExtension_apply_of_mem (hR : IsSetRing R)
    (hμ : IsPreMeasure R μ) {E : Set X} (hE : E ∈ R) :
    daniellCaratheodoryExtension hR hμ E = μ E := by
  rw [daniellCaratheodoryExtension_def, trim_measurableSet_eq
      (generateFrom_le_daniellMeasurableSpace_ringSimple hR hμ
        (isDaniellMeasurableFn_univ_ringSimple hR hμ))
      (MeasurableSpace.measurableSet_generateFrom hE)]
  exact daniellMeasure_ringSimple_eq hR hμ (isDaniellMeasurableFn_univ_ringSimple hR hμ) hE

/-- Carathéodory's Extension Theorem via the Daniell–Stone theorem: every pre-measure `μ` on a
set ring `R` extends to a measure on `MeasurableSpace.generateFrom R`. -/
theorem caratheodory_extension_via_daniell_stone (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    ∃ μ' : @Measure X (MeasurableSpace.generateFrom R), ∀ E ∈ R, μ' E = μ E :=
  ⟨daniellCaratheodoryExtension hR hμ,
    fun _ hE ↦ daniellCaratheodoryExtension_apply_of_mem hR hμ hE⟩

/-- Under `σ`-finiteness of `μ` on `R`, the Daniell–Stone extension `daniellCaratheodoryExtension`
coincides with the outer-measure `caratheodoryExtension` on `MeasurableSpace.generateFrom R`. -/
theorem daniellCaratheodoryExtension_eq_caratheodoryExtension (hR : IsSetRing R)
    (hμ : IsPreMeasure R μ) (hσ : IsSigmaFinitePreMeasure R μ) :
    daniellCaratheodoryExtension hR hμ = caratheodoryExtension hR hμ :=
  caratheodory_extension_unique hR hσ _ _
    (fun _ hE ↦ daniellCaratheodoryExtension_apply_of_mem hR hμ hE)
    (fun _ hE ↦ caratheodoryExtension_apply_of_mem hR hμ hE)

end CaratheodoryDaniell
end Papers.arxiv_2211_14964
