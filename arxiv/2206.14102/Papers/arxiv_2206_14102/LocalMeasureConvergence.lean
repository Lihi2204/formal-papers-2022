module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2206_14102.Preliminaries
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Local vs. Global Convergence in Measure and Bogachev's Typewriter Sequence

Formalization of the opening discussion of Section 4 (lines 636–662) of Sorin G. Gal and
Constantin P. Niculescu, *Korovkin type theorems for weakly nonlinear and monotone operators*
(`arXiv:2206.14102v1`).

## Main declarations

- `TendstoLocallyInMeasure`, `tendstoLocallyInMeasure_def`, `tendstoLocallyInMeasure_iff`,
  `tendstoInMeasure_real_iff`, `tendstoLocallyInMeasure_of_tendstoInMeasure`,
  `tendstoLocallyInMeasure_iff_tendstoInMeasure_of_isFiniteMeasure`,
  `tendstoLocallyInMeasure_of_tendsto_ae`, `tendstoInMeasure_of_tendsto_ae_finite`,
  `tendstoLocallyInMeasure_iff_subseq_ae_of_sigmaFinite`: local convergence in measure on
  finite-measure sets, equivalence with global convergence in measure for finite measures,
  implication from almost everywhere convergence, and the `σ`-finite subsequence a.e.-convergence
  characterization.
- `typewriterSeq`, `typewriterSeq_def`, `measurable_typewriterSeq`,
  `tendstoInMeasure_typewriterSeq`, `not_tendsto_typewriterSeq`: Bogachev's typewriter sequence
  on `[0, 1]` converging in Lebesgue measure to `0` while diverging at every point of `[0, 1]`.

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 4 (lines 636–662):
  local vs. global convergence in measure and Bogachev Example 2.2.4.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_14102

/-! ### 1. Local and Global Convergence in Measure -/

section LocalConvergenceInMeasure

variable {α : Type*} [MeasurableSpace α]

/-- A sequence of real-valued functions `f : ℕ → α → ℝ` *converges locally in `μ`-measure* to `g`
if for every measurable set `A` of finite measure (`μ A ≠ ⊤`) and every `ε > 0`,
`μ {x ∈ A | ε ≤ |f n x - g x|} → 0` as `n → ∞`. -/
def TendstoLocallyInMeasure (μ : Measure α) (f : ℕ → α → ℝ) (g : α → ℝ) : Prop :=
  ∀ A : Set α, MeasurableSet A → μ A ≠ ⊤ →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ {x ∈ A | ε ≤ |f n x - g x|}) atTop (𝓝 0)

/-- Definitional unfolding of `TendstoLocallyInMeasure`. -/
theorem tendstoLocallyInMeasure_def (μ : Measure α) (f : ℕ → α → ℝ) (g : α → ℝ) :
    TendstoLocallyInMeasure μ f g =
      ∀ A : Set α, MeasurableSet A → μ A ≠ ⊤ →
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ {x ∈ A | ε ≤ |f n x - g x|}) atTop (𝓝 0) :=
  rfl

/-- Logical characterization of `TendstoLocallyInMeasure`. -/
@[simp, grind =]
theorem tendstoLocallyInMeasure_iff {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ} :
    TendstoLocallyInMeasure μ f g ↔
      ∀ A : Set α, MeasurableSet A → μ A ≠ ⊤ →
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ {x ∈ A | ε ≤ |f n x - g x|}) atTop (𝓝 0) :=
  Iff.rfl

/-- Real-valued characterization of `TendstoInMeasure`. -/
theorem tendstoInMeasure_real_iff {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ} :
    TendstoInMeasure μ f atTop g ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ {x | ε ≤ |f n x - g x|}) atTop (𝓝 0) := by
  simp only [tendstoInMeasure_iff_norm, Real.norm_eq_abs]

private lemma tendstoInMeasure_restrict_iff {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    {A : Set α} (hA : MeasurableSet A) :
    TendstoInMeasure (μ.restrict A) f atTop g ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ {x ∈ A | ε ≤ |f n x - g x|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_real_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  have heq : ∀ n : ℕ, (μ.restrict A) {x | ε ≤ |f n x - g x|} = μ {x ∈ A | ε ≤ |f n x - g x|} :=
    fun n ↦ by rw [Measure.restrict_apply' hA]; congr 1; ext x; simp [and_comm]
  simp_rw [heq]

/-- Global convergence in measure implies local convergence in measure. -/
theorem tendstoLocallyInMeasure_of_tendstoInMeasure {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (h : TendstoInMeasure μ f atTop g) : TendstoLocallyInMeasure μ f g := by
  intro A _ _ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_real_iff.mp h ε hε) (fun _ ↦ bot_le) fun n ↦ measure_mono fun x hx ↦ hx.2

/-- On a finite measure space, local and global convergence in measure coincide. -/
theorem tendstoLocallyInMeasure_iff_tendstoInMeasure_of_isFiniteMeasure {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ} :
    TendstoLocallyInMeasure μ f g ↔ TendstoInMeasure μ f atTop g := by
  refine ⟨fun h ↦ tendstoInMeasure_real_iff.mpr fun ε hε ↦ ?_,
    tendstoLocallyInMeasure_of_tendstoInMeasure⟩
  simpa using h Set.univ MeasurableSet.univ (measure_ne_top μ Set.univ) ε hε

/-- Almost everywhere convergence of `AEStronglyMeasurable` functions implies local convergence in
measure. -/
theorem tendstoLocallyInMeasure_of_tendsto_ae {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    TendstoLocallyInMeasure μ f g := by
  intro A hA hAfin
  have : Fact (μ A < ∞) := ⟨lt_top_iff_ne_top.mpr hAfin⟩
  exact (tendstoInMeasure_restrict_iff hA).mp <|
    MeasureTheory.tendstoInMeasure_of_tendsto_ae (fun n ↦ (hf n).restrict) (ae_restrict_of_ae hfg)

/-- On a finite measure space, almost everywhere convergence of `AEStronglyMeasurable` functions
implies global convergence in measure. -/
theorem tendstoInMeasure_of_tendsto_ae_finite {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    TendstoInMeasure μ f atTop g :=
  MeasureTheory.tendstoInMeasure_of_tendsto_ae hf hfg

/-- On a `σ`-finite measure space, a sequence of `AEStronglyMeasurable` functions converges locally
in measure to `g` if and only if every subsequence has a further subsequence converging almost
everywhere to `g`. -/
theorem tendstoLocallyInMeasure_iff_subseq_ae_of_sigmaFinite {μ : Measure α} [SigmaFinite μ]
    {f : ℕ → α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ) {g : α → ℝ} :
    TendstoLocallyInMeasure μ f g ↔
      ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ns' : ℕ → ℕ, StrictMono ns' ∧
        ∀ᵐ x ∂μ, Tendsto (fun i ↦ f (ns (ns' i)) x) atTop (𝓝 (g x)) := by
  constructor
  · intro hloc ns hns
    have hstep : ∀ (k : ℕ) (φ : ℕ → ℕ), StrictMono φ →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∀ᵐ x ∂(μ.restrict (spanningSets μ k)),
            Tendsto (fun i ↦ f (φ (ψ i)) x) atTop (𝓝 (g x)) := fun k φ hφ ↦ by
      have hmeas := measurableSet_spanningSets μ k
      have htm : TendstoInMeasure (μ.restrict (spanningSets μ k)) f atTop g :=
        (tendstoInMeasure_restrict_iff hmeas).mpr
          (hloc _ hmeas (measure_spanningSets_lt_top μ k).ne)
      exact (htm.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    let recSeq : ℕ → {p : ℕ → ℕ // StrictMono p} := fun k ↦
      Nat.rec ⟨ns, hns⟩ (fun m prev ↦
        let ex := hstep m prev.1 prev.2
        ⟨prev.1 ∘ ex.choose, prev.2.comp ex.choose_spec.1⟩) k
    have hrec_ae : ∀ k : ℕ, ∀ᵐ x ∂(μ.restrict (spanningSets μ k)),
        Tendsto (fun i ↦ f ((recSeq (k + 1)).1 i) x) atTop (𝓝 (g x)) := fun k ↦
      (hstep k (recSeq k).1 (recSeq k).2).choose_spec.2
    have hrec_tail : ∀ k m : ℕ, k ≤ m → ∃ τ : ℕ → ℕ, StrictMono τ ∧
        (recSeq m).1 = (recSeq k).1 ∘ τ := by
      intro k m hkm
      induction m, hkm using Nat.le_induction with
      | base => exact ⟨id, strictMono_id, rfl⟩
      | succ m _ ih =>
        obtain ⟨τ, hτ, hτeq⟩ := ih
        let ex := hstep m (recSeq m).1 (recSeq m).2
        refine ⟨τ ∘ ex.choose, hτ.comp ex.choose_spec.1, ?_⟩
        funext i; exact congrFun hτeq (ex.choose i)
    have hrec_sub_ns : ∀ k : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (recSeq k).1 = ns ∘ τ := fun k ↦
      hrec_tail 0 k (Nat.zero_le k)
    let diagIdx : ℕ → ℕ := fun k ↦ (hrec_sub_ns (k + 1)).choose k
    have hdiag_eq : ∀ k : ℕ, ns (diagIdx k) = (recSeq (k + 1)).1 k := fun k ↦
      (congrFun (hrec_sub_ns (k + 1)).choose_spec.2 k).symm
    have hdiag_strict : StrictMono diagIdx := by
      refine strictMono_nat_of_lt_succ fun k ↦ hns.lt_iff_lt.mp ?_
      rw [hdiag_eq k, hdiag_eq (k + 1)]
      let ex := hstep (k + 1) (recSeq (k + 1)).1 (recSeq (k + 1)).2
      exact (recSeq (k + 1)).2
        (lt_of_lt_of_le (Nat.lt_succ_self k) (ex.choose_spec.1.id_le (k + 1)))
    refine ⟨diagIdx, hdiag_strict, ?_⟩
    have hae_each : ∀ k : ℕ, ∀ᵐ x ∂(μ.restrict (spanningSets μ k)),
        Tendsto (fun i ↦ f (ns (diagIdx i)) x) atTop (𝓝 (g x)) := fun k ↦ by
      filter_upwards [hrec_ae k] with x hx
      rw [← tendsto_add_atTop_iff_nat k]
      have hcomp : ∀ j : ℕ, ∃ m : ℕ, j ≤ m ∧
          f (ns (diagIdx (j + k))) x = f ((recSeq (k + 1)).1 m) x := fun j ↦ by
        obtain ⟨τ, hτ, hτeq⟩ := hrec_tail (k + 1) (j + k + 1) (by omega)
        refine ⟨τ (j + k), le_trans (Nat.le_add_right j k) (hτ.id_le (j + k)), ?_⟩
        rw [hdiag_eq (j + k), hτeq]; rfl
      choose idx hidx_le hidx_eq using hcomp
      exact (hx.comp (tendsto_atTop_mono hidx_le tendsto_id)).congr fun j ↦ (hidx_eq j).symm
    rw [ae_iff]
    have huniv : {x | ¬Tendsto (fun i ↦ f (ns (diagIdx i)) x) atTop (𝓝 (g x))} =
        ⋃ k : ℕ, {x | ¬Tendsto (fun i ↦ f (ns (diagIdx i)) x) atTop (𝓝 (g x))} ∩
          spanningSets μ k := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    rw [huniv]
    refine measure_iUnion_null fun k ↦ ?_
    have hk := hae_each k
    rw [ae_iff, Measure.restrict_apply' (measurableSet_spanningSets μ k)] at hk
    exact hk
  · intro hsub A hA hAfin
    have : Fact (μ A < ∞) := ⟨lt_top_iff_ne_top.mpr hAfin⟩
    rw [← tendstoInMeasure_restrict_iff hA,
      exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (hf n).restrict)]
    intro ns hns
    obtain ⟨ns', hns', hae⟩ := hsub ns hns
    exact ⟨ns', hns', ae_restrict_of_ae hae⟩

/-! #### Bogachev's Typewriter Sequence on `[0, 1]` -/

/-- Bogachev's typewriter sequence on `ℝ`: for `n = 0`, `typewriterSeq 0 = 0`; for `n ≥ 1`,
writing `k = Nat.log 2 n` and `j = n - 2 ^ k`, `typewriterSeq n` is the indicator function of
`[j / 2 ^ k, (j + 1) / 2 ^ k]`. -/
noncomputable def typewriterSeq (n : ℕ) : ℝ → ℝ :=
  if n = 0 then 0
  else
    let k := Nat.log 2 n
    let j := n - 2 ^ k
    (Set.Icc ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k)).indicator (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `typewriterSeq`. -/
theorem typewriterSeq_def (n : ℕ) :
    typewriterSeq n =
      if n = 0 then 0
      else
        let k := Nat.log 2 n
        let j := n - 2 ^ k
        (Set.Icc ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k)).indicator
          (fun _ ↦ (1 : ℝ)) :=
  rfl

/-- Every function in `typewriterSeq` is Borel measurable. -/
theorem measurable_typewriterSeq (n : ℕ) : Measurable (typewriterSeq n) := by
  rw [typewriterSeq_def]
  split_ifs
  · exact measurable_const
  · exact measurable_const.indicator measurableSet_Icc

/-- The typewriter sequence converges in Lebesgue measure on `[0, 1]` to `0`. -/
theorem tendstoInMeasure_typewriterSeq :
    TendstoInMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) typewriterSeq atTop 0 := by
  rw [tendstoInMeasure_real_iff]
  intro ε hε
  have hpow : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (2 : ℝ) ^ Nat.log 2 n)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ Nat.log 2 n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 ^ b, fun n hn ↦
        (Nat.le_log_iff_pow_le (by norm_num) (lt_of_lt_of_le (by positivity) hn).ne').mpr hn⟩
    have hgeom : Tendsto (fun k : ℕ ↦ 1 / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [one_div_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / (2 : ℝ)) (by norm_num) (by norm_num)
    have hcomp : Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ Nat.log 2 n) atTop (𝓝 0) := hgeom.comp hlog
    have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (2 : ℝ) ^ Nat.log 2 n))
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hcomp
    simpa only [ENNReal.ofReal_zero] using hof
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ bot_le) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    have hemp : {x : ℝ | ε ≤ |typewriterSeq 0 x - (0 : ℝ → ℝ) x|} = ∅ := by
      ext x; simp [typewriterSeq_def, not_le.mpr hε]
    rw [hemp, measure_empty]; exact bot_le
  · set k := Nat.log 2 n
    set j := n - 2 ^ k
    have hsub : {x : ℝ | ε ≤ |typewriterSeq n x - (0 : ℝ → ℝ) x|} ⊆
        Set.Icc ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k) := by
      intro x hx
      by_contra hnot
      have hval : typewriterSeq n x = 0 := by
        rw [typewriterSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
        exact Set.indicator_of_notMem hnot _
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, hval, abs_zero] at hx
      linarith
    calc
      (volume.restrict (Set.Icc (0 : ℝ) 1)) {x : ℝ | ε ≤ |typewriterSeq n x - (0 : ℝ → ℝ) x|}
          ≤ volume {x : ℝ | ε ≤ |typewriterSeq n x - (0 : ℝ → ℝ) x|} :=
        Measure.restrict_apply_le _ _
      _ ≤ volume (Set.Icc ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k)) :=
        measure_mono hsub
      _ = ENNReal.ofReal (1 / (2 : ℝ) ^ k) := by rw [Real.volume_Icc]; congr 1; ring

/-- The typewriter sequence fails to converge at every point `x ∈ [0, 1]`. -/
theorem not_tendsto_typewriterSeq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (L : ℝ) :
    ¬Tendsto (fun n ↦ typewriterSeq n x) atTop (𝓝 L) := by
  have hfreq1 : ∀ N : ℕ, ∃ n ≥ N, typewriterSeq n x = 1 := fun N ↦ by
    set k := max N 2
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    let j : ℕ := min (Nat.floor (x * (2 : ℝ) ^ k)) (2 ^ k - 1)
    have hj_lt : j < 2 ^ k := Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
      (Nat.sub_lt (by positivity) Nat.zero_lt_one)
    let n : ℕ := 2 ^ k + j
    have hn_ne : n ≠ 0 := by
      have h2pos : 0 < 2 ^ k := pow_pos (by norm_num : 0 < 2) k
      dsimp only [n]; omega
    have hlog : Nat.log 2 n = k := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hn_ne⟩)]
      refine ⟨Nat.le_add_right _ _, ?_⟩
      dsimp only [n]; rw [pow_succ, mul_two]; omega
    have hx_mem : x ∈ Set.Icc ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k) := by
      rw [Set.mem_Icc, div_le_iff₀ hpos, le_div_iff₀ hpos]
      by_cases hlt : Nat.floor (x * (2 : ℝ) ^ k) ≤ 2 ^ k - 1
      · have hj_eq : j = Nat.floor (x * (2 : ℝ) ^ k) := min_eq_left hlt
        rw [hj_eq]
        exact ⟨Nat.floor_le (mul_nonneg hx.1 hpos.le), (Nat.lt_floor_add_one _).le⟩
      · have hj_eq : j = 2 ^ k - 1 := min_eq_right (le_of_not_ge hlt)
        have hfl : 2 ^ k ≤ Nat.floor (x * (2 : ℝ) ^ k) := by omega
        have hge : ((2 ^ k : ℕ) : ℝ) ≤ x * (2 : ℝ) ^ k :=
          (Nat.cast_le.mpr hfl).trans (Nat.floor_le (mul_nonneg hx.1 hpos.le))
        have hx1 : x = 1 := le_antisymm hx.2 (by
          have h1 : (2 : ℝ) ^ k ≤ x * (2 : ℝ) ^ k := by simpa using hge
          nlinarith)
        rw [hj_eq, hx1, one_mul, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one]
        constructor <;> linarith
    refine ⟨n, le_trans (le_trans (le_max_left N 2) Nat.lt_two_pow_self.le) (Nat.le_add_right _ _),
      ?_⟩
    rw [typewriterSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn_ne]
    change (Set.Icc (((n - 2 ^ Nat.log 2 n : ℕ) : ℝ) / (2 : ℝ) ^ Nat.log 2 n)
      ((((n - 2 ^ Nat.log 2 n : ℕ) : ℝ) + 1) / (2 : ℝ) ^ Nat.log 2 n)).indicator
      (fun _ ↦ (1 : ℝ)) x = 1
    rw [hlog, show n - 2 ^ k = j from Nat.add_sub_cancel_left _ _, Set.indicator_of_mem hx_mem]
  have hfreq0 : ∀ N : ℕ, ∃ n ≥ N, typewriterSeq n x = 0 := fun N ↦ by
    set k := max N 2
    have h2k_ge : 4 ≤ 2 ^ k := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (le_max_right N 2)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    let j : ℕ := if x ≤ 1 / 2 then 2 ^ k - 1 else 0
    have hj_lt : j < 2 ^ k := by dsimp [j]; split_ifs <;> omega
    let n : ℕ := 2 ^ k + j
    have hn_ne : n ≠ 0 := by dsimp only [n]; omega
    have hlog : Nat.log 2 n = k := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hn_ne⟩)]
      refine ⟨Nat.le_add_right _ _, ?_⟩
      dsimp only [n]; rw [pow_succ, mul_two]; omega
    have hx_notMem : x ∉ Set.Icc ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k) := by
      intro hmem
      rw [Set.mem_Icc, div_le_iff₀ hpos, le_div_iff₀ hpos] at hmem
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2k_ge
      by_cases hxh : x ≤ 1 / 2
      · have hj_eq : j = 2 ^ k - 1 := ite_eq_left_iff.mpr fun h ↦ absurd hxh h
        rw [hj_eq, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one] at hmem
        nlinarith [hmem.1]
      · have hj_eq : j = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hxh
        rw [hj_eq, Nat.cast_zero, zero_add] at hmem
        push Not at hxh; nlinarith [hmem.2]
    refine ⟨n, le_trans (le_trans (le_max_left N 2) Nat.lt_two_pow_self.le) (Nat.le_add_right _ _),
      ?_⟩
    rw [typewriterSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn_ne]
    change (Set.Icc (((n - 2 ^ Nat.log 2 n : ℕ) : ℝ) / (2 : ℝ) ^ Nat.log 2 n)
      ((((n - 2 ^ Nat.log 2 n : ℕ) : ℝ) + 1) / (2 : ℝ) ^ Nat.log 2 n)).indicator
      (fun _ ↦ (1 : ℝ)) x = 0
    rw [hlog, show n - 2 ^ k = j from Nat.add_sub_cancel_left _ _,
      Set.indicator_of_notMem hx_notMem]
  intro ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (1 / 2) (by norm_num)
  obtain ⟨n₁, hn₁, hv₁⟩ := hfreq1 N
  obtain ⟨n₀, hn₀, hv₀⟩ := hfreq0 N
  have h1 := hN n₁ hn₁; rw [hv₁, Real.dist_eq] at h1
  have h0 := hN n₀ hn₀; rw [hv₀, Real.dist_eq] at h0
  have htri : (1 : ℝ) ≤ |1 - L| + |0 - L| := by
    have h := abs_sub (1 - L) (0 - L)
    rw [show (1 - L) - (0 - L) = (1 : ℝ) by ring, abs_one] at h
    exact h
  linarith

end LocalConvergenceInMeasure

end arxiv_2206_14102

end Papers
