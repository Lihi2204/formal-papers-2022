module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Variational.ConcentrationCompactness
public import Papers.arxiv_2206_02174.Existence

/-!
# Section 5: Half-Plane Concentration-Compactness Lemma and Source Erratum Counterexample

Formalizes P.-L. Lions's concentration-compactness trichotomy on the open upper half-plane
`Π = PDE.upperHalfPlane` (`lemma_5_2_concentration_compactness`, Lemma `5.2` / `\label{lm4.2}`) and
its compiled-source discrepancy counterexample (`lemma52_uniform_all_k_counterexample`) for Section
5 (`\label{sect4}`) of Shanfa Lai, Guolin Qin, and Weicheng Zhan, *Existence and Stability of the
Lamb Dipoles for the Quasi-Geostrophic Shallow-Water Equations*
(`main.tex`, `arXiv:2206.02174v2`), proved under standard Lean
axioms:

1. **Half-plane concentration-compactness trichotomy** (`lemma_5_2_concentration_compactness`): for
   a sequence `ξ_n ≥ 0` a.e. in `L¹(Π)` with `∫_Π ξ_n → μ > 0`, a strictly increasing subsequence
   `φ` satisfies either `(i)` compactness around centers `y_k ∈ Π` (hence `y_k ∈ closure Π`), giving
   both the eventual interior bound `∫_{Π ∩ B_R(y_k)} ξ_{φ_k} ≥ μ - ε` (`∀ᶠ k in atTop`) and the
   uniform exterior tail bound `∫_{Π \ B_R(y_k)} ξ_{φ_k} ≤ ε` (`∀ k : ℕ`), `(ii)` vanishing, or
   `(iii)` diagonalized dichotomy with diverging support separation.
2. **Compiled-source counterexample to uniform-in-all-`k` interior compactness**
   (`lemma52_uniform_all_k_counterexample`): for every `μ > 0`, constructs a nonnegative sequence
   `ξ_n ∈ L¹(Π)` supported in a fixed ball inside `Π` with `∫_Π ξ_n = (1 - 1 / (n + 2)) μ → μ` that
   satisfies neither vanishing nor dichotomy along any subsequence, yet for every strictly
   increasing `φ` and every `y : ℕ → ℝ²` refutes the uniform `∀ k : ℕ` interior lower bound written
   in `main.tex` line 1099.

## Main declarations

* `Papers.«arxiv-2206.02174».lemma_5_2_concentration_compactness`: repaired Lemma `5.2` on `Π`.
* `Papers.«arxiv-2206.02174».lemma52_uniform_all_k_counterexample`: counterexample to the uniform
  `∀ n ≥ 1` interior lower bound in Lemma `5.2(i)` under `∫_Π ξ_n → μ`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`, Section 5 / `\label{sect4}`):
  - Lemma `5.2` (`\label{lm4.2}`, lines 1090–1115): `lemma_5_2_concentration_compactness`,
    `lemma52_uniform_all_k_counterexample`.

## Formalization notes

* Section 5, Lemma `5.2(i)` (`main.tex` lines 1093 and 1099, `arXiv:2206.02174v2`): when the masses
  `∫_Π ξ_n dx` approach `μ > 0` strictly from below rather than equaling `μ` identically (and note
  line 1093 also writes `\limsup_{n \to \infty} \int_\Pi \xi_n dx \to \mu` for `\lim_{n \to \infty}
  \int_\Pi \xi_n dx = \mu`), the interior tightness inequality
  `∫_{Π ∩ B_R(y_{n_k})} ξ_{n_k} dx ≥ μ - ε` holds eventually (`∀ᶠ k in atTop`) rather than for
  every index `k` (`∀ n ≥ 1`), whereas the complementary exterior bound
  `∫_{Π \ B_R(y_{n_k})} ξ_{n_k} dx ≤ ε` holds uniformly for all `k`. Disproved for `∀ k` by
  `lemma52_uniform_all_k_counterexample` and repaired in `lemma_5_2_concentration_compactness`;
  see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Repaired Half-Plane Concentration-Compactness Trichotomy (Lemma 5.2) -/

/-- Concentration-compactness trichotomy on `Π = upperHalfPlane` for integrable sequences
`ξ_n ≥ 0` a.e. on `Π` with `∫_Π ξ_n → μ > 0`: along a strictly increasing subsequence `φ`, one of
`(i)` compactness around centers `y_k ∈ Π` (eventual interior lower bound in `k` and uniform
exterior tail bound over all `k : ℕ`), `(ii)` vanishing, or `(iii)` diagonalized dichotomy holds. -/
theorem lemma_5_2_concentration_compactness
    {ξ : ℕ → E2 → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hInt : ∀ n, IntegrableOn (ξ n) PDE.upperHalfPlane volume)
    (hNonneg : ∀ n, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ξ n x)
    (hLim : Tendsto (fun n ↦ ∫ x in PDE.upperHalfPlane, ξ n x) atTop (𝓝 μ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ y : ℕ → E2, (∀ k, y k ∈ PDE.upperHalfPlane) ∧
        ∀ ε > 0, ∃ R > 0,
          (∀ᶠ k in atTop,
            μ - ε ≤ ∫ x in PDE.upperHalfPlane ∩ Metric.ball (y k) R, ξ (φ k) x) ∧
          (∀ k, ∫ x in PDE.upperHalfPlane \ Metric.ball (y k) R, ξ (φ k) x ≤ ε)) ∨
      (∀ R > 0,
        Tendsto (fun k ↦
          sSup ((fun y ↦ ∫ x in Metric.ball y R ∩ PDE.upperHalfPlane, ξ (φ k) x) ''
            PDE.upperHalfPlane))
          atTop (𝓝 0)) ∨
      (∃ α ∈ Ioo 0 μ, ∃ ξ₁ ξ₂ : ℕ → E2 → ℝ,
        (∀ k, IntegrableOn (ξ₁ k) PDE.upperHalfPlane volume ∧
          IntegrableOn (ξ₂ k) PDE.upperHalfPlane volume) ∧
        (∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane,
          0 ≤ ξ₁ k x ∧ 0 ≤ ξ₂ k x ∧ ξ₁ k x + ξ₂ k x ≤ ξ (φ k) x) ∧
        Tendsto (fun k ↦
          (∫ x in PDE.upperHalfPlane, |ξ (φ k) x - ξ₁ k x - ξ₂ k x|) +
            |α - ∫ x in PDE.upperHalfPlane, ξ₁ k x| +
            |μ - α - ∫ x in PDE.upperHalfPlane, ξ₂ k x|) atTop (𝓝 0) ∧
        ∃ d : ℕ → ℝ, Tendsto d atTop atTop ∧
          ∀ k, ∀ x ∈ Function.support (ξ₁ k), ∀ z ∈ Function.support (ξ₂ k),
            d k ≤ dist x z)) := by
  obtain ⟨φ₀, hφ₀, hcases⟩ :=
    MeasureTheory.lions_concentration_compactness_on PDE.measurableSet_upperHalfPlane
      hInt hNonneg hLim hμ
  rcases hcases with ⟨y, hyU, hy⟩ | hvan | ⟨α, hα, hdich⟩
  · refine ⟨φ₀, hφ₀, Or.inl ⟨y, hyU, fun ε hε ↦ ?_⟩⟩
    obtain ⟨R, hR, hcompl, hball⟩ := hy ε hε
    refine ⟨R, hR, hball, fun k ↦ ?_⟩
    rw [Set.sdiff_eq]
    exact hcompl k
  · refine ⟨φ₀, hφ₀, Or.inr (Or.inl fun R hR ↦ ?_)⟩
    have hcomm : (fun k ↦
        sSup ((fun y ↦ ∫ x in Metric.ball y R ∩ PDE.upperHalfPlane, ξ (φ₀ k) x) ''
          PDE.upperHalfPlane)) =
        fun k ↦ sSup ((fun y ↦ ∫ x in PDE.upperHalfPlane ∩ Metric.ball y R, ξ (φ₀ k) x) ''
          PDE.upperHalfPlane) := by
      ext k
      congr 1
      ext v
      simp only [Set.mem_image, Set.inter_comm]
    rw [hcomm]
    exact hvan R hR
  · obtain ⟨ψ, R₁, R₂, y, hψ, -, hR_ord, hdiff_top, -, hdom, htend₁, htend₂, htend₃, -⟩ :=
      MeasureTheory.exists_dichotomy_subseq_of_dichotomy_on PDE.measurableSet_upperHalfPlane hdich
    let φ : ℕ → ℕ := fun k ↦ φ₀ (ψ k)
    have hφ : StrictMono φ := hφ₀.comp hψ
    let ξ₁ : ℕ → E2 → ℝ := fun k ↦
      (PDE.upperHalfPlane ∩ Metric.ball (y k) (R₁ k)).indicator (ξ (φ k))
    let ξ₂ : ℕ → E2 → ℝ := fun k ↦
      (PDE.upperHalfPlane ∩ (Metric.ball (y k) (R₂ k))ᶜ).indicator (ξ (φ k))
    refine ⟨φ, hφ, Or.inr (Or.inr ⟨α, hα, ξ₁, ξ₂, ?_, ?_, ?_, ?_⟩)⟩
    · intro k
      exact ⟨(hInt (φ k)).indicator
          (PDE.measurableSet_upperHalfPlane.inter isOpen_ball.measurableSet),
        (hInt (φ k)).indicator
          (PDE.measurableSet_upperHalfPlane.inter isOpen_ball.measurableSet.compl)⟩
    · intro k
      filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hNonneg (φ k)] with
        x hxU hx0
      obtain ⟨h1_nn, h2_nn, h3_nn, -, -, -⟩ := hdom k x hxU hx0
      dsimp only [Pi.sub_apply] at h3_nn
      rw [Set.indicator_of_mem hxU] at h3_nn
      exact ⟨h1_nn, h2_nn, by dsimp only [ξ₁, ξ₂, φ]; linarith⟩
    · have hrem : Tendsto (fun k ↦
          ∫ x in PDE.upperHalfPlane, |ξ (φ k) x - ξ₁ k x - ξ₂ k x|) atTop (𝓝 0) := by
        refine htend₃.congr fun k ↦ ?_
        refine setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x hxU ↦ ?_
        dsimp only [ξ₁, ξ₂, φ, Pi.sub_apply]
        rw [Set.indicator_of_mem hxU]
      have hd1 : Tendsto (fun k ↦ |α - ∫ x in PDE.upperHalfPlane, ξ₁ k x|) atTop (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := α)).sub htend₁).abs
        rwa [sub_self, abs_zero] at h
      have hd2 : Tendsto (fun k ↦ |μ - α - ∫ x in PDE.upperHalfPlane, ξ₂ k x|) atTop (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := μ - α)).sub htend₂).abs
        rwa [sub_self, abs_zero] at h
      simpa using (hrem.add hd1).add hd2
    · refine ⟨fun k ↦ R₂ k - R₁ k, hdiff_top, fun k x hx z hz ↦ ?_⟩
      have hx_mem : x ∈ PDE.upperHalfPlane ∩ Metric.ball (y k) (R₁ k) :=
        Set.support_indicator_subset hx
      have hz_mem : z ∈ PDE.upperHalfPlane ∩ (Metric.ball (y k) (R₂ k))ᶜ :=
        Set.support_indicator_subset hz
      have hx_lt : dist x (y k) < R₁ k := Metric.mem_ball.mp hx_mem.2
      have hz_ge : R₂ k ≤ dist z (y k) := not_lt.mp (Metric.mem_ball.not.mp hz_mem.2)
      have htri : dist z (y k) ≤ dist x z + dist x (y k) := by
        simpa [dist_comm z x] using dist_triangle z x (y k)
      linarith

/-! ### 2. Counterexample to Uniform-in-All-`k` Compactness in Lemma 5.2(i) -/

/-- Counterexample to uniform-in-all-`k` interior mass tightness under converging total mass: for
every `μ > 0`, there exists a sequence of nonnegative integrable functions `ξ_n` on `Π` with
`∫_Π ξ_n = (1 - 1 / (n + 2)) μ → μ` such that neither vanishing nor dichotomy holds along any
subsequence, yet the uniform all-`k` bound `∀ k : ℕ, μ - ε ≤ ∫_{Π ∩ B_R(y_k)} ξ_{φ_k}` fails for
every strictly increasing `φ : ℕ → ℕ` and every center sequence `y : ℕ → ℝ²`. -/
theorem lemma52_uniform_all_k_counterexample {μ : ℝ} (hμ : 0 < μ) :
    ∃ ξ : ℕ → E2 → ℝ,
      (∀ n, IntegrableOn (ξ n) PDE.upperHalfPlane volume) ∧
      (∀ n x, 0 ≤ ξ n x) ∧
      (∀ n, ∫ x in PDE.upperHalfPlane, ξ n x = (1 - 1 / ((n : ℝ) + 2)) * μ) ∧
      Tendsto (fun n ↦ ∫ x in PDE.upperHalfPlane, ξ n x) atTop (𝓝 μ) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ →
        ¬ (∀ R > 0,
          Tendsto (fun k ↦
            sSup ((fun y ↦ ∫ x in Metric.ball y R ∩ PDE.upperHalfPlane, ξ (φ k) x) ''
              PDE.upperHalfPlane))
            atTop (𝓝 0))) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ →
        ¬ (∃ α ∈ Ioo 0 μ, ∃ ξ₁ ξ₂ : ℕ → E2 → ℝ,
          (∀ k, IntegrableOn (ξ₁ k) PDE.upperHalfPlane volume ∧
            IntegrableOn (ξ₂ k) PDE.upperHalfPlane volume) ∧
          (∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane,
            0 ≤ ξ₁ k x ∧ 0 ≤ ξ₂ k x ∧ ξ₁ k x + ξ₂ k x ≤ ξ (φ k) x) ∧
          Tendsto (fun k ↦
            (∫ x in PDE.upperHalfPlane, |ξ (φ k) x - ξ₁ k x - ξ₂ k x|) +
              |α - ∫ x in PDE.upperHalfPlane, ξ₁ k x| +
              |μ - α - ∫ x in PDE.upperHalfPlane, ξ₂ k x|) atTop (𝓝 0) ∧
          ∃ d : ℕ → ℝ, Tendsto d atTop atTop ∧
            ∀ k, ∀ x ∈ Function.support (ξ₁ k), ∀ z ∈ Function.support (ξ₂ k),
              d k ≤ dist x z)) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ y : ℕ → E2,
        ¬ (∀ ε > 0, ∃ R > 0, ∀ k : ℕ,
          μ - ε ≤ ∫ x in PDE.upperHalfPlane ∩ Metric.ball (y k) R, ξ (φ k) x)) := by
  let y₀ : E2 := !₂[0, 2]
  let S₀ : Set E2 := Metric.ball y₀ 1
  have hy₀_mem : y₀ ∈ PDE.upperHalfPlane := by
    rw [PDE.mem_upperHalfPlane_iff]
    change (0 : ℝ) < 2
    norm_num
  have hS₀_sub : S₀ ⊆ PDE.upperHalfPlane := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h1 : |x 1 - 2| ≤ ‖x - y₀‖ := by
      have hsq : |x 1 - 2| ^ 2 ≤ ‖x - y₀‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
        simp only [PiLp.sub_apply, y₀]
        change (x 1 - 2) ^ 2 ≤ (x 0 - 0) ^ 2 + (x 1 - 2) ^ 2
        nlinarith [sq_nonneg (x 0 - 0)]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hlt : |x 1 - 2| < 1 := h1.trans_lt hx
    rw [PDE.mem_upperHalfPlane_iff]
    linarith [(abs_lt.mp hlt).1]
  let v₀ : ℝ := (volume S₀).toReal
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos volume y₀ zero_lt_one).ne' measure_ball_lt_top.ne
  let c : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * μ / v₀
  let ξ : ℕ → E2 → ℝ := fun n ↦ c n • S₀.indicator 1
  have hfac_lb : ∀ n : ℕ, (1 / 2 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := fun n ↦ by
    have hle : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
      one_div_le_one_div_of_le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by
    have hf : 0 < 1 - 1 / ((n : ℝ) + 2) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hfac_lb n)
    dsimp only [c]
    positivity
  have hξ_nn : ∀ n x, 0 ≤ ξ n x := fun n x ↦
    mul_nonneg (hc_pos n).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hS₀_int : Integrable (S₀.indicator (1 : E2 → ℝ)) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
      isOpen_ball.measurableSet
  have hξ_int_whole : ∀ n, Integrable (ξ n) volume := fun n ↦ hS₀_int.smul (c n)
  have hξ_int : ∀ n, IntegrableOn (ξ n) PDE.upperHalfPlane volume := fun n ↦
    (hξ_int_whole n).integrableOn
  have hξ_S₀_eq : ∀ n, ∫ x in S₀, ξ n x = (1 - 1 / ((n : ℝ) + 2)) * μ := fun n ↦ by
    have hcongr : ∫ x in S₀, ξ n x = ∫ x in S₀, c n :=
      setIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦ by
        simp [ξ, hx]
    rw [hcongr, setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
    exact div_mul_cancel₀ _ hv₀_pos.ne'
  have hξ_mass : ∀ n, ∫ x in PDE.upperHalfPlane, ξ n x = (1 - 1 / ((n : ℝ) + 2)) * μ := fun n ↦ by
    have hind : PDE.upperHalfPlane.indicator (ξ n) = ξ n := by
      ext x
      by_cases hxS : x ∈ S₀
      · exact Set.indicator_of_mem (hS₀_sub hxS) (ξ n)
      · simp [ξ, hxS]
    have h1 : ∫ x in PDE.upperHalfPlane, ξ n x = ∫ x, ξ n x := by
      rw [← integral_indicator PDE.measurableSet_upperHalfPlane, hind]
    have h2 : ∫ x, ξ n x = ∫ x in S₀, ξ n x := by
      have hindS : S₀.indicator (ξ n) = ξ n := by
        ext x; by_cases hxS : x ∈ S₀ <;> simp [ξ, hxS]
      rw [← integral_indicator isOpen_ball.measurableSet, hindS]
    rw [h1, h2, hξ_S₀_eq]
  have hξ_lim : Tendsto (fun n ↦ ∫ x in PDE.upperHalfPlane, ξ n x) atTop (𝓝 μ) := by
    simp_rw [hξ_mass]
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      exact (tendsto_inv_atTop_zero.comp hden).congr fun n ↦ (one_div _).symm
    have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const μ
    rwa [sub_zero, one_mul] at hsub
  refine ⟨ξ, hξ_int, hξ_nn, hξ_mass, hξ_lim, ?_, ?_, ?_⟩
  · intro φ _ hvan
    have h1 := hvan 1 zero_lt_one
    have hlb : ∀ k : ℕ,
        μ / 2 ≤ sSup ((fun y ↦ ∫ x in Metric.ball y 1 ∩ PDE.upperHalfPlane, ξ (φ k) x) ''
          PDE.upperHalfPlane) := fun k ↦ by
      have hbdd : BddAbove ((fun y ↦ ∫ x in Metric.ball y 1 ∩ PDE.upperHalfPlane, ξ (φ k) x) ''
          PDE.upperHalfPlane) := by
        refine ⟨∫ x in PDE.upperHalfPlane, ξ (φ k) x, ?_⟩
        rintro _ ⟨y, -, rfl⟩
        exact setIntegral_mono_set (hξ_int (φ k))
          (Eventually.of_forall fun x ↦ hξ_nn (φ k) x)
          (Eventually.of_forall Set.inter_subset_right)
      have hmem : ∫ x in Metric.ball y₀ 1 ∩ PDE.upperHalfPlane, ξ (φ k) x ≤
          sSup ((fun y ↦ ∫ x in Metric.ball y 1 ∩ PDE.upperHalfPlane, ξ (φ k) x) ''
            PDE.upperHalfPlane) :=
        le_csSup hbdd ⟨y₀, hy₀_mem, rfl⟩
      have hinter_eq : Metric.ball y₀ 1 ∩ PDE.upperHalfPlane = S₀ :=
        Set.inter_eq_left.mpr hS₀_sub
      rw [hinter_eq, hξ_S₀_eq (φ k)] at hmem
      have hge : μ / 2 ≤ (1 - 1 / ((φ k : ℝ) + 2)) * μ := by
        nlinarith [hfac_lb (φ k)]
      exact hge.trans hmem
    linarith [ge_of_tendsto' h1 hlb]
  · rintro φ _ ⟨α, ⟨hα_pos, hα_lt⟩, ξ₁, ξ₂, h12_int, h12_dom, hsum_tend, d, hd_top, hd_sep⟩
    have hn1_nn : ∀ k, 0 ≤ ∫ x in PDE.upperHalfPlane, |ξ (φ k) x - ξ₁ k x - ξ₂ k x| :=
      fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    have ht1 : Tendsto (fun k ↦ |α - ∫ x in PDE.upperHalfPlane, ξ₁ k x|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
        (fun _ ↦ abs_nonneg _)
        (fun k ↦ by linarith [hn1_nn k, abs_nonneg (μ - α - ∫ x in PDE.upperHalfPlane, ξ₂ k x)])
    have ht2 : Tendsto (fun k ↦ |μ - α - ∫ x in PDE.upperHalfPlane, ξ₂ k x|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
        (fun _ ↦ abs_nonneg _)
        (fun k ↦ by linarith [hn1_nn k, abs_nonneg (α - ∫ x in PDE.upperHalfPlane, ξ₁ k x)])
    have hβ_pos : 0 < μ - α := sub_pos.mpr hα_lt
    obtain ⟨k, ⟨hk1, hk2⟩, hkd⟩ :=
      (((ht1.eventually (eventually_lt_nhds (half_pos hα_pos))).and
        (ht2.eventually (eventually_lt_nhds (half_pos hβ_pos)))).and
        (tendsto_atTop.mp hd_top 2)).exists
    have hS₀_eq_dom : ∀ {g : E2 → ℝ}, IntegrableOn g PDE.upperHalfPlane volume →
        (∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ g x ∧ g x ≤ ξ (φ k) x) →
        ∫ x in PDE.upperHalfPlane, g x = ∫ x in S₀, g x := fun {g} hg_int hg_dom ↦ by
      have hunion : S₀ ∪ (PDE.upperHalfPlane \ S₀) = PDE.upperHalfPlane :=
        Set.union_sdiff_cancel hS₀_sub
      rw [← hunion, setIntegral_union disjoint_sdiff_self_right
        (PDE.measurableSet_upperHalfPlane.diff isOpen_ball.measurableSet)
        (hg_int.mono_set hS₀_sub) (hg_int.mono_set Set.sdiff_subset)]
      have hzero : ∫ x in PDE.upperHalfPlane \ S₀, g x = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem
          (PDE.measurableSet_upperHalfPlane.diff isOpen_ball.measurableSet),
          ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hg_dom] with x hx hbd
        have hx0 : ξ (φ k) x = 0 := by simp [ξ, hx.2]
        exact le_antisymm (hbd.2.trans_eq hx0) hbd.1
      rw [hzero, add_zero]
    have hS₀_eq₁ : ∫ x in PDE.upperHalfPlane, ξ₁ k x = ∫ x in S₀, ξ₁ k x :=
      hS₀_eq_dom (h12_int k).1 ((h12_dom k).mono fun _ h ↦ ⟨h.1, by linarith [h.2.1, h.2.2]⟩)
    have hS₀_eq₂ : ∫ x in PDE.upperHalfPlane, ξ₂ k x = ∫ x in S₀, ξ₂ k x :=
      hS₀_eq_dom (h12_int k).2 ((h12_dom k).mono fun _ h ↦ ⟨h.2.1, by linarith [h.1, h.2.2]⟩)
    have hint1_pos : 0 < ∫ x in S₀, ξ₁ k x := by
      rw [← hS₀_eq₁]
      linarith [(abs_lt.mp hk1).2]
    have hint2_pos : 0 < ∫ x in S₀, ξ₂ k x := by
      rw [← hS₀_eq₂]
      linarith [(abs_lt.mp hk2).2]
    have hex1 : ∃ x ∈ S₀, ξ₁ k x ≠ 0 := by
      by_contra hall
      push Not at hall
      linarith [setIntegral_eq_zero_of_forall_eq_zero (μ := volume) hall]
    have hex2 : ∃ z ∈ S₀, ξ₂ k z ≠ 0 := by
      by_contra hall
      push Not at hall
      linarith [setIntegral_eq_zero_of_forall_eq_zero (μ := volume) hall]
    obtain ⟨x, hxS, hx_ne⟩ := hex1
    obtain ⟨z, hzS, hz_ne⟩ := hex2
    have hsep := hd_sep k x hx_ne z hz_ne
    have hx_lt : dist x y₀ < 1 := Metric.mem_ball.mp hxS
    have hz_lt : dist y₀ z < 1 := by rw [dist_comm]; exact Metric.mem_ball.mp hzS
    linarith [dist_triangle x y₀ z]
  · intro φ _ y hunif
    let ε : ℝ := μ / (2 * ((φ 0 : ℝ) + 2))
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    obtain ⟨R, -, hR⟩ := hunif ε hε_pos
    have h0 := hR 0
    have hub : ∫ x in PDE.upperHalfPlane ∩ Metric.ball (y 0) R, ξ (φ 0) x ≤
        (1 - 1 / ((φ 0 : ℝ) + 2)) * μ :=
      (setIntegral_mono_set (hξ_int (φ 0))
        (Eventually.of_forall fun x ↦ hξ_nn (φ 0) x)
        (Eventually.of_forall Set.inter_subset_left)).trans_eq (hξ_mass (φ 0))
    have hden_pos : 0 < (φ 0 : ℝ) + 2 := by positivity
    have hgap : (1 - 1 / ((φ 0 : ℝ) + 2)) * μ < μ - ε := by
      dsimp only [ε]
      have hpos_div : 0 < μ / ((φ 0 : ℝ) + 2) := div_pos hμ hden_pos
      have heq1 : (1 - 1 / ((φ 0 : ℝ) + 2)) * μ = μ - μ / ((φ 0 : ℝ) + 2) := by ring
      have heq2 : μ / (2 * ((φ 0 : ℝ) + 2)) = (μ / ((φ 0 : ℝ) + 2)) / 2 := by
        field_simp [hden_pos.ne']
      linarith
    linarith

end Papers.arxiv_2206_02174

end
