module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Backhoff-Veraguas, Clara Unterberger,
   "On the specific relative entropy between martingale diffusions on the line",
   arXiv:2207.03312v2, https://arxiv.org/abs/2207.03312, DOI: https://doi.org/10.1214/23-ecp548.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import PaperLib.InformationTheory.KullbackLeibler.SubSigma

/-!
# Wiener Grid Filtration and Specific Relative Entropy on Path Space

This module sets up the canonical continuous path space, uniform time-grid filtrations, and
specific relative entropy functional for formalizing Backhoff-Veraguas and Unterberger's specific
relative entropy formula for one-dimensional martingale diffusions on `C(unitInterval, ℝ)`:

1. **Canonical Wiener path space and uniform grid σ-algebras**:
   - `Papers.«arxiv-2207.03312».coordProc`: coordinate process $X_t(\omega) = \omega(t)$ on
     `C(unitInterval, ℝ)`, together with the identification of the Borel σ-algebra with the
     cylindrical σ-algebra $\sigma(X_t : t \in [0, 1])$.
   - `Papers.«arxiv-2207.03312».gridTime`, `Papers.«arxiv-2207.03312».gridEval`,
     `Papers.«arxiv-2207.03312».droppedGridEval`, and `Papers.«arxiv-2207.03312».gridSigmaAlg`:
     uniform grid nodes $k/n$, finite-dimensional grid evaluations, dropped-initial-coordinate
     evaluations, and $\mathcal{F}^n = \sigma(X_{k/n} : k = 0, \dots, n) \le \mathcal{F}$.
2. **Grid relative entropy and specific relative entropy**:
   - `Papers.«arxiv-2207.03312».gridRelEntr`: $H(\mathbb{Q} \mid \mathbb{P})|_{\mathcal{F}^n}$
     defined as `klDiv` of trimmed measures on `gridSigmaAlg n`, with piecewise log-Radon–Nikodym
     and pushforward `gridEval n` characterizations.
   - `Papers.«arxiv-2207.03312».upperSpecificRelEntr`,
     `Papers.«arxiv-2207.03312».lowerSpecificRelEntr`,
     `Papers.«arxiv-2207.03312».HasSpecificRelEntr`,
     `Papers.«arxiv-2207.03312».specificRelEntrENNReal`, and
     `Papers.«arxiv-2207.03312».specificRelEntr`: $h^u$, $h^\ell$, existence, and
     $h(\mathbb{Q} \mid \mathbb{P})$, including squeeze convergence extraction lemmas.

## Main declarations

* `Papers.«arxiv-2207.03312».coordProc`, `Papers.«arxiv-2207.03312».gridTime`,
  `Papers.«arxiv-2207.03312».gridEval`, `Papers.«arxiv-2207.03312».droppedGridEval`,
  `Papers.«arxiv-2207.03312».gridSigmaAlg`,
  `Papers.«arxiv-2207.03312».borel_continuousMap_eq_iSup_comap_coordProc`.
* `Papers.«arxiv-2207.03312».gridRelEntr`, `Papers.«arxiv-2207.03312».gridRelEntr_eq_ite`,
  `Papers.«arxiv-2207.03312».gridRelEntr_eq_klDiv_map_gridEval`,
  `Papers.«arxiv-2207.03312».upperSpecificRelEntr`,
  `Papers.«arxiv-2207.03312».lowerSpecificRelEntr`,
  `Papers.«arxiv-2207.03312».HasSpecificRelEntr`,
  `Papers.«arxiv-2207.03312».specificRelEntrENNReal`,
  `Papers.«arxiv-2207.03312».specificRelEntr`,
  `Papers.«arxiv-2207.03312».hasSpecificRelEntr_and_eq_of_real_sandwich`.

## Source correspondence

* `arXiv:2207.03312v2` (`Preprint.tex`):
  * Section 1 setup (ll. 40–42): `coordProc`, `gridTime`, `gridSigmaAlg`,
    `borel_continuousMap_eq_iSup_comap_coordProc`.
  * Definition 1 (ll. 47–70): `gridRelEntr`, `gridRelEntr_eq_ite`, `upperSpecificRelEntr`,
    `lowerSpecificRelEntr`, `HasSpecificRelEntr`, `specificRelEntrENNReal`, `specificRelEntr`.
-/

public section

namespace Papers.arxiv_2207_03312

open InformationTheory Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Canonical Wiener space, coordinate process, and uniform grid σ-algebras -/

section WienerGrid

/-- Canonical coordinate process $X_t(\omega) = \omega(t)$ on `C(unitInterval, ℝ)`. -/
@[expose] def coordProc (t : unitInterval) (ω : C(unitInterval, ℝ)) : ℝ := ω t

/-- Definitional expansion of `coordProc`. -/
theorem coordProc_def (t : unitInterval) : coordProc t = fun ω : C(unitInterval, ℝ) ↦ ω t := rfl

/-- Pointwise evaluation of `coordProc`. -/
@[simp, grind =]
theorem coordProc_apply (t : unitInterval) (ω : C(unitInterval, ℝ)) :
    coordProc t ω = ω t := rfl

/-- Continuity of `coordProc t` on `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem continuous_coordProc (t : unitInterval) : Continuous (coordProc t) :=
  continuous_eval_const t

/-- Borel measurability of `coordProc t` on `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem measurable_coordProc (t : unitInterval) : Measurable (coordProc t) :=
  ContinuousMap.measurable_eval t

/-- The Borel σ-algebra on `C(unitInterval, ℝ)` equals the cylindrical σ-algebra generated by all
coordinate evaluations `coordProc t`. -/
theorem borel_continuousMap_eq_iSup_comap_coordProc :
    borel C(unitInterval, ℝ) =
      ⨆ t : unitInterval, (inferInstance : MeasurableSpace ℝ).comap (coordProc t) := by
  rw [ContinuousMap.borel_eq_iSup_comap_eval (X := unitInterval) (Y := ℝ)]
  simp_rw [BorelSpace.measurable_eq (α := ℝ)]
  rfl

/-- The canonical `MeasurableSpace` instance on `C(unitInterval, ℝ)` equals
$\sigma(X_t : t \in [0, 1])$. -/
theorem measurableSpace_continuousMap_eq_iSup_comap_coordProc :
    (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
      ⨆ t : unitInterval, (inferInstance : MeasurableSpace ℝ).comap (coordProc t) :=
  ContinuousMap.measurableSpace_eq_iSup_comap_eval

/-- Uniform grid point $k / n \in [0, 1]$ for `n : ℕ` and `k : Fin (n + 1)` (defaulting cleanly
to `0` when `n = 0`). -/
def gridTime (n : ℕ) (k : Fin (n + 1)) : unitInterval :=
  if n = 0 then 0
  else ⟨(k : ℝ) / n,
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)) (Nat.cast_nonneg _)⟩⟩

/-- Definitional expansion of `gridTime`. -/
theorem gridTime_def (n : ℕ) (k : Fin (n + 1)) :
    gridTime n k =
      if n = 0 then 0
      else ⟨(k : ℝ) / n,
        ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)) (Nat.cast_nonneg _)⟩⟩ := by
  rfl

/-- At `n = 0`, `gridTime 0 k = 0`. -/
@[simp]
theorem gridTime_zero (k : Fin 1) : gridTime 0 k = 0 := by
  simp [gridTime]

/-- Real value of `gridTime n k` for `n ≠ 0`: `(gridTime n k : ℝ) = k / n`. -/
theorem gridTime_coe_of_ne_zero {n : ℕ} (hn : n ≠ 0) (k : Fin (n + 1)) :
    ((gridTime n k : unitInterval) : ℝ) = (k : ℝ) / n := by
  simp [gridTime, hn]

/-- At index `k = 0`, `gridTime n 0 = 0`. -/
@[simp]
theorem gridTime_apply_zero (n : ℕ) : gridTime n 0 = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · ext; simp [gridTime, hn]

/-- At the last index `Fin.last n`, `gridTime n (Fin.last n) = 1` whenever `0 < n`. -/
theorem gridTime_apply_last {n : ℕ} (hn : 0 < n) : gridTime n (Fin.last n) = 1 := by
  ext
  rw [gridTime_coe_of_ne_zero hn.ne']
  simp [hn.ne']

/-- Nonnegative real value of `gridTime n k` for `n ≠ 0`. -/
theorem gridTime_nnreal_of_ne_zero {n : ℕ} (hn : n ≠ 0) (k : Fin (n + 1)) :
    (⟨(gridTime n k : ℝ), (gridTime n k).2.1⟩ : ℝ≥0) = (k : ℝ≥0) / (n : ℝ≥0) := by
  ext
  simp [gridTime_coe_of_ne_zero hn]

/-- `gridTime n` is monotone in the grid index `k : Fin (n + 1)`. -/
theorem monotone_gridTime (n : ℕ) : Monotone (gridTime n) := by
  intro a b hab
  by_cases hn : n = 0
  · subst hn; simp
  · rw [← Subtype.coe_le_coe, gridTime_coe_of_ne_zero hn, gridTime_coe_of_ne_zero hn]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg _)

/-- `gridTime n` is strictly monotone in `k : Fin (n + 1)` when `0 < n`. -/
theorem strictMono_gridTime {n : ℕ} (hn : 0 < n) : StrictMono (gridTime n) := by
  intro a b hab
  rw [← Subtype.coe_lt_coe, gridTime_coe_of_ne_zero hn.ne', gridTime_coe_of_ne_zero hn.ne']
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (Nat.cast_pos.mpr hn)

/-- Finite-dimensional path evaluation $(X_{0/n}(\omega), X_{1/n}(\omega), \dots, X_{n/n}(\omega))$
on `C(unitInterval, ℝ)`. -/
@[expose] def gridEval (n : ℕ) (ω : C(unitInterval, ℝ)) (k : Fin (n + 1)) : ℝ :=
  ω (gridTime n k)

/-- Definitional expansion of `gridEval`. -/
theorem gridEval_def (n : ℕ) (ω : C(unitInterval, ℝ)) :
    gridEval n ω = fun k : Fin (n + 1) ↦ ω (gridTime n k) := rfl

/-- Pointwise evaluation of `gridEval`. -/
@[simp, grind =]
theorem gridEval_apply (n : ℕ) (ω : C(unitInterval, ℝ)) (k : Fin (n + 1)) :
    gridEval n ω k = ω (gridTime n k) := rfl

/-- Continuity of `gridEval n`. -/
@[fun_prop]
theorem continuous_gridEval (n : ℕ) : Continuous (gridEval n) :=
  continuous_pi fun k ↦ continuous_eval_const (gridTime n k)

/-- Borel measurability of `gridEval n`. -/
@[fun_prop]
theorem measurable_gridEval (n : ℕ) : Measurable (gridEval n) :=
  (continuous_gridEval n).measurable

/-- Dropped-initial-coordinate evaluation $(X_{1/n}(\omega), \dots, X_{n/n}(\omega)) \in
\mathbb{R}^n$ on `C(unitInterval, ℝ)`. -/
@[expose] def droppedGridEval (n : ℕ) (ω : C(unitInterval, ℝ)) (k : Fin n) : ℝ :=
  ω (gridTime n k.succ)

/-- Definitional expansion of `droppedGridEval`. -/
theorem droppedGridEval_def (n : ℕ) (ω : C(unitInterval, ℝ)) :
    droppedGridEval n ω = fun k : Fin n ↦ ω (gridTime n k.succ) := rfl

/-- Pointwise evaluation of `droppedGridEval`. -/
@[simp, grind =]
theorem droppedGridEval_apply (n : ℕ) (ω : C(unitInterval, ℝ)) (k : Fin n) :
    droppedGridEval n ω k = ω (gridTime n k.succ) := rfl

/-- Continuity of `droppedGridEval n`. -/
@[fun_prop]
theorem continuous_droppedGridEval (n : ℕ) : Continuous (droppedGridEval n) :=
  continuous_pi fun k ↦ continuous_eval_const (gridTime n k.succ)

/-- Borel measurability of `droppedGridEval n`. -/
@[fun_prop]
theorem measurable_droppedGridEval (n : ℕ) : Measurable (droppedGridEval n) :=
  (continuous_droppedGridEval n).measurable

/-- Uniform grid σ-algebra $\mathcal{F}^n = \sigma(X_{k/n} : k = 0, \dots, n)$ on
`C(unitInterval, ℝ)`. -/
@[instance_reducible] def gridSigmaAlg (n : ℕ) : MeasurableSpace C(unitInterval, ℝ) :=
  ⨆ k : Fin (n + 1), (inferInstance : MeasurableSpace ℝ).comap (coordProc (gridTime n k))

/-- Definitional expansion of `gridSigmaAlg`. -/
theorem gridSigmaAlg_def (n : ℕ) :
    gridSigmaAlg n =
      ⨆ k : Fin (n + 1), (inferInstance : MeasurableSpace ℝ).comap (coordProc (gridTime n k)) := by
  rfl

/-- `gridSigmaAlg n` equals the pullback of the product Borel σ-algebra on `Fin (n + 1) → ℝ`
under `gridEval n`. -/
theorem gridSigmaAlg_eq_comap_gridEval (n : ℕ) :
    gridSigmaAlg n =
      (inferInstance : MeasurableSpace (Fin (n + 1) → ℝ)).comap (gridEval n) := by
  rw [gridSigmaAlg_def, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_congr fun k ↦ ?_
  rw [MeasurableSpace.comap_comp]
  rfl

/-- `gridSigmaAlg n` is a sub-σ-algebra of the ambient Borel σ-algebra on `C(unitInterval, ℝ)`. -/
theorem gridSigmaAlg_le (n : ℕ) :
    gridSigmaAlg n ≤ (inferInstance : MeasurableSpace C(unitInterval, ℝ)) := by
  rw [gridSigmaAlg_eq_comap_gridEval]
  exact (measurable_gridEval n).comap_le

/-- At `n = 0`, `gridSigmaAlg 0` is generated by `coordProc 0`. -/
theorem gridSigmaAlg_zero :
    gridSigmaAlg 0 = (inferInstance : MeasurableSpace ℝ).comap (coordProc 0) := by
  rw [gridSigmaAlg_def]
  simp only [gridTime_zero, iSup_const]

/-- `coordProc (gridTime n k)` is measurable with respect to `gridSigmaAlg n`. -/
theorem measurable_coordProc_gridTime (n : ℕ) (k : Fin (n + 1)) :
    @Measurable C(unitInterval, ℝ) ℝ (gridSigmaAlg n) _ (coordProc (gridTime n k)) :=
  Measurable.of_comap_le (le_iSup (fun j : Fin (n + 1) ↦
    (inferInstance : MeasurableSpace ℝ).comap (coordProc (gridTime n j))) k)

/-- `gridEval n` is measurable with respect to `gridSigmaAlg n`. -/
theorem measurable_gridEval_gridSigmaAlg (n : ℕ) :
    @Measurable C(unitInterval, ℝ) (Fin (n + 1) → ℝ) (gridSigmaAlg n) _ (gridEval n) := by
  rw [gridSigmaAlg_eq_comap_gridEval]
  exact comap_measurable (gridEval n)

end WienerGrid

/-! ### 2. Grid relative entropy and specific relative entropy -/

section SpecificRelEntr

/-- Relative entropy of `Q` with respect to `P` restricted to the uniform grid σ-algebra
$\mathcal{F}^n$, i.e., $H(\mathbb{Q} \mid \mathbb{P})|_{\mathcal{F}^n}$. -/
noncomputable def gridRelEntr (n : ℕ) (Q P : Measure C(unitInterval, ℝ)) : ℝ≥0∞ :=
  klDiv (Q.trim (gridSigmaAlg_le n)) (P.trim (gridSigmaAlg_le n))

/-- Definitional expansion of `gridRelEntr`. -/
theorem gridRelEntr_def (n : ℕ) (Q P : Measure C(unitInterval, ℝ)) :
    gridRelEntr n Q P = klDiv (Q.trim (gridSigmaAlg_le n)) (P.trim (gridSigmaAlg_le n)) := by
  rfl

/-- Self grid relative entropy vanishes for finite measures. -/
@[simp]
theorem gridRelEntr_self (n : ℕ) (P : Measure C(unitInterval, ℝ)) [IsFiniteMeasure P] :
    gridRelEntr n P P = 0 := by
  have : SigmaFinite (P.trim (gridSigmaAlg_le n)) := inferInstance
  exact klDiv_self (P.trim (gridSigmaAlg_le n))

private lemma trim_gridSigmaAlg_univ (n : ℕ) (Q : Measure C(unitInterval, ℝ))
    [IsProbabilityMeasure Q] : (Q.trim (gridSigmaAlg_le n)) univ = 1 := by
  rw [trim_measurableSet_eq (gridSigmaAlg_le n) (@MeasurableSet.univ _ (gridSigmaAlg n)),
    measure_univ]

private lemma klDiv_trim_eq_of_eq {α : Type*} {m₁ m₂ m₀ : MeasurableSpace α} (h : m₁ = m₂)
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) (ν μ : @Measure α m₀) :
    klDiv (ν.trim hm₁) (μ.trim hm₁) = klDiv (ν.trim hm₂) (μ.trim hm₂) := by
  subst h; rfl

/-- Explicit Radon–Nikodym integral formula for `gridRelEntr n Q P` on probability measures when
the trimmed measures satisfy absolute continuity and log-likelihood integrability. -/
theorem gridRelEntr_of_ac_of_integrable {n : ℕ} {Q P : Measure C(unitInterval, ℝ)}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hac : Q.trim (gridSigmaAlg_le n) ≪ P.trim (gridSigmaAlg_le n))
    (hint : Integrable (llr (Q.trim (gridSigmaAlg_le n)) (P.trim (gridSigmaAlg_le n)))
      (Q.trim (gridSigmaAlg_le n))) :
    gridRelEntr n Q P =
      ENNReal.ofReal (∫ ω, llr (Q.trim (gridSigmaAlg_le n)) (P.trim (gridSigmaAlg_le n)) ω
        ∂(Q.trim (gridSigmaAlg_le n))) := by
  have hQr : (Q.trim (gridSigmaAlg_le n)).real univ = 1 := by
    simp [Measure.real, trim_gridSigmaAlg_univ]
  have hPr : (P.trim (gridSigmaAlg_le n)).real univ = 1 := by
    simp [Measure.real, trim_gridSigmaAlg_univ]
  rw [gridRelEntr_def, klDiv_of_ac_of_integrable hac hint, hQr, hPr, add_sub_cancel_right]

/-- Piecewise Radon–Nikodym characterization of `gridRelEntr n Q P` for probability measures
`Q` and `P`. -/
theorem gridRelEntr_eq_ite (n : ℕ) (Q P : Measure C(unitInterval, ℝ))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    [Decidable (Q.trim (gridSigmaAlg_le n) ≪ P.trim (gridSigmaAlg_le n) ∧
      Integrable (llr (Q.trim (gridSigmaAlg_le n)) (P.trim (gridSigmaAlg_le n)))
        (Q.trim (gridSigmaAlg_le n)))] :
    gridRelEntr n Q P =
      if Q.trim (gridSigmaAlg_le n) ≪ P.trim (gridSigmaAlg_le n) ∧
          Integrable (llr (Q.trim (gridSigmaAlg_le n)) (P.trim (gridSigmaAlg_le n)))
            (Q.trim (gridSigmaAlg_le n))
      then ENNReal.ofReal
        (∫ ω, llr (Q.trim (gridSigmaAlg_le n)) (P.trim (gridSigmaAlg_le n)) ω
          ∂(Q.trim (gridSigmaAlg_le n)))
      else ⊤ := by
  split_ifs with h
  · exact gridRelEntr_of_ac_of_integrable h.1 h.2
  · rw [gridRelEntr_def]
    exact klDiv_eq_top_iff.mpr fun hac hint ↦ h ⟨hac, hint⟩

/-- `gridRelEntr n Q P` equals the relative entropy of the `gridEval n` pushforward laws on
$\mathbb{R}^{n+1}$ for finite measures `Q` and `P`. -/
theorem gridRelEntr_eq_klDiv_map_gridEval (n : ℕ) (Q P : Measure C(unitInterval, ℝ))
    [IsFiniteMeasure Q] [IsFiniteMeasure P] :
    gridRelEntr n Q P = klDiv (Q.map (gridEval n)) (P.map (gridEval n)) := by
  rw [gridRelEntr_def, klDiv_map_eq_klDiv_trim_comap Q P (measurable_gridEval n)]
  exact klDiv_trim_eq_of_eq (gridSigmaAlg_eq_comap_gridEval n) (gridSigmaAlg_le n)
    (measurable_gridEval n).comap_le Q P

/-- Real-valued integral formula for `gridRelEntr n Q P` when `Q` and `P` are probability measures
whose `gridRelEntr n Q P` is finite (equivalently, `Q|_{F^n} ≪ P|_{F^n}` with `llr ∈ L¹`). -/
theorem toReal_gridRelEntr_of_ne_top {n : ℕ} {Q P : Measure C(unitInterval, ℝ)}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (hfin : gridRelEntr n Q P ≠ ⊤) :
    (gridRelEntr n Q P).toReal =
      ∫ ω, llr (Q.trim (gridSigmaAlg_le n)) (P.trim (gridSigmaAlg_le n)) ω
        ∂(Q.trim (gridSigmaAlg_le n)) := by
  rw [gridRelEntr_def] at hfin ⊢
  obtain ⟨hac, -⟩ := klDiv_ne_top_iff.mp hfin
  have hQu := trim_gridSigmaAlg_univ n Q
  have hPu := trim_gridSigmaAlg_univ n P
  exact @toReal_klDiv_of_measure_eq _ (gridSigmaAlg n)
    (Q.trim (gridSigmaAlg_le n)) (P.trim (gridSigmaAlg_le n))
    ⟨by rw [hQu]; exact ENNReal.one_lt_top⟩ ⟨by rw [hPu]; exact ENNReal.one_lt_top⟩
    hac (hQu.trans hPu.symm)

/-- Upper specific relative entropy $h^u(\mathbb{Q} \mid \mathbb{P}) =
\limsup_{n \to \infty} \frac{1}{n} H(\mathbb{Q} \mid \mathbb{P})|_{\mathcal{F}^n}$ in
`ℝ≥0∞`. -/
noncomputable def upperSpecificRelEntr (Q P : Measure C(unitInterval, ℝ)) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ ↦ ((n : ℝ≥0∞)⁻¹) * gridRelEntr n Q P) Filter.atTop

/-- Definitional expansion of `upperSpecificRelEntr`. -/
theorem upperSpecificRelEntr_def (Q P : Measure C(unitInterval, ℝ)) :
    upperSpecificRelEntr Q P =
      Filter.limsup (fun n : ℕ ↦ ((n : ℝ≥0∞)⁻¹) * gridRelEntr n Q P) Filter.atTop := by
  rfl

/-- Lower specific relative entropy $h^\ell(\mathbb{Q} \mid \mathbb{P}) =
\liminf_{n \to \infty} \frac{1}{n} H(\mathbb{Q} \mid \mathbb{P})|_{\mathcal{F}^n}$ in
`ℝ≥0∞`. -/
noncomputable def lowerSpecificRelEntr (Q P : Measure C(unitInterval, ℝ)) : ℝ≥0∞ :=
  Filter.liminf (fun n : ℕ ↦ ((n : ℝ≥0∞)⁻¹) * gridRelEntr n Q P) Filter.atTop

/-- Definitional expansion of `lowerSpecificRelEntr`. -/
theorem lowerSpecificRelEntr_def (Q P : Measure C(unitInterval, ℝ)) :
    lowerSpecificRelEntr Q P =
      Filter.liminf (fun n : ℕ ↦ ((n : ℝ≥0∞)⁻¹) * gridRelEntr n Q P) Filter.atTop := by
  rfl

/-- Existence predicate $h^\ell(\mathbb{Q} \mid \mathbb{P}) = h^u(\mathbb{Q} \mid \mathbb{P})$
for the specific relative entropy. -/
def HasSpecificRelEntr (Q P : Measure C(unitInterval, ℝ)) : Prop :=
  lowerSpecificRelEntr Q P = upperSpecificRelEntr Q P

/-- Definitional expansion of `HasSpecificRelEntr`. -/
theorem hasSpecificRelEntr_def (Q P : Measure C(unitInterval, ℝ)) :
    HasSpecificRelEntr Q P = (lowerSpecificRelEntr Q P = upperSpecificRelEntr Q P) := by
  rfl

/-- Logical characterization of `HasSpecificRelEntr`. -/
@[simp, grind =]
theorem hasSpecificRelEntr_iff {Q P : Measure C(unitInterval, ℝ)} :
    HasSpecificRelEntr Q P ↔ lowerSpecificRelEntr Q P = upperSpecificRelEntr Q P := Iff.rfl

/-- Specific relative entropy $h(\mathbb{Q} \mid \mathbb{P})$ valued in `ℝ≥0∞` (coinciding with
both $h^\ell$ and $h^u$ whenever `HasSpecificRelEntr Q P` holds). -/
noncomputable def specificRelEntrENNReal (Q P : Measure C(unitInterval, ℝ)) : ℝ≥0∞ :=
  upperSpecificRelEntr Q P

/-- Definitional expansion of `specificRelEntrENNReal`. -/
theorem specificRelEntrENNReal_def (Q P : Measure C(unitInterval, ℝ)) :
    specificRelEntrENNReal Q P = upperSpecificRelEntr Q P := by
  rfl

/-- Real-valued specific relative entropy $h(\mathbb{Q} \mid \mathbb{P})$ (valid whenever
`HasSpecificRelEntr Q P` and `upperSpecificRelEntr Q P ≠ ⊤`). -/
noncomputable def specificRelEntr (Q P : Measure C(unitInterval, ℝ)) : ℝ :=
  (upperSpecificRelEntr Q P).toReal

/-- Definitional expansion of `specificRelEntr`. -/
theorem specificRelEntr_def (Q P : Measure C(unitInterval, ℝ)) :
    specificRelEntr Q P = (upperSpecificRelEntr Q P).toReal := by
  rfl

/-- Lower specific relative entropy always bounds upper specific relative entropy from below. -/
theorem lowerSpecificRelEntr_le_upperSpecificRelEntr (Q P : Measure C(unitInterval, ℝ)) :
    lowerSpecificRelEntr Q P ≤ upperSpecificRelEntr Q P :=
  Filter.liminf_le_limsup

/-- Self specific relative entropy vanishes in `ℝ≥0∞` for every finite measure `P`. -/
@[simp]
theorem specificRelEntrENNReal_self (P : Measure C(unitInterval, ℝ)) [IsFiniteMeasure P] :
    specificRelEntrENNReal P P = 0 := by
  rw [specificRelEntrENNReal_def, upperSpecificRelEntr_def]
  simp_rw [gridRelEntr_self, mul_zero, limsup_const]

/-- Self specific relative entropy predicate holds for every finite measure `P`. -/
theorem hasSpecificRelEntr_self (P : Measure C(unitInterval, ℝ)) [IsFiniteMeasure P] :
    HasSpecificRelEntr P P := by
  rw [hasSpecificRelEntr_iff, lowerSpecificRelEntr_def, upperSpecificRelEntr_def]
  simp_rw [gridRelEntr_self, mul_zero, liminf_const, limsup_const]

/-- Self real-valued specific relative entropy vanishes for every finite measure `P`. -/
@[simp]
theorem specificRelEntr_self (P : Measure C(unitInterval, ℝ)) [IsFiniteMeasure P] :
    specificRelEntr P P = 0 := by
  rw [specificRelEntr_def, ← specificRelEntrENNReal_def, specificRelEntrENNReal_self,
    ENNReal.toReal_zero]

/-- If the scaled grid relative entropies converge in `ℝ≥0∞` to `L`, then `HasSpecificRelEntr Q P`
holds and `specificRelEntrENNReal Q P = L`. -/
theorem hasSpecificRelEntr_of_tendsto_ennreal {Q P : Measure C(unitInterval, ℝ)} {L : ℝ≥0∞}
    (hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞)⁻¹) * gridRelEntr n Q P) atTop (𝓝 L)) :
    HasSpecificRelEntr Q P ∧ specificRelEntrENNReal Q P = L := by
  have hu : upperSpecificRelEntr Q P = L := hlim.limsup_eq
  have hl : lowerSpecificRelEntr Q P = L := hlim.liminf_eq
  exact ⟨hl.trans hu.symm, hu⟩

/-- Conversely, `HasSpecificRelEntr Q P` yields `ℝ≥0∞`-convergence of the scaled grid relative
entropies to `specificRelEntrENNReal Q P`. -/
theorem tendsto_specificRelEntrENNReal_of_hasSpecificRelEntr {Q P : Measure C(unitInterval, ℝ)}
    (h : HasSpecificRelEntr Q P) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞)⁻¹) * gridRelEntr n Q P) atTop
      (𝓝 (specificRelEntrENNReal Q P)) :=
  tendsto_of_liminf_eq_limsup h rfl

/-- Squeeze criterion on `ℝ≥0∞`: if the scaled grid relative entropies are eventually bounded
above and below by real sequences converging to `l` (with `0 ≤ l`), then
`HasSpecificRelEntr Q P`, `upperSpecificRelEntr Q P ≠ ⊤`, `specificRelEntrENNReal Q P =
ENNReal.ofReal l`, `specificRelEntr Q P = l`, and `(n : ℝ)⁻¹ * (gridRelEntr n Q P).toReal → l`. -/
theorem hasSpecificRelEntr_and_eq_of_real_sandwich {Q P : Measure C(unitInterval, ℝ)}
    {u v : ℕ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hlo : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (u n) ≤ ((n : ℝ≥0∞)⁻¹) * gridRelEntr n Q P)
    (hhi : ∀ᶠ n : ℕ in atTop, ((n : ℝ≥0∞)⁻¹) * gridRelEntr n Q P ≤ ENNReal.ofReal (v n))
    (hu : Tendsto u atTop (𝓝 l)) (hv : Tendsto v atTop (𝓝 l)) :
    HasSpecificRelEntr Q P ∧ upperSpecificRelEntr Q P ≠ ⊤ ∧
      specificRelEntrENNReal Q P = ENNReal.ofReal l ∧ specificRelEntr Q P = l ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (gridRelEntr n Q P).toReal) atTop (𝓝 l) := by
  have hu_e : Tendsto (fun n ↦ ENNReal.ofReal (u n)) atTop (𝓝 (ENNReal.ofReal l)) :=
    ENNReal.continuous_ofReal.tendsto l |>.comp hu
  have hv_e : Tendsto (fun n ↦ ENNReal.ofReal (v n)) atTop (𝓝 (ENNReal.ofReal l)) :=
    ENNReal.continuous_ofReal.tendsto l |>.comp hv
  have hlim_e : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞)⁻¹) * gridRelEntr n Q P) atTop
      (𝓝 (ENNReal.ofReal l)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hu_e hv_e hlo hhi
  obtain ⟨hhas, hspec⟩ := hasSpecificRelEntr_of_tendsto_ennreal hlim_e
  have hntop : upperSpecificRelEntr Q P ≠ ⊤ := by
    rw [← specificRelEntrENNReal_def, hspec]
    exact ENNReal.ofReal_ne_top
  have hreal : specificRelEntr Q P = l := by
    rw [specificRelEntr_def, ← specificRelEntrENNReal_def, hspec, ENNReal.toReal_ofReal hl]
  have hlim_r : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (gridRelEntr n Q P).toReal) atTop (𝓝 l) := by
    have htoReal : Tendsto (fun n : ℕ ↦ (((n : ℝ≥0∞)⁻¹) * gridRelEntr n Q P).toReal) atTop
        (𝓝 (ENNReal.ofReal l).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlim_e
    rw [ENNReal.toReal_ofReal hl] at htoReal
    refine htoReal.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
    simp [ENNReal.toReal_mul]
  exact ⟨hhas, hntop, hspec, hreal, hlim_r⟩

end SpecificRelEntr

end

end Papers.arxiv_2207_03312

end
