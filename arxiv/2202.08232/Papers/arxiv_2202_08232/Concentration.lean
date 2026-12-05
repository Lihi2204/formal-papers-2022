module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfan Abedi, Salman Beigi, Leila Taghavi,
   "Quantum Lazy Training", arXiv:2202.08232, https://arxiv.org/abs/2202.08232, DOI:
   https://doi.org/10.22331/q-2023-04-27-989. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08232.LightCone
public import TauCeti.Probability.McDiarmid.Independent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Concentration of the Quantum Tangent Kernel

This module formalizes Lemma 1 (`lem:McDiarmid`), Theorem 1 (`thm:concentration`,
`eq:concentration-result`), and Remark 1 of Abedi, Beigi, and Taghavi, *Quantum Lazy Training*
(`arXiv:2202.08232`):

* `mcdiarmid_inequality` and `mcdiarmid_inequality_two_sided`: 1:1 recalls of McDiarmid's
  concentration inequality from `TauCeti.Probability.McDiarmid.Independent`.
* `GeometricallyLocalPQC.abs_tangentKernel_sub_le`: coordinate bounded-difference estimate
  `|K_Θ(x, x') - K_{Θ'}(x, x')| ≤ concentrationCoeff · c² / m` proved via the exact set of
  affected active triples `affectedTriples j₀` (`j₀ ∈ 𝒩_k ∪ 𝒩_{k'}`).
* `GeometricallyLocalPQC.theorem_concentration`: non-asymptotic two-sided concentration bound
  `P(|K_Θ(x, x') - E[K_Θ(x, x')]| ≥ ε) ≤ 2 exp(-2 m² ε² / (p · concentrationCoeff² · c⁴))`.
* `GeometricallyLocalPQC.theorem_concentration_exp` and
  `GeometricallyLocalPQC.remark_linear_params_concentration`: asymptotic `exp(-Ω(m² ε² / (p c⁴)))`
  form (`eq:concentration-result`) and exponential decay in `m` when `p = O(m)` (Remark 1).
-/

public section

namespace Papers.arxiv_2202_08232

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal RealInnerProductSpace

/-! ### Lemma 1: McDiarmid's Concentration Inequality (`lem:McDiarmid`) -/

/-- **Lemma 1 (`lem:McDiarmid`)**: McDiarmid's one-sided bounded-differences inequality for
independent random variables `X₁, …, X_n` taking values in `α`, recalled from
`TauCeti.Probability.McDiarmid.Independent`. -/
theorem mcdiarmid_inequality {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → α}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (f : (Fin n → α) → ℝ) (hf : Measurable f) (c : Fin n → ℝ≥0)
    (hbd : ∀ (i : Fin n) (x x' : Fin n → α),
      (∀ j, j ≠ i → x j = x' j) → |f x - f x'| ≤ c i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ f (fun i => X i ω) - ∫ ω', f (fun i => X i ω') ∂P} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i : Fin n, (c i : ℝ) ^ 2) :=
  hindep.measureReal_sub_integral_ge_le_of_bounded_differences hX f hf c hbd hε

/-- Two-sided McDiarmid concentration inequality, recalled from
`TauCeti.Probability.McDiarmid.Independent`. -/
theorem mcdiarmid_inequality_two_sided {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → α}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (f : (Fin n → α) → ℝ) (hf : Measurable f) (c : Fin n → ℝ≥0)
    (hbd : ∀ (i : Fin n) (x x' : Fin n → α),
      (∀ j, j ≠ i → x j = x' j) → |f x - f x'| ≤ c i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |f (fun i => X i ω) - ∫ ω', f (fun i => X i ω') ∂P|} ≤
      2 * Real.exp (-2 * ε ^ 2 / ∑ i : Fin n, (c i : ℝ) ^ 2) :=
  hindep.measureReal_abs_sub_integral_ge_le_of_bounded_differences hX f hf c hbd hε

/-! ### Theorem 1: Concentration of the Quantum Tangent Kernel (`thm:concentration`) -/

namespace GeometricallyLocalPQC

variable {m p : ℕ} {X : Type*} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
variable (C : GeometricallyLocalPQC m p X G)

/-- Explicit geometric-locality constant `16 · maxParamsPerSite · (maxDeg + 1)^(3 · coneRadius)`,
independent of the qubit count `m`, parameter count `p`, derivative bound `c`, and inputs. -/
def concentrationCoeff : ℕ :=
  16 * C.maxParamsPerSite * (C.maxDeg + 1) ^ (3 * C.coneRadius)

/-- Changing a coordinate `j₀ ∉ 𝒩_k` leaves `∂_j f_k(Θ, x)` unchanged. -/
theorem partialDeriv_localModelFn_eq_of_eq_off_notMem_lightCone {k : Fin m} {j j₀ : Fin p}
    (hj₀ : j₀ ∉ C.lightCone k) {Θ Θ' : EuclideanSpace ℝ (Fin p)}
    (heq : ∀ l : Fin p, l ≠ j₀ → Θ.ofLp l = Θ'.ofLp l) (x : X) :
    partialDeriv j (fun θ => C.localModelFn k θ x) Θ =
      partialDeriv j (fun θ => C.localModelFn k θ x) Θ' := by
  by_cases hjj₀ : j = j₀
  · subst hjj₀
    rw [C.partialDeriv_localModelFn_eq_zero_of_notMem_lightCone hj₀,
      C.partialDeriv_localModelFn_eq_zero_of_notMem_lightCone hj₀]
  · apply partialDeriv_congr_updateCoord (heq j hjj₀)
    intro s
    apply C.localModelFn_eq_of_eq_on_lightCone k x
    intro l hl
    have hlj₀ : l ≠ j₀ := fun h => hj₀ (h ▸ hl)
    by_cases hlj : l = j
    · subst hlj
      simp [updateCoord_ofLp_same]
    · simp [updateCoord_ofLp_ne, hlj, heq l hlj₀]

/-- Bounded-differences estimate for the quantum tangent kernel: modifying a single parameter
`θ_{j₀}` changes `K_Θ(x, x')` by at most `concentrationCoeff · c² / m`. -/
theorem abs_tangentKernel_sub_le (j₀ : Fin p) {Θ Θ' : EuclideanSpace ℝ (Fin p)}
    (heq : ∀ l : Fin p, l ≠ j₀ → Θ.ofLp l = Θ'.ofLp l) (x x' : X) :
    |tangentKernel C.modelFn Θ x x' - tangentKernel C.modelFn Θ' x x'| ≤
      (C.concentrationCoeff : ℝ) * C.derivBound ^ 2 / (m : ℝ) := by
  rw [C.tangentKernel_eq_sum_activeTriples Θ x x', C.tangentKernel_eq_sum_activeTriples Θ' x x',
    ← mul_sub, ← Finset.sum_sub_distrib]
  let T : Fin m × Fin m × Fin p → EuclideanSpace ℝ (Fin p) → ℝ :=
    fun t θ => partialDeriv t.2.2 (fun φ => C.localModelFn t.1 φ x) θ *
      partialDeriv t.2.2 (fun φ => C.localModelFn t.2.1 φ x') θ
  have hzero : ∀ t ∈ C.activeTriples, t ∉ C.affectedTriples j₀ → T t Θ - T t Θ' = 0 := by
    intro ⟨k, k', j⟩ ht hnot
    rw [C.mem_affectedTriples] at hnot
    have hnot' : ¬(j₀ ∈ C.lightCone k ∨ j₀ ∈ C.lightCone k') := fun h => hnot ⟨ht, h⟩
    rw [not_or] at hnot'
    have h1 := C.partialDeriv_localModelFn_eq_of_eq_off_notMem_lightCone hnot'.1 heq x (j := j)
    have h2 := C.partialDeriv_localModelFn_eq_of_eq_off_notMem_lightCone hnot'.2 heq x' (j := j)
    simp only [T, h1, h2, sub_self]
  have hrestrict :
      ∑ t ∈ C.activeTriples, (T t Θ - T t Θ') =
        ∑ t ∈ C.affectedTriples j₀, (T t Θ - T t Θ') := by
    symm
    exact Finset.sum_subset (C.affectedTriples_subset_activeTriples j₀) hzero
  change |(1 / (m : ℝ)) * ∑ t ∈ C.activeTriples, (T t Θ - T t Θ')| ≤ _
  rw [hrestrict, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))]
  have hTbound (t : Fin m × Fin m × Fin p) (θ : EuclideanSpace ℝ (Fin p)) :
      |T t θ| ≤ 4 * C.derivBound ^ 2 := by
    simp only [T, abs_mul]
    have h1 := C.abs_partialDeriv_localModelFn_le t.1 t.2.2 θ x
    have h2 := C.abs_partialDeriv_localModelFn_le t.2.1 t.2.2 θ x'
    have hc : 0 ≤ C.derivBound := le_of_lt C.derivBound_pos
    calc
      |partialDeriv t.2.2 (fun φ => C.localModelFn t.1 φ x) θ| *
          |partialDeriv t.2.2 (fun φ => C.localModelFn t.2.1 φ x') θ|
        ≤ (2 * C.derivBound) * (2 * C.derivBound) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 4 * C.derivBound ^ 2 := by ring
  have hdiff (t : Fin m × Fin m × Fin p) : |T t Θ - T t Θ'| ≤ 8 * C.derivBound ^ 2 := by
    calc
      |T t Θ - T t Θ'| ≤ |T t Θ| + |T t Θ'| := abs_sub _ _
      _ ≤ 4 * C.derivBound ^ 2 + 4 * C.derivBound ^ 2 := add_le_add (hTbound t Θ) (hTbound t Θ')
      _ = 8 * C.derivBound ^ 2 := by ring
  have hcard : ((C.affectedTriples j₀).card : ℝ) ≤
      (2 * C.maxParamsPerSite * (C.maxDeg + 1) ^ (3 * C.coneRadius) : ℕ) := by
    exact_mod_cast C.card_affectedTriples_le j₀
  calc
    (1 / (m : ℝ)) * |∑ t ∈ C.affectedTriples j₀, (T t Θ - T t Θ')|
      ≤ (1 / (m : ℝ)) * ∑ t ∈ C.affectedTriples j₀, |T t Θ - T t Θ'| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / (m : ℝ)) * ∑ _t ∈ C.affectedTriples j₀, (8 * C.derivBound ^ 2) := by
        gcongr with t _
        exact hdiff t
    _ = (1 / (m : ℝ)) * (((C.affectedTriples j₀).card : ℝ) * (8 * C.derivBound ^ 2)) := by
        simp [Finset.sum_const]
    _ ≤ (1 / (m : ℝ)) *
          (((2 * C.maxParamsPerSite * (C.maxDeg + 1) ^ (3 * C.coneRadius) : ℕ) : ℝ) *
            (8 * C.derivBound ^ 2)) := by
        gcongr
    _ = (C.concentrationCoeff : ℝ) * C.derivBound ^ 2 / (m : ℝ) := by
        unfold concentrationCoeff
        push_cast
        ring

/-- Continuity of `Θ ↦ K_Θ(x, x')` on `ℝ^p`. -/
theorem continuous_tangentKernel (x x' : X) :
    Continuous (fun Θ : EuclideanSpace ℝ (Fin p) => tangentKernel C.modelFn Θ x x') := by
  have heq : (fun Θ : EuclideanSpace ℝ (Fin p) => tangentKernel C.modelFn Θ x x') =
      fun Θ => ⟪gradient (fun θ => C.modelFn θ x) Θ, gradient (fun θ => C.modelFn θ x') Θ⟫ :=
    funext fun Θ => tangentKernel_eq_inner_gradient C.modelFn Θ x x'
  rw [heq]
  have h1 : Continuous (gradient fun θ => C.modelFn θ x) :=
    (C.contDiff_modelFn x).continuous_gradient (by decide)
  have h2 : Continuous (gradient fun θ => C.modelFn θ x') :=
    (C.contDiff_modelFn x').continuous_gradient (by decide)
  exact h1.inner h2

/-- Measurability of the tangent kernel as a function of coordinate tuples `Fin p → ℝ`. -/
theorem measurable_tangentKernel (x x' : X) :
    Measurable (fun v : Fin p → ℝ => tangentKernel C.modelFn (WithLp.toLp 2 v) x x') :=
  ((C.continuous_tangentKernel x x').comp (PiLp.continuous_toLp 2 (fun _ : Fin p => ℝ))).measurable

/-- **Theorem 1 (`thm:concentration`, non-asymptotic form from proof line 444)**:
When the circuit parameters `θ₁, …, θ_p` are chosen independently at random, the quantum tangent
kernel concentrates around its expectation with sub-Gaussian tail
`P(|K_Θ(x, x') - E[K_Θ(x, x')]| ≥ ε) ≤ 2 exp(-2 m² ε² / (p · concentrationCoeff² · c⁴))`. -/
theorem theorem_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin p → Ω → ℝ} (hindep : iIndepFun Θ P)
    (hmeas : ∀ j : Fin p, AEMeasurable (Θ j) P) (x x' : X) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |tangentKernel C.modelFn (WithLp.toLp 2 fun j => Θ j ω) x x' -
        ∫ ω', tangentKernel C.modelFn (WithLp.toLp 2 fun j => Θ j ω') x x' ∂P|} ≤
      2 * Real.exp (-(2 * (m : ℝ) ^ 2 * ε ^ 2) /
        ((p : ℝ) * (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4)) := by
  let f : (Fin p → ℝ) → ℝ := fun v => tangentKernel C.modelFn (WithLp.toLp 2 v) x x'
  let b : ℝ≥0 := ⟨(C.concentrationCoeff : ℝ) * C.derivBound ^ 2 / (m : ℝ), by positivity⟩
  have hbd : ∀ (j : Fin p) (v v' : Fin p → ℝ),
      (∀ l, l ≠ j → v l = v' l) → |f v - f v'| ≤ (b : ℝ) := by
    intro j v v' heq
    exact C.abs_tangentKernel_sub_le j heq x x'
  have hmc := mcdiarmid_inequality_two_sided hindep hmeas f (C.measurable_tangentKernel x x')
    (fun _ => b) hbd hε
  have hexp :
      -2 * ε ^ 2 / ∑ _j : Fin p, (b : ℝ) ^ 2 =
        -(2 * (m : ℝ) ^ 2 * ε ^ 2) /
          ((p : ℝ) * (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4) := by
    have hb : (b : ℝ) = (C.concentrationCoeff : ℝ) * C.derivBound ^ 2 / (m : ℝ) := rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hb]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      by_cases hp : p = 0
      · subst hp
        simp
      · have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
        by_cases hC : C.concentrationCoeff = 0
        · simp [hC]
        · have hCR : (C.concentrationCoeff : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC
          have hcR : C.derivBound ≠ 0 := ne_of_gt C.derivBound_pos
          field_simp
  rwa [hexp] at hmc

/-- **Theorem 1 (`thm:concentration`, asymptotic form `eq:concentration-result`)**:
Whenever the exponent scale `u := m² ε² / (p · concentrationCoeff² · c⁴)` satisfies `log 2 ≤ u`,
the prefactor `2` is absorbed into the exponent to give
`P(|K_Θ(x, x') - E[K_Θ(x, x')]| ≥ ε) ≤ exp(-m² ε² / (p · concentrationCoeff² · c⁴))`. -/
theorem theorem_concentration_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin p → Ω → ℝ} (hindep : iIndepFun Θ P)
    (hmeas : ∀ j : Fin p, AEMeasurable (Θ j) P) (x x' : X) {ε : ℝ} (hε : 0 ≤ ε)
    (hlarge : Real.log 2 ≤ (m : ℝ) ^ 2 * ε ^ 2 /
      ((p : ℝ) * (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4)) :
    P.real {ω | ε ≤ |tangentKernel C.modelFn (WithLp.toLp 2 fun j => Θ j ω) x x' -
        ∫ ω', tangentKernel C.modelFn (WithLp.toLp 2 fun j => Θ j ω') x x' ∂P|} ≤
      Real.exp (-((m : ℝ) ^ 2 * ε ^ 2 /
        ((p : ℝ) * (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4))) := by
  have h1 := C.theorem_concentration hindep hmeas x x' hε
  set u : ℝ := (m : ℝ) ^ 2 * ε ^ 2 /
    ((p : ℝ) * (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4)
  have h2 : -(2 * (m : ℝ) ^ 2 * ε ^ 2) /
      ((p : ℝ) * (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4) = -(2 * u) := by
    simp only [u]
    ring
  rw [h2] at h1
  refine h1.trans ?_
  calc
    2 * Real.exp (-(2 * u)) = Real.exp (Real.log 2) * Real.exp (-(2 * u)) := by
      rw [Real.exp_log (by norm_num)]
    _ = Real.exp (Real.log 2 + -(2 * u)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)

/-- **Remark 1**: When the number of parameters grows at most linearly in the number of qubits
(`0 < p` and `p ≤ α · m`), the concentration failure probability decays exponentially in `m`. -/
theorem remark_linear_params_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin p → Ω → ℝ} (hindep : iIndepFun Θ P)
    (hmeas : ∀ j : Fin p, AEMeasurable (Θ j) P) (x x' : X) {ε α : ℝ}
    (hε : 0 ≤ ε) (hp : 0 < p) (hα : 0 < α) (hlin : (p : ℝ) ≤ α * (m : ℝ)) :
    P.real {ω | ε ≤ |tangentKernel C.modelFn (WithLp.toLp 2 fun j => Θ j ω) x x' -
        ∫ ω', tangentKernel C.modelFn (WithLp.toLp 2 fun j => Θ j ω') x x' ∂P|} ≤
      2 * Real.exp (-(2 * (m : ℝ) * ε ^ 2) /
        (α * (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4)) := by
  refine (C.theorem_concentration hindep hmeas x x' hε).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  by_cases hC : C.concentrationCoeff = 0
  · simp [hC]
  · have hCR : (0 : ℝ) < C.concentrationCoeff := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC)
    have hc4 : 0 < C.derivBound ^ 4 := pow_pos C.derivBound_pos 4
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hmR : (0 : ℝ) < m := by nlinarith
    have hd1 : 0 < (p : ℝ) * (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4 := by positivity
    have hd2 : 0 < α * (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4 := by positivity
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hd2 hd1]
    have hmul : 2 * (m : ℝ) * ε ^ 2 * (p : ℝ) ≤ 2 * (m : ℝ) ^ 2 * ε ^ 2 * α := by
      have : 0 ≤ 2 * (m : ℝ) * ε ^ 2 := by positivity
      nlinarith
    have hpos : 0 ≤ (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4 := by positivity
    calc
      2 * (m : ℝ) * ε ^ 2 * ((p : ℝ) * (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4)
        = (2 * (m : ℝ) * ε ^ 2 * (p : ℝ)) *
            ((C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4) := by
          ring
      _ ≤ (2 * (m : ℝ) ^ 2 * ε ^ 2 * α) *
            ((C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4) :=
          mul_le_mul_of_nonneg_right hmul hpos
      _ = 2 * (m : ℝ) ^ 2 * ε ^ 2 * (α * (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4) := by
          ring

end GeometricallyLocalPQC

end Papers.arxiv_2202_08232
