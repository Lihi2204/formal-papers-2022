module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Wachsmuth, "A topological
   derivative-based algorithm to solve optimal control problems with $L^0(\Omega)$ control
   cost", arXiv:2211.12246 (v7), https://arxiv.org/abs/2211.12246, DOI:
   https://doi.org/10.46298/jnsao-2024-12366. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12246.Stability

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Convex.Conjugate

/-!
# Reduced Hamiltonian and Value-Function Expansion (`arXiv:2211.12246v7`, Section 3.2)

Hamiltonian minimization $\bar{H}(p) := \inf_{u \in \mathbb{R}} (p u + g(u)) = -g^*(-p)$,
Lipschitz estimates for $\bar{H}$, the higher-order value-function expansion `thm_exp_valuef`,
the strengthened $\frac{3}{2}(\frac{1}{2} - \frac{1}{q})$ stability estimate, and the
$2(\frac{1}{2} - \frac{1}{q})$ adjoint-smoothing remark.

## Main declarations

- `Papers.arxiv_2211_12246.hamiltonian`, `Papers.arxiv_2211_12246.minHamiltonian`,
  `Papers.arxiv_2211_12246.minHamiltonian_eq_neg_fenchelConjugate`,
  `Papers.arxiv_2211_12246.exists_isMinOn_hamiltonian_of_isStrongConvexCost`,
  `Papers.arxiv_2211_12246.exists_isMinOn_hamiltonian_of_hasBoundedDom`: Hamiltonian $H(u, p)$
  and reduced Hamiltonian $\bar{H}(p) = -g^*(-p)$, existence and finiteness under `(A4)` or
  `(A4')`, and pointwise Lipschitz bound.
- `Papers.arxiv_2211_12246.lem_barH_lipschitz` (`lem_barH_lipschitz`),
  `Papers.arxiv_2211_12246.lem_expJ_of_integrable`,
  `Papers.arxiv_2211_12246.lem_expJ` (`lem_expJ`),
  `Papers.arxiv_2211_12246.thm_exp_valuef` (`thm_exp_valuef`),
  `Papers.arxiv_2211_12246.thm_exp_valuef_stability`,
  `Papers.arxiv_2211_12246.thm_exp_valuef_adjoint_remark`: $L^{q/2}$ Lipschitz estimate for
  $\bar{H}(p_A)$, one-sided and symmetric expansions of $J(A) - J(B)$ with remainder
  $O(\|\chi_A - \chi_B\|_{L^1}^{3(1/2 - 1/q)})$, strengthened stability of $(u_A, y_A)$, and the
  $2(1/2 - 1/q)$ remark under `(A5')`.

## Source correspondence

Corresponds to `top.tex` (`arXiv:2211.12246v7`), Section 3.2:
- Lemma 3.4 (`top.tex:666–673`): `lem_barH_lipschitz`
- Lemma 3.5 (`top.tex:695–705`): `lem_expJ`, `lem_expJ_of_integrable`
- Theorem 3.6 (`top.tex:756–767`): `thm_exp_valuef`
- Section 3.2 strengthened stability & Remark (`S^* \in \mathcal{L}(Y, L^q)`):
  `thm_exp_valuef_stability`, `thm_exp_valuef_adjoint_remark`

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal symmDiff InnerProductSpace

namespace Papers.arxiv_2211_12246

section HamiltonianAndExpansion

/-- Hamiltonian `(3.x)`: $H(u, p) := p u + g(u) \in \bar{\mathbb{R}}$. -/
def hamiltonian (g : ℝ → EReal) (u p : ℝ) : EReal :=
  ((p * u : ℝ) : EReal) + g u

/-- Definitional unfolding of `hamiltonian`. -/
theorem hamiltonian_def (g : ℝ → EReal) (u p : ℝ) :
    hamiltonian g u p = ((p * u : ℝ) : EReal) + g u := by rfl

/-- Reduced Hamiltonian: $\bar{H}(p) := \inf_{u \in \mathbb{R}} H(u, p) \in \bar{\mathbb{R}}$. -/
def minHamiltonian (g : ℝ → EReal) (p : ℝ) : EReal :=
  ⨅ u : ℝ, hamiltonian g u p

/-- Definitional unfolding of `minHamiltonian`. -/
theorem minHamiltonian_def (g : ℝ → EReal) (p : ℝ) :
    minHamiltonian g p = ⨅ u : ℝ, hamiltonian g u p := by rfl

/-- Convex conjugate identity: $\bar{H}(p) = -g^*(-p)$, using `TauCeti.fenchelConjugate` with
`LinearMap.mul ℝ ℝ`. -/
theorem minHamiltonian_eq_neg_fenchelConjugate (g : ℝ → EReal) (p : ℝ) :
    minHamiltonian g p = -TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) g (-p) := by
  have hpt (u : ℝ) :
      hamiltonian g u p = -(((LinearMap.mul ℝ ℝ u (-p) : ℝ) : EReal) - g u) := by
    rw [hamiltonian_def, LinearMap.mul_apply', mul_neg, sub_eq_add_neg]
    cases g u with
    | bot =>
      rw [EReal.add_bot, EReal.neg_bot, EReal.coe_add_top, EReal.neg_top]
    | top =>
      rw [EReal.coe_add_top, EReal.neg_top, EReal.add_bot, EReal.neg_bot]
    | coe r =>
      rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_eq_coe_iff]
      ring
  rw [minHamiltonian_def, TauCeti.fenchelConjugate_apply]
  apply le_antisymm
  · rw [EReal.le_neg]
    refine iSup_le fun u ↦ ?_
    have hle : ⨅ v : ℝ, hamiltonian g v p ≤ hamiltonian g u p := iInf_le _ u
    rw [hpt u] at hle
    exact EReal.le_neg.mp hle
  · refine le_iInf fun u ↦ ?_
    rw [hpt u, EReal.neg_le_neg_iff]
    exact le_iSup (fun x ↦ (((LinearMap.mul ℝ ℝ x (-p) : ℝ) : EReal) - g x)) u

/-- `minHamiltonian g p ≤ 0` when `g 0 = 0`. -/
theorem minHamiltonian_le_zero {g : ℝ → EReal} (hg0 : g 0 = 0) (p : ℝ) :
    minHamiltonian g p ≤ 0 := by
  refine (iInf_le (fun u ↦ hamiltonian g u p) 0).trans_eq ?_
  simp [hamiltonian_def, hg0]

/-- `minHamiltonian g p ≠ ⊤` whenever `g 0 = 0`. -/
theorem minHamiltonian_ne_top {g : ℝ → EReal} (hg0 : g 0 = 0) (p : ℝ) :
    minHamiltonian g p ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top 0) (minHamiltonian_le_zero hg0 p)

/-- Lower bound under $\mu$-strong convexity ($\mu > 0$):
$\bar{H}(p)$ is finite and attained at some $u \in \mathbb{R}$ with $|u| \le \frac{2}{\mu}|p|$. -/
theorem exists_isMinOn_hamiltonian_of_isStrongConvexCost {g : ℝ → EReal} {μ : ℝ}
    (hg : IsAdmissibleCost g) (hμ : IsStrongConvexCost g μ) (hμ_pos : 0 < μ) (p : ℝ) :
    ∃ u : ℝ, IsMinOn (fun v ↦ hamiltonian g v p) Set.univ u ∧
      |u| ≤ (2 / μ) * |p| ∧
      minHamiltonian g p = hamiltonian g u p ∧ minHamiltonian g p ≠ ⊥ ∧
      minHamiltonian g p ≠ ⊤ ∧ ((minHamiltonian g p).toReal : EReal) = minHamiltonian g p := by
  let φ : ℝ → EReal := fun v ↦ hamiltonian g v p
  have hlsc : LowerSemicontinuous φ := by
    have hc1 : Continuous (fun v : ℝ ↦ ((p * v : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (continuous_const.mul continuous_id)
    refine LowerSemicontinuous.add' hc1.lowerSemicontinuous hg.lowerSemicontinuous fun x ↦ ?_
    exact EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  have hcoerc : ∀ r : ℝ, Bornology.IsBounded {v : ℝ | φ v ≤ (r : EReal)} := by
    intro r
    refine isBounded_iff_forall_norm_le.mpr
      ⟨|p| / μ + Real.sqrt (2 / μ * (max r 0 + p ^ 2 / (2 * μ))), fun v hv ↦ ?_⟩
    rw [mem_ofPred_eq] at hv
    have hgt : g v ≠ ⊤ := by
      intro htop
      rw [show φ v = ((p * v : ℝ) : EReal) + g v from rfl, htop, EReal.coe_add_top] at hv
      exact (EReal.coe_lt_top r).not_ge hv
    have hco := hμ.coercive hg v
    rw [show φ v = ((p * v : ℝ) : EReal) + g v from rfl, ← EReal.coe_toReal hgt (hg.ne_bot v),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hv
    rw [← EReal.coe_toReal hgt (hg.ne_bot v), EReal.coe_le_coe_iff] at hco
    have hquad : μ / 2 * (v + p / μ) ^ 2 ≤ max r 0 + p ^ 2 / (2 * μ) := by
      have h1 : p * v + μ / 2 * v ^ 2 ≤ r := by linarith
      have hid : μ / 2 * (v + p / μ) ^ 2 = p * v + μ / 2 * v ^ 2 + p ^ 2 / (2 * μ) := by
        field_simp [hμ_pos.ne']; ring
      linarith [le_max_left r 0]
    have hsq : (v + p / μ) ^ 2 ≤ 2 / μ * (max r 0 + p ^ 2 / (2 * μ)) := by
      have := mul_le_mul_of_nonneg_left hquad (div_pos zero_lt_two hμ_pos).le
      have hl : 2 / μ * (μ / 2 * (v + p / μ) ^ 2) = (v + p / μ) ^ 2 := by
        field_simp [hμ_pos.ne']
      rwa [hl] at this
    have habs : |v + p / μ| ≤ Real.sqrt (2 / μ * (max r 0 + p ^ 2 / (2 * μ))) :=
      Real.le_sqrt_of_sq_le (by rwa [sq_abs])
    rw [Real.norm_eq_abs]
    have htri : |v| ≤ |v + p / μ| + |-(p / μ)| := by
      simpa using abs_add_le (v + p / μ) (-(p / μ))
    have hpm : |-(p / μ)| = |p| / μ := by rw [abs_neg, abs_div, abs_of_pos hμ_pos]
    linarith
  let S₀ : Set ℝ := {v : ℝ | φ v ≤ 0}
  have hS0_ne : S₀.Nonempty := ⟨0, by simp [S₀, φ, hamiltonian_def, hg.map_zero]⟩
  have hS0_compact : IsCompact S₀ :=
    Metric.isCompact_of_isClosed_isBounded (hlsc.isClosed_preimage 0) (hcoerc 0)
  have hne_bot : ∀ v ∈ S₀, φ v ≠ ⊥ := fun v _ ↦ by
    dsimp only [φ, hamiltonian_def]
    exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg.ne_bot v⟩
  obtain ⟨u, huS, hu_min⟩ := (hlsc.lowerSemicontinuousOn S₀).exists_isMinOn hS0_ne hS0_compact
  have hu_univ : IsMinOn φ Set.univ u := isMinOn_iff.mpr fun v _ ↦ by
    by_cases hv : v ∈ S₀
    · exact isMinOn_iff.mp hu_min v hv
    · have h0 : φ u ≤ 0 := huS
      exact h0.trans (lt_of_not_ge (by simpa [S₀] using hv)).le
  have hubound : |u| ≤ (2 / μ) * |p| := by
    have h0 := isMinOn_iff.mp hu_univ 0 (mem_univ 0)
    rw [show φ 0 = 0 by simp [φ, hamiltonian_def, hg.map_zero]] at h0
    have hgut : g u ≠ ⊤ := by
      intro htop
      rw [show φ u = ((p * u : ℝ) : EReal) + g u from rfl, htop, EReal.coe_add_top] at h0
      exact (EReal.coe_lt_top (0 : ℝ)).not_ge h0
    have hco := hμ.coercive hg u
    rw [show φ u = ((p * u : ℝ) : EReal) + g u from rfl, ← EReal.coe_toReal hgut (hg.ne_bot u),
      ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
    rw [← EReal.coe_toReal hgut (hg.ne_bot u), EReal.coe_le_coe_iff] at hco
    have hsq_le : μ / 2 * |u| ^ 2 ≤ |p| * |u| := by
      rw [sq_abs]
      have h1 : μ / 2 * u ^ 2 ≤ -(p * u) := by linarith
      have h2 : -(p * u) ≤ |p * u| := neg_le_abs _
      rw [abs_mul] at h2
      exact h1.trans h2
    rcases eq_or_lt_of_le (abs_nonneg u) with h0u | hposu
    · rw [← h0u]; positivity
    · have h1 : μ / 2 * |u| ≤ |p| := by
        have hmul : (μ / 2 * |u|) * |u| ≤ |p| * |u| := by
          calc (μ / 2 * |u|) * |u| = μ / 2 * |u| ^ 2 := by ring
            _ ≤ |p| * |u| := hsq_le
        exact le_of_mul_le_mul_right hmul hposu
      have h2 := mul_le_mul_of_nonneg_left h1 (div_pos zero_lt_two hμ_pos).le
      have h3 : (2 / μ) * (μ / 2 * |u|) = |u| := by field_simp [hμ_pos.ne']
      rwa [h3] at h2
  have hmin_eq : minHamiltonian g p = φ u :=
    le_antisymm (iInf_le _ u) (le_iInf fun v ↦ isMinOn_iff.mp hu_univ v (mem_univ v))
  have hnb : minHamiltonian g p ≠ ⊥ := hmin_eq.symm ▸ hne_bot u huS
  have hnt : minHamiltonian g p ≠ ⊤ := minHamiltonian_ne_top hg.map_zero p
  exact ⟨u, hu_univ, hubound, hmin_eq, hnb, hnt, EReal.coe_toReal hnt hnb⟩

/-- Existence, attainment, and finiteness of `minHamiltonian g p` under `(A4')` (`HasBoundedDom g`),
with `|u| ≤ domBound g`. -/
theorem exists_isMinOn_hamiltonian_of_hasBoundedDom {g : ℝ → EReal}
    (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g) (p : ℝ) :
    ∃ u : ℝ, IsMinOn (fun v ↦ hamiltonian g v p) Set.univ u ∧
      |u| ≤ domBound g ∧
      minHamiltonian g p = hamiltonian g u p ∧ minHamiltonian g p ≠ ⊥ ∧
      minHamiltonian g p ≠ ⊤ ∧ ((minHamiltonian g p).toReal : EReal) = minHamiltonian g p := by
  let φ : ℝ → EReal := fun v ↦ hamiltonian g v p
  have hlsc : LowerSemicontinuous φ := by
    have hc1 : Continuous (fun v : ℝ ↦ ((p * v : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (continuous_const.mul continuous_id)
    refine LowerSemicontinuous.add' hc1.lowerSemicontinuous hg.lowerSemicontinuous fun x ↦ ?_
    exact EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  let S₀ : Set ℝ := {v : ℝ | φ v ≤ 0}
  have hS0_ne : S₀.Nonempty := ⟨0, by simp [S₀, φ, hamiltonian_def, hg.map_zero]⟩
  have hS0_sub : S₀ ⊆ effDom g := fun v hv ↦ by
    rw [mem_effDom_iff_ne_top]
    intro htop
    rw [mem_ofPred_eq, show φ v = ((p * v : ℝ) : EReal) + g v from rfl, htop,
      EReal.coe_add_top] at hv
    exact (EReal.coe_lt_top (0 : ℝ)).not_ge hv
  have hS0_compact : IsCompact S₀ :=
    Metric.isCompact_of_isClosed_isBounded (hlsc.isClosed_preimage 0)
      (hbdd.bounded_dom.subset hS0_sub)
  obtain ⟨u, huS, hu_min⟩ := (hlsc.lowerSemicontinuousOn S₀).exists_isMinOn hS0_ne hS0_compact
  have hu_univ : IsMinOn φ Set.univ u := isMinOn_iff.mpr fun v _ ↦ by
    by_cases hv : v ∈ S₀
    · exact isMinOn_iff.mp hu_min v hv
    · have h0 : φ u ≤ 0 := huS
      exact h0.trans (lt_of_not_ge (by simpa [S₀] using hv)).le
  have hubound : |u| ≤ domBound g := hbdd.abs_le_domBound (hS0_sub huS)
  have hmin_eq : minHamiltonian g p = φ u :=
    le_antisymm (iInf_le _ u) (le_iInf fun v ↦ isMinOn_iff.mp hu_univ v (mem_univ v))
  have hnb : minHamiltonian g p ≠ ⊥ := by
    rw [hmin_eq]
    exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg.ne_bot u⟩
  have hnt : minHamiltonian g p ≠ ⊤ := minHamiltonian_ne_top hg.map_zero p
  exact ⟨u, hu_univ, hubound, hmin_eq, hnb, hnt, EReal.coe_toReal hnt hnb⟩

/-- Under `(A3)` and `(A4)`, `minHamiltonian g p ≠ ⊥` for every `p : ℝ`. -/
theorem minHamiltonian_ne_bot_of_isStrongConvexCost {g : ℝ → EReal} {μ : ℝ}
    (hg : IsAdmissibleCost g) (hμ : IsStronglyConvexCost g μ) (p : ℝ) :
    minHamiltonian g p ≠ ⊥ := by
  obtain ⟨-, -, -, -, hnb, -, -⟩ :=
    exists_isMinOn_hamiltonian_of_isStrongConvexCost hg hμ.toIsStrongConvexCost hμ.mu_pos p
  exact hnb

/-- Under `(A3)` and `(A4')`, `minHamiltonian g p ≠ ⊥` for every `p : ℝ`. -/
theorem minHamiltonian_ne_bot_of_hasBoundedDom {g : ℝ → EReal}
    (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g) (p : ℝ) :
    minHamiltonian g p ≠ ⊥ := by
  obtain ⟨-, -, -, -, hnb, -, -⟩ := exists_isMinOn_hamiltonian_of_hasBoundedDom hg hbdd p
  exact hnb

/-- Pointwise Lipschitz bound for `minHamiltonian`: whenever `u₁, u₂` attain the minima at
`p₁, p₂`, `|(barH p₁).toReal - (barH p₂).toReal| ≤ |p₁ - p₂| * max |u₁| |u₂|`. -/
theorem abs_sub_minHamiltonian_le {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {p₁ p₂ u₁ u₂ : ℝ}
    (h1 : IsMinOn (fun v ↦ hamiltonian g v p₁) Set.univ u₁)
    (h2 : IsMinOn (fun v ↦ hamiltonian g v p₂) Set.univ u₂) :
    |(minHamiltonian g p₁).toReal - (minHamiltonian g p₂).toReal| ≤
      |p₁ - p₂| * max |u₁| |u₂| := by
  have hm₁ : minHamiltonian g p₁ = hamiltonian g u₁ p₁ :=
    le_antisymm (iInf_le _ u₁) (le_iInf fun v ↦ isMinOn_iff.mp h1 v (mem_univ v))
  have hm₂ : minHamiltonian g p₂ = hamiltonian g u₂ p₂ :=
    le_antisymm (iInf_le _ u₂) (le_iInf fun v ↦ isMinOn_iff.mp h2 v (mem_univ v))
  have h10 := isMinOn_iff.mp h1 0 (mem_univ 0)
  have h20 := isMinOn_iff.mp h2 0 (mem_univ 0)
  have hgu1 : g u₁ ≠ ⊤ := by
    intro ht
    simp only [hamiltonian_def, ht, EReal.coe_add_top, mul_zero, EReal.coe_zero, zero_add,
      hg.map_zero] at h10
    exact (EReal.coe_lt_top (0 : ℝ)).not_ge h10
  have hgu2 : g u₂ ≠ ⊤ := by
    intro ht
    simp only [hamiltonian_def, ht, EReal.coe_add_top, mul_zero, EReal.coe_zero, zero_add,
      hg.map_zero] at h20
    exact (EReal.coe_lt_top (0 : ℝ)).not_ge h20
  have hm1_nb : minHamiltonian g p₁ ≠ ⊥ := by
    rw [hm₁, hamiltonian_def]
    exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg.ne_bot u₁⟩
  have hm2_nb : minHamiltonian g p₂ ≠ ⊥ := by
    rw [hm₂, hamiltonian_def]
    exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg.ne_bot u₂⟩
  have hm1_nt : minHamiltonian g p₁ ≠ ⊤ := minHamiltonian_ne_top hg.map_zero p₁
  have hm2_nt : minHamiltonian g p₂ ≠ ⊤ := minHamiltonian_ne_top hg.map_zero p₂
  have hm1_eq : (minHamiltonian g p₁).toReal = p₁ * u₁ + (g u₁).toReal := by
    rw [hm₁, hamiltonian_def,
      EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hgu1 (hg.ne_bot u₁),
      EReal.toReal_coe]
  have hm2_eq : (minHamiltonian g p₂).toReal = p₂ * u₂ + (g u₂).toReal := by
    rw [hm₂, hamiltonian_def,
      EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hgu2 (hg.ne_bot u₂),
      EReal.toReal_coe]
  have hle1 : (minHamiltonian g p₁).toReal ≤ (p₁ - p₂) * u₂ + (minHamiltonian g p₂).toReal := by
    have hle := isMinOn_iff.mp h1 u₂ (mem_univ u₂)
    rw [← hm₁, hamiltonian_def, ← EReal.coe_toReal hm1_nt hm1_nb,
      ← EReal.coe_toReal hgu2 (hg.ne_bot u₂), ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    rw [hm2_eq]
    linarith
  have hle2 : (minHamiltonian g p₂).toReal ≤ (p₂ - p₁) * u₁ + (minHamiltonian g p₁).toReal := by
    have hle := isMinOn_iff.mp h2 u₁ (mem_univ u₁)
    rw [← hm₂, hamiltonian_def, ← EReal.coe_toReal hm2_nt hm2_nb,
      ← EReal.coe_toReal hgu1 (hg.ne_bot u₁), ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    rw [hm1_eq]
    linarith
  rw [abs_le]
  constructor
  · have : (p₂ - p₁) * u₁ ≤ |p₁ - p₂| * max |u₁| |u₂| := by
      calc (p₂ - p₁) * u₁ ≤ |(p₂ - p₁) * u₁| := le_abs_self _
        _ = |p₂ - p₁| * |u₁| := abs_mul _ _
        _ = |p₁ - p₂| * |u₁| := by rw [abs_sub_comm]
        _ ≤ |p₁ - p₂| * max |u₁| |u₂| := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
    linarith
  · have : (p₁ - p₂) * u₂ ≤ |p₁ - p₂| * max |u₁| |u₂| := by
      calc (p₁ - p₂) * u₂ ≤ |(p₁ - p₂) * u₂| := le_abs_self _
        _ = |p₁ - p₂| * |u₂| := abs_mul _ _
        _ ≤ |p₁ - p₂| * max |u₁| |u₂| := mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
    linarith

private theorem measurable_minHamiltonian {g : ℝ → EReal} :
    Measurable (fun p : ℝ ↦ (minHamiltonian g p).toReal) := by
  have hlsc_conj : LowerSemicontinuous (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) g) :=
    TauCeti.lowerSemicontinuous_fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun _ ↦ continuous_const.mul continuous_id) g
  have hmeas_conj : Measurable (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) g) :=
    hlsc_conj.measurable
  have hmeas_barH : Measurable (minHamiltonian g) := by
    have heq : minHamiltonian g =
        fun p ↦ -(TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) g (-p)) := by
      ext p; exact minHamiltonian_eq_neg_fenchelConjugate g p
    rw [heq]
    exact measurable_neg.comp (hmeas_conj.comp measurable_neg)
  exact hmeas_barH.ereal_toReal

/-- Almost-everywhere evaluation `barH (p_A(x)) = g(u_A(x)) + p_A(x) u_A(x)` for a minimizer
`uA` of `(P_A)`. -/
theorem minHamiltonian_ae_eq_of_isSubproblemMin {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    ∀ᵐ x ∂(volume.restrict Ω),
      (x ∈ A → minHamiltonian g (adjointOf Ω S yd A hA uA x) =
        hamiltonian g (uA x) (adjointOf Ω S yd A hA uA x) ∧
        (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal =
          adjointOf Ω S yd A hA uA x * uA x + (g (uA x)).toReal) ∧
      (x ∉ A → uA x = 0) := by
  let μ := volume.restrict Ω
  let pA := adjointOf Ω S yd A hA uA
  have hchi := chiMulCLM_eq_self_of_isSubproblemMin hg hmin
  have hae_chi : ∀ᵐ x ∂μ, charFun A x * uA x = uA x :=
    (chiMulCLM_eq_self_iff μ hA uA).mp hchi
  have huA_nt : costIntegral μ g uA ≠ ⊤ := (controlObj_ne_top_of_isMin hg hmin).2
  obtain ⟨hgu_nt, -, -⟩ := costIntegral_integrable_of_ne_top hg huA_nt
  filter_upwards [subproblemMin_ae_isMinOn_hamiltonian hΩ hg hmin, hae_chi, hgu_nt]
    with x hpmp hxchi hgut
  refine ⟨fun hxA ↦ ?_, fun hxnA ↦ ?_⟩
  · have hmin_h : IsMinOn (fun v : ℝ ↦ hamiltonian g v (pA x)) Set.univ (uA x) := by
      refine isMinOn_iff.mpr fun v hv ↦ ?_
      have := isMinOn_iff.mp hpmp v hv
      simpa only [charFun_of_mem hxA, one_mul, hamiltonian_def] using this
    have heq : minHamiltonian g (pA x) = hamiltonian g (uA x) (pA x) :=
      le_antisymm (iInf_le _ (uA x)) (le_iInf fun v ↦ isMinOn_iff.mp hmin_h v (mem_univ v))
    refine ⟨heq, ?_⟩
    rw [heq, hamiltonian_def,
      EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hgut (hg.ne_bot _),
      EReal.toReal_coe]
  · simpa only [charFun_of_notMem hxnA, zero_mul] using hxchi.symm

/-- Measurability and $L^1$ integrability of `x ↦ (minHamiltonian g (pA x)).toReal` whenever
`|(barH p).toReal| ≤ C * p^2 + D * |p|` for $p_A \in L^2$. -/
theorem integrable_minHamiltonian_of_quad_bound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω) {g : ℝ → EReal}
    {pA : EuclideanSpace ℝ (Fin d) → ℝ} (hpA : MemLp pA 2 (volume.restrict Ω))
    {C D : ℝ} (hbound : ∀ p : ℝ, |(minHamiltonian g p).toReal| ≤ C * p ^ 2 + D * |p|) :
    Integrable (fun x ↦ (minHamiltonian g (pA x)).toReal) (volume.restrict Ω) := by
  let μ := volume.restrict Ω
  let _ : IsFiniteMeasure μ := hΩ.isFiniteMeasure_restrict
  have haesm : AEStronglyMeasurable (fun x ↦ (minHamiltonian g (pA x)).toReal) μ :=
    (measurable_minHamiltonian.comp_aemeasurable
      hpA.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have h1 : Integrable (fun x ↦ C * (pA x) ^ 2) μ := by
    have hi : Integrable (fun x ↦ (pA x) ^ 2) μ := hpA.integrable_sq
    exact hi.const_mul C
  have h2 : Integrable (fun x ↦ D * |pA x|) μ := by
    have hi : Integrable pA μ := hpA.integrable one_le_two
    exact hi.abs.const_mul D
  refine (h1.add h2).mono' haesm (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  exact hbound (pA x)

/-- Under `(A1)`–`(A4)`, `x ↦ (minHamiltonian g (pA x)).toReal` is integrable on `Ω`. -/
theorem integrable_minHamiltonian_of_isStrongConvexCost {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) :
    Integrable (fun x ↦ (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal)
      (volume.restrict Ω) := by
  refine integrable_minHamiltonian_of_quad_bound hΩ (Lp.memLp _) (C := 2 / μ) (D := 0) fun p ↦ ?_
  obtain ⟨u, hu_min, hu_bd, -, -, -, -⟩ :=
    exists_isMinOn_hamiltonian_of_isStrongConvexCost hg hμ.toIsStrongConvexCost hμ.mu_pos p
  have h0 : IsMinOn (fun v ↦ hamiltonian g v 0) Set.univ 0 := isMinOn_iff.mpr fun v _ ↦ by
    simp only [hamiltonian_def, zero_mul, EReal.coe_zero, zero_add, hg.map_zero]
    exact hg.nonneg v
  have h0val : (minHamiltonian g 0).toReal = 0 := by
    have hmeq : minHamiltonian g 0 = hamiltonian g 0 0 :=
      le_antisymm (iInf_le _ 0) (le_iInf fun v ↦ isMinOn_iff.mp h0 v (mem_univ v))
    simp [hmeq, hamiltonian_def, hg.map_zero]
  have hlip := abs_sub_minHamiltonian_le hg hu_min h0
  rw [sub_zero, h0val, sub_zero, abs_zero, max_eq_left (abs_nonneg u)] at hlip
  calc |(minHamiltonian g p).toReal|
      ≤ |p| * |u| := hlip
    _ ≤ |p| * ((2 / μ) * |p|) := mul_le_mul_of_nonneg_left hu_bd (abs_nonneg p)
    _ = (2 / μ) * p ^ 2 + 0 * |p| := by rw [← sq_abs p]; ring

/-- Under `(A1)`–`(A3)` and `(A4')`, `x ↦ (minHamiltonian g (pA x)).toReal` is integrable on `Ω`. -/
theorem integrable_minHamiltonian_of_hasBoundedDom {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) :
    Integrable (fun x ↦ (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal)
      (volume.restrict Ω) := by
  refine integrable_minHamiltonian_of_quad_bound hΩ (Lp.memLp _) (C := 0) (D := domBound g)
    fun p ↦ ?_
  obtain ⟨u, hu_min, hu_bd, -, -, -, -⟩ :=
    exists_isMinOn_hamiltonian_of_hasBoundedDom hg hbdd p
  have h0 : IsMinOn (fun v ↦ hamiltonian g v 0) Set.univ 0 := isMinOn_iff.mpr fun v _ ↦ by
    simp only [hamiltonian_def, zero_mul, EReal.coe_zero, zero_add, hg.map_zero]
    exact hg.nonneg v
  have h0val : (minHamiltonian g 0).toReal = 0 := by
    have hmeq : minHamiltonian g 0 = hamiltonian g 0 0 :=
      le_antisymm (iInf_le _ 0) (le_iInf fun v ↦ isMinOn_iff.mp h0 v (mem_univ v))
    simp [hmeq, hamiltonian_def, hg.map_zero]
  have hlip := abs_sub_minHamiltonian_le hg hu_min h0
  rw [sub_zero, h0val, sub_zero, abs_zero, max_eq_left (abs_nonneg u)] at hlip
  calc |(minHamiltonian g p).toReal|
      ≤ |p| * |u| := hlip
    _ ≤ |p| * domBound g := mul_le_mul_of_nonneg_left hu_bd (abs_nonneg p)
    _ = 0 * p ^ 2 + domBound g * |p| := by ring

private lemma adjointOf_norm_le_P0 {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    (eLpNorm (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict Ω)).toReal ≤
      ‖sstarSLift hS‖ * boundM yd μ +
        ‖hS.memLp_adjoint_yd.toLp (S.adjoint yd : EuclideanSpace ℝ (Fin d) → ℝ)‖ := by
  let μ_vol := volume.restrict Ω
  let pLq : Lp ℝ q μ_vol := adjointLq Ω hS A hA uA
  have hae : (pLq : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ_vol]
      (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) :=
    adjointLq_coeFn hS hA uA
  have hnorm_eq : (eLpNorm (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q
      μ_vol).toReal = ‖pLq‖ := by
    rw [eLpNorm_congr_ae hae.symm, Lp.norm_def]
  have huA_le : ‖uA‖ ≤ boundM yd μ := by
    have huy := lem_bound_uy hg hμ hmin
    linarith [norm_nonneg (stateOf Ω S A hA uA - yd)]
  have hchi_le : ‖chiMulCLM μ_vol hA uA‖ ≤ boundM yd μ :=
    (norm_chiMulCLM_le μ_vol hA uA).trans huA_le
  have hlift_le : ‖sstarSLift hS (chiMulCLM μ_vol hA uA)‖ ≤ ‖sstarSLift hS‖ * boundM yd μ :=
    ((sstarSLift hS).le_opNorm _).trans (mul_le_mul_of_nonneg_left hchi_le (norm_nonneg _))
  rw [hnorm_eq]
  change ‖sstarSLift hS (chiMulCLM μ_vol hA uA) -
      hS.memLp_adjoint_yd.toLp (S.adjoint yd : EuclideanSpace ℝ (Fin d) → ℝ)‖ ≤ _
  exact (norm_sub_le _ _).trans (add_le_add hlift_le le_rfl)

/-- **Lipschitz estimate for reduced Hamiltonian** (Lemma 3.4, `top.tex:666–673`): under
`(A1)`–`(A5)`, for all measurable `A, B ⊆ Ω` and minimizers `(uA, yA, pA)`, `(uB, yB, pB)`,
`‖barH(pA) - barH(pB)‖_{L^{q/2}} ≤ P * ‖pA - pB‖_{L^q} ≤ P * K * |A ∆ B|^{1/2 - 1/q}`. -/
theorem lem_barH_lipschitz {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    {uA uB : Lp ℝ 2 (volume.restrict Ω)}
    (hminA : IsSubproblemMin Ω S yd g β A hA uA)
    (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    MemLp (fun x ↦ (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal -
        (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) (q / 2) (volume.restrict Ω) ∧
      (eLpNorm (fun x ↦ (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal -
        (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) (q / 2)
        (volume.restrict Ω)).toReal ≤
        boundP hS μ *
          (eLpNorm (adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB :
            EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)).toReal ∧
      (eLpNorm (fun x ↦ (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal -
        (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) (q / 2)
        (volume.restrict Ω)).toReal ≤
        boundP hS μ * stabilityConstK hS μ *
          ((volume.restrict Ω).real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  let pA := adjointOf Ω S yd A hA uA
  let pB := adjointOf Ω S yd B hB uB
  obtain ⟨-, -, -, hpA_mem, -, -⟩ := cor_linfty_bound hΩ hg hμ hS hminA
  obtain ⟨-, -, -, hpB_mem, -, -⟩ := cor_linfty_bound hΩ hg hμ hS hminB
  let P₀ : ℝ := ‖sstarSLift hS‖ * boundM yd μ +
    ‖hS.memLp_adjoint_yd.toLp (S.adjoint yd : EuclideanSpace ℝ (Fin d) → ℝ)‖
  have hpA_P₀ : (eLpNorm (pA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal ≤ P₀ :=
    adjointOf_norm_le_P0 hg hμ hS hA hminA
  have hpB_P₀ : (eLpNorm (pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal ≤ P₀ :=
    adjointOf_norm_le_P0 hg hμ hS hB hminB
  have h2P₀_le_P : (2 / μ) * P₀ ≤ boundP hS μ / 2 := by
    rw [boundP_def]
    dsimp only
    have h1 : (2 / μ) * P₀ ≤ max P₀ ((2 / μ) * P₀) := le_max_right _ _
    have h2 : max P₀ ((2 / μ) * P₀) ≤ max 1 (max P₀ ((2 / μ) * P₀)) := le_max_right _ _
    linarith
  let uopt : ℝ → ℝ := fun p ↦ Classical.choose
    (exists_isMinOn_hamiltonian_of_isStrongConvexCost hg hμ.toIsStrongConvexCost hμ.mu_pos p)
  have huopt_spec (p : ℝ) :
      IsMinOn (fun v ↦ hamiltonian g v p) Set.univ (uopt p) ∧
        |uopt p| ≤ (2 / μ) * |p| := by
    have h := Classical.choose_spec
      (exists_isMinOn_hamiltonian_of_isStrongConvexCost hg hμ.toIsStrongConvexCost hμ.mu_pos p)
    exact ⟨h.1, h.2.1⟩
  let env : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (2 / μ) * (|pA x| + |pB x|)
  have henv_mem : MemLp env q μ_vol :=
    ((hpA_mem.abs.add hpB_mem.abs).const_smul (2 / μ)).ae_eq (Eventually.of_forall fun _ ↦ rfl)
  have henv_bound : (eLpNorm env q μ_vol).toReal ≤ boundP hS μ := by
    have hae_norm_le : eLpNorm env q μ_vol ≤
        ENNReal.ofReal (2 / μ) * (eLpNorm (pA : _ → ℝ) q μ_vol + eLpNorm (pB : _ → ℝ) q μ_vol) := by
      have hadd := eLpNorm_add_le (μ := μ_vol) (p := q)
        (f := fun x ↦ |pA x|) (g := fun x ↦ |pB x|) Fact.out
      calc eLpNorm env q μ_vol
          = eLpNorm ((2 / μ) • fun x ↦ |pA x| + |pB x|) q μ_vol := rfl
        _ = ‖(2 / μ : ℝ)‖ₑ * eLpNorm (fun x ↦ |pA x| + |pB x|) q μ_vol :=
            eLpNorm_const_smul _ _ _ _
        _ = ENNReal.ofReal (2 / μ) * eLpNorm (fun x ↦ |pA x| + |pB x|) q μ_vol := by
            rw [Real.eNorm_of_nonneg (div_pos zero_lt_two hμ.mu_pos).le]
        _ ≤ ENNReal.ofReal (2 / μ) *
              (eLpNorm (fun x ↦ |pA x|) q μ_vol + eLpNorm (fun x ↦ |pB x|) q μ_vol) :=
            mul_le_mul_of_nonneg_left hadd bot_le
        _ = ENNReal.ofReal (2 / μ) *
              (eLpNorm (pA : _ → ℝ) q μ_vol + eLpNorm (pB : _ → ℝ) q μ_vol) := by
            have hna : (fun x ↦ |pA x|) = fun x ↦ ‖(pA : _ → ℝ) x‖ :=
              funext fun _ ↦ (Real.norm_eq_abs _).symm
            have hnb : (fun x ↦ |pB x|) = fun x ↦ ‖(pB : _ → ℝ) x‖ :=
              funext fun _ ↦ (Real.norm_eq_abs _).symm
            rw [hna, hnb, eLpNorm_norm (pA : _ → ℝ) hpA_mem.aestronglyMeasurable,
              eLpNorm_norm (pB : _ → ℝ) hpB_mem.aestronglyMeasurable]
    have hfin : ENNReal.ofReal (2 / μ) *
        (eLpNorm (pA : _ → ℝ) q μ_vol + eLpNorm (pB : _ → ℝ) q μ_vol) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hpA_mem.eLpNorm_ne_top, hpB_mem.eLpNorm_ne_top⟩)
    have htoReal := ENNReal.toReal_mono hfin hae_norm_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos zero_lt_two hμ.mu_pos).le,
      ENNReal.toReal_add hpA_mem.eLpNorm_ne_top hpB_mem.eLpNorm_ne_top] at htoReal
    calc (eLpNorm env q μ_vol).toReal
        ≤ (2 / μ) * ((eLpNorm (pA : _ → ℝ) q μ_vol).toReal +
            (eLpNorm (pB : _ → ℝ) q μ_vol).toReal) := htoReal
      _ ≤ (2 / μ) * (P₀ + P₀) := by
          gcongr
          exact div_nonneg zero_le_two hμ.mu_pos.le
      _ = 2 * ((2 / μ) * P₀) := by ring
      _ ≤ 2 * (boundP hS μ / 2) := by linarith
      _ = boundP hS μ := by ring
  have hht : ENNReal.HolderTriple q q (q / 2) := by
    refine ⟨?_⟩
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · rw [ENNReal.top_div_of_ne_top (by norm_num), ENNReal.inv_top, add_zero]
    · have hq0 : q ≠ 0 := (lt_trans (by norm_num) hS.six_lt_q).ne'
      calc q⁻¹ + q⁻¹ = 2 * q⁻¹ := (two_mul _).symm
        _ = (q / 2)⁻¹ := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            inv_inv, mul_comm]
  have hp_sub_mem : MemLp (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol :=
    hpA_mem.sub hpB_mem
  have hprod_mem : MemLp (fun x ↦ env x * (pA x - pB x)) (q / 2) μ_vol :=
    henv_mem.mul hp_sub_mem (hpqr := hht)
  have haesm_barH : AEStronglyMeasurable
      (fun x ↦ (minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal) μ_vol :=
    (measurable_minHamiltonian.comp_aemeasurable
      hpA_mem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.sub
      (measurable_minHamiltonian.comp_aemeasurable
        hpB_mem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hae_dom : ∀ᵐ x ∂μ_vol,
      ‖(minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal‖ ≤
        ‖env x * (pA x - pB x)‖ := by
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have h1 := abs_sub_minHamiltonian_le hg (huopt_spec (pA x)).1 (huopt_spec (pB x)).1
    have h2 : max |uopt (pA x)| |uopt (pB x)| ≤ env x := by
      dsimp only [env]
      have hpos : 0 ≤ (2 / μ) := (div_pos zero_lt_two hμ.mu_pos).le
      rw [max_le_iff]
      refine ⟨(huopt_spec (pA x)).2.trans ?_, (huopt_spec (pB x)).2.trans ?_⟩
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hpos
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hpos
    have henv_nn : 0 ≤ env x := mul_nonneg (div_pos zero_lt_two hμ.mu_pos).le
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [abs_of_nonneg henv_nn]
    calc |(minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal|
        ≤ |pA x - pB x| * max |uopt (pA x)| |uopt (pB x)| := h1
      _ ≤ |pA x - pB x| * env x := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = env x * |pA x - pB x| := mul_comm _ _
  have hmem : MemLp (fun x ↦ (minHamiltonian g (pA x)).toReal -
      (minHamiltonian g (pB x)).toReal) (q / 2) μ_vol :=
    MemLp.mono hprod_mem haesm_barH hae_dom
  have heLp_prod : eLpNorm (fun x ↦ env x * (pA x - pB x)) (q / 2) μ_vol ≤
      eLpNorm env q μ_vol * eLpNorm (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol :=
    eLpNorm_smul_le_mul_eLpNorm henv_mem.aestronglyMeasurable hp_sub_mem.aestronglyMeasurable
      (hpqr := hht)
  have heLp_le : eLpNorm (fun x ↦ (minHamiltonian g (pA x)).toReal -
      (minHamiltonian g (pB x)).toReal) (q / 2) μ_vol ≤
      eLpNorm env q μ_vol * eLpNorm (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol :=
    (eLpNorm_mono_ae haesm_barH hae_dom).trans heLp_prod
  have hfin_rhs :
      eLpNorm env q μ_vol * eLpNorm (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol ≠ ⊤ :=
    ENNReal.mul_ne_top henv_mem.eLpNorm_ne_top hp_sub_mem.eLpNorm_ne_top
  have hreal_le := ENNReal.toReal_mono hfin_rhs heLp_le
  rw [ENNReal.toReal_mul] at hreal_le
  have hfirst : (eLpNorm (fun x ↦ (minHamiltonian g (pA x)).toReal -
      (minHamiltonian g (pB x)).toReal) (q / 2) μ_vol).toReal ≤
      boundP hS μ * (eLpNorm (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal :=
    hreal_le.trans (mul_le_mul_of_nonneg_right henv_bound ENNReal.toReal_nonneg)
  have hstab := thm_stability hΩ hg hμ hS hA hB hminA hminB
  have hp_stab : (eLpNorm (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal ≤
      stabilityConstK hS μ * (μ_vol.real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) := by
    have hnn1 : 0 ≤ ‖uA - uB‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ := norm_nonneg _
    linarith
  have hsecond : (eLpNorm (fun x ↦ (minHamiltonian g (pA x)).toReal -
      (minHamiltonian g (pB x)).toReal) (q / 2) μ_vol).toReal ≤
      boundP hS μ * stabilityConstK hS μ *
        (μ_vol.real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) := by
    calc (eLpNorm (fun x ↦ (minHamiltonian g (pA x)).toReal -
            (minHamiltonian g (pB x)).toReal) (q / 2) μ_vol).toReal
        ≤ boundP hS μ * (eLpNorm (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal := hfirst
      _ ≤ boundP hS μ * (stabilityConstK hS μ *
            (μ_vol.real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal)) :=
          mul_le_mul_of_nonneg_left hp_stab (boundP_pos hS μ).le
      _ = _ := by ring
  exact ⟨hmem, hfirst, hsecond⟩

/-- **Unified one-sided expansion of the value function** (Lemma 3.5 core, `top.tex:695–705`): under
`(A1)`–`(A3)`, `(A6)`, and $\mu$-strong convexity ($\mu \ge 0$, unifying `(A4)` and $\mu = 0$),
whenever $\bar{H}(p_A) \ne \bot$ a.e. and $\bar{H}(p_A)$ is integrable on `Ω` (which holds
automatically under `(A4)` in `lem_expJ` and under `(A4')` in `lem_expJ_nsc`),
`J(A) - J(B) + (μ/2) ∫_{A ∩ B} (u_B - u_A)² + (1/2) ‖y_B - y_A‖² ≤ ∫_Ω (χ_A - χ_B) (β +
barH(p_A))`. -/
theorem lem_expJ_of_integrable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {μ : ℝ} (hμ : IsStrongConvexCost g μ)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    {uA uB : Lp ℝ 2 (volume.restrict Ω)}
    (hminA : IsSubproblemMin Ω S yd g β A hA uA)
    (hminB : IsSubproblemMin Ω S yd g β B hB uB)
    (hbarH_nb : ∀ᵐ x ∂(volume.restrict Ω), minHamiltonian g (adjointOf Ω S yd A hA uA x) ≠ ⊥)
    (hbarH_int : Integrable (fun x ↦ (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal)
      (volume.restrict Ω)) :
    valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB +
        (μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω)) +
        (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 ≤
      ∫ x, (charFun A x - charFun B x) *
        (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal) ∂(volume.restrict Ω) := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  let pA := adjointOf Ω S yd A hA uA
  have hdiff := lem_diff_J_final hg hβ hA hB hminA hminB
  obtain ⟨hguA_nt, hgA_int, -⟩ := integrable_g_toReal_of_isMin hg hminA
  obtain ⟨hguB_nt, hgB_int, -⟩ := integrable_g_toReal_of_isMin hg hminB
  have hae_evalA := minHamiltonian_ae_eq_of_isSubproblemMin hΩ hg hminA
  have hae_evalB := minHamiltonian_ae_eq_of_isSubproblemMin hΩ hg hminB
  have hae_subA := subproblemMin_ae_mem_realSubdiff hΩ hg hminA
  let lhsFn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (g (uA x)).toReal - (g (uB x)).toReal + (charFun A x * pA x) * (uA x - uB x) +
      (charFun A x - charFun B x) * (β x + pA x * uB x)
  let rhsFn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    -(charFun (A ∩ B) x * ((μ / 2 : ℝ) * (uB x - uA x) ^ 2)) +
      (charFun A x - charFun B x) * (β x + (minHamiltonian g (pA x)).toReal)
  have hi_lhs : Integrable lhsFn μ_vol := by
    have hi_g := hgA_int.sub hgB_int
    have hi_p1 := integrable_sub_mul_adjoint hA pA uA uB
    have hi_p2 := integrable_diffChar_mul A B hA hB pA uB
    have hi_β : Integrable (fun x ↦ (charFun A x - charFun B x) * β x) μ_vol := by
      refine ((hβ.indicator₀ hA).sub (hβ.indicator₀ hB)).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    have hcomb := (hi_g.add hi_p1).add (hi_β.add hi_p2)
    refine hcomb.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [lhsFn, Pi.add_apply, Pi.sub_apply]; ring
  have hi_sq_AB : Integrable (fun x ↦ charFun (A ∩ B) x * ((μ / 2 : ℝ) * (uB x - uA x) ^ 2))
      μ_vol := by
    have hi : Integrable (fun x ↦ (μ / 2 : ℝ) * (uB x - uA x) ^ 2) μ_vol := by
      have hsq : Integrable (fun x ↦ ((uB - uA : Lp ℝ 2 μ_vol) x) ^ 2) μ_vol := by
        refine (L2.integrable_inner (𝕜 := ℝ) (uB - uA) (uB - uA)).congr (Eventually.of_forall ?_)
        intro x
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, sq]
      refine (hsq.const_mul (μ / 2)).congr ?_
      filter_upwards [Lp.coeFn_sub uB uA] with x hx
      rw [hx, Pi.sub_apply]
    refine (hi.indicator₀ (hA.inter hB)).congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A ∩ B <;> simp [hx]
  have hi_diffChar : Integrable (fun x ↦ (charFun A x - charFun B x) *
      (β x + (minHamiltonian g (pA x)).toReal)) μ_vol := by
    have hsum : Integrable (fun x ↦ β x + (minHamiltonian g (pA x)).toReal) μ_vol :=
      hβ.add hbarH_int
    refine ((hsum.indicator₀ hA).sub (hsum.indicator₀ hB)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  have hi_rhs : Integrable rhsFn μ_vol := hi_sq_AB.neg.add hi_diffChar
  have hae_point : ∀ᵐ x ∂μ_vol, lhsFn x ≤ rhsFn x := by
    filter_upwards [hguA_nt, hguB_nt, hae_evalA, hae_evalB, hae_subA, hbarH_nb]
      with x hgtA hgtB hEA hEB hsubA hbarH_nb_x
    dsimp only [lhsFn, rhsFn]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · have hquad := hμ.subgrad_quad_le hg hsubA (uB x)
      rw [← EReal.coe_toReal hgtA (hg.ne_bot _), ← EReal.coe_toReal hgtB (hg.ne_bot _),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hquad
      simp only [charFun_of_mem hxA, charFun_of_mem hxB, charFun_of_mem (mem_inter hxA hxB),
        sub_self, zero_mul, add_zero, one_mul] at hquad ⊢
      linarith
    · have huB0 : uB x = 0 := hEB.2 hxB
      have hbarH_A := (hEA.1 hxA).2
      have hnotAB : x ∉ A ∩ B := fun h ↦ hxB h.2
      rw [charFun_of_mem hxA, charFun_of_notMem hxB, charFun_of_notMem hnotAB, huB0, hg.map_zero,
        EReal.toReal_zero]
      dsimp only [pA] at hbarH_A ⊢
      rw [hbarH_A]
      ring_nf; exact le_rfl
    · have huA0 : uA x = 0 := hEA.2 hxA
      have hmin_pA : minHamiltonian g (pA x) ≤ hamiltonian g (uB x) (pA x) :=
        iInf_le (fun v ↦ hamiltonian g v (pA x)) (uB x)
      have hbarH_nt : minHamiltonian g (pA x) ≠ ⊤ := minHamiltonian_ne_top hg.map_zero (pA x)
      rw [hamiltonian_def, ← EReal.coe_toReal hbarH_nt hbarH_nb_x,
        ← EReal.coe_toReal hgtB (hg.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_pA
      have hnotAB : x ∉ A ∩ B := fun h ↦ hxA h.1
      rw [charFun_of_notMem hxA, charFun_of_mem hxB, charFun_of_notMem hnotAB, huA0, hg.map_zero,
        EReal.toReal_zero]
      linarith
    · have huA0 : uA x = 0 := hEA.2 hxA
      have huB0 : uB x = 0 := hEB.2 hxB
      rw [charFun_of_notMem hxA, charFun_of_notMem hxB, huA0, huB0, hg.map_zero]
      simp
  have hint_mono := integral_mono_ae hi_lhs hi_rhs hae_point
  have hrhs_eq : ∫ x, rhsFn x ∂μ_vol =
      -(μ / 2 * ∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol) +
        ∫ x, (charFun A x - charFun B x) * (β x + (minHamiltonian g (pA x)).toReal) ∂μ_vol := by
    have hadd : ∫ x, rhsFn x ∂μ_vol =
        ∫ x, -(charFun (A ∩ B) x * ((μ / 2 : ℝ) * (uB x - uA x) ^ 2)) ∂μ_vol +
          ∫ x, (charFun A x - charFun B x) *
            (β x + (minHamiltonian g (pA x)).toReal) ∂μ_vol :=
      integral_add hi_sq_AB.neg hi_diffChar
    rw [hadd, integral_neg,
      ← setIntegral_eq_integral_charFun_mul (hA.inter hB) (fun x ↦ (μ / 2 : ℝ) * (uB x - uA x) ^ 2),
      integral_const_mul]
  dsimp only [μ_vol, lhsFn] at hdiff hint_mono hrhs_eq
  linarith [hdiff, hint_mono, hrhs_eq]

/-- **One-sided expansion of the value function** (Lemma 3.5, `top.tex:695–705`): under
`(A1)`–`(A4)` and `(A6)`,
`J(A) - J(B) + (μ/2) ∫_{A ∩ B} (u_B - u_A)² + (1/2) ‖y_B - y_A‖² ≤ ∫_Ω (χ_A - χ_B) (β +
barH(p_A))` (for the $\mu = 0$ case under `(A4')`, see `lem_expJ_nsc`). -/
theorem lem_expJ {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    {uA uB : Lp ℝ 2 (volume.restrict Ω)}
    (hminA : IsSubproblemMin Ω S yd g β A hA uA)
    (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB +
        (μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω)) +
        (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 ≤
      ∫ x, (charFun A x - charFun B x) *
        (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal) ∂(volume.restrict Ω) :=
  lem_expJ_of_integrable hΩ hg hμ.toIsStrongConvexCost hβ hA hB hminA hminB
    (Eventually.of_forall fun _ ↦ minHamiltonian_ne_bot_of_isStrongConvexCost hg hμ _)
    (integrable_minHamiltonian_of_isStrongConvexCost hΩ (S := S) (yd := yd) hg hμ hA uA)

/-- **Higher-order expansion of the value function** (Theorem 3.6, `top.tex:756–767`): under
`(A1)`–`(A6)` (for `6 < q ≤ ∞`),
`|J(A) - J(B) - ∫_Ω (χ_A - χ_B)(β + barH(p_B))| + (μ/2) ∫_{A ∩ B} (u_B - u_A)² +
(1/2) ‖y_B - y_A‖² ≤ P * K * |A ∆ B|^{3(1/2 - 1/q)}`. -/
theorem thm_exp_valuef {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    {uA uB : Lp ℝ 2 (volume.restrict Ω)}
    (hminA : IsSubproblemMin Ω S yd g β A hA uA)
    (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    |valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB -
        ∫ x, (charFun A x - charFun B x) *
          (β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal)
          ∂(volume.restrict Ω)| +
      (μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω)) +
      (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 ≤
      boundP hS μ * stabilityConstK hS μ *
        ((volume.restrict Ω).real (A ∆ B)) ^ (3 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  let pA := adjointOf Ω S yd A hA uA
  let pB := adjointOf Ω S yd B hB uB
  let yA := stateOf Ω S A hA uA
  let yB := stateOf Ω S B hB uB
  have hbarH_intA :=
    integrable_minHamiltonian_of_isStrongConvexCost hΩ (S := S) (yd := yd) hg hμ hA uA
  have hbarH_intB :=
    integrable_minHamiltonian_of_isStrongConvexCost hΩ (S := S) (yd := yd) hg hμ hB uB
  have hexpAB := lem_expJ hΩ hg hμ hβ hA hB hminA hminB
  have hexpBA := lem_expJ hΩ hg hμ hβ hB hA hminB hminA
  have hq2 : (2 : ℝ≥0∞) ≤ q := le_trans (by norm_num) hS.six_lt_q.le
  obtain ⟨hlip_mem, -, hlip_le⟩ := lem_barH_lipschitz hΩ hg hμ hS hA hB hminA hminB
  have hholder := integral_diffChar_sub_barH_le hΩ hA hB hq2 hlip_mem
  have hrpow_mul : (μ_vol.real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) *
      (μ_vol.real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) =
      (μ_vol.real (A ∆ B)) ^ (3 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) := by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ_vol) (s := A ∆ B)) with hm0 | hmpos
    · rw [← hm0]
      have h1pos : 0 < (1 : ℝ) - 2 * (q⁻¹).toReal := by
        have hqinv : (q⁻¹).toReal < 1 / 6 := by
          rcases eq_or_ne q ⊤ with rfl | hqt
          · simp
          · have hlt : (6 : ℝ≥0∞) < q := hS.six_lt_q
            have h6 : ((6 : ℝ≥0∞)⁻¹).toReal = 1 / 6 := by simp [one_div]
            have hq0 : q ≠ 0 := (lt_trans (by norm_num) hlt).ne'
            rw [← h6, ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hq0) (by simp)]
            exact ENNReal.inv_lt_inv.mpr hlt
        linarith
      have h2pos : 0 < (1 / 2 : ℝ) - (q⁻¹).toReal := by linarith
      have h3pos : 0 < 3 * ((1 / 2 : ℝ) - (q⁻¹).toReal) := by linarith
      rw [Real.zero_rpow h1pos.ne', Real.zero_rpow h2pos.ne', zero_mul, Real.zero_rpow h3pos.ne']
    · rw [← Real.rpow_add hmpos]
      congr 1; ring
  have herr_le : |∫ x, (charFun A x - charFun B x) *
      ((minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal) ∂μ_vol| ≤
      boundP hS μ * stabilityConstK hS μ *
        (μ_vol.real (A ∆ B)) ^ (3 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) := by
    calc |∫ x, (charFun A x - charFun B x) *
            ((minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal) ∂μ_vol|
        ≤ (μ_vol.real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) *
            (eLpNorm (fun x ↦ (minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal)
              (q / 2) μ_vol).toReal := hholder
      _ ≤ (μ_vol.real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) *
            (boundP hS μ * stabilityConstK hS μ *
              (μ_vol.real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal)) :=
          mul_le_mul_of_nonneg_left hlip_le (Real.rpow_nonneg measureReal_nonneg _)
      _ = boundP hS μ * stabilityConstK hS μ *
            ((μ_vol.real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) *
              (μ_vol.real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal)) := by ring
      _ = boundP hS μ * stabilityConstK hS μ *
            (μ_vol.real (A ∆ B)) ^ (3 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) := by rw [hrpow_mul]
  have hi_βH_A : Integrable (fun x ↦ (charFun A x - charFun B x) *
      (β x + (minHamiltonian g (pA x)).toReal)) μ_vol := by
    refine ((hβ.add hbarH_intA).indicator₀ hA).sub ((hβ.add hbarH_intA).indicator₀ hB) |>.congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [pA]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, Pi.add_apply]
  have hi_βH_B : Integrable (fun x ↦ (charFun A x - charFun B x) *
      (β x + (minHamiltonian g (pB x)).toReal)) μ_vol := by
    refine ((hβ.add hbarH_intB).indicator₀ hA).sub ((hβ.add hbarH_intB).indicator₀ hB) |>.congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [pB]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, Pi.add_apply]
  have hi_diff_barH : Integrable (fun x ↦ (charFun A x - charFun B x) *
      ((minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal)) μ_vol := by
    refine (hi_βH_A.sub hi_βH_B).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]; ring
  have hsplit_int : ∫ x, (charFun A x - charFun B x) *
        (β x + (minHamiltonian g (pA x)).toReal) ∂μ_vol -
      ∫ x, (charFun A x - charFun B x) *
        (β x + (minHamiltonian g (pB x)).toReal) ∂μ_vol =
      ∫ x, (charFun A x - charFun B x) *
        ((minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal) ∂μ_vol := by
    rw [← integral_sub hi_βH_A hi_βH_B]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hrev_int : ∫ x, (charFun B x - charFun A x) *
      (β x + (minHamiltonian g (pB x)).toReal) ∂μ_vol =
      - ∫ x, (charFun A x - charFun B x) * (β x + (minHamiltonian g (pB x)).toReal) ∂μ_vol := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hrev_AB : ∫ x in B ∩ A, (uA x - uB x) ^ 2 ∂μ_vol =
      ∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol := by
    rw [inter_comm B A]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hrev_norm : ‖stateOf Ω S A hA uA - stateOf Ω S B hB uB‖ = ‖yB - yA‖ :=
    norm_sub_rev _ _
  have hlower : ∫ x, (charFun A x - charFun B x) * (β x + (minHamiltonian g (pB x)).toReal) ∂μ_vol +
      ((μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol) +
        (1 / 2 : ℝ) * ‖yB - yA‖ ^ 2) ≤
      valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB := by
    rw [hrev_int, hrev_AB, hrev_norm] at hexpBA
    linarith
  have hupper : valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB +
      (μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol) +
      (1 / 2 : ℝ) * ‖yB - yA‖ ^ 2 ≤
      ∫ x, (charFun A x - charFun B x) * (β x + (minHamiltonian g (pB x)).toReal) ∂μ_vol +
        boundP hS μ * stabilityConstK hS μ *
          (μ_vol.real (A ∆ B)) ^ (3 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) := by
    have h1 : ∫ x, (charFun A x - charFun B x) * (β x + (minHamiltonian g (pA x)).toReal) ∂μ_vol -
        ∫ x, (charFun A x - charFun B x) * (β x + (minHamiltonian g (pB x)).toReal) ∂μ_vol ≤
        boundP hS μ * stabilityConstK hS μ *
          (μ_vol.real (A ∆ B)) ^ (3 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) := by
      rw [hsplit_int]; exact (le_abs_self _).trans herr_le
    linarith
  set D : ℝ := valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB -
    ∫ x, (charFun A x - charFun B x) * (β x + (minHamiltonian g (pB x)).toReal) ∂μ_vol
  set Q : ℝ := (μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol) +
    (1 / 2 : ℝ) * ‖yB - yA‖ ^ 2
  set E : ℝ := boundP hS μ * stabilityConstK hS μ *
    (μ_vol.real (A ∆ B)) ^ (3 * ((1 / 2 : ℝ) - (q⁻¹).toReal))
  have hQ_nn : 0 ≤ Q := add_nonneg
    (mul_nonneg (div_nonneg hμ.mu_pos.le zero_le_two) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (by norm_num) (sq_nonneg _))
  have hE_nn : 0 ≤ E := mul_nonneg
    (mul_nonneg (boundP_pos hS μ).le (stabilityConstK_pos hS hμ.mu_pos).le)
    (Real.rpow_nonneg measureReal_nonneg _)
  have hD_le : D + Q ≤ E := by dsimp only [D, Q, E]; linarith
  have hD_ge : Q ≤ D := by dsimp only [D]; linarith [hlower]
  have hcomb : |D| + Q ≤ E := by
    rw [abs_of_nonneg (hQ_nn.trans hD_ge)]
    exact hD_le
  simpa only [D, Q, E, add_assoc] using hcomb

/-- **Strengthened stability estimate** (Section 3, lines 796–802): under `(A1)`–`(A6)`
(`6 < q ≤ ∞`), `‖uB - uA‖_{L²(A ∩ B)} + ‖yB - yA‖_Y ≤ K' * |A ∆ B|^{(3/2)(1/2 - 1/q)}`. -/
theorem thm_exp_valuef_stability {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω)) :
    ∃ K' > 0, ∀ {A B : Set (EuclideanSpace ℝ (Fin d))}
      (hA : NullMeasurableSet A (volume.restrict Ω))
      (hB : NullMeasurableSet B (volume.restrict Ω))
      {uA uB : Lp ℝ 2 (volume.restrict Ω)},
      IsSubproblemMin Ω S yd g β A hA uA → IsSubproblemMin Ω S yd g β B hB uB →
        Real.sqrt (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω)) +
          ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ≤
          K' * ((volume.restrict Ω).real (A ∆ B)) ^
            ((3 / 2 : ℝ) * ((1 / 2 : ℝ) - (q⁻¹).toReal)) := by
  let P := boundP hS μ
  let K := stabilityConstK hS μ
  have hP := boundP_pos hS μ
  have hK := stabilityConstK_pos hS hμ.mu_pos
  let c : ℝ := min (μ / 2) (1 / 2)
  have hc_pos : 0 < c := lt_min (half_pos hμ.mu_pos) (by norm_num)
  let K' : ℝ := Real.sqrt (2 * (P * K) / c)
  refine ⟨K', Real.sqrt_pos.mpr (by positivity), fun {A B} hA hB {uA uB} hminA hminB ↦ ?_⟩
  have hexp := thm_exp_valuef hΩ hg hμ hS hβ hA hB hminA hminB
  let a : ℝ := Real.sqrt (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω))
  let b : ℝ := ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖
  have ha_sq : a ^ 2 = ∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω) :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hquad : c * (a ^ 2 + b ^ 2) ≤ P * K *
      ((volume.restrict Ω).real (A ∆ B)) ^ (3 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) := by
    have h1 : c * a ^ 2 ≤ (μ / 2) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω)) := by
      rw [ha_sq]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h2 : c * b ^ 2 ≤ (1 / 2 : ℝ) * b ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have h3 : (μ / 2) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω)) +
        (1 / 2 : ℝ) * b ^ 2 ≤
        P * K * ((volume.restrict Ω).real (A ∆ B)) ^ (3 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) := by
      linarith [abs_nonneg (valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB -
        ∫ x, (charFun A x - charFun B x) *
          (β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) ∂(volume.restrict Ω))]
    linarith
  have hsum_sq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have hcs : c * (a + b) ^ 2 ≤ 2 * (P * K) *
      ((volume.restrict Ω).real (A ∆ B)) ^ (3 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) := by
    calc c * (a + b) ^ 2 ≤ c * (2 * (a ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_left hsum_sq hc_pos.le
      _ = 2 * (c * (a ^ 2 + b ^ 2)) := by ring
      _ ≤ 2 * (P * K * ((volume.restrict Ω).real (A ∆ B)) ^ (3 * ((1 / 2 : ℝ) - (q⁻¹).toReal))) :=
          mul_le_mul_of_nonneg_left hquad zero_le_two
      _ = _ := by ring
  have hrpow_sq : ((volume.restrict Ω).real (A ∆ B)) ^ (3 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) =
      (((volume.restrict Ω).real (A ∆ B)) ^ ((3 / 2 : ℝ) * ((1 / 2 : ℝ) - (q⁻¹).toReal))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]
    congr 1; norm_num; ring
  have hdiv : (a + b) ^ 2 ≤ (K' * ((volume.restrict Ω).real (A ∆ B)) ^
      ((3 / 2 : ℝ) * ((1 / 2 : ℝ) - (q⁻¹).toReal))) ^ 2 := by
    rw [mul_pow, ← hrpow_sq, show K' ^ 2 = 2 * (P * K) / c from Real.sq_sqrt (by positivity)]
    rw [div_mul_eq_mul_div, le_div_iff₀' hc_pos]
    exact hcs
  have hrhs_nn : 0 ≤ K' * ((volume.restrict Ω).real (A ∆ B)) ^
      ((3 / 2 : ℝ) * ((1 / 2 : ℝ) - (q⁻¹).toReal)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg measureReal_nonneg _)
  nlinarith [add_nonneg (Real.sqrt_nonneg (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω)))
    (norm_nonneg (stateOf Ω S B hB uB - stateOf Ω S A hA uA)), hrhs_nn]

/-- **Improved stability under adjoint smoothing Remark** (Section 3, lines 805–812):
under `(A1)`–`(A4)`, `(A6)`, and `(A5')` (`HasAdjointSmoothing S q`) with `6 < q ≤ ∞`,
`‖uB - uA‖_{L²(A ∩ B)} + ‖yB - yA‖_Y ≤ K' * |A ∆ B|^{2(1/2 - 1/q)}`. -/
theorem thm_exp_valuef_adjoint_remark {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} (yd : Y)
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hSadj : HasAdjointSmoothing S q) (hq6 : 6 < q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω)) :
    ∃ K' > 0, ∀ {A B : Set (EuclideanSpace ℝ (Fin d))}
      (hA : NullMeasurableSet A (volume.restrict Ω))
      (hB : NullMeasurableSet B (volume.restrict Ω))
      {uA uB : Lp ℝ 2 (volume.restrict Ω)},
      IsSubproblemMin Ω S yd g β A hA uA → IsSubproblemMin Ω S yd g β B hB uB →
        Real.sqrt (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω)) +
          ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ≤
          K' * ((volume.restrict Ω).real (A ∆ B)) ^ (2 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  let hS := hSadj.toHasSmoothingOperator hq6 yd
  let Tstar := sstarLift hSadj
  let P := boundP hS μ
  let c : ℝ := min (μ / 2) (1 / 2)
  have hc_pos : 0 < c := lt_min (half_pos hμ.mu_pos) (by norm_num)
  have hP := boundP_pos hS μ
  let C₁ : ℝ := 2 * (P * ‖Tstar‖) / c
  have hC1_nn : 0 ≤ C₁ := by positivity
  let K' : ℝ := max 1 (2 * C₁)
  refine ⟨K', by positivity, fun {A B} hA hB {uA uB} hminA hminB ↦ ?_⟩
  let pA := adjointOf Ω S yd A hA uA
  let pB := adjointOf Ω S yd B hB uB
  let yA := stateOf Ω S A hA uA
  let yB := stateOf Ω S B hB uB
  have hbarH_intA :=
    integrable_minHamiltonian_of_isStrongConvexCost hΩ (S := S) (yd := yd) hg hμ hA uA
  have hbarH_intB :=
    integrable_minHamiltonian_of_isStrongConvexCost hΩ (S := S) (yd := yd) hg hμ hB uB
  have hexpAB := lem_expJ hΩ hg hμ hβ hA hB hminA hminB
  have hexpBA := lem_expJ hΩ hg hμ hβ hB hA hminB hminA
  have hrev_int : ∫ x, (charFun B x - charFun A x) *
      (β x + (minHamiltonian g (pB x)).toReal) ∂μ_vol =
      - ∫ x, (charFun A x - charFun B x) * (β x + (minHamiltonian g (pB x)).toReal) ∂μ_vol := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hrev_AB : ∫ x in B ∩ A, (uA x - uB x) ^ 2 ∂μ_vol =
      ∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol := by
    rw [inter_comm B A]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hrev_norm : ‖yA - yB‖ = ‖yB - yA‖ := norm_sub_rev _ _
  have hi_βH_A : Integrable (fun x ↦ (charFun A x - charFun B x) *
      (β x + (minHamiltonian g (pA x)).toReal)) μ_vol := by
    refine ((hβ.add hbarH_intA).indicator₀ hA).sub ((hβ.add hbarH_intA).indicator₀ hB) |>.congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [pA]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, Pi.add_apply]
  have hi_βH_B : Integrable (fun x ↦ (charFun A x - charFun B x) *
      (β x + (minHamiltonian g (pB x)).toReal)) μ_vol := by
    refine ((hβ.add hbarH_intB).indicator₀ hA).sub ((hβ.add hbarH_intB).indicator₀ hB) |>.congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [pB]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, Pi.add_apply]
  have hsum_exp : μ * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol) + ‖yB - yA‖ ^ 2 ≤
      ∫ x, (charFun A x - charFun B x) *
        ((minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal) ∂μ_vol := by
    have hadd : (μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol) +
        (1 / 2 : ℝ) * ‖yB - yA‖ ^ 2 +
        ((μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol) +
          (1 / 2 : ℝ) * ‖yB - yA‖ ^ 2) ≤
        ∫ x, (charFun A x - charFun B x) * (β x + (minHamiltonian g (pA x)).toReal) ∂μ_vol -
        ∫ x, (charFun A x - charFun B x) * (β x + (minHamiltonian g (pB x)).toReal) ∂μ_vol := by
      rw [hrev_int, hrev_AB, hrev_norm] at hexpBA
      linarith
    rw [← integral_sub hi_βH_A hi_βH_B] at hadd
    have heq : ∫ x, ((charFun A x - charFun B x) * (β x + (minHamiltonian g (pA x)).toReal) -
        (charFun A x - charFun B x) * (β x + (minHamiltonian g (pB x)).toReal)) ∂μ_vol =
        ∫ x, (charFun A x - charFun B x) *
          ((minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal) ∂μ_vol := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; ring
    linarith [hadd, heq]
  have hp_diff_y : (eLpNorm (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal ≤
      ‖Tstar‖ * ‖yB - yA‖ := by
    have hadj_diff : pA - pB = S.adjoint (yA - yB) := by
      dsimp only [pA, pB, yA, yB]
      rw [adjointOf_def, adjointOf_def, ← map_sub]
      congr 1; abel
    have hae : (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ_vol] ⇑(Tstar (yA - yB)) := by
      filter_upwards [Lp.coeFn_sub pA pB, sstarLift_coeFn hSadj (yA - yB)] with x hsub hlift
      have heq : (pA - pB : Lp ℝ 2 μ_vol) x = S.adjoint (yA - yB) x := by rw [hadj_diff]
      dsimp only [Tstar]
      rw [← hsub, heq, ← hlift]
    rw [eLpNorm_congr_ae hae, ← Lp.norm_def, ← norm_sub_rev yA yB]
    exact Tstar.le_opNorm (yA - yB)
  have hq2 : (2 : ℝ≥0∞) ≤ q := le_trans (by norm_num) hq6.le
  obtain ⟨hlip_mem, hlip_p, -⟩ := lem_barH_lipschitz hΩ hg hμ hS hA hB hminA hminB
  have hholder := (le_abs_self _).trans (integral_diffChar_sub_barH_le hΩ hA hB hq2 hlip_mem)
  let a : ℝ := Real.sqrt (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol)
  let b : ℝ := ‖yB - yA‖
  have ha_sq : a ^ 2 = ∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hc_le_ab : c * (a ^ 2 + b ^ 2) ≤ (μ / 2) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2 := by
    have h1 : c * a ^ 2 ≤ (μ / 2) * a ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : c * b ^ 2 ≤ (1 / 2 : ℝ) * b ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  have hmain_sq : 2 * c * (a ^ 2 + b ^ 2) ≤
      P * ‖Tstar‖ * (μ_vol.real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) * b := by
    have h2_eq : 2 * ((μ / 2) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2) = μ * a ^ 2 + b ^ 2 := by ring
    calc 2 * c * (a ^ 2 + b ^ 2)
        = 2 * (c * (a ^ 2 + b ^ 2)) := by ring
      _ ≤ 2 * ((μ / 2) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2) :=
          mul_le_mul_of_nonneg_left hc_le_ab zero_le_two
      _ = μ * a ^ 2 + b ^ 2 := h2_eq
      _ ≤ ∫ x, (charFun A x - charFun B x) *
            ((minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal) ∂μ_vol := by
          rw [ha_sq]; exact hsum_exp
      _ ≤ (μ_vol.real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) *
            (eLpNorm (fun x ↦ (minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal)
              (q / 2) μ_vol).toReal := hholder
      _ ≤ (μ_vol.real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) *
            (P * (eLpNorm (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal) :=
          mul_le_mul_of_nonneg_left hlip_p (Real.rpow_nonneg measureReal_nonneg _)
      _ ≤ (μ_vol.real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) * (P * (‖Tstar‖ * b)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_diff_y hP.le)
            (Real.rpow_nonneg measureReal_nonneg _)
      _ = P * ‖Tstar‖ * (μ_vol.real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) * b := by ring
  have hsum_sq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have hexp_eq : (1 - 2 * (q⁻¹).toReal) = 2 * ((1 / 2 : ℝ) - (q⁻¹).toReal) := by ring
  have hquad_sum : (a + b) ^ 2 ≤ K' * (μ_vol.real (A ∆ B)) ^ (2 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) *
      (a + b) := by
    have hmul : c * (a + b) ^ 2 ≤ 2 * c * (a ^ 2 + b ^ 2) := by
      calc c * (a + b) ^ 2 ≤ c * (2 * (a ^ 2 + b ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_sq hc_pos.le
        _ = 2 * c * (a ^ 2 + b ^ 2) := by ring
    have hcomb : c * (a + b) ^ 2 ≤
        P * ‖Tstar‖ * (μ_vol.real (A ∆ B)) ^ (2 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) * (a + b) := by
      calc c * (a + b) ^ 2 ≤ 2 * c * (a ^ 2 + b ^ 2) := hmul
        _ ≤ P * ‖Tstar‖ * (μ_vol.real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) * b := hmain_sq
        _ ≤ P * ‖Tstar‖ * (μ_vol.real (A ∆ B)) ^ (2 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) * (a + b) := by
            rw [← hexp_eq]
            refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) ?_
            exact mul_nonneg (mul_nonneg hP.le (norm_nonneg _))
              (Real.rpow_nonneg measureReal_nonneg _)
    have hdiv : (a + b) ^ 2 ≤
        (P * ‖Tstar‖ * (μ_vol.real (A ∆ B)) ^ (2 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) * (a + b)) / c :=
      (le_div_iff₀' hc_pos).mpr hcomb
    have hC_le : P * ‖Tstar‖ / c ≤ K' := by
      have h1 : P * ‖Tstar‖ / c ≤ C₁ := by
        dsimp only [C₁]
        exact (le_mul_of_one_le_left
          (div_nonneg (mul_nonneg hP.le (norm_nonneg Tstar)) hc_pos.le) one_le_two).trans_eq
          (mul_div_assoc 2 (P * ‖Tstar‖) c).symm
      exact h1.trans (le_trans (le_mul_of_one_le_left hC1_nn one_le_two) (le_max_right 1 (2 * C₁)))
    have hrhs_eq :
        (P * ‖Tstar‖ * (μ_vol.real (A ∆ B)) ^ (2 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) * (a + b)) / c =
        (P * ‖Tstar‖ / c) * (μ_vol.real (A ∆ B)) ^ (2 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) * (a + b) :=
      by ring
    calc (a + b) ^ 2
        ≤ (P * ‖Tstar‖ / c) * (μ_vol.real (A ∆ B)) ^ (2 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) *
            (a + b) := hdiv.trans_eq hrhs_eq
      _ ≤ K' * (μ_vol.real (A ∆ B)) ^ (2 * ((1 / 2 : ℝ) - (q⁻¹).toReal)) * (a + b) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg measureReal_nonneg _)) ?_
          exact add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rcases eq_or_lt_of_le (add_nonneg (Real.sqrt_nonneg (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol))
      (norm_nonneg (yB - yA))) with hab0 | habpos
  · change a + b ≤ _
    rw [← hab0]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg measureReal_nonneg _)
  · change a + b ≤ _
    have habpos' : 0 < a + b := habpos
    exact le_of_mul_le_mul_right (by simpa only [sq] using hquad_sum) habpos'

end HamiltonianAndExpansion

end Papers.arxiv_2211_12246

end

end
