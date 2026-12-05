module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rivu Bardhan, Cenep Ozel, Liliana Guran, "A
   generalization of Kannan and Fisher fixed point theorems with an application to Volterra type
   integral equations", arXiv:2202.01067 (v1), https://arxiv.org/abs/2202.01067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Interval.Set.Instances
public import Papers.arxiv_2202_01067.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Preliminary Fixed-Point Theorems and Concrete Unit-Interval Contraction Examples

This module formalizes the preliminary fixed-point theorems of Section 1 and all concrete
contraction examples of Section 2 in Bardhan, Özel, and Guran (`arXiv:2202.01067v1`) under
standard Lean axioms.

## Main declarations

- `geraghty_fixed_point`, `kannan_fixed_point`, `fisher_fixed_point`: classical Geraghty,
  Kannan, and Fisher fixed-point theorems on nonempty complete metric spaces.
- `alshumraniMax`, `alshumraniTwoPt`, `alshumraniSwap`, `alshumraniSwap_satisfies_literal_sq`,
  `not_exists_fixedPoint_alshumraniSwap`, `alshumrani_geraghty_fixed_point`: the three-term
  multi-tuple maximum distance functional, a two-point complete counterexample to the literal
  printed inequality omitting `β`, and the sharp repaired multi-tuple Geraghty fixed-point
  existence theorem for all arities `η ≥ 1`.
- `exKannanFinMap`, `isKannanGenContractionFin_exKannanFinMap`, `exKannanInfMap`,
  `isKannanGenContractionInf_exKannanInfMap`: discontinuous finite- and infinite-arity
  generalized Kannan contractions on `Set.Icc (0 : ℝ) 1`.
- `exLinearFinMap`, `exLinearInfMap`, `isFisherGenContractionFin_exLinearFinMap`,
  `isFisherGenContractionInf_exLinearInfMap`, `isHContraction_exLinearFinMap`,
  `isCContraction_exLinearFinMap`, `isGenCContraction_exLinearInfMap`: linear coordinate scaling
  witnesses on `Set.Icc (0 : ℝ) 1` for Fisher, $H^\alpha_\eta$, and $\mathcal{C}_\eta$
  contraction classes in finite and infinite arity.
- `exGenH275Map`, `isGenHContraction_exGenH275Map`: piecewise linear discontinuous witness for
  `IsGenHContraction` with parameters `α = 1 / 4` and `β = 1 / 4`.
- `exGenC508Map`, `isGenCContraction_exGenC508Map`, `isInfFixedPoint_exGenC508Map_zero`,
  `existsUnique_isInfFixedPoint_exGenC508Map`: piecewise quadratic discontinuous witness for
  `IsGenCContraction` with unique infinite-tuple fixed point `0`.
- `exGenH558Map`, `isGenHContraction_exGenH558Map`, `isInfFixedPoint_exGenH558Map_zero`,
  `existsUnique_isInfFixedPoint_exGenH558Map`: piecewise linear discontinuous witness for
  `IsGenHContraction` with `α = 1 / 2`, `β = 1 / 4`, and unique infinite-tuple fixed point `0`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2202.01067v1`)
- `main.tex:58-67` (Theorem 1.1): `geraghty_fixed_point`
- `main.tex:69-75` (Theorem 1.2): `kannan_fixed_point`
- `main.tex:77-83` (Theorem 1.3): `fisher_fixed_point`
- `main.tex:88-99` (Theorem 1.4): `alshumraniMax`, `alshumraniTwoPt`, `alshumraniSwap`,
  `alshumraniSwap_satisfies_literal_sq`, `not_exists_fixedPoint_alshumraniSwap`,
  `alshumrani_geraghty_fixed_point`
- `main.tex:153-159` (, Example 2.7): `exKannanFinMap`,
  `isKannanGenContractionFin_exKannanFinMap`
- `main.tex:168-170` (Example 2.9): `exKannanInfMap`,
  `isKannanGenContractionInf_exKannanInfMap`
- `main.tex:179-181` (, Example 2.11): `exLinearFinMap`,
  `isFisherGenContractionFin_exLinearFinMap`
- `main.tex:190-192` (Example 2.13): `exLinearInfMap`,
  `isFisherGenContractionInf_exLinearInfMap`
- `main.tex:264-266` (Example 2.23): `isHContraction_exLinearFinMap`
- `main.tex:275-280` (Example 2.25): `exGenH275Map`, `isGenHContraction_exGenH275Map`
- `main.tex:288-290` (, Example 2.27): `isCContraction_exLinearFinMap`
- `main.tex:298-300` (Example 2.29): `isGenCContraction_exLinearInfMap`
- `main.tex:508-516` (Example 2.31): `exGenC508Map`,
  `isGenCContraction_exGenC508Map`, `isInfFixedPoint_exGenC508Map_zero`,
  `existsUnique_isInfFixedPoint_exGenC508Map`
- `main.tex:558-566` (Example 2.36): `exGenH558Map`, `isGenHContraction_exGenH558Map`,
  `isInfFixedPoint_exGenH558Map_zero`, `existsUnique_isInfFixedPoint_exGenH558Map`

## Formalization Notes

- `main.tex:91-92` (`arXiv:2202.01067v1`, Theorem 1.4): the displayed inequality prints
  `d(U(w_1, …, w_η), U(w_2, …, w_{η+1})) ≤ M(…) M(…)`, omitting the Geraghty factor `β` that is
  explicitly introduced on `main.tex:94` (`where β ∈ G`). Under the literal `M · M` display,
  the swap map `alshumraniSwap` on the two-point complete metric space `alshumraniTwoPt = {0, 2}`
  satisfies `d ≤ 2 ≤ 2 · 2 = M · M` (`alshumraniSwap_satisfies_literal_sq`) while admitting no
  fixed point (`not_exists_fixedPoint_alshumraniSwap`). Restoring the factor `β(M) · M` yields
  the sharp multi-tuple Geraghty fixed-point theorem `alshumrani_geraghty_fixed_point` proved for
  all `η ≥ 1`.
-/

public section

namespace Papers.arxiv_2202_01067

open Filter Set Function

section PreliminaryFixedPointTheorems

/-- Geraghty's fixed-point theorem: on a nonempty complete metric space, every self-mapping `U`
satisfying `d(U x, U y) ≤ β(d(x, y)) d(x, y)` for a Geraghty auxiliary function `β` on `[0, ∞)`
admits a unique fixed point. -/
theorem geraghty_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {U : X → X} {β : ℝ → ℝ} (hβ : IsGeraghtyFunction β)
    (hU : ∀ x y : X, dist (U x) (U y) ≤ β (dist x y) * dist x y) :
    ∃! w : X, IsFixedPt U w :=
  hβ.existsUnique_fixedPt hU

/-- Kannan's fixed-point theorem: on a nonempty complete metric space, every self-mapping `U`
satisfying `d(U x, U y) ≤ c (d(U x, x) + d(U y, y))` with `c ∈ (0, 1 / 2)` admits a unique fixed
point. -/
theorem kannan_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {U : X → X} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hU : ∀ x y : X, dist (U x) (U y) ≤ c * (dist (U x) x + dist (U y) y)) :
    ∃! w : X, IsFixedPt U w := by
  have hK : IsKannanContraction c U := by
    rw [isKannanContraction_iff]
    refine ⟨hc0.le, hc1, fun x y ↦ ?_⟩
    simpa only [dist_comm x (U x), dist_comm y (U y)] using hU x y
  exact hK.existsUnique_fixedPt

/-- Fisher's fixed-point theorem: on a nonempty complete metric space, every self-mapping `U`
satisfying `d(U x, U y) ≤ c (d(U x, y) + d(U y, x))` with `c ∈ (0, 1 / 2)` admits a unique fixed
point. -/
theorem fisher_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {U : X → X} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hU : ∀ x y : X, dist (U x) (U y) ≤ c * (dist (U x) y + dist (U y) x)) :
    ∃! w : X, IsFixedPt U w := by
  have hC : IsChatterjeaContraction c U := by
    rw [isChatterjeaContraction_iff]
    refine ⟨hc0.le, hc1, fun x y ↦ ?_⟩
    rw [dist_comm x (U y), dist_comm y (U x), add_comm]
    exact hU x y
  exact hC.existsUnique_fixedPt

/-- Three-term multi-tuple maximum functional
`max {d(u_{η-1}, v_{η-1}), d(u_{η-1}, U u), d(v_{η-1}, U v)}` associated with an `η`-ary operator
`U : (Fin η → X) → X`. -/
def alshumraniMax {X : Type*} [PseudoMetricSpace X] {η : ℕ} [NeZero η]
    (U : (Fin η → X) → X) (u v : Fin η → X) : ℝ :=
  max (dist (u (etaLast η)) (v (etaLast η)))
    (max (dist (u (etaLast η)) (U u)) (dist (v (etaLast η)) (U v)))

lemma alshumraniMax_def {X : Type*} [PseudoMetricSpace X] {η : ℕ} [NeZero η]
    (U : (Fin η → X) → X) :
    alshumraniMax U = fun u v ↦
      max (dist (u (etaLast η)) (v (etaLast η)))
        (max (dist (u (etaLast η)) (U u)) (dist (v (etaLast η)) (U v))) := by rfl

@[simp, grind =]
lemma alshumraniMax_apply {X : Type*} [PseudoMetricSpace X] {η : ℕ} [NeZero η]
    (U : (Fin η → X) → X) (u v : Fin η → X) :
    alshumraniMax U u v =
      max (dist (u (etaLast η)) (v (etaLast η)))
        (max (dist (u (etaLast η)) (U u)) (dist (v (etaLast η)) (U v))) := by rfl

lemma alshumraniMax_nonneg {X : Type*} [PseudoMetricSpace X] {η : ℕ} [NeZero η]
    (U : (Fin η → X) → X) (u v : Fin η → X) :
    0 ≤ alshumraniMax U u v :=
  le_max_of_le_left dist_nonneg

/-- Two-point closed subspace `{0, 2} ⊆ ℝ` witnessing that the literal quadratic inequality
`d(U u, U v) ≤ M(u, v) · M(u, v)` without a Geraghty factor fails to force a fixed point. -/
def alshumraniTwoPt : Set ℝ := {0, 2}

lemma alshumraniTwoPt_def : alshumraniTwoPt = ({0, 2} : Set ℝ) := by rfl

@[simp, grind =]
lemma mem_alshumraniTwoPt_iff {x : ℝ} : x ∈ alshumraniTwoPt ↔ x = 0 ∨ x = 2 := by
  simp [alshumraniTwoPt_def]

/-- `alshumraniTwoPt` is closed in `ℝ`. -/
theorem isClosed_alshumraniTwoPt : IsClosed alshumraniTwoPt := by
  rw [alshumraniTwoPt_def]
  exact isClosed_singleton.union isClosed_singleton

/-- `alshumraniTwoPt` is a complete metric space under the induced metric from `ℝ`. -/
instance instCompleteSpaceAlshumraniTwoPt : CompleteSpace alshumraniTwoPt :=
  isClosed_alshumraniTwoPt.completeSpace_coe

/-- `alshumraniTwoPt` is nonempty. -/
instance instNonemptyAlshumraniTwoPt : Nonempty alshumraniTwoPt :=
  ⟨⟨0, by simp⟩⟩

/-- `alshumraniTwoPt` contains two distinct points `0` and `2`. -/
instance instNontrivialAlshumraniTwoPt : Nontrivial alshumraniTwoPt :=
  ⟨⟨0, by simp⟩, ⟨2, by simp⟩, fun h ↦ by norm_num [Subtype.ext_iff] at h⟩

/-- Fixed-point-free swap operator on `Fin 1 → alshumraniTwoPt` exchanging `0` and `2`. -/
noncomputable def alshumraniSwap (u : Fin 1 → alshumraniTwoPt) : alshumraniTwoPt :=
  ⟨2 - (u 0).1, by
    rcases mem_alshumraniTwoPt_iff.mp (u 0).2 with h | h <;> simp [h]⟩

lemma alshumraniSwap_def :
    alshumraniSwap = fun u : Fin 1 → alshumraniTwoPt ↦
      ⟨2 - (u 0).1, by
        rcases mem_alshumraniTwoPt_iff.mp (u 0).2 with h | h <;> simp [h]⟩ := by rfl

@[simp, grind =]
lemma coe_alshumraniSwap (u : Fin 1 → alshumraniTwoPt) :
    (alshumraniSwap u : ℝ) = 2 - (u 0).1 := by rfl

/-- On the two-point complete metric space `alshumraniTwoPt`, the swap map `alshumraniSwap`
satisfies the literal squared inequality `d(U u, U v) ≤ M(u, v) · M(u, v)` for every pair of
consecutive `1`-windows. -/
theorem alshumraniSwap_satisfies_literal_sq (w : Fin 2 → alshumraniTwoPt) :
    dist (alshumraniSwap (fun i ↦ w i.castSucc)) (alshumraniSwap (fun i ↦ w i.succ)) ≤
      alshumraniMax alshumraniSwap (fun i ↦ w i.castSucc) (fun i ↦ w i.succ) *
        alshumraniMax alshumraniSwap (fun i ↦ w i.castSucc) (fun i ↦ w i.succ) := by
  have hlast : etaLast 1 = 0 := Fin.eq_zero _
  simp only [alshumraniMax_apply, hlast, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Subtype.dist_eq, coe_alshumraniSwap, Real.dist_eq]
  rcases w 0 with ⟨x0, hx0⟩
  rcases w 1 with ⟨x1, hx1⟩
  rcases mem_alshumraniTwoPt_iff.mp hx0 with rfl | rfl <;>
    rcases mem_alshumraniTwoPt_iff.mp hx1 with rfl | rfl <;> norm_num

/-- `alshumraniSwap` admits no Prešić fixed point on `alshumraniTwoPt`. -/
theorem not_exists_fixedPoint_alshumraniSwap :
    ¬ ∃ w : alshumraniTwoPt, IsPresicFixedPoint alshumraniSwap w := by
  rintro ⟨⟨x, hx⟩, hfp⟩
  rw [isPresicFixedPoint_iff, Subtype.ext_iff, coe_alshumraniSwap] at hfp
  rcases mem_alshumraniTwoPt_iff.mp hx with rfl | rfl <;> norm_num at hfp

private lemma tendsto_zero_of_le_add_geraghty_max {β : ℝ → ℝ} (hβ : IsGeraghtyFunction β)
    {a e c : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (he : ∀ k, 0 ≤ e k)
    (he0 : Tendsto e atTop (nhds 0)) (hc0 : Tendsto c atTop (nhds 0))
    (hle : ∀ k, a k ≤ e k + β (max (c k) (a k)) * max (c k) (a k)) :
    Tendsto a atTop (nhds 0) := by
  classical
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hbad⟩ := hnot
  choose φ hφ_ge hφ_dist using hbad
  have hφ_δ : ∀ k, δ ≤ a (φ k) := fun k ↦ by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (ha (φ k))] using hφ_dist k
  have hφ_top : Tendsto φ atTop atTop := tendsto_atTop_mono hφ_ge tendsto_id
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hc0.comp hφ_top).eventually (gt_mem_nhds hδ))
  let ψ : ℕ → ℕ := fun k ↦ φ (k + K)
  let u : ℕ → ℝ := fun k ↦ a (ψ k)
  have hψ_top : Tendsto ψ atTop atTop := hφ_top.comp (tendsto_add_atTop_nat K)
  have hu_δ : ∀ k, δ ≤ u k := fun k ↦ hφ_δ (k + K)
  have hu_pos : ∀ k, 0 < u k := fun k ↦ lt_of_lt_of_le hδ (hu_δ k)
  rcases isGeraghtyFunction_iff.mp hβ with ⟨hβ_range, hβ_lim⟩
  have hlow : Tendsto (fun k ↦ 1 - e (ψ k) / δ) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((he0.comp hψ_top).div_const δ)
  have hβ_tend : Tendsto (fun k ↦ β (u k)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k ↦ ?_) (fun k ↦ (hβ_range (u k) (hu_pos k).le).2.le)
    have hc_le : c (ψ k) ≤ u k :=
      (hK (k + K) (Nat.le_add_left K k)).le.trans (hu_δ k)
    have hstep : u k ≤ e (ψ k) + β (u k) * u k := by
      simpa only [u, max_eq_right hc_le] using hle (ψ k)
    have hdiv1 : e (ψ k) / u k ≤ e (ψ k) / δ :=
      div_le_div_of_nonneg_left (he (ψ k)) hδ (hu_δ k)
    have hdiv2 : 1 - e (ψ k) / u k ≤ β (u k) := by
      rw [show 1 - e (ψ k) / u k = (u k - e (ψ k)) / u k by
        rw [sub_div, div_self (hu_pos k).ne']]
      exact (div_le_iff₀ (hu_pos k)).mpr (by linarith)
    linarith
  have hu0 : Tendsto u atTop (nhds 0) := hβ_lim u (fun k ↦ (hu_pos k).le) hβ_tend
  linarith [ge_of_tendsto hu0 (Eventually.of_forall hu_δ)]

private lemma tendsto_zero_of_geraghty_step_max {β : ℝ → ℝ} (hβ : IsGeraghtyFunction β)
    {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (hstep : ∀ n, d (n + 1) ≤ β (max (d n) (d (n + 1))) * max (d n) (d (n + 1))) :
    Tendsto d atTop (nhds 0) := by
  rcases isGeraghtyFunction_iff.mp hβ with ⟨hβ_range, hβ_lim⟩
  have hanti_step : ∀ n, d (n + 1) ≤ d n := fun n ↦ by
    by_contra hlt
    have hgt : d n < d (n + 1) := not_le.mp hlt
    have hpos : 0 < d (n + 1) := lt_of_le_of_lt (hd n) hgt
    have h1 : d (n + 1) ≤ β (d (n + 1)) * d (n + 1) := by
      simpa only [max_eq_right hgt.le] using hstep n
    have h2 : β (d (n + 1)) * d (n + 1) < 1 * d (n + 1) :=
      mul_lt_mul_of_pos_right (hβ_range (d (n + 1)) hpos.le).2 hpos
    linarith
  have hanti : Antitone d := antitone_nat_of_succ_le hanti_step
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hd n⟩
  let L : ℝ := ⨅ n, d n
  have htend : Tendsto d atTop (nhds L) := tendsto_atTop_ciInf hanti hbdd
  have hL_nn : 0 ≤ L := le_ciInf hd
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · rwa [← hL0] at htend
  · exfalso
    have hd_ge : ∀ n, L ≤ d n := ciInf_le hbdd
    have hd_pos : ∀ n, 0 < d n := fun n ↦ lt_of_lt_of_le hL_pos (hd_ge n)
    have hlow : Tendsto (fun n ↦ L / d n) atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := L)).div htend hL_pos.ne'
      rwa [div_self hL_pos.ne'] at h
    have hβ_tend : Tendsto (fun n ↦ β (d n)) atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n ↦ ?_) (fun n ↦ (hβ_range (d n) (hd n)).2.le)
      have hle : d (n + 1) ≤ β (d n) * d n := by
        simpa only [max_eq_left (hanti_step n)] using hstep n
      exact (div_le_iff₀ (hd_pos n)).mpr ((hd_ge (n + 1)).trans hle)
    exact hL_pos.ne' (tendsto_nhds_unique htend (hβ_lim d hd hβ_tend))

private lemma tendsto_dist_add_const_of_step_zero {X : Type*} [PseudoMetricSpace X] {x : ℕ → X}
    (hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (nhds 0)) (p : ℕ) :
    Tendsto (fun n ↦ dist (x n) (x (n + p))) atTop (nhds 0) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hshift : Tendsto (fun n ↦ dist (x (n + p)) (x (n + p + 1))) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat p).mpr hstep
    have hup : Tendsto (fun n ↦ dist (x n) (x (n + p)) + dist (x (n + p)) (x (n + p + 1)))
        atTop (nhds 0) := by
      simpa using ih.add hshift
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle (x n) (x (n + p)) (x (n + (p + 1))))

private lemma exists_subseq_atTop_of_not_cauchySeq {X : Type*} [PseudoMetricSpace X] {x : ℕ → X}
    (hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (nhds 0))
    (hcauchy : ¬ CauchySeq x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ, Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧
      (∀ k, ε ≤ dist (x (m k)) (x (n k))) ∧
      Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (nhds ε) := by
  classical
  rw [Metric.cauchySeq_iff] at hcauchy
  push Not at hcauchy
  obtain ⟨ε, hε, hbad⟩ := hcauchy
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep (ε / 2) (half_pos hε)
  have hstep_lt : ∀ j ≥ N₀, dist (x j) (x (j + 1)) < ε / 2 := fun j hj ↦ by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hN₀ j hj
  have hmin_nat : ∀ {P : ℕ → Prop}, (∃ d, P d) → ∃ d, P d ∧ ∀ j < d, ¬ P j := by
    intro P ⟨d₀, hd₀⟩
    induction d₀ using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hlt : ∃ j < d, P j
      · obtain ⟨j, hjd, hj⟩ := hlt
        exact ih j hjd hj
      · push Not at hlt
        exact ⟨d, hd₀, hlt⟩
  have hex : ∀ k : ℕ, ∃ m prev : ℕ, k ≤ m ∧ k ≤ prev ∧
      ε ≤ dist (x m) (x (prev + 1)) ∧ dist (x m) (x prev) < ε := fun k ↦ by
    obtain ⟨a, ha, b, hb, hab_dist⟩ := hbad (k + N₀)
    have hab_ne : a ≠ b := by
      rintro rfl
      rw [dist_self] at hab_dist
      linarith
    have hdist_mm : ε ≤ dist (x (min a b)) (x (max a b)) := by
      rcases le_total a b with hle | hle
      · simpa only [min_eq_left hle, max_eq_right hle] using hab_dist
      · simpa only [min_eq_right hle, max_eq_left hle, dist_comm] using hab_dist
    have hmin_ge : k + N₀ ≤ min a b := le_min ha hb
    have hmin_lt : min a b < max a b := min_lt_max.mpr hab_ne
    obtain ⟨d, hd, hmin_d⟩ := hmin_nat
      (P := fun d ↦ ε ≤ dist (x (min a b)) (x (min a b + d + 1)))
      ⟨max a b - min a b - 1, by
        have heq : min a b + (max a b - min a b - 1) + 1 = max a b := by omega
        rwa [heq]⟩
    rcases d with _ | e
    · exfalso
      simp only [Nat.add_zero] at hd
      linarith [hstep_lt (min a b) ((Nat.le_add_left N₀ k).trans hmin_ge)]
    · exact ⟨min a b, min a b + e + 1, by omega, by omega, hd, not_le.mp (hmin_d e (by omega))⟩
  choose m prev hm_ge hprev_ge hge_eps hlt_prev using hex
  let n : ℕ → ℕ := fun k ↦ prev k + 1
  have hm_top : Tendsto m atTop atTop := tendsto_atTop_mono hm_ge tendsto_id
  have hprev_top : Tendsto prev atTop atTop := tendsto_atTop_mono hprev_ge tendsto_id
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hprev_ge k).trans (Nat.le_succ _)) tendsto_id
  have htend : Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (nhds ε) := by
    have hup : Tendsto (fun k ↦ ε + dist (x (prev k)) (x (prev k + 1))) atTop (nhds ε) := by
      simpa using (tendsto_const_nhds (x := ε)).add (hstep.comp hprev_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hge_eps fun k ↦ ?_
    exact (dist_triangle _ _ _).trans (add_le_add_left (hlt_prev k).le _)
  exact ⟨ε, hε, m, n, hm_top, hn_top, hge_eps, htend⟩

private lemma tendsto_dist_subseq_offsets {X : Type*} [PseudoMetricSpace X] {x : ℕ → X}
    (hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (nhds 0))
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop) {ε : ℝ}
    (hmn : Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (nhds ε)) (p q : ℕ) :
    Tendsto (fun k ↦ dist (x (m k + p)) (x (n k + q))) atTop (nhds ε) := by
  have hp := (tendsto_dist_add_const_of_step_zero hstep p).comp hm
  have hq := (tendsto_dist_add_const_of_step_zero hstep q).comp hn
  have hlow : Tendsto (fun k ↦ dist (x (m k)) (x (n k)) -
      dist (x (m k)) (x (m k + p)) - dist (x (n k)) (x (n k + q))) atTop (nhds ε) := by
    simpa using (hmn.sub hp).sub hq
  have hup : Tendsto (fun k ↦ dist (x (m k)) (x (n k)) +
      dist (x (m k)) (x (m k + p)) + dist (x (n k)) (x (n k + q))) atTop (nhds ε) := by
    simpa using (hmn.add hp).add hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
  · have h1 := dist_triangle (x (m k)) (x (m k + p)) (x (n k + q))
    have h2 := dist_triangle (x (m k)) (x (n k + q)) (x (n k))
    rw [dist_comm (x (n k + q)) (x (n k))] at h2
    linarith
  · have h1 := dist_triangle (x (m k + p)) (x (m k)) (x (n k + q))
    have h2 := dist_triangle (x (m k)) (x (n k)) (x (n k + q))
    rw [dist_comm (x (m k + p)) (x (m k))] at h1
    linarith

private lemma presicSeq_step_tendsto_zero_of_alshumrani {X : Type*} [PseudoMetricSpace X]
    {η : ℕ} [NeZero η] {U : (Fin η → X) → X} {β : ℝ → ℝ} (hβ : IsGeraghtyFunction β)
    (hU : ∀ w : Fin (η + 1) → X,
      dist (U (fun i ↦ w i.castSucc)) (U (fun i ↦ w i.succ)) ≤
        β (alshumraniMax U (fun i ↦ w i.castSucc) (fun i ↦ w i.succ)) *
          alshumraniMax U (fun i ↦ w i.castSucc) (fun i ↦ w i.succ))
    (init : Fin η → X) :
    Tendsto (fun n ↦ dist (presicSeq U init n) (presicSeq U init (n + 1))) atTop (nhds 0) := by
  have hη : 0 < η := NeZero.pos η
  let x : ℕ → X := presicSeq U init
  let s : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1))
  have htail : Tendsto (fun n ↦ s (n + (η - 1))) atTop (nhds 0) := by
    refine tendsto_zero_of_geraghty_step_max hβ (fun _ ↦ dist_nonneg) fun n ↦ ?_
    let w : Fin (η + 1) → X := fun j ↦ x (n + j.val)
    have hUw0 : U (fun i : Fin η ↦ w i.castSucc) = x (n + η) := by
      simpa only [x, w, Fin.val_castSucc] using (presicSeq_add_right U init n).symm
    have hUw1 : U (fun i : Fin η ↦ w i.succ) = x (n + 1 + η) := by
      have hw1 : (fun i : Fin η ↦ w i.succ) = fun i : Fin η ↦ x (n + 1 + i.val) := by
        ext i
        dsimp only [w, Fin.val_succ]
        congr 1
        omega
      rw [hw1]
      exact (presicSeq_add_right U init (n + 1)).symm
    have hw_last0 : w (etaLast η).castSucc = x (n + (η - 1)) := by
      simp [w]
    have hw_last1 : w (etaLast η).succ = x (n + η) := by
      dsimp only [w, Fin.val_succ]
      rw [val_etaLast]
      congr 1
      omega
    have hidx1 : n + (η - 1) + 1 = n + η := by omega
    have hidx2 : n + 1 + (η - 1) = n + η := by omega
    have hidx3 : n + 1 + η = n + η + 1 := by omega
    have hmax : alshumraniMax U (fun i ↦ w i.castSucc) (fun i ↦ w i.succ) =
        max (s (n + (η - 1))) (s (n + 1 + (η - 1))) := by
      rw [alshumraniMax_apply, hw_last0, hw_last1, hUw0, hUw1, hidx3, hidx2]
      dsimp only [s]
      rw [hidx1, ← max_assoc, max_self]
    have hle := hU w
    rw [hUw0, hUw1, hidx3, hmax] at hle
    simpa only [s, hidx2] using hle
  exact (tendsto_add_atTop_iff_nat (η - 1)).mp htail

private lemma cauchySeq_presicSeq_of_alshumrani {X : Type*} [PseudoMetricSpace X]
    {η : ℕ} [NeZero η] {U : (Fin η → X) → X} {β : ℝ → ℝ} (hβ : IsGeraghtyFunction β)
    (hU : ∀ w : Fin (η + 1) → X,
      dist (U (fun i ↦ w i.castSucc)) (U (fun i ↦ w i.succ)) ≤
        β (alshumraniMax U (fun i ↦ w i.castSucc) (fun i ↦ w i.succ)) *
          alshumraniMax U (fun i ↦ w i.castSucc) (fun i ↦ w i.succ))
    (init : Fin η → X) :
    CauchySeq (presicSeq U init) := by
  have hη : 0 < η := NeZero.pos η
  let x : ℕ → X := presicSeq U init
  let s : ℕ → ℝ := fun r ↦ dist (x r) (x (r + 1))
  have hs : Tendsto s atTop (nhds 0) := presicSeq_step_tendsto_zero_of_alshumrani hβ hU init
  by_contra hnot
  obtain ⟨ε, hε, m, n, hm, hn, _, hmn⟩ := exists_subseq_atTop_of_not_cauchySeq hs hnot
  let u : ℕ → ℕ → Fin η → X := fun k j i ↦
    if i.val < η - j then x (m k + j + i.val) else x (n k + (i.val - (η - j)))
  have hu_step : ∀ k j, j < η →
      dist (U (u k j)) (U (u k (j + 1))) ≤
        β (alshumraniMax U (u k j) (u k (j + 1))) *
          alshumraniMax U (u k j) (u k (j + 1)) := by
    intro k j hj
    let w : Fin (η + 1) → X := fun r ↦
      if r.val < η - j then x (m k + j + r.val) else x (n k + (r.val - (η - j)))
    have hw0 : (fun i : Fin η ↦ w i.castSucc) = u k j := by
      ext i; simp [w, u]
    have hw1 : (fun i : Fin η ↦ w i.succ) = u k (j + 1) := by
      ext i
      dsimp only [w, u, Fin.val_succ]
      split_ifs with h1 h2 h2
      · congr 1; omega
      · omega
      · omega
      · congr 1; omega
    simpa only [hw0, hw1] using hU w
  have hu_last : ∀ k j, 1 ≤ j → j ≤ η → u k j (etaLast η) = x (n k + (j - 1)) := by
    intro k j hj1 hjη
    have hnot_lt : ¬ (η - 1 < η - j) := by omega
    dsimp only [u]
    simp only [val_etaLast, hnot_lt, ↓reduceIte]
    congr 1
    omega
  let b : ℕ → ℕ → ℝ := fun j k ↦ dist (x (n k + (j - 1))) (U (u k j))
  have hb_back : ∀ d : ℕ, d < η → Tendsto (b (η - d)) atTop (nhds 0) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have huη : ∀ k, U (u k η) = x (n k + η) := fun k ↦ by
        have hEq : u k η = fun i : Fin η ↦ x (n k + i.val) := by
          ext i; simp [u]
        rw [hEq]
        exact (presicSeq_add_right U init (n k)).symm
      have hbη : b η = fun k ↦ s (n k + (η - 1)) := by
        ext k
        dsimp only [b, s]
        rw [huη k]
        congr 2
        omega
      rw [hbη]
      exact hs.comp ((tendsto_add_atTop_nat (η - 1)).comp hn)
    | succ d ih =>
      intro hd
      let j : ℕ := η - (d + 1)
      have hj1 : 1 ≤ j := by omega
      have hj_lt : j < η := by omega
      have hj_succ : j + 1 = η - d := by omega
      have hb_next : Tendsto (b (j + 1)) atTop (nhds 0) := by
        rw [hj_succ]
        exact ih (by omega)
      have hs_j : Tendsto (fun k ↦ s (n k + (j - 1))) atTop (nhds 0) :=
        hs.comp ((tendsto_add_atTop_nat (j - 1)).comp hn)
      refine tendsto_zero_of_le_add_geraghty_max hβ
        (e := fun k ↦ s (n k + (j - 1)) + b (j + 1) k)
        (c := fun k ↦ max (s (n k + (j - 1))) (b (j + 1) k))
        (fun _ ↦ dist_nonneg)
        (fun _ ↦ add_nonneg dist_nonneg dist_nonneg)
        (by simpa using hs_j.add hb_next)
        (by simpa using hs_j.max hb_next)
        fun k ↦ ?_
      have hidx : n k + (j - 1) + 1 = n k + j := by omega
      have hb_next_eq : b (j + 1) k = dist (x (n k + j)) (U (u k (j + 1))) := by
        dsimp only [b]
        simp only [Nat.add_sub_cancel]
      have hs_eq : s (n k + (j - 1)) = dist (x (n k + (j - 1))) (x (n k + j)) := by
        dsimp only [s]
        rw [hidx]
      have hmax : alshumraniMax U (u k j) (u k (j + 1)) =
          max (max (s (n k + (j - 1))) (b (j + 1) k)) (b j k) := by
        rw [alshumraniMax_apply, hu_last k j hj1 hj_lt.le,
          hu_last k (j + 1) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel]
        rw [← hs_eq, ← hb_next_eq]
        change max (s (n k + (j - 1))) (max (b j k) (b (j + 1) k)) =
          max (max (s (n k + (j - 1))) (b (j + 1) k)) (b j k)
        rw [max_comm (b j k) (b (j + 1) k), ← max_assoc]
      have htri : b j k ≤
          s (n k + (j - 1)) + b (j + 1) k + dist (U (u k j)) (U (u k (j + 1))) := by
        rw [hs_eq, hb_next_eq, dist_comm (U (u k j)) (U (u k (j + 1)))]
        exact dist_triangle4 (x (n k + (j - 1))) (x (n k + j))
          (U (u k (j + 1))) (U (u k j))
      have hstep_j := hu_step k j hj_lt
      rw [hmax] at hstep_j
      linarith [htri, hstep_j]
  have hb1 : Tendsto (fun k ↦ dist (x (n k)) (U (u k 1))) atTop (nhds 0) := by
    have h := hb_back (η - 1) (by omega)
    have h1 : η - (η - 1) = 1 := by omega
    rw [h1] at h
    simpa only [b, Nat.sub_self, Nat.add_zero] using h
  have hu0_eval : ∀ k, U (u k 0) = x (m k + η) := fun k ↦ by
    have hEq : u k 0 = fun i : Fin η ↦ x (m k + i.val) := by
      ext i
      dsimp only [u]
      simp only [Nat.sub_zero, i.isLt, ↓reduceIte, Nat.add_zero]
    rw [hEq]
    exact (presicSeq_add_right U init (m k)).symm
  have hu0_last : ∀ k, u k 0 (etaLast η) = x (m k + (η - 1)) := fun k ↦ by
    have hlt : η - 1 < η := by omega
    dsimp only [u]
    simp only [Nat.sub_zero, val_etaLast, hlt, ↓reduceIte, Nat.add_zero]
  let M₀ : ℕ → ℝ := fun k ↦ alshumraniMax U (u k 0) (u k 1)
  have hM₀_tend : Tendsto M₀ atTop (nhds ε) := by
    have hd1 : Tendsto (fun k ↦ dist (x (m k + (η - 1))) (x (n k))) atTop (nhds ε) := by
      simpa only [Nat.add_zero] using tendsto_dist_subseq_offsets hs hm hn hmn (η - 1) 0
    have hd2 : Tendsto (fun k ↦ s (m k + (η - 1))) atTop (nhds 0) :=
      hs.comp ((tendsto_add_atTop_nat (η - 1)).comp hm)
    have hM₀_eq : M₀ = fun k ↦ max (dist (x (m k + (η - 1))) (x (n k)))
        (max (s (m k + (η - 1))) (dist (x (n k)) (U (u k 1)))) := by
      ext k
      dsimp only [M₀, s]
      rw [alshumraniMax_apply, hu0_last k, hu0_eval k, hu_last k 1 le_rfl hη]
      simp only [Nat.sub_self, Nat.add_zero]
      have hidx : m k + (η - 1) + 1 = m k + η := by omega
      rw [hidx]
    rw [hM₀_eq]
    simpa only [max_self, max_eq_left hε.le] using hd1.max (hd2.max hb1)
  have hU01_tend : Tendsto (fun k ↦ dist (U (u k 0)) (U (u k 1))) atTop (nhds ε) := by
    have hd_base : Tendsto (fun k ↦ dist (x (m k + η)) (x (n k))) atTop (nhds ε) := by
      simpa only [Nat.add_zero] using tendsto_dist_subseq_offsets hs hm hn hmn η 0
    have hlow : Tendsto (fun k ↦ dist (x (m k + η)) (x (n k)) - dist (x (n k)) (U (u k 1)))
        atTop (nhds ε) := by
      simpa using hd_base.sub hb1
    have hup : Tendsto (fun k ↦ dist (x (m k + η)) (x (n k)) + dist (x (n k)) (U (u k 1)))
        atTop (nhds ε) := by
      simpa using hd_base.add hb1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [hu0_eval k]
      have htri := dist_triangle (x (m k + η)) (U (u k 1)) (x (n k))
      rw [dist_comm (U (u k 1)) (x (n k))] at htri
      linarith
    · rw [hu0_eval k]
      exact dist_triangle (x (m k + η)) (x (n k)) (U (u k 1))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hM₀_tend.eventually (lt_mem_nhds (half_lt_self hε)))
  let μ : ℕ → ℝ := fun k ↦ M₀ (k + K)
  have hμ_pos : ∀ k, 0 < μ k := fun k ↦
    lt_trans (half_pos hε) (hK (k + K) (Nat.le_add_left K k))
  have hμ_tend : Tendsto μ atTop (nhds ε) := (tendsto_add_atTop_iff_nat K).mpr hM₀_tend
  have hU_shift : Tendsto (fun k ↦ dist (U (u (k + K) 0)) (U (u (k + K) 1))) atTop (nhds ε) :=
    (tendsto_add_atTop_iff_nat K).mpr hU01_tend
  rcases isGeraghtyFunction_iff.mp hβ with ⟨hβ_range, hβ_lim⟩
  have hratio : Tendsto (fun k ↦ dist (U (u (k + K) 0)) (U (u (k + K) 1)) / μ k)
      atTop (nhds 1) := by
    have h := hU_shift.div hμ_tend hε.ne'
    rwa [div_self hε.ne'] at h
  have hβ_tend : Tendsto (fun k ↦ β (μ k)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hratio tendsto_const_nhds
      (fun k ↦ (div_le_iff₀ (hμ_pos k)).mpr (hu_step (k + K) 0 hη))
      (fun k ↦ (hβ_range (μ k) (hμ_pos k).le).2.le)
  exact hε.ne' (tendsto_nhds_unique hμ_tend (hβ_lim μ (fun k ↦ (hμ_pos k).le) hβ_tend))

/-- Multi-tuple Geraghty fixed-point existence theorem: on a nonempty complete metric space, if
`β` is a Geraghty auxiliary function on `[0, ∞)` and `U : (Fin η → X) → X` (`η ≥ 1`) satisfies
`d(U(w_0, …, w_{η-1}), U(w_1, …, w_η)) ≤ β(M) · M` for all `(η + 1)`-tuples `w` where `M` is
`alshumraniMax`, then `U` admits a Prešić fixed point `w` satisfying `U(w, …, w) = w`. -/
theorem alshumrani_geraghty_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {η : ℕ} [NeZero η] {U : (Fin η → X) → X} {β : ℝ → ℝ}
    (hβ : IsGeraghtyFunction β)
    (hU : ∀ w : Fin (η + 1) → X,
      dist (U (fun i ↦ w i.castSucc)) (U (fun i ↦ w i.succ)) ≤
        β (alshumraniMax U (fun i ↦ w i.castSucc) (fun i ↦ w i.succ)) *
          alshumraniMax U (fun i ↦ w i.castSucc) (fun i ↦ w i.succ)) :
    ∃ w : X, IsPresicFixedPoint U w := by
  have hη : 0 < η := NeZero.pos η
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let init : Fin η → X := fun _ ↦ x₀
  let x : ℕ → X := presicSeq U init
  let s : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1))
  have hs : Tendsto s atTop (nhds 0) := presicSeq_step_tendsto_zero_of_alshumrani hβ hU init
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_presicSeq_of_alshumrani hβ hU init)
  let v : ℕ → ℕ → Fin η → X := fun n j i ↦
    if i.val < η - j then x (n + j + i.val) else w
  have hv_step : ∀ n j, j < η →
      dist (U (v n j)) (U (v n (j + 1))) ≤
        β (alshumraniMax U (v n j) (v n (j + 1))) *
          alshumraniMax U (v n j) (v n (j + 1)) := by
    intro n j hj
    let tupleW : Fin (η + 1) → X := fun r ↦
      if r.val < η - j then x (n + j + r.val) else w
    have hw0 : (fun i : Fin η ↦ tupleW i.castSucc) = v n j := by
      ext i; simp [tupleW, v]
    have hw1 : (fun i : Fin η ↦ tupleW i.succ) = v n (j + 1) := by
      ext i
      dsimp only [tupleW, v, Fin.val_succ]
      split_ifs with h1 h2 h2
      · congr 1; omega
      · omega
      · omega
      · rfl
    simpa only [hw0, hw1] using hU tupleW
  let a : ℕ → ℕ → ℝ := fun j n ↦ dist w (U (v n j))
  have hv0_eval : ∀ n, U (v n 0) = x (n + η) := fun n ↦ by
    have hEq : v n 0 = fun i : Fin η ↦ x (n + i.val) := by
      ext i
      dsimp only [v]
      simp only [Nat.sub_zero, i.isLt, ↓reduceIte, Nat.add_zero]
    rw [hEq]
    exact (presicSeq_add_right U init n).symm
  have ha_ind : ∀ j : ℕ, j ≤ η → Tendsto (a j) atTop (nhds 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      have ha0 : a 0 = fun n ↦ dist w (x (n + η)) := funext fun n ↦ by simp [a, hv0_eval n]
      rw [ha0]
      have hx_shift : Tendsto (fun n ↦ x (n + η)) atTop (nhds w) :=
        (tendsto_add_atTop_iff_nat η).mpr hw
      simpa only [dist_self] using (tendsto_const_nhds (x := w)).dist hx_shift
    | succ j ih =>
      intro hj_succ
      have hj_lt : j < η := hj_succ
      have haj : Tendsto (a j) atTop (nhds 0) := ih hj_lt.le
      rcases eq_or_ne j 0 with rfl | hj0
      · have hx_last : Tendsto (fun n ↦ dist (x (n + (η - 1))) w) atTop (nhds 0) := by
          have hx_shift : Tendsto (fun n ↦ x (n + (η - 1))) atTop (nhds w) :=
            (tendsto_add_atTop_iff_nat (η - 1)).mpr hw
          simpa only [dist_self] using hx_shift.dist (tendsto_const_nhds (x := w))
        have hs_last : Tendsto (fun n ↦ s (n + (η - 1))) atTop (nhds 0) :=
          (tendsto_add_atTop_iff_nat (η - 1)).mpr hs
        refine tendsto_zero_of_le_add_geraghty_max hβ
          (e := a 0)
          (c := fun n ↦ max (dist (x (n + (η - 1))) w) (s (n + (η - 1))))
          (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg) haj
          (by simpa using hx_last.max hs_last) fun n ↦ ?_
        have hv0_last : v n 0 (etaLast η) = x (n + (η - 1)) := by
          have hlt : η - 1 < η := by omega
          dsimp only [v]
          simp only [Nat.sub_zero, val_etaLast, hlt, ↓reduceIte, Nat.add_zero]
        have hv1_last : v n 1 (etaLast η) = w := by
          have hnot_lt : ¬ (η - 1 < η - 1) := by omega
          dsimp only [v]
          simp only [val_etaLast, hnot_lt, ↓reduceIte]
        have hidx : n + (η - 1) + 1 = n + η := by omega
        have hmax : alshumraniMax U (v n 0) (v n 1) =
            max (max (dist (x (n + (η - 1))) w) (s (n + (η - 1)))) (a 1 n) := by
          rw [alshumraniMax_apply, hv0_last, hv1_last, hv0_eval n]
          dsimp only [s, a]
          rw [hidx, max_assoc]
        have hstep0 := hv_step n 0 hη
        rw [hmax] at hstep0
        have htri : a 1 n ≤ a 0 n + dist (U (v n 0)) (U (v n 1)) :=
          dist_triangle w (U (v n 0)) (U (v n 1))
        linarith [htri, hstep0]
      · refine tendsto_zero_of_le_add_geraghty_max hβ
          (e := a j) (c := a j)
          (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg) haj haj fun n ↦ ?_
        have hvj_last : v n j (etaLast η) = w := by
          have hnot_lt : ¬ (η - 1 < η - j) := by omega
          dsimp only [v]
          simp only [val_etaLast, hnot_lt, ↓reduceIte]
        have hvj1_last : v n (j + 1) (etaLast η) = w := by
          have hnot_lt : ¬ (η - 1 < η - (j + 1)) := by omega
          dsimp only [v]
          simp only [val_etaLast, hnot_lt, ↓reduceIte]
        have hmax : alshumraniMax U (v n j) (v n (j + 1)) = max (a j n) (a (j + 1) n) := by
          rw [alshumraniMax_apply, hvj_last, hvj1_last, dist_self]
          dsimp only [a]
          exact max_eq_right (le_max_of_le_left dist_nonneg)
        have hstepj := hv_step n j hj_lt
        rw [hmax] at hstepj
        have htri : a (j + 1) n ≤ a j n + dist (U (v n j)) (U (v n (j + 1))) :=
          dist_triangle w (U (v n j)) (U (v n (j + 1)))
        linarith [htri, hstepj]
  have haη : Tendsto (a η) atTop (nhds 0) := ha_ind η le_rfl
  have hvη : ∀ n, v n η = fun _ : Fin η ↦ w := fun n ↦ by
    ext i; simp [v]
  have haη_const : a η = fun _ : ℕ ↦ dist w (U (fun _ ↦ w)) :=
    funext fun n ↦ by simp [a, hvη n]
  rw [haη_const] at haη
  have hdist0 : dist w (U (fun _ ↦ w)) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := dist w (U (fun _ ↦ w)))) haη
  exact ⟨w, isPresicFixedPoint_iff.mpr (dist_eq_zero.mp hdist0).symm⟩

end PreliminaryFixedPointTheorems

section ConcreteUnitIntervalExamples

/-- Discontinuous `η`-ary operator on `Set.Icc (0 : ℝ) 1` sending `u` to `x / 8^η` when
`x = (u (etaLast η)).1 < 1` and to `1 / 16^η` when `x = 1`. -/
noncomputable def exKannanFinMap (η : ℕ) [NeZero η]
    (u : Fin η → Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨if (u (etaLast η)).1 < 1 then (u (etaLast η)).1 / (8 : ℝ) ^ η else 1 / (16 : ℝ) ^ η, by
    have hx0 : 0 ≤ (u (etaLast η)).1 := (u (etaLast η)).2.1
    have hp1 : (1 : ℝ) ≤ (8 : ℝ) ^ η := one_le_pow₀ (by norm_num)
    have hq1 : (1 : ℝ) ≤ (16 : ℝ) ^ η := one_le_pow₀ (by norm_num)
    split_ifs with hlt
    · exact ⟨by positivity, (div_le_one (by positivity)).mpr (hlt.le.trans hp1)⟩
    · exact ⟨by positivity, div_le_one_of_le₀ hq1 (by positivity)⟩⟩

lemma exKannanFinMap_def (η : ℕ) [NeZero η] (u : Fin η → Set.Icc (0 : ℝ) 1) :
    exKannanFinMap η u =
      ⟨if (u (etaLast η)).1 < 1 then (u (etaLast η)).1 / (8 : ℝ) ^ η else 1 / (16 : ℝ) ^ η, by
        have hx0 : 0 ≤ (u (etaLast η)).1 := (u (etaLast η)).2.1
        have hp1 : (1 : ℝ) ≤ (8 : ℝ) ^ η := one_le_pow₀ (by norm_num)
        have hq1 : (1 : ℝ) ≤ (16 : ℝ) ^ η := one_le_pow₀ (by norm_num)
        split_ifs with hlt
        · exact ⟨by positivity, (div_le_one (by positivity)).mpr (hlt.le.trans hp1)⟩
        · exact ⟨by positivity, div_le_one_of_le₀ hq1 (by positivity)⟩⟩ := by rfl

@[simp, grind =]
lemma coe_exKannanFinMap (η : ℕ) [NeZero η] (u : Fin η → Set.Icc (0 : ℝ) 1) :
    (exKannanFinMap η u : ℝ) =
      if (u (etaLast η)).1 < 1 then (u (etaLast η)).1 / (8 : ℝ) ^ η else 1 / (16 : ℝ) ^ η := by
  rfl

private lemma coe_exKannanFinMap_le_quarter_dist (η : ℕ) [NeZero η]
    (u : Fin η → Set.Icc (0 : ℝ) 1) :
    (exKannanFinMap η u : ℝ) ≤ (1 / 4) * dist (exKannanFinMap η u) (u (etaLast η)) := by
  have hx0 : 0 ≤ (u (etaLast η)).1 := (u (etaLast η)).2.1
  have hx1 : (u (etaLast η)).1 ≤ 1 := (u (etaLast η)).2.2
  have hp8 : (8 : ℝ) ≤ (8 : ℝ) ^ η := le_self_pow₀ (by norm_num) (NeZero.ne η)
  have hq16 : (16 : ℝ) ≤ (16 : ℝ) ^ η := le_self_pow₀ (by norm_num) (NeZero.ne η)
  rw [Subtype.dist_eq, Real.dist_eq, coe_exKannanFinMap]
  split_ifs with hlt
  · have hdiv_nn : 0 ≤ (u (etaLast η)).1 / (8 : ℝ) ^ η := by positivity
    have hdiv_le : (u (etaLast η)).1 / (8 : ℝ) ^ η ≤ (u (etaLast η)).1 / 8 :=
      div_le_div_of_nonneg_left hx0 (by norm_num) hp8
    have hsub_nonpos : (u (etaLast η)).1 / (8 : ℝ) ^ η - (u (etaLast η)).1 ≤ 0 := by linarith
    rw [abs_of_nonpos hsub_nonpos]
    linarith
  · have hx_eq : (u (etaLast η)).1 = 1 := le_antisymm hx1 (not_lt.mp hlt)
    have hdiv_nn : 0 ≤ 1 / (16 : ℝ) ^ η := by positivity
    have hdiv_le : 1 / (16 : ℝ) ^ η ≤ (1 / 16 : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hq16
    rw [hx_eq, abs_of_nonpos (by linarith)]
    linarith

/-- `exKannanFinMap η` is a finite-arity generalized Kannan contraction on `Set.Icc (0 : ℝ) 1`
with parameter `c = 1 / 4`. -/
theorem isKannanGenContractionFin_exKannanFinMap (η : ℕ) [NeZero η] :
    IsKannanGenContractionFin (1 / 4) (exKannanFinMap η) := by
  rw [isKannanGenContractionFin_iff]
  refine ⟨by norm_num, by norm_num, fun u v ↦ ?_⟩
  rw [kannanFin_apply, Subtype.dist_eq, Real.dist_eq]
  have hu := coe_exKannanFinMap_le_quarter_dist η u
  have hv := coe_exKannanFinMap_le_quarter_dist η v
  have hu0 : 0 ≤ (exKannanFinMap η u : ℝ) := (exKannanFinMap η u).2.1
  have hv0 : 0 ≤ (exKannanFinMap η v : ℝ) := (exKannanFinMap η v).2.1
  have habs : |(exKannanFinMap η u : ℝ) - (exKannanFinMap η v : ℝ)| ≤
      (exKannanFinMap η u : ℝ) + (exKannanFinMap η v : ℝ) := by
    calc
      |(exKannanFinMap η u : ℝ) - (exKannanFinMap η v : ℝ)|
        ≤ |(exKannanFinMap η u : ℝ)| + |(exKannanFinMap η v : ℝ)| := abs_sub _ _
      _ = (exKannanFinMap η u : ℝ) + (exKannanFinMap η v : ℝ) := by
        rw [abs_of_nonneg hu0, abs_of_nonneg hv0]
  linarith

/-- Infinite-arity lifting of `exKannanFinMap η` to `(ℕ → Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1`
evaluating at index `η - 1`. -/
noncomputable def exKannanInfMap (η : ℕ) [NeZero η] :
    (ℕ → Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1 :=
  liftEta (exKannanFinMap η)

lemma exKannanInfMap_def (η : ℕ) [NeZero η] :
    exKannanInfMap η = liftEta (exKannanFinMap η) := by rfl

@[simp, grind =]
lemma exKannanInfMap_apply (η : ℕ) [NeZero η] (w : ℕ → Set.Icc (0 : ℝ) 1) :
    exKannanInfMap η w = exKannanFinMap η (fun i ↦ w i.val) := by
  rw [exKannanInfMap_def, liftEta_apply]

/-- `exKannanInfMap η` is an infinite-arity generalized Kannan contraction on
`Set.Icc (0 : ℝ) 1` with parameter `c = 1 / 4`. -/
theorem isKannanGenContractionInf_exKannanInfMap (η : ℕ) [NeZero η] :
    IsKannanGenContractionInf η (1 / 4) (exKannanInfMap η) := by
  rw [exKannanInfMap_def, isKannanGenContractionInf_iff_fin, restrictEta_liftEta]
  exact isKannanGenContractionFin_exKannanFinMap η

/-- Linear `η`-ary operator `u ↦ α · u_{η-1}` on `Set.Icc (0 : ℝ) 1` for `α ∈ (0, 1 / 2)`. -/
noncomputable def exLinearFinMap (η : ℕ) [NeZero η] (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (u : Fin η → Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨α * (u (etaLast η)).1, ⟨mul_nonneg hα0.le (u (etaLast η)).2.1,
    by nlinarith [(u (etaLast η)).2.1, (u (etaLast η)).2.2]⟩⟩

lemma exLinearFinMap_def (η : ℕ) [NeZero η] (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (u : Fin η → Set.Icc (0 : ℝ) 1) :
    exLinearFinMap η α hα0 hα1 u =
      ⟨α * (u (etaLast η)).1, ⟨mul_nonneg hα0.le (u (etaLast η)).2.1,
        by nlinarith [(u (etaLast η)).2.1, (u (etaLast η)).2.2]⟩⟩ := by rfl

@[simp, grind =]
lemma coe_exLinearFinMap (η : ℕ) [NeZero η] (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (u : Fin η → Set.Icc (0 : ℝ) 1) :
    (exLinearFinMap η α hα0 hα1 u : ℝ) = α * (u (etaLast η)).1 := by rfl

private lemma dist_exLinearFinMap (η : ℕ) [NeZero η] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (u v : Fin η → Set.Icc (0 : ℝ) 1) :
    dist (exLinearFinMap η α hα0 hα1 u) (exLinearFinMap η α hα0 hα1 v) =
      α * |(u (etaLast η)).1 - (v (etaLast η)).1| := by
  rw [Subtype.dist_eq, Real.dist_eq, coe_exLinearFinMap, coe_exLinearFinMap, ← mul_sub,
    abs_mul, abs_of_pos hα0]

private lemma le_fisherFin_exLinearFinMap (η : ℕ) [NeZero η] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1 / 2) (u v : Fin η → Set.Icc (0 : ℝ) 1) :
    (1 + α) * |(u (etaLast η)).1 - (v (etaLast η)).1| ≤
      fisherFin (exLinearFinMap η α hα0 hα1) u v := by
  let x : ℝ := (u (etaLast η)).1
  let y : ℝ := (v (etaLast η)).1
  rw [fisherFin_apply, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    coe_exLinearFinMap, coe_exLinearFinMap]
  have hid : (1 + α) * (x - y) = (α * x - y) - (α * y - x) := by ring
  calc
    (1 + α) * |x - y| = |(1 + α) * (x - y)| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + α)]
    _ = |(α * x - y) - (α * y - x)| := by rw [hid]
    _ ≤ |α * x - y| + |α * y - x| := abs_sub _ _

private lemma le_kannanFin_exLinearFinMap (η : ℕ) [NeZero η] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1 / 2) (u v : Fin η → Set.Icc (0 : ℝ) 1) :
    (1 - α) * |(u (etaLast η)).1 - (v (etaLast η)).1| ≤
      kannanFin (exLinearFinMap η α hα0 hα1) u v := by
  let x : ℝ := (u (etaLast η)).1
  let y : ℝ := (v (etaLast η)).1
  rw [kannanFin_apply, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    coe_exLinearFinMap, coe_exLinearFinMap]
  have hid : (1 - α) * (y - x) = (α * x - x) - (α * y - y) := by ring
  calc
    (1 - α) * |x - y| = (1 - α) * |y - x| := by rw [abs_sub_comm]
    _ = |(1 - α) * (y - x)| := by rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - α)]
    _ = |(α * x - x) - (α * y - y)| := by rw [hid]
    _ ≤ |α * x - x| + |α * y - y| := abs_sub _ _

/-- For every `α ∈ (0, 1 / 2)`, `exLinearFinMap η α hα0 hα1` is a finite-arity generalized Fisher
contraction on `Set.Icc (0 : ℝ) 1` with constant `c = α / (1 + α) ∈ (0, 1 / 2)`. -/
theorem isFisherGenContractionFin_exLinearFinMap (η : ℕ) [NeZero η] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    IsFisherGenContractionFin (α / (1 + α)) (exLinearFinMap η α hα0 hα1) := by
  have h1α : 0 < 1 + α := by linarith
  rw [isFisherGenContractionFin_iff]
  refine ⟨div_pos hα0 h1α, (div_lt_iff₀ h1α).mpr (by linarith), fun u v ↦ ?_⟩
  rw [dist_exLinearFinMap η hα0 hα1 u v]
  have hf := le_fisherFin_exLinearFinMap η hα0 hα1 u v
  have hc_pos : 0 ≤ α / (1 + α) := (div_pos hα0 h1α).le
  calc
    α * |(u (etaLast η)).1 - (v (etaLast η)).1|
      = (α / (1 + α)) * ((1 + α) * |(u (etaLast η)).1 - (v (etaLast η)).1|) := by
        field_simp [h1α.ne']
    _ ≤ (α / (1 + α)) * fisherFin (exLinearFinMap η α hα0 hα1) u v :=
      mul_le_mul_of_nonneg_left hf hc_pos

/-- Infinite-arity lifting of `exLinearFinMap η α hα0 hα1` to
`(ℕ → Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1`. -/
noncomputable def exLinearInfMap (η : ℕ) [NeZero η] (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    (ℕ → Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1 :=
  liftEta (exLinearFinMap η α hα0 hα1)

lemma exLinearInfMap_def (η : ℕ) [NeZero η] (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    exLinearInfMap η α hα0 hα1 = liftEta (exLinearFinMap η α hα0 hα1) := by rfl

@[simp, grind =]
lemma exLinearInfMap_apply (η : ℕ) [NeZero η] (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (w : ℕ → Set.Icc (0 : ℝ) 1) :
    exLinearInfMap η α hα0 hα1 w = exLinearFinMap η α hα0 hα1 (fun i ↦ w i.val) := by
  rw [exLinearInfMap_def, liftEta_apply]

/-- For every `α ∈ (0, 1 / 2)`, `exLinearInfMap η α hα0 hα1` is an infinite-arity generalized
Fisher contraction on `Set.Icc (0 : ℝ) 1` with constant `c = α / (1 + α)`. -/
theorem isFisherGenContractionInf_exLinearInfMap (η : ℕ) [NeZero η] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    IsFisherGenContractionInf η (α / (1 + α)) (exLinearInfMap η α hα0 hα1) := by
  rw [exLinearInfMap_def, isFisherGenContractionInf_iff_fin, restrictEta_liftEta]
  exact isFisherGenContractionFin_exLinearFinMap η hα0 hα1

/-- For every `α ∈ (0, 1 / 2)`, `exLinearFinMap η α hα0 hα1` is a finite-arity $H^{\alpha^*}_\eta$
contraction on `Set.Icc (0 : ℝ) 1` with constant generalized Geraghty function
`t ↦ α / ((1 - α) (1 + 2 α)) ∈ G_{1/2}`. -/
theorem isHContraction_exLinearFinMap (η : ℕ) [NeZero η] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    IsHContraction α (fun _ ↦ α / ((1 - α) * (1 + 2 * α))) (exLinearFinMap η α hα0 hα1) := by
  let den : ℝ := (1 - α) * (1 + 2 * α)
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 1 + 2 * α := by linarith
  have hden : 0 < den := mul_pos h1α h2α
  have hlt_half : α / den < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    have hpos : 0 < (1 - 2 * α) * (1 + α) := mul_pos (by linarith) (by linarith)
    dsimp only [den]
    nlinarith
  rw [isHContraction_iff]
  refine ⟨hα0.le, by linarith,
    isGeraghtyGen_const (by norm_num) (div_pos hα0 hden).le hlt_half, fun u v ↦ ?_⟩
  rw [dist_exLinearFinMap η hα0 hα1 u v, genMFin_apply]
  have hk := le_kannanFin_exLinearFinMap η hα0 hα1 u v
  have hf := le_fisherFin_exLinearFinMap η hα0 hα1 u v
  have hM : den * |(u (etaLast η)).1 - (v (etaLast η)).1| ≤
      α * kannanFin (exLinearFinMap η α hα0 hα1) u v +
        (1 - α) * fisherFin (exLinearFinMap η α hα0 hα1) u v := by
    dsimp only [den]
    nlinarith
  calc
    α * |(u (etaLast η)).1 - (v (etaLast η)).1|
      = (α / den) * (den * |(u (etaLast η)).1 - (v (etaLast η)).1|) := by
        field_simp [hden.ne']
    _ ≤ (α / den) * (α * kannanFin (exLinearFinMap η α hα0 hα1) u v +
          (1 - α) * fisherFin (exLinearFinMap η α hα0 hα1) u v) :=
      mul_le_mul_of_nonneg_left hM (div_pos hα0 hden).le

private lemma dist_piecewiseLinear_le_quarter_genM {a b α x y : ℝ}
    (ha : 10 ≤ a) (hb : 18 ≤ b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(if x < 1 then x / a else 1 / b) - (if y < 1 then y / a else 1 / b)| ≤
      (1 / 4) * (α * (|(if x < 1 then x / a else 1 / b) - x| +
          |(if y < 1 then y / a else 1 / b) - y|) +
        (1 - α) * (|(if x < 1 then x / a else 1 / b) - y| +
          |(if y < 1 then y / a else 1 / b) - x|)) := by
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  split_ifs with hxl hyl hyl
  · have ha_pos : 0 < a := by linarith
    have hlhs : |x / a - y / a| ≤ (1 / 10) * |x - y| := by
      calc
        |x / a - y / a| = |(x - y) / a| := by rw [sub_div]
        _ = |x - y| / a := by rw [abs_div, abs_of_pos ha_pos]
        _ ≤ |x - y| / 10 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) ha
        _ = (1 / 10) * |x - y| := by ring
    have hf : |x - y| ≤ |x / a - y| + |y / a - x| := by
      have ha_inv : 0 ≤ 1 / a := by positivity
      have h1a : 1 ≤ 1 + 1 / a := by linarith
      have hid : (1 + 1 / a) * (x - y) = (x / a - y) - (y / a - x) := by
        field_simp [ha_pos.ne']
        ring
      calc
        |x - y| ≤ (1 + 1 / a) * |x - y| := by nlinarith [abs_nonneg (x - y)]
        _ = |(1 + 1 / a) * (x - y)| := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + 1 / a)]
        _ = |(x / a - y) - (y / a - x)| := by rw [hid]
        _ ≤ |x / a - y| + |y / a - x| := abs_sub _ _
    have hprod : (1 / 2) * |x - y| ≤ (1 - α) * (|x / a - y| + |y / a - x|) :=
      mul_le_mul (by linarith) hf (abs_nonneg _) (by linarith)
    have hnn : 0 ≤ α * (|x / a - x| + |y / a - y|) :=
      mul_nonneg hα0 (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith [abs_nonneg (x - y)]
  · have hy_eq : y = 1 := le_antisymm hy1 (not_lt.mp hyl)
    have hxa : 0 ≤ x / a ∧ x / a ≤ 1 / 10 :=
      ⟨by positivity, (div_le_div_of_nonneg_left hx0 (by norm_num) ha).trans (by linarith)⟩
    have h1b : 0 ≤ 1 / b ∧ 1 / b ≤ (1 / 18 : ℝ) :=
      ⟨by positivity, div_le_div_of_nonneg_left zero_le_one (by norm_num) hb⟩
    have hlhs : |x / a - 1 / b| ≤ 1 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hfy : 9 / 10 ≤ |x / a - y| := by
      rw [hy_eq, abs_of_nonpos (by linarith)]
      linarith
    nlinarith [abs_nonneg (x / a - x), abs_nonneg (1 / b - y), abs_nonneg (1 / b - x)]
  · have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hxl)
    have hya : 0 ≤ y / a ∧ y / a ≤ 1 / 10 :=
      ⟨by positivity, (div_le_div_of_nonneg_left hy0 (by norm_num) ha).trans (by linarith)⟩
    have h1b : 0 ≤ 1 / b ∧ 1 / b ≤ (1 / 18 : ℝ) :=
      ⟨by positivity, div_le_div_of_nonneg_left zero_le_one (by norm_num) hb⟩
    have hlhs : |1 / b - y / a| ≤ 1 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hfx : 9 / 10 ≤ |y / a - x| := by
      rw [hx_eq, abs_of_nonpos (by linarith)]
      linarith
    nlinarith [abs_nonneg (1 / b - x), abs_nonneg (y / a - y), abs_nonneg (1 / b - y)]
  · rw [sub_self, abs_zero]
    have h1α : 0 ≤ 1 - α := by linarith
    positivity

/-- Piecewise linear infinite-arity operator on `Set.Icc (0 : ℝ) 1` sending `w` to `x / 20` when
`x = (w (η - 1)).1 < 1` and to `1 / 18` when `x = 1`. -/
noncomputable def exGenH275Map (η : ℕ) [NeZero η]
    (w : ℕ → Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨if (w (etaLast η).val).1 < 1 then (w (etaLast η).val).1 / 20 else 1 / 18, by
    have hx0 : 0 ≤ (w (etaLast η).val).1 := (w (etaLast η).val).2.1
    split_ifs with hlt
    · exact ⟨by positivity, by linarith⟩
    · constructor <;> norm_num⟩

lemma exGenH275Map_def (η : ℕ) [NeZero η] (w : ℕ → Set.Icc (0 : ℝ) 1) :
    exGenH275Map η w =
      ⟨if (w (etaLast η).val).1 < 1 then (w (etaLast η).val).1 / 20 else 1 / 18, by
        have hx0 : 0 ≤ (w (etaLast η).val).1 := (w (etaLast η).val).2.1
        split_ifs with hlt
        · exact ⟨by positivity, by linarith⟩
        · constructor <;> norm_num⟩ := by rfl

@[simp, grind =]
lemma coe_exGenH275Map (η : ℕ) [NeZero η] (w : ℕ → Set.Icc (0 : ℝ) 1) :
    (exGenH275Map η w : ℝ) =
      if (w (η - 1)).1 < 1 then (w (η - 1)).1 / 20 else 1 / 18 := by
  simp only [exGenH275Map_def, val_etaLast]

/-- `exGenH275Map η` is a generalized $H^\alpha_\eta$ contraction on `Set.Icc (0 : ℝ) 1` with
`α = 1 / 4` and constant `β = 1 / 4 ∈ G_{1/2}`. -/
theorem isGenHContraction_exGenH275Map (η : ℕ) [NeZero η] :
    IsGenHContraction η (1 / 4) (fun _ ↦ 1 / 4) (exGenH275Map η) := by
  rw [isGenHContraction_iff]
  refine ⟨by norm_num, by norm_num,
    isGeraghtyGen_const (by norm_num) (by norm_num) (by norm_num), fun u v ↦ ?_⟩
  rw [genMInf_apply, kannanInf_apply, fisherInf_apply]
  simp only [Subtype.dist_eq, Real.dist_eq, coe_exGenH275Map, etaExtend_sub_one]
  exact dist_piecewiseLinear_le_quarter_genM (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (u (etaLast η)).2 (v (etaLast η)).2

/-- For every `α ∈ (0, 1 / 2)`, `exLinearFinMap η α hα0 hα1` is a finite-arity $\mathcal{C}_\eta$
contraction on `Set.Icc (0 : ℝ) 1` with weights `(1, 0, 0)` and constant `β = α ∈ G_{1/2}`. -/
theorem isCContraction_exLinearFinMap (η : ℕ) [NeZero η] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    IsCContraction 1 0 0 (fun _ ↦ α) (exLinearFinMap η α hα0 hα1) := by
  rw [isCContraction_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    isGeraghtyGen_const (by norm_num) hα0.le hα1, fun u v ↦ ?_⟩
  rw [dist_exLinearFinMap η hα0 hα1 u v, genMPrimeFin_apply, banachFin_apply,
    Subtype.dist_eq, Real.dist_eq]
  linarith

/-- For every `α ∈ (0, 1 / 2)`, `exLinearInfMap η α hα0 hα1` is an infinite-arity generalized
$\mathcal{C}_\eta$ contraction on `Set.Icc (0 : ℝ) 1` with weights `(1, 0, 0)` and constant
`β = α ∈ G_{1/2}`. -/
theorem isGenCContraction_exLinearInfMap (η : ℕ) [NeZero η] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    IsGenCContraction η 1 0 0 (fun _ ↦ α) (exLinearInfMap η α hα0 hα1) := by
  rw [exLinearInfMap_def, isGenCContraction_iff_fin, restrictEta_liftEta]
  exact isCContraction_exLinearFinMap η hα0 hα1

/-- Piecewise quadratic infinite-arity operator on `Set.Icc (0 : ℝ) 1` sending `w` to `x^2 / 30`
when `x = (w (η - 1)).1 < 1` and to `1 / 60` when `x = 1`. -/
noncomputable def exGenC508Map (η : ℕ) [NeZero η]
    (w : ℕ → Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨if (w (etaLast η).val).1 < 1 then (w (etaLast η).val).1 ^ 2 / 30 else 1 / 60, by
    have hx0 : 0 ≤ (w (etaLast η).val).1 := (w (etaLast η).val).2.1
    split_ifs with hlt
    · exact ⟨by positivity, by nlinarith⟩
    · constructor <;> norm_num⟩

lemma exGenC508Map_def (η : ℕ) [NeZero η] (w : ℕ → Set.Icc (0 : ℝ) 1) :
    exGenC508Map η w =
      ⟨if (w (etaLast η).val).1 < 1 then (w (etaLast η).val).1 ^ 2 / 30 else 1 / 60, by
        have hx0 : 0 ≤ (w (etaLast η).val).1 := (w (etaLast η).val).2.1
        split_ifs with hlt
        · exact ⟨by positivity, by nlinarith⟩
        · constructor <;> norm_num⟩ := by rfl

@[simp, grind =]
lemma coe_exGenC508Map (η : ℕ) [NeZero η] (w : ℕ → Set.Icc (0 : ℝ) 1) :
    (exGenC508Map η w : ℝ) =
      if (w (η - 1)).1 < 1 then (w (η - 1)).1 ^ 2 / 30 else 1 / 60 := by
  simp only [exGenC508Map_def, val_etaLast]

/-- `exGenC508Map η` is a generalized $\mathcal{C}_\eta$ contraction on `Set.Icc (0 : ℝ) 1` with
weights `α = 1 / 2`, `γ = 1 / 8`, `δ = 1 / 8` and constant `β = 3 / 8 ∈ G_{1/2}`. -/
theorem isGenCContraction_exGenC508Map (η : ℕ) [NeZero η] :
    IsGenCContraction η (1 / 2) (1 / 8) (1 / 8) (fun _ ↦ 3 / 8) (exGenC508Map η) := by
  rw [isGenCContraction_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    isGeraghtyGen_const (by norm_num) (by norm_num) (by norm_num), fun u v ↦ ?_⟩
  rw [genMPrimeInf_apply, banachInf_apply, kannanInf_apply, fisherInf_apply]
  simp only [Subtype.dist_eq, Real.dist_eq, coe_exGenC508Map, etaExtend_sub_one]
  rcases (u (etaLast η)) with ⟨x, hx0, hx1⟩
  rcases (v (etaLast η)) with ⟨y, hy0, hy1⟩
  dsimp only
  split_ifs with hx hy hy
  · have hquad : |x ^ 2 / 30 - y ^ 2 / 30| ≤ (1 / 15) * |x - y| := by
      calc
        |x ^ 2 / 30 - y ^ 2 / 30|
          = |(x + y) / 30 * (x - y)| := by
            congr 1; ring
        _ = ((x + y) / 30) * |x - y| := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x + y) / 30)]
        _ ≤ (1 / 15) * |x - y| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    nlinarith [abs_nonneg (x - y), abs_nonneg (x ^ 2 / 30 - x), abs_nonneg (y ^ 2 / 30 - y),
      abs_nonneg (x ^ 2 / 30 - y), abs_nonneg (y ^ 2 / 30 - x)]
  · have hy_eq : y = 1 := le_antisymm hy1 (not_lt.mp hy)
    have hx_sq : 0 ≤ x ^ 2 / 30 ∧ x ^ 2 / 30 ≤ 1 / 30 := ⟨by positivity, by nlinarith⟩
    have hlhs : |x ^ 2 / 30 - 1 / 60| ≤ 1 / 30 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hy_eq]
    norm_num at hlhs ⊢
    linarith [abs_nonneg (x - 1), abs_nonneg (x ^ 2 / 30 - x),
      abs_nonneg (x ^ 2 / 30 - 1), abs_nonneg (1 / 60 - x)]
  · have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hx)
    have hy_sq : 0 ≤ y ^ 2 / 30 ∧ y ^ 2 / 30 ≤ 1 / 30 := ⟨by positivity, by nlinarith⟩
    have hlhs : |1 / 60 - y ^ 2 / 30| ≤ 1 / 30 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hx_eq]
    norm_num at hlhs ⊢
    linarith [abs_nonneg (1 - y), abs_nonneg (y ^ 2 / 30 - y),
      abs_nonneg (1 / 60 - y), abs_nonneg (y ^ 2 / 30 - 1)]
  · rw [sub_self, abs_zero]
    positivity

/-- The zero endpoint `0 : Set.Icc (0 : ℝ) 1` is an infinite-tuple fixed point of
`exGenC508Map η`. -/
theorem isInfFixedPoint_exGenC508Map_zero (η : ℕ) [NeZero η] :
    IsInfFixedPoint (exGenC508Map η) 0 := by
  rw [isInfFixedPoint_iff, Subtype.ext_iff, coe_exGenC508Map, Set.Icc.coe_zero]
  norm_num

/-- `0` is the unique infinite-tuple fixed point of `exGenC508Map η` on `Set.Icc (0 : ℝ) 1`. -/
theorem existsUnique_isInfFixedPoint_exGenC508Map (η : ℕ) [NeZero η] :
    ∃! w : Set.Icc (0 : ℝ) 1, IsInfFixedPoint (exGenC508Map η) w := by
  refine ⟨0, isInfFixedPoint_exGenC508Map_zero η, fun w hw ↦ ?_⟩
  dsimp only at hw
  rw [isInfFixedPoint_iff, Subtype.ext_iff, coe_exGenC508Map] at hw
  ext
  rw [Set.Icc.coe_zero]
  split_ifs at hw with hlt
  · nlinarith [w.2.1]
  · linarith [w.2.2]

/-- Piecewise linear infinite-arity operator on `Set.Icc (0 : ℝ) 1` sending `w` to `x / 10` when
`x = (w (η - 1)).1 < 1` and to `1 / 25` when `x = 1`. -/
noncomputable def exGenH558Map (η : ℕ) [NeZero η]
    (w : ℕ → Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨if (w (etaLast η).val).1 < 1 then (w (etaLast η).val).1 / 10 else 1 / 25, by
    have hx0 : 0 ≤ (w (etaLast η).val).1 := (w (etaLast η).val).2.1
    split_ifs with hlt
    · exact ⟨by positivity, by linarith⟩
    · constructor <;> norm_num⟩

lemma exGenH558Map_def (η : ℕ) [NeZero η] (w : ℕ → Set.Icc (0 : ℝ) 1) :
    exGenH558Map η w =
      ⟨if (w (etaLast η).val).1 < 1 then (w (etaLast η).val).1 / 10 else 1 / 25, by
        have hx0 : 0 ≤ (w (etaLast η).val).1 := (w (etaLast η).val).2.1
        split_ifs with hlt
        · exact ⟨by positivity, by linarith⟩
        · constructor <;> norm_num⟩ := by rfl

@[simp, grind =]
lemma coe_exGenH558Map (η : ℕ) [NeZero η] (w : ℕ → Set.Icc (0 : ℝ) 1) :
    (exGenH558Map η w : ℝ) =
      if (w (η - 1)).1 < 1 then (w (η - 1)).1 / 10 else 1 / 25 := by
  simp only [exGenH558Map_def, val_etaLast]

/-- `exGenH558Map η` is a generalized $H^\alpha_\eta$ contraction on `Set.Icc (0 : ℝ) 1` with
`α = 1 / 2` and constant `β = 1 / 4 ∈ G_{1/2}`. -/
theorem isGenHContraction_exGenH558Map (η : ℕ) [NeZero η] :
    IsGenHContraction η (1 / 2) (fun _ ↦ 1 / 4) (exGenH558Map η) := by
  rw [isGenHContraction_iff]
  refine ⟨by norm_num, by norm_num,
    isGeraghtyGen_const (by norm_num) (by norm_num) (by norm_num), fun u v ↦ ?_⟩
  rw [genMInf_apply, kannanInf_apply, fisherInf_apply]
  simp only [Subtype.dist_eq, Real.dist_eq, coe_exGenH558Map, etaExtend_sub_one]
  exact dist_piecewiseLinear_le_quarter_genM (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (u (etaLast η)).2 (v (etaLast η)).2

/-- The zero endpoint `0 : Set.Icc (0 : ℝ) 1` is an infinite-tuple fixed point of
`exGenH558Map η`. -/
theorem isInfFixedPoint_exGenH558Map_zero (η : ℕ) [NeZero η] :
    IsInfFixedPoint (exGenH558Map η) 0 := by
  rw [isInfFixedPoint_iff, Subtype.ext_iff, coe_exGenH558Map, Set.Icc.coe_zero]
  norm_num

/-- `0` is the unique infinite-tuple fixed point of `exGenH558Map η` on `Set.Icc (0 : ℝ) 1`. -/
theorem existsUnique_isInfFixedPoint_exGenH558Map (η : ℕ) [NeZero η] :
    ∃! w : Set.Icc (0 : ℝ) 1, IsInfFixedPoint (exGenH558Map η) w := by
  refine ⟨0, isInfFixedPoint_exGenH558Map_zero η, fun w hw ↦ ?_⟩
  dsimp only at hw
  rw [isInfFixedPoint_iff, Subtype.ext_iff, coe_exGenH558Map] at hw
  ext
  rw [Set.Icc.coe_zero]
  split_ifs at hw with hlt
  · linarith
  · linarith [w.2.2]

end ConcreteUnitIntervalExamples

end Papers.arxiv_2202_01067
