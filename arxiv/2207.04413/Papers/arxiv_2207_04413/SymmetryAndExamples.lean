module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Doicu, Lei Zhao, Adrian Doicu, "A
   numerical analysis of planar central and balanced configurations in the (n+1)-body problem
   with a small mass", arXiv:2207.04413 (v1), https://arxiv.org/abs/2207.04413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04413.AnalyticContinuation

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Section 4 Metrics and Symmetry Inheritance

Formalization of Section 4 and Section 5 symmetry results of `arXiv:2207.04413v1`: coordinate and
radial RMS error metrics and convergence (`\Delta q_{0kl}`, `\Delta q_0`, `\Delta R_m`, `\Delta R`),
and sharp $\mathrm{O}(2)$ symmetry inheritance along analytic continuation branches. Concrete
non-degenerate joint-satisfiability witnesses reside in `ConcreteWitnesses.lean`, and compiling
errata counterexamples reside in `ErrataCounterexamples.lean`.

## Main declarations

- **Section 4 RMS metrics & convergence**: `rmsCoordError`, `rmsCoordError_le_norm`,
  `tendsto_rmsCoordError`, `avgRmsCoordError`, `tendsto_avgRmsCoordError`,
  `card_filter_lt_eq`, `rmsRadialErrorWrong`, `rmsRadialError`, `avgRmsRadialError`,
  `rmsRadialError_eq_zero_iff`, `tendsto_rmsRadialError`, `tendsto_avgRmsRadialError`.
- **$\mathrm{O}(2)$ symmetry inheritance**: `liftPerm`, `ortho_rot90`,
  `symm_inheritance_of_analytic_branch`, `symm_inheritance_of_analytic_branch_aniso`,
  `prop4_analyticContinuation_symmetric`, `prop4_analyticContinuation_reflectX`,
  `prop4_analyticContinuation_reflectY`, `prop4_analyticContinuation_rotPi`,
  `prop4_analyticContinuation_central_symm`.

## Source correspondence

From `AlgorithmNmasZeroFinal.tex`:
- Section 4 (RMS metrics `\Delta q_{0kl}`, `\Delta q_0`, `\Delta R_m`, `\Delta R`):
  `rmsCoordError`, `avgRmsCoordError`, `rmsRadialError`, `avgRmsRadialError`,
  `tendsto_rmsCoordError`, `tendsto_avgRmsCoordError`, `tendsto_rmsRadialError`.
- Section 4.1(1), Section 4.2(1), Section 5(1) (symmetry inheritance under reflections and
  origin symmetry): `symm_inheritance_of_analytic_branch`,
  `prop4_analyticContinuation_reflectX`, `prop4_analyticContinuation_reflectY`,
  `prop4_analyticContinuation_rotPi`, `prop4_analyticContinuation_central_symm`.

## Formalization Notes

Section 4 defines the radial RMS error `\Delta R_m` over $1 \le i < j \le n$ (`rmsRadialErrorWrong`)
while normalizing by $\mathcal{N} = n(n+1)/2$; `rmsRadialError` formalizes the repaired formula over
all $1 \le i < j \le n + 1$. Section 4.1(1), 4.2(1), and 5(1) omit the invariance hypothesis on the
restricted position $q_{0,n+1}$. See `ErrataCounterexamples.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_04413

open Filter
open scoped InnerProductSpace RealInnerProductSpace Matrix Topology

/-! ### Section 4 RMS metrics and convergence -/

section RmsMetrics

/-- Cartesian-coordinate RMS deviation
$\Delta q_{0kl} = \sqrt{(n + 1)^{-1} \sum_{i=1}^{n+1} \|q_i - q_{0i}\|^2}$ between two
$(n+1)$-body configurations. -/
noncomputable def rmsCoordError {n : ℕ} (Q Q₀ : PlanarConfig (n + 1)) : ℝ :=
  Real.sqrt (((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), ‖Q i - Q₀ i‖ ^ 2)

lemma rmsCoordError_def {n : ℕ} (Q Q₀ : PlanarConfig (n + 1)) :
    rmsCoordError Q Q₀ = Real.sqrt (((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), ‖Q i - Q₀ i‖ ^ 2) := by
  rfl

lemma rmsCoordError_nonneg {n : ℕ} (Q Q₀ : PlanarConfig (n + 1)) :
    0 ≤ rmsCoordError Q Q₀ := Real.sqrt_nonneg _

@[simp, grind =] lemma rmsCoordError_self {n : ℕ} (Q : PlanarConfig (n + 1)) :
    rmsCoordError Q Q = 0 := by simp [rmsCoordError_def]

lemma rmsCoordError_symm {n : ℕ} (Q Q₀ : PlanarConfig (n + 1)) :
    rmsCoordError Q Q₀ = rmsCoordError Q₀ Q := by
  simp only [rmsCoordError_def, norm_sub_rev]

lemma rmsCoordError_sq {n : ℕ} (Q Q₀ : PlanarConfig (n + 1)) :
    rmsCoordError Q Q₀ ^ 2 = ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), ‖Q i - Q₀ i‖ ^ 2 := by
  rw [rmsCoordError_def, Real.sq_sqrt]
  positivity

@[simp, grind =] lemma rmsCoordError_eq_zero_iff {n : ℕ} (Q Q₀ : PlanarConfig (n + 1)) :
    rmsCoordError Q Q₀ = 0 ↔ Q = Q₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rmsCoordError_self Q⟩
  have hsq : ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), ‖Q i - Q₀ i‖ ^ 2 = 0 := by
    rw [← rmsCoordError_sq, h, zero_pow two_ne_zero]
  have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  have hsum : ∑ i : Fin (n + 1), ‖Q i - Q₀ i‖ ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left hpos.ne'
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at hsum
  ext i c
  have hi : Q i = Q₀ i := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (hsum i (Finset.mem_univ i))))
  rw [hi]

/-- Cartesian RMS deviation is bounded above by the supremum norm `‖Q - Q₀‖`. -/
theorem rmsCoordError_le_norm {n : ℕ} (Q Q₀ : PlanarConfig (n + 1)) :
    rmsCoordError Q Q₀ ≤ ‖Q - Q₀‖ := by
  rw [rmsCoordError_def, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  have hle : ∀ i : Fin (n + 1), ‖Q i - Q₀ i‖ ^ 2 ≤ ‖Q - Q₀‖ ^ 2 := fun i ↦ by
    have hi : ‖Q i - Q₀ i‖ ≤ ‖Q - Q₀‖ := norm_le_pi_norm (Q - Q₀) i
    exact sq_le_sq' (by linarith [norm_nonneg (Q i - Q₀ i)]) hi
  have hsum : ∑ i : Fin (n + 1), ‖Q i - Q₀ i‖ ^ 2 ≤ (n + 1 : ℝ) * ‖Q - Q₀‖ ^ 2 := by
    calc ∑ i : Fin (n + 1), ‖Q i - Q₀ i‖ ^ 2
        ≤ ∑ _i : Fin (n + 1), ‖Q - Q₀‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hle i
      _ = (n + 1 : ℝ) * ‖Q - Q₀‖ ^ 2 := by simp [nsmul_eq_mul]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  calc ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), ‖Q i - Q₀ i‖ ^ 2
      ≤ ((n + 1 : ℝ)⁻¹) * ((n + 1 : ℝ) * ‖Q - Q₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ‖Q - Q₀‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Convergence $\Delta q_{0kl}(m_{n+1}) \to 0$ as $m_{n+1} \to 0$ along any continuous branch. -/
theorem tendsto_rmsCoordError {n : ℕ} {q : ℝ → PlanarConfig (n + 1)} {q₀ : PlanarConfig (n + 1)}
    (hq : Tendsto q (nhds 0) (nhds q₀)) :
    Tendsto (fun mNext ↦ rmsCoordError (q mNext) q₀) (nhds 0) (nhds 0) := by
  have hnorm : Tendsto (fun mNext ↦ ‖q mNext - q₀‖) (nhds 0) (nhds 0) := by
    simpa [sub_self, norm_zero] using (hq.sub (tendsto_const_nhds (x := q₀))).norm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
    (fun mNext ↦ rmsCoordError_nonneg (q mNext) q₀)
    (fun mNext ↦ rmsCoordError_le_norm (q mNext) q₀)

/-- Corollary for `(appendConfig (q mNext) (qNext mNext))` along continuous $(n+1)$-body
branches through `(q₀, q₀Next)`. -/
theorem tendsto_rmsCoordError_append {n : ℕ} {q : ℝ → PlanarConfig n} {qNext : ℝ → PlanarVec}
    {q₀ : PlanarConfig n} {q₀Next : PlanarVec}
    (hq_cont : ContinuousAt q 0) (hqN_cont : ContinuousAt qNext 0)
    (hq0 : q 0 = q₀) (hqN0 : qNext 0 = q₀Next) :
    Tendsto (fun mNext ↦ rmsCoordError (appendConfig (q mNext) (qNext mNext))
      (appendConfig q₀ q₀Next)) (nhds 0) (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (alg1_tendsto_zero hq_cont hqN_cont hq0 hqN0)
    (fun _ ↦ rmsCoordError_nonneg _ _)
    (fun _ ↦ rmsCoordError_le_norm _ _)

/-- Average Cartesian-coordinate RMS error $\Delta q_0$ over a two-level family of solutions
$(k, l)$. -/
noncomputable def avgRmsCoordError {n K : ℕ} {L : Fin K → ℕ}
    (Q Q₀ : (k : Fin K) → Fin (L k) → PlanarConfig (n + 1)) : ℝ :=
  Real.sqrt ((K : ℝ)⁻¹ * ∑ k : Fin K, (L k : ℝ)⁻¹ *
    ∑ l : Fin (L k), rmsCoordError (Q k l) (Q₀ k l) ^ 2)

lemma avgRmsCoordError_def {n K : ℕ} {L : Fin K → ℕ}
    (Q Q₀ : (k : Fin K) → Fin (L k) → PlanarConfig (n + 1)) :
    avgRmsCoordError Q Q₀ = Real.sqrt ((K : ℝ)⁻¹ * ∑ k : Fin K, (L k : ℝ)⁻¹ *
      ∑ l : Fin (L k), rmsCoordError (Q k l) (Q₀ k l) ^ 2) := by rfl

lemma avgRmsCoordError_nonneg {n K : ℕ} {L : Fin K → ℕ}
    (Q Q₀ : (k : Fin K) → Fin (L k) → PlanarConfig (n + 1)) :
    0 ≤ avgRmsCoordError Q Q₀ := Real.sqrt_nonneg _

@[simp, grind =] lemma avgRmsCoordError_self {n K : ℕ} {L : Fin K → ℕ}
    (Q : (k : Fin K) → Fin (L k) → PlanarConfig (n + 1)) :
    avgRmsCoordError Q Q = 0 := by simp [avgRmsCoordError_def]

/-- When $K > 0$ and every $L_k > 0$, `avgRmsCoordError Q Q₀ = 0` iff every configuration coincides
with its reference configuration. -/
theorem avgRmsCoordError_eq_zero_iff {n K : ℕ} (hK : 0 < K) {L : Fin K → ℕ} (hL : ∀ k, 0 < L k)
    (Q Q₀ : (k : Fin K) → Fin (L k) → PlanarConfig (n + 1)) :
    avgRmsCoordError Q Q₀ = 0 ↔ Q = Q₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ avgRmsCoordError_self Q⟩
  rw [avgRmsCoordError_def, Real.sqrt_eq_zero (by positivity), mul_eq_zero] at h
  have hKpos : (0 : ℝ) < (K : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hK)
  have hsumK := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).mp
    (h.resolve_left hKpos.ne')
  ext k l i c
  have hLpos : (0 : ℝ) < (L k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hL k))
  have hsumL := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ by positivity).mp
    ((mul_eq_zero.mp (hsumK k (Finset.mem_univ k))).resolve_left hLpos.ne')
  have hrms : rmsCoordError (Q k l) (Q₀ k l) = 0 :=
    sq_eq_zero_iff.mp (hsumL l (Finset.mem_univ l))
  rw [(rmsCoordError_eq_zero_iff _ _).mp hrms]

/-- Convergence of the average Cartesian RMS error $\Delta q_0(m_{n+1}) \to 0$ as $m_{n+1} \to 0$.
-/
theorem tendsto_avgRmsCoordError {n K : ℕ} {L : Fin K → ℕ}
    {Q : ℝ → (k : Fin K) → Fin (L k) → PlanarConfig (n + 1)}
    {Q₀ : (k : Fin K) → Fin (L k) → PlanarConfig (n + 1)}
    (hQ : ∀ k l, Tendsto (fun mNext ↦ rmsCoordError (Q mNext k l) (Q₀ k l)) (nhds 0) (nhds 0)) :
    Tendsto (fun mNext ↦ avgRmsCoordError (Q mNext) Q₀) (nhds 0) (nhds 0) := by
  have hinner : Tendsto (fun mNext ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, (L k : ℝ)⁻¹ *
      ∑ l : Fin (L k), rmsCoordError (Q mNext k l) (Q₀ k l) ^ 2) (nhds 0) (nhds 0) := by
    have hk : ∀ k : Fin K, Tendsto (fun mNext ↦ (L k : ℝ)⁻¹ *
        ∑ l : Fin (L k), rmsCoordError (Q mNext k l) (Q₀ k l) ^ 2) (nhds 0) (nhds 0) :=
      fun k ↦ by
        have hl : Tendsto (fun mNext ↦ ∑ l : Fin (L k), rmsCoordError (Q mNext k l) (Q₀ k l) ^ 2)
            (nhds 0) (nhds (∑ _l : Fin (L k), (0 : ℝ))) :=
          tendsto_finsetSum Finset.univ fun l _ ↦ by
            simpa only [zero_pow two_ne_zero] using (hQ k l).pow 2
        rw [Finset.sum_const_zero] at hl
        simpa only [mul_zero] using (tendsto_const_nhds (x := (L k : ℝ)⁻¹)).mul hl
    have hsum : Tendsto (fun mNext ↦ ∑ k : Fin K, (L k : ℝ)⁻¹ *
        ∑ l : Fin (L k), rmsCoordError (Q mNext k l) (Q₀ k l) ^ 2) (nhds 0) (nhds 0) := by
      have hksum := tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦ hk k
      simpa only [Finset.sum_const_zero] using hksum
    simpa only [mul_zero] using (tendsto_const_nhds (x := (K : ℝ)⁻¹)).mul hsum
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hinner
  simpa only [Function.comp_def, Real.sqrt_zero, ← avgRmsCoordError_def] using hsqrt

/-- Cardinality of ordered index pairs $\{(i, j) \in \mathrm{Fin}\, k \times \mathrm{Fin}\, k \mid
i < j\}$ equals $k(k - 1)/2$. -/
theorem card_filter_lt_eq (k : ℕ) :
    (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).card = k * (k - 1) / 2 := by
  classical
  let s (m : ℕ) := Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2)
  change (s k).card = k * (k - 1) / 2
  induction k with
  | zero => simp [s]
  | succ m ih =>
      let f : Fin m → Fin (m + 1) × Fin (m + 1) := fun i ↦ (i.castSucc, Fin.last m)
      let g : Fin m × Fin m → Fin (m + 1) × Fin (m + 1) := fun p ↦ (p.1.castSucc, p.2.castSucc)
      have hf_inj : Function.Injective f := fun i j h ↦
        Fin.castSucc_injective m (congrArg Prod.fst h)
      have hg_inj : Function.Injective g := fun p q h ↦
        Prod.ext (Fin.castSucc_injective m (congrArg Prod.fst h))
          (Fin.castSucc_injective m (congrArg Prod.snd h))
      have hdisj : Disjoint (Finset.univ.image f) ((s m).image g) := by
        rw [Finset.disjoint_left]
        rintro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hx2
        exact (Fin.castSucc_ne_last p.2) (congrArg Prod.snd hp)
      have hunion : s (m + 1) = Finset.univ.image f ∪ (s m).image g := by
        ext ⟨a, b⟩
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, s, f, g]
        cases b using Fin.lastCases with
        | last =>
            refine ⟨fun h ↦ Or.inl ?_, fun h ↦ ?_⟩
            · cases a using Fin.lastCases with
              | last => exact absurd h (lt_irrefl _)
              | cast i => exact ⟨i, rfl⟩
            · rcases h with ⟨i, rfl, _⟩ | ⟨p, _, h⟩
              · exact Fin.castSucc_lt_last i
              · exact absurd (congrArg Prod.snd h) (Fin.castSucc_ne_last p.2)
        | cast j =>
            refine ⟨fun h ↦ Or.inr ?_, fun h ↦ ?_⟩
            · cases a using Fin.lastCases with
              | last => exact absurd h (not_lt.mpr (Fin.le_last j.castSucc))
              | cast i =>
                  refine ⟨(i, j), Fin.castSucc_lt_castSucc_iff.mp h, rfl⟩
            · rcases h with ⟨i, hi⟩ | ⟨p, hp, hpg⟩
              · exact absurd (congrArg Prod.snd hi) (Fin.castSucc_ne_last j).symm
              · cases a using Fin.lastCases with
                | last =>
                    exact absurd (congrArg Prod.fst hpg) (Fin.castSucc_ne_last p.1)
                | cast i =>
                    have hp1 : p.1 = i := Fin.castSucc_injective m (congrArg Prod.fst hpg)
                    have hp2 : p.2 = j := Fin.castSucc_injective m (congrArg Prod.snd hpg)
                    rw [← hp1, ← hp2]
                    exact Fin.castSucc_lt_castSucc_iff.mpr hp
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf_inj,
        Finset.card_image_of_injective _ hg_inj, Finset.card_fin, ih]
      have heven : ∃ a : ℕ, 2 * a = m * (m - 1) := by
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (m - 1), by rw [hr]; ring⟩
        · cases r with
          | zero => simp [hr]
          | succ r' =>
              have hm1 : m - 1 = 2 * (r' + 1) := by omega
              exact ⟨m * (r' + 1), by rw [hm1]; ring⟩
      rcases heven with ⟨a, ha⟩
      have hdiv1 : m * (m - 1) / 2 = a := by omega
      have hmul : (m + 1) * (m + 1 - 1) = 2 * (m + a) := by
        rw [Nat.add_sub_cancel]
        have hstep : m * m = m * (m - 1) + m := by
          cases m with
          | zero => simp
          | succ r => simp only [Nat.add_sub_cancel]; ring
        calc (m + 1) * m = m * m + m := by ring
          _ = m * (m - 1) + 2 * m := by rw [hstep]; ring
          _ = 2 * (m + a) := by rw [← ha]; ring
      rw [hdiv1, hmul]; omega

/-- Literal radial-distance RMS expression from the source paper, summing only primary pairs
$1 \le i < j \le n$ while dividing by $\mathcal{N} = n(n + 1)/2$. -/
noncomputable def rmsRadialErrorWrong {n : ℕ} (Q₁ Q₂ : PlanarConfig (n + 1)) : ℝ :=
  Real.sqrt ((((n * (n + 1) / 2 : ℕ) : ℝ)⁻¹) *
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      (‖Q₁ p.1.castSucc - Q₁ p.2.castSucc‖ - ‖Q₂ p.1.castSucc - Q₂ p.2.castSucc‖) ^ 2)

/-- Repaired radial mutual-distance RMS error $\Delta R_m$ summing over all
$\mathcal{N} = n(n+1)/2$ pairs $1 \le i < j \le n + 1$. -/
noncomputable def rmsRadialError {n : ℕ} (Q₁ Q₂ : PlanarConfig (n + 1)) : ℝ :=
  Real.sqrt ((((n * (n + 1) / 2 : ℕ) : ℝ)⁻¹) *
    ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2),
      (‖Q₁ p.1 - Q₁ p.2‖ - ‖Q₂ p.1 - Q₂ p.2‖) ^ 2)

lemma rmsRadialErrorWrong_def {n : ℕ} (Q₁ Q₂ : PlanarConfig (n + 1)) :
    rmsRadialErrorWrong Q₁ Q₂ = Real.sqrt ((((n * (n + 1) / 2 : ℕ) : ℝ)⁻¹) *
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (‖Q₁ p.1.castSucc - Q₁ p.2.castSucc‖ - ‖Q₂ p.1.castSucc - Q₂ p.2.castSucc‖) ^ 2) := by rfl

lemma rmsRadialError_def {n : ℕ} (Q₁ Q₂ : PlanarConfig (n + 1)) :
    rmsRadialError Q₁ Q₂ = Real.sqrt ((((n * (n + 1) / 2 : ℕ) : ℝ)⁻¹) *
      ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2),
        (‖Q₁ p.1 - Q₁ p.2‖ - ‖Q₂ p.1 - Q₂ p.2‖) ^ 2) := by rfl

lemma rmsRadialError_nonneg {n : ℕ} (Q₁ Q₂ : PlanarConfig (n + 1)) :
    0 ≤ rmsRadialError Q₁ Q₂ := Real.sqrt_nonneg _

lemma rmsRadialErrorWrong_nonneg {n : ℕ} (Q₁ Q₂ : PlanarConfig (n + 1)) :
    0 ≤ rmsRadialErrorWrong Q₁ Q₂ := Real.sqrt_nonneg _

@[simp, grind =] lemma rmsRadialError_self {n : ℕ} (Q : PlanarConfig (n + 1)) :
    rmsRadialError Q Q = 0 := by simp [rmsRadialError_def]

lemma rmsRadialError_sq {n : ℕ} (Q₁ Q₂ : PlanarConfig (n + 1)) :
    rmsRadialError Q₁ Q₂ ^ 2 = (((n * (n + 1) / 2 : ℕ) : ℝ)⁻¹) *
      ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2),
        (‖Q₁ p.1 - Q₁ p.2‖ - ‖Q₂ p.1 - Q₂ p.2‖) ^ 2 := by
  rw [rmsRadialError_def, Real.sq_sqrt]
  positivity

/-- Repaired radial RMS error vanishes on `1 ≤ n` iff all pairwise mutual distances match. -/
theorem rmsRadialError_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (Q₁ Q₂ : PlanarConfig (n + 1)) :
    rmsRadialError Q₁ Q₂ = 0 ↔ ∀ i j : Fin (n + 1), i < j → ‖Q₁ i - Q₁ j‖ = ‖Q₂ i - Q₂ j‖ := by
  have hden : 0 < ((n * (n + 1) / 2 : ℕ) : ℝ)⁻¹ := by
    refine inv_pos.mpr (Nat.cast_pos.mpr ?_)
    have hprod : 2 ≤ n * (n + 1) := by nlinarith
    omega
  rw [rmsRadialError_def, Real.sqrt_eq_zero (by positivity), mul_eq_zero,
    or_iff_right hden.ne', Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h i j hij ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
      (h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))),
    fun h p hp ↦ ?_⟩
  rw [h p.1 p.2 (Finset.mem_filter.mp hp).2, sub_self, zero_pow two_ne_zero]

/-- An orthogonal transformation `orthoConfig O` preserves all mutual distances and therefore
has zero radial RMS deviation. -/
@[simp] lemma rmsRadialError_orthoConfig {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (Q : PlanarConfig (n + 1)) : rmsRadialError (orthoConfig O Q) Q = 0 := by
  rw [rmsRadialError_def, Real.sqrt_eq_zero (by positivity)]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ ↦ ?_)
  have hmap : ‖orthoConfig O Q p.1 - orthoConfig O Q p.2‖ = ‖Q p.1 - Q p.2‖ := by
    rw [orthoConfig_apply, orthoConfig_apply, ← map_sub]
    exact (Dynamics.orthogonalLinearIsometryEquiv O).norm_map _
  rw [hmap, sub_self, zero_pow two_ne_zero]

/-- Convergence of the repaired radial RMS error $\Delta R_m(m_{n+1}) \to 0$ as
$Q(m_{n+1}) \to Q_0$. -/
theorem tendsto_rmsRadialError {n : ℕ} {Q : ℝ → PlanarConfig (n + 1)} {Q₀ : PlanarConfig (n + 1)}
    (hQ : Tendsto Q (nhds 0) (nhds Q₀)) :
    Tendsto (fun mNext ↦ rmsRadialError (Q mNext) Q₀) (nhds 0) (nhds 0) := by
  have hsum : Tendsto (fun mNext ↦ ∑ p ∈ Finset.univ.filter
      (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2),
      (‖Q mNext p.1 - Q mNext p.2‖ - ‖Q₀ p.1 - Q₀ p.2‖) ^ 2) (nhds 0) (nhds 0) := by
    have hp : ∀ p : Fin (n + 1) × Fin (n + 1),
        Tendsto (fun mNext ↦ (‖Q mNext p.1 - Q mNext p.2‖ - ‖Q₀ p.1 - Q₀ p.2‖) ^ 2)
          (nhds 0) (nhds 0) := fun p ↦ by
      have hsub := (((continuous_apply p.1).tendsto Q₀).comp hQ).sub
        (((continuous_apply p.2).tendsto Q₀).comp hQ)
      simpa only [Function.comp_def, sub_self, zero_pow two_ne_zero] using
        (hsub.norm.sub (tendsto_const_nhds (x := ‖Q₀ p.1 - Q₀ p.2‖))).pow 2
    have hs : Tendsto (fun mNext ↦ ∑ p ∈ Finset.univ.filter
        (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2),
        (‖Q mNext p.1 - Q mNext p.2‖ - ‖Q₀ p.1 - Q₀ p.2‖) ^ 2)
        (nhds 0) (nhds (∑ _p ∈ Finset.univ.filter
          (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2), (0 : ℝ))) :=
      tendsto_finsetSum _ fun p _ ↦ hp p
    simpa only [Finset.sum_const_zero] using hs
  have hmul : Tendsto (fun mNext ↦ (((n * (n + 1) / 2 : ℕ) : ℝ)⁻¹) *
      ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2),
        (‖Q mNext p.1 - Q mNext p.2‖ - ‖Q₀ p.1 - Q₀ p.2‖) ^ 2) (nhds 0) (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := ((n * (n + 1) / 2 : ℕ) : ℝ)⁻¹)).mul hsum
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hmul
  simpa only [Function.comp_def, Real.sqrt_zero, ← rmsRadialError_def] using hsqrt

/-- Average radial mutual-distance RMS error $\Delta R$ over $M$ direct-method solutions matched
against reference solutions. -/
noncomputable def avgRmsRadialError {n M : ℕ}
    (Qhat Qref : Fin M → PlanarConfig (n + 1)) : ℝ :=
  Real.sqrt ((M : ℝ)⁻¹ * ∑ m : Fin M, rmsRadialError (Qhat m) (Qref m) ^ 2)

lemma avgRmsRadialError_def {n M : ℕ} (Qhat Qref : Fin M → PlanarConfig (n + 1)) :
    avgRmsRadialError Qhat Qref =
      Real.sqrt ((M : ℝ)⁻¹ * ∑ m : Fin M, rmsRadialError (Qhat m) (Qref m) ^ 2) := by rfl

lemma avgRmsRadialError_nonneg {n M : ℕ} (Qhat Qref : Fin M → PlanarConfig (n + 1)) :
    0 ≤ avgRmsRadialError Qhat Qref := Real.sqrt_nonneg _

/-- Convergence of the average radial RMS error $\Delta R(m_{n+1}) \to 0$ as $m_{n+1} \to 0$. -/
theorem tendsto_avgRmsRadialError {n M : ℕ} {Qhat : ℝ → Fin M → PlanarConfig (n + 1)}
    {Qref : Fin M → PlanarConfig (n + 1)}
    (hQ : ∀ m, Tendsto (fun mNext ↦ rmsRadialError (Qhat mNext m) (Qref m)) (nhds 0) (nhds 0)) :
    Tendsto (fun mNext ↦ avgRmsRadialError (Qhat mNext) Qref) (nhds 0) (nhds 0) := by
  have hsum : Tendsto (fun mNext ↦ ∑ m : Fin M, rmsRadialError (Qhat mNext m) (Qref m) ^ 2)
      (nhds 0) (nhds 0) := by
    have hm := tendsto_finsetSum (Finset.univ : Finset (Fin M)) fun m _ ↦ by
      simpa only [zero_pow two_ne_zero] using (hQ m).pow 2
    simpa only [Finset.sum_const_zero] using hm
  have hmul : Tendsto (fun mNext ↦ (M : ℝ)⁻¹ *
      ∑ m : Fin M, rmsRadialError (Qhat mNext m) (Qref m) ^ 2) (nhds 0) (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (M : ℝ)⁻¹)).mul hsum
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hmul
  simpa only [Function.comp_def, Real.sqrt_zero, ← avgRmsRadialError_def] using hsqrt

end RmsMetrics

/-! ### $\mathrm{O}(2)$ symmetry inheritance along analytic continuation branches -/

section SymmetryInheritance

private noncomputable def reflectXOrth : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨diagMat2 1 (-1), by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagMat2_def, Matrix.mul_apply]⟩

private noncomputable def reflectYOrth : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨diagMat2 (-1) 1, by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagMat2_def, Matrix.mul_apply]⟩

private noncomputable def rotPiOrth : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff]⟩

private lemma reflectXOrth_apply (v : PlanarVec) :
    reflectXOrth.1.toEuclideanLin v = reflectXVec v := by
  ext i; fin_cases i <;> simp [reflectXOrth]

private lemma reflectYOrth_apply (v : PlanarVec) :
    reflectYOrth.1.toEuclideanLin v = reflectYVec v := by
  ext i; fin_cases i <;> simp [reflectYOrth]

private lemma rotPiOrth_apply (v : PlanarVec) :
    rotPiOrth.1.toEuclideanLin v = -v := by
  ext i; fin_cases i <;> simp [rotPiOrth]

private lemma orthoConfig_reflectXOrth {n : ℕ} (q : PlanarConfig n) :
    orthoConfig reflectXOrth q = reflectXConfig q := by
  ext i c; rw [orthoConfig_apply, reflectXConfig_apply, reflectXOrth_apply]

private lemma orthoConfig_reflectYOrth {n : ℕ} (q : PlanarConfig n) :
    orthoConfig reflectYOrth q = reflectYConfig q := by
  ext i c; rw [orthoConfig_apply, reflectYConfig_apply, reflectYOrth_apply]

private lemma orthoConfig_rotPiOrth {n : ℕ} (q : PlanarConfig n) :
    orthoConfig rotPiOrth q = rotPiConfig q := by
  ext i c; rw [orthoConfig_apply, rotPiConfig_apply, rotPiOrth_apply]

private lemma reflectXOrth_conj_diagMat2 (σx σy : ℝ) :
    reflectXOrth.1 * diagMat2 σx σy * reflectXOrth.1ᵀ = diagMat2 σx σy := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflectXOrth, diagMat2_def, Matrix.mul_apply]

private lemma reflectYOrth_conj_diagMat2 (σx σy : ℝ) :
    reflectYOrth.1 * diagMat2 σx σy * reflectYOrth.1ᵀ = diagMat2 σx σy := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflectYOrth, diagMat2_def, Matrix.mul_apply]

private lemma rotPiOrth_conj (S : Matrix (Fin 2) (Fin 2) ℝ) :
    rotPiOrth.1 * S * rotPiOrth.1ᵀ = S := by simp [rotPiOrth]

/-- Lift a primary-body permutation `τ : Fin n ≃ Fin n` to `Fin (n + 1) ≃ Fin (n + 1)` by fixing
the $(n+1)$-th body `Fin.last n`. -/
def liftPerm {n : ℕ} (τ : Fin n ≃ Fin n) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun k := k.lastCases (Fin.last n) (fun i ↦ (τ i).castSucc)
  invFun k := k.lastCases (Fin.last n) (fun i ↦ (τ.symm i).castSucc)
  left_inv k := by cases k using Fin.lastCases <;> simp
  right_inv k := by cases k using Fin.lastCases <;> simp

@[simp, grind =] lemma liftPerm_castSucc {n : ℕ} (τ : Fin n ≃ Fin n) (i : Fin n) :
    liftPerm τ i.castSucc = (τ i).castSucc := by simp [liftPerm]

@[simp, grind =] lemma liftPerm_last {n : ℕ} (τ : Fin n ≃ Fin n) :
    liftPerm τ (Fin.last n) = Fin.last n := by simp [liftPerm]

@[simp, grind =] lemma liftPerm_symm {n : ℕ} (τ : Fin n ≃ Fin n) :
    (liftPerm τ).symm = liftPerm τ.symm := by rfl

lemma appendMass_liftPerm {n : ℕ} (τ : Fin n ≃ Fin n) {m : Fin n → ℝ}
    (hmτ : ∀ i, m (τ i) = m i) (mNext : ℝ) (k : Fin (n + 1)) :
    appendMass m mNext (liftPerm τ k) = appendMass m mNext k := by
  cases k using Fin.lastCases with
  | last => simp
  | cast i => simp [hmτ]

lemma permuteConfig_liftPerm_appendConfig {n : ℕ} (τ : Fin n ≃ Fin n)
    (q : PlanarConfig n) (qNext : PlanarVec) :
    permuteConfig (liftPerm τ) (appendConfig q qNext) = appendConfig (permuteConfig τ q) qNext := by
  ext k c
  cases k using Fin.lastCases <;> simp [permuteConfig_apply]

lemma orthoConfig_appendConfig {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) :
    orthoConfig O (appendConfig q qNext) =
      appendConfig (orthoConfig O q) (O.1.toEuclideanLin qNext) := by
  ext k c
  cases k using Fin.lastCases <;> simp [orthoConfig_apply]

/-- Orthogonal transformation law for the $90^\circ$ planar rotation `rot90`:
$\mathrm{rot90}(O v) = \det(O) \, O (\mathrm{rot90}(v))$ for every $O \in \mathrm{O}(2)$. -/
theorem ortho_rot90 (O : Matrix.orthogonalGroup (Fin 2) ℝ) (v : PlanarVec) :
    rot90 (O.1.toEuclideanLin v) = O.1.det • O.1.toEuclideanLin (rot90 v) := by
  have hOO : O.1 * O.1ᵀ = 1 := by have h := O.2; rwa [Matrix.mem_orthogonalGroup_iff] at h
  set a := O.1 0 0
  set b := O.1 0 1
  set c := O.1 1 0
  set d := O.1 1 1
  have h00 : a ^ 2 + b ^ 2 = 1 := by
    have h := congr_fun (congr_fun hOO 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, pow_two, a, b] using h
  have h11 : c ^ 2 + d ^ 2 = 1 := by
    have h := congr_fun (congr_fun hOO 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, pow_two, c, d] using h
  have h01 : a * c + b * d = 0 := by
    have h := congr_fun (congr_fun hOO 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using h
  have hbd : b * d = -(a * c) := by linarith
  have hac : a * c = -(b * d) := by linarith
  have hdet : O.1.det = a * d - b * c := Matrix.det_fin_two O.1
  have hb_det : (a * d - b * c) * b = -c := by
    calc (a * d - b * c) * b = a * (b * d) - b ^ 2 * c := by ring
      _ = a * (-(a * c)) - b ^ 2 * c := by rw [hbd]
      _ = -(a ^ 2 + b ^ 2) * c := by ring
      _ = -c := by rw [h00]; ring
  have ha_det : (a * d - b * c) * (-a) = -d := by
    calc (a * d - b * c) * (-a) = -(a ^ 2 * d) + (a * c) * b := by ring
      _ = -(a ^ 2 * d) + (-(b * d)) * b := by rw [hac]
      _ = -((a ^ 2 + b ^ 2) * d) := by ring
      _ = -d := by rw [h00]; ring
  have hd_det : (a * d - b * c) * d = a := by
    calc (a * d - b * c) * d = a * d ^ 2 - (b * d) * c := by ring
      _ = a * d ^ 2 - (-(a * c)) * c := by rw [hbd]
      _ = a * (c ^ 2 + d ^ 2) := by ring
      _ = a := by rw [h11]; ring
  have hc_det : (a * d - b * c) * (-c) = b := by
    calc (a * d - b * c) * (-c) = -(a * c) * d + b * c ^ 2 := by ring
      _ = -(-(b * d)) * d + b * c ^ 2 := by rw [hac]
      _ = b * (c ^ 2 + d ^ 2) := by ring
      _ = b := by rw [h11]; ring
  have hlin : ∀ (x : PlanarVec) (i : Fin 2), O.1.toEuclideanLin x i =
      O.1 i 0 * x 0 + O.1 i 1 * x 1 := fun x i ↦ by
    change (O.1 *ᵥ x.ofLp) i = O.1 i 0 * x 0 + O.1 i 1 * x 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ext i
  fin_cases i
  · change rot90 (O.1.toEuclideanLin v) 0 = (O.1.det • O.1.toEuclideanLin (rot90 v)) 0
    rw [rot90_apply_zero, PiLp.smul_apply, smul_eq_mul, hlin, hlin, rot90_apply_zero,
      rot90_apply_one, hdet]
    change -(c * v 0 + d * v 1) = (a * d - b * c) * (a * (-v 1) + b * v 0)
    calc -(c * v 0 + d * v 1) = (-c) * v 0 + (-d) * v 1 := by ring
      _ = (a * d - b * c) * b * v 0 + (a * d - b * c) * (-a) * v 1 := by rw [hb_det, ha_det]
      _ = (a * d - b * c) * (a * (-v 1) + b * v 0) := by ring
  · change rot90 (O.1.toEuclideanLin v) 1 = (O.1.det • O.1.toEuclideanLin (rot90 v)) 1
    rw [rot90_apply_one, PiLp.smul_apply, smul_eq_mul, hlin, hlin, rot90_apply_zero,
      rot90_apply_one, hdet]
    change a * v 0 + b * v 1 = (a * d - b * c) * (c * (-v 1) + d * v 0)
    calc a * v 0 + b * v 1 = (a * d - b * c) * d * v 0 + (a * d - b * c) * (-c) * v 1 := by
          rw [hd_det, hc_det]
      _ = (a * d - b * c) * (c * (-v 1) + d * v 0) := by ring

private lemma eventuallyEq_nhds_of_eventuallyEq_nhdsGT {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (heq : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f t = g t) :
    ∀ᶠ t in nhds (0 : ℝ), f t = g t := by
  have hfreq : ∃ᶠ t in nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ), f t = g t :=
    heq.frequently.filter_mono (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht)
  exact (hf.frequently_eq_iff_eventually_eq hg).mp hfreq

private noncomputable def symmTransCLM {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (τ : Fin n ≃ Fin n) : PlanarConfig n →L[ℝ] PlanarConfig n :=
  ContinuousLinearMap.pi fun i ↦
    (LinearMap.toContinuousLinearMap O.1.toEuclideanLin).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) (τ i))

@[simp] private lemma symmTransCLM_apply {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (τ : Fin n ≃ Fin n) (q : PlanarConfig n) :
    symmTransCLM O τ q = permuteConfig τ (orthoConfig O q) := by
  ext i; simp [symmTransCLM, permuteConfig_apply, orthoConfig_apply]

private lemma isNormalizedBalancedConfig_symmTrans {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {O : Matrix.orthogonalGroup (Fin 2) ℝ} (hOS : O.1 * S * O.1ᵀ = S) {τ : Fin n ≃ Fin n}
    {m : Fin n → ℝ} (hmτ : ∀ i, m (τ i) = m i) {mNext : ℝ} {q : PlanarConfig n}
    {qNext : PlanarVec}
    (hbal : IsNormalizedBalancedConfig S (appendMass m mNext) (appendConfig q qNext)) :
    IsNormalizedBalancedConfig S (appendMass m mNext)
      (appendConfig (permuteConfig τ.symm (orthoConfig O q)) (O.1.toEuclideanLin qNext)) := by
  have heq : appendConfig (permuteConfig τ.symm (orthoConfig O q)) (O.1.toEuclideanLin qNext) =
      permuteConfig (liftPerm τ.symm) (orthoConfig O (appendConfig q qNext)) := by
    rw [orthoConfig_appendConfig, permuteConfig_liftPerm_appendConfig]
  rw [heq, isNormalizedBalancedConfig_permuteConfig_iff_of_mass_eq (liftPerm τ.symm) S
      (fun k ↦ appendMass_liftPerm τ.symm (fun i ↦ by simpa using (hmτ (τ.symm i)).symm) mNext k)]
  nth_rw 1 [← hOS]
  exact (isNormalizedBalancedConfig_orthoConfig_iff O S _ _).mpr hbal

/-- **Sharp symmetry inheritance along any analytic branch**: if `(q, qNext)` is any analytic
branch continuing a non-degenerate normalized primary `q₀` and non-degenerate restricted
`q₀Next` (lying in `(J q₀)^⊥` when $\sigma_x = \sigma_y$), and if $(O, \tau)$ fixes $(m, S, q_0)$
with $O q_{0,n+1} = q_{0,n+1}$, then $(O, \tau)$ persists identically along the continued branch in
a neighborhood of $m_{n+1} = 0$. -/
theorem symm_inheritance_of_analytic_branch {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNondegenerateNormalizedBC σx σy m q₀) {q₀Next : PlanarVec}
    (hq₀Next : IsNondegenerateRestrictedBC (diagMat2 σx σy) m q₀ q₀Next)
    (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (hOS : O.1 * diagMat2 σx σy * O.1ᵀ = diagMat2 σx σy)
    (τ : Fin n ≃ Fin n) (hmτ : ∀ i, m (τ i) = m i)
    (hq₀_sym : orthoConfig O q₀ = permuteConfig τ q₀)
    (hq₀Next_sym : O.1.toEuclideanLin q₀Next = q₀Next)
    {q : ℝ → PlanarConfig n} {qNext : ℝ → PlanarVec}
    (hq_an : AnalyticAt ℝ q 0) (hqNext_an : AnalyticAt ℝ qNext 0)
    (hq0 : q 0 = q₀) (hqNext0 : qNext 0 = q₀Next)
    (hslice : σx = σy → ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      q mNext - q₀ ∈ rotSliceSubmodule m q₀)
    (hbal : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsNormalizedBalancedConfig (diagMat2 σx σy) (appendMass m mNext)
        (appendConfig (q mNext) (qNext mNext))) :
    ∀ᶠ mNext in nhds (0 : ℝ),
      orthoConfig O (q mNext) = permuteConfig τ (q mNext) ∧
      O.1.toEuclideanLin (qNext mNext) = qNext mNext := by
  let S := diagMat2 σx σy
  have hS : S.PosDef := (diagMat2_posDef_iff σx σy).mpr ⟨hσx, hσy⟩
  have hn := two_le_of_mem_normalizedConfigSet hm
    (isNondegenerateNormalizedBC_iff.mp hq₀).1.mem_normalizedConfigSet
  obtain ⟨qStar, qNextStar, _, _, _, _, _, _, huniq⟩ :=
    prop4_analyticContinuation_unique hσx hσy hm hq₀ hq₀Next
  let T : PlanarConfig n →L[ℝ] PlanarConfig n := symmTransCLM O τ.symm
  let L : PlanarVec →L[ℝ] PlanarVec := LinearMap.toContinuousLinearMap O.1.toEuclideanLin
  let q' : ℝ → PlanarConfig n := fun mNext ↦ T (q mNext)
  let qNext' : ℝ → PlanarVec := fun mNext ↦ L (qNext mNext)
  have hq'_an : AnalyticAt ℝ q' 0 := (T.analyticAt _).comp hq_an
  have hqNext'_an : AnalyticAt ℝ qNext' 0 := (L.analyticAt _).comp hqNext_an
  have hT_q₀ : T q₀ = q₀ := by
    funext i
    have hi := congrFun (congrArg (permuteConfig τ.symm) hq₀_sym) i
    simpa [T, symmTransCLM_apply, permuteConfig_apply] using hi
  have hq'0 : q' 0 = q₀ := by simp [q', hq0, hT_q₀]
  have hqNext'0 : qNext' 0 = q₀Next := by simp [qNext', L, hqNext0, hq₀Next_sym]
  have h_tend : Tendsto (fun mNext ↦ (mNext, (q mNext, qNext mNext)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0, (q₀, q₀Next))) := by
    have hq_t : Tendsto q (nhds 0) (nhds q₀) := by simpa [hq0] using hq_an.continuousAt.tendsto
    have hqN_t : Tendsto qNext (nhds 0) (nhds q₀Next) := by
      simpa [hqNext0] using hqNext_an.continuousAt.tendsto
    exact ((tendsto_id.prodMk (hq_t.prodMk hqN_t)).mono_left nhdsWithin_le_nhds).trans_eq
      (by simp [nhds_prod_eq])
  have h_tend' : Tendsto (fun mNext ↦ (mNext, (q' mNext, qNext' mNext)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0, (q₀, q₀Next))) := by
    have hq_t : Tendsto q' (nhds 0) (nhds q₀) := by
      simpa [hq'0] using hq'_an.continuousAt.tendsto
    have hqN_t : Tendsto qNext' (nhds 0) (nhds q₀Next) := by
      simpa [hqNext'0] using hqNext'_an.continuousAt.tendsto
    exact ((tendsto_id.prodMk (hq_t.prodMk hqN_t)).mono_left nhdsWithin_le_nhds).trans_eq
      (by simp [nhds_prod_eq])
  have hslice' : σx = σy → ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      q' mNext - q₀ ∈ rotSliceSubmodule m q₀ := fun hxy ↦ by
    filter_upwards [hslice hxy] with mNext hmSlice
    rw [mem_rotSliceSubmodule_iff] at hmSlice ⊢
    have hdiff : q' mNext - q₀ = T (q mNext - q₀) := by
      calc q' mNext - q₀ = T (q mNext) - T q₀ := by rw [hT_q₀]
        _ = T (q mNext - q₀) := (map_sub T _ _).symm
    have hrot : ∀ i, rotConfig q₀ i =
        O.1.det • O.1.toEuclideanLin (rotConfig q₀ (τ.symm i)) := fun i ↦ by
      have hi : q₀ i = O.1.toEuclideanLin (q₀ (τ.symm i)) := by
        simpa [T, symmTransCLM_apply, permuteConfig_apply, orthoConfig_apply] using
          congrFun hT_q₀.symm i
      rw [rotConfig_apply, hi, ortho_rot90, rotConfig_apply]
    rw [hdiff, Dynamics.massInner_def]
    have hterm : ∀ i : Fin n, m i * ⟪rotConfig q₀ i, T (q mNext - q₀) i⟫_ℝ =
        O.1.det * (m (τ.symm i) * ⟪rotConfig q₀ (τ.symm i), (q mNext - q₀) (τ.symm i)⟫_ℝ) :=
      fun i ↦ by
      have hmi : m (τ.symm i) = m i := by simpa using (hmτ (τ.symm i)).symm
      rw [hrot i, real_inner_smul_left]
      have hinner : ⟪O.1.toEuclideanLin (rotConfig q₀ (τ.symm i)),
          T (q mNext - q₀) i⟫_ℝ = ⟪rotConfig q₀ (τ.symm i), (q mNext - q₀) (τ.symm i)⟫_ℝ := by
        change ⟪Dynamics.orthogonalLinearIsometryEquiv O (rotConfig q₀ (τ.symm i)),
          Dynamics.orthogonalLinearIsometryEquiv O ((q mNext - q₀) (τ.symm i))⟫_ℝ = _
        exact (Dynamics.orthogonalLinearIsometryEquiv O).inner_map_map _ _
      rw [hinner, hmi]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Equiv.sum_comp τ.symm (fun j ↦ m j * ⟪rotConfig q₀ j, (q mNext - q₀) j⟫_ℝ)]
    rw [← Dynamics.massInner_def, hmSlice, mul_zero]
  have hbal' : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsNormalizedBalancedConfig S (appendMass m mNext)
        (appendConfig (q' mNext) (qNext' mNext)) := by
    filter_upwards [hbal] with mNext hmBal
    simpa [q', qNext', T, L, symmTransCLM_apply] using
      isNormalizedBalancedConfig_symmTrans hOS hmτ hmBal
  have hrel : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ k : Fin (n + 1), relEqVec S (appendMass m mNext)
        (appendConfig (q mNext) (qNext mNext)) k = 0 := by
    filter_upwards [hbal, self_mem_nhdsWithin] with mNext hmBal hmNext_pos
    exact ((isNormalizedBalancedConfig_iff_relEqVec hS (appendMass_pos_iff.mpr ⟨hm, hmNext_pos⟩)
      (by omega) _).mp hmBal).2.2
  have hrel' : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ k : Fin (n + 1), relEqVec S (appendMass m mNext)
        (appendConfig (q' mNext) (qNext' mNext)) k = 0 := by
    filter_upwards [hbal', self_mem_nhdsWithin] with mNext hmBal' hmNext_pos
    exact ((isNormalizedBalancedConfig_iff_relEqVec hS (appendMass_pos_iff.mpr ⟨hm, hmNext_pos⟩)
      (by omega) _).mp hmBal').2.2
  have hq_star : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      q mNext = qStar mNext ∧ qNext mNext = qNextStar mNext := by
    by_cases hxy : σx = σy
    · filter_upwards [h_tend.eventually huniq, hslice hxy, hrel] with mNext hfn hs hr
      exact hfn (fun _ ↦ hs) hr
    · filter_upwards [h_tend.eventually huniq, hrel] with mNext hfn hr
      exact hfn (fun h ↦ absurd h hxy) hr
  have hq'_star : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      q' mNext = qStar mNext ∧ qNext' mNext = qNextStar mNext := by
    by_cases hxy : σx = σy
    · filter_upwards [h_tend'.eventually huniq, hslice' hxy, hrel'] with mNext hfn hs hr
      exact hfn (fun _ ↦ hs) hr
    · filter_upwards [h_tend'.eventually huniq, hrel'] with mNext hfn hr
      exact hfn (fun h ↦ absurd h hxy) hr
  have hgt_q : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0), q' mNext = q mNext := by
    filter_upwards [hq_star, hq'_star] with mNext h1 h2
    exact h2.1.trans h1.1.symm
  have hgt_qN : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0), qNext' mNext = qNext mNext := by
    filter_upwards [hq_star, hq'_star] with mNext h1 h2
    exact h2.2.trans h1.2.symm
  have hnh_q := eventuallyEq_nhds_of_eventuallyEq_nhdsGT hq'_an hq_an hgt_q
  have hnh_qN := eventuallyEq_nhds_of_eventuallyEq_nhdsGT hqNext'_an hqNext_an hgt_qN
  filter_upwards [hnh_q, hnh_qN] with mNext hm_q hm_qN
  refine ⟨?_, ?_⟩
  · funext i
    have hi := congrFun (congrArg (permuteConfig τ) hm_q) i
    simpa [q', T, symmTransCLM_apply, permuteConfig_apply] using hi
  · simpa [qNext', L] using hm_qN

/-- Anisotropic symmetry inheritance without any rotational-slice hypothesis when
$\sigma_x \ne \sigma_y$. -/
theorem symm_inheritance_of_analytic_branch_aniso {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx)
    (hσy : 0 < σy) (hne : σx ≠ σy) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNondegenerateNormalizedBC σx σy m q₀) {q₀Next : PlanarVec}
    (hq₀Next : IsNondegenerateRestrictedBC (diagMat2 σx σy) m q₀ q₀Next)
    (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (hOS : O.1 * diagMat2 σx σy * O.1ᵀ = diagMat2 σx σy)
    (τ : Fin n ≃ Fin n) (hmτ : ∀ i, m (τ i) = m i)
    (hq₀_sym : orthoConfig O q₀ = permuteConfig τ q₀)
    (hq₀Next_sym : O.1.toEuclideanLin q₀Next = q₀Next)
    {q : ℝ → PlanarConfig n} {qNext : ℝ → PlanarVec}
    (hq_an : AnalyticAt ℝ q 0) (hqNext_an : AnalyticAt ℝ qNext 0)
    (hq0 : q 0 = q₀) (hqNext0 : qNext 0 = q₀Next)
    (hbal : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsNormalizedBalancedConfig (diagMat2 σx σy) (appendMass m mNext)
        (appendConfig (q mNext) (qNext mNext))) :
    ∀ᶠ mNext in nhds (0 : ℝ),
      orthoConfig O (q mNext) = permuteConfig τ (q mNext) ∧
      O.1.toEuclideanLin (qNext mNext) = qNext mNext :=
  symm_inheritance_of_analytic_branch hσx hσy hm hq₀ hq₀Next O hOS τ hmτ hq₀_sym hq₀Next_sym
    hq_an hqNext_an hq0 hqNext0 (fun h ↦ absurd h hne) hbal

/-- Existence of a symmetric analytic continuation branch whenever $(O, \tau)$ leaves
$(m, \mathrm{diag}(\sigma_x, \sigma_y), q_0, q_{0,n+1})$ invariant. -/
theorem prop4_analyticContinuation_symmetric {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNondegenerateNormalizedBC σx σy m q₀) {q₀Next : PlanarVec}
    (hq₀Next : IsNondegenerateRestrictedBC (diagMat2 σx σy) m q₀ q₀Next)
    (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (hOS : O.1 * diagMat2 σx σy * O.1ᵀ = diagMat2 σx σy)
    (τ : Fin n ≃ Fin n) (hmτ : ∀ i, m (τ i) = m i)
    (hq₀_sym : orthoConfig O q₀ = permuteConfig τ q₀)
    (hq₀Next_sym : O.1.toEuclideanLin q₀Next = q₀Next) :
    ∃ (q : ℝ → PlanarConfig n) (qNext : ℝ → PlanarVec),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = q₀ ∧ qNext 0 = q₀Next ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        IsNormalizedBalancedConfig (diagMat2 σx σy) (appendMass m mNext)
          (appendConfig (q mNext) (qNext mNext))) ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        orthoConfig O (appendConfig (q mNext) (qNext mNext)) =
          permuteConfig (liftPerm τ) (appendConfig (q mNext) (qNext mNext))) := by
  obtain ⟨q, qNext, hqa, hqNa, hq0, hqN0, hslice, hbal, _⟩ :=
    prop4_analyticContinuation_unique hσx hσy hm hq₀ hq₀Next
  have hsym := symm_inheritance_of_analytic_branch hσx hσy hm hq₀ hq₀Next O hOS τ hmτ
    hq₀_sym hq₀Next_sym hqa hqNa hq0 hqN0 (fun h ↦ (hslice h).filter_mono nhdsWithin_le_nhds)
    ((hbal.mono fun _ h ↦ h.1).filter_mono nhdsWithin_le_nhds)
  refine ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal.mono fun _ h ↦ h.1, ?_⟩
  filter_upwards [hsym] with mNext ⟨hm_q, hm_qN⟩
  rw [orthoConfig_appendConfig, permuteConfig_liftPerm_appendConfig, hm_q, hm_qN]

/-- Specialization of symmetry inheritance to $x$-axis reflection $\mathcal{C}_x$
(requires `reflectXVec q₀Next = q₀Next`, i.e., `q₀Next 1 = 0`). -/
theorem prop4_analyticContinuation_reflectX {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNondegenerateNormalizedBC σx σy m q₀) {q₀Next : PlanarVec}
    (hq₀Next : IsNondegenerateRestrictedBC (diagMat2 σx σy) m q₀ q₀Next)
    (τ : Fin n ≃ Fin n) (hmτ : ∀ i, m (τ i) = m i)
    (hq₀_sym : reflectXConfig q₀ = permuteConfig τ q₀)
    (hq₀Next_sym : reflectXVec q₀Next = q₀Next) :
    ∃ (q : ℝ → PlanarConfig n) (qNext : ℝ → PlanarVec),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = q₀ ∧ qNext 0 = q₀Next ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        IsNormalizedBalancedConfig (diagMat2 σx σy) (appendMass m mNext)
          (appendConfig (q mNext) (qNext mNext))) ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        reflectXConfig (appendConfig (q mNext) (qNext mNext)) =
          permuteConfig (liftPerm τ) (appendConfig (q mNext) (qNext mNext))) := by
  obtain ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal, hsym⟩ :=
    prop4_analyticContinuation_symmetric hσx hσy hm hq₀ hq₀Next reflectXOrth
      (reflectXOrth_conj_diagMat2 σx σy) τ hmτ
      (by rwa [orthoConfig_reflectXOrth]) (by rwa [reflectXOrth_apply])
  refine ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal, ?_⟩
  filter_upwards [hsym] with mNext hmSym
  simpa only [orthoConfig_reflectXOrth] using hmSym

/-- Specialization of symmetry inheritance to $y$-axis reflection $\mathcal{C}_y$
(requires `reflectYVec q₀Next = q₀Next`, i.e., `q₀Next 0 = 0`). -/
theorem prop4_analyticContinuation_reflectY {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNondegenerateNormalizedBC σx σy m q₀) {q₀Next : PlanarVec}
    (hq₀Next : IsNondegenerateRestrictedBC (diagMat2 σx σy) m q₀ q₀Next)
    (τ : Fin n ≃ Fin n) (hmτ : ∀ i, m (τ i) = m i)
    (hq₀_sym : reflectYConfig q₀ = permuteConfig τ q₀)
    (hq₀Next_sym : reflectYVec q₀Next = q₀Next) :
    ∃ (q : ℝ → PlanarConfig n) (qNext : ℝ → PlanarVec),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = q₀ ∧ qNext 0 = q₀Next ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        IsNormalizedBalancedConfig (diagMat2 σx σy) (appendMass m mNext)
          (appendConfig (q mNext) (qNext mNext))) ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        reflectYConfig (appendConfig (q mNext) (qNext mNext)) =
          permuteConfig (liftPerm τ) (appendConfig (q mNext) (qNext mNext))) := by
  obtain ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal, hsym⟩ :=
    prop4_analyticContinuation_symmetric hσx hσy hm hq₀ hq₀Next reflectYOrth
      (reflectYOrth_conj_diagMat2 σx σy) τ hmτ
      (by rwa [orthoConfig_reflectYOrth]) (by rwa [reflectYOrth_apply])
  refine ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal, ?_⟩
  filter_upwards [hsym] with mNext hmSym
  simpa only [orthoConfig_reflectYOrth] using hmSym

/-- Specialization of symmetry inheritance to origin inversion $\mathcal{R}_\pi(q) = -q$
(requires `-q₀Next = q₀Next`, i.e., `q₀Next = 0`). -/
theorem prop4_analyticContinuation_rotPi {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNondegenerateNormalizedBC σx σy m q₀) {q₀Next : PlanarVec}
    (hq₀Next : IsNondegenerateRestrictedBC (diagMat2 σx σy) m q₀ q₀Next)
    (τ : Fin n ≃ Fin n) (hmτ : ∀ i, m (τ i) = m i)
    (hq₀_sym : rotPiConfig q₀ = permuteConfig τ q₀)
    (hq₀Next_sym : -q₀Next = q₀Next) :
    ∃ (q : ℝ → PlanarConfig n) (qNext : ℝ → PlanarVec),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = q₀ ∧ qNext 0 = q₀Next ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        IsNormalizedBalancedConfig (diagMat2 σx σy) (appendMass m mNext)
          (appendConfig (q mNext) (qNext mNext))) ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        rotPiConfig (appendConfig (q mNext) (qNext mNext)) =
          permuteConfig (liftPerm τ) (appendConfig (q mNext) (qNext mNext))) := by
  obtain ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal, hsym⟩ :=
    prop4_analyticContinuation_symmetric hσx hσy hm hq₀ hq₀Next rotPiOrth
      (rotPiOrth_conj _) τ hmτ
      (by rwa [orthoConfig_rotPiOrth]) (by rwa [rotPiOrth_apply])
  refine ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal, ?_⟩
  filter_upwards [hsym] with mNext hmSym
  simpa only [orthoConfig_rotPiOrth] using hmSym

/-- Arbitrary $\mathrm{O}(2)$ reflection-axis or rotational symmetry inheritance in the isotropic
central-configuration case ($\sigma_x = \sigma_y = \sigma > 0$). -/
theorem prop4_analyticContinuation_central_symm {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNondegenerateNormalizedBC σ σ m q₀) {q₀Next : PlanarVec}
    (hq₀Next : IsNondegenerateRestrictedBC (diagMat2 σ σ) m q₀ q₀Next)
    (O : Matrix.orthogonalGroup (Fin 2) ℝ) (τ : Fin n ≃ Fin n) (hmτ : ∀ i, m (τ i) = m i)
    (hq₀_sym : orthoConfig O q₀ = permuteConfig τ q₀)
    (hq₀Next_sym : O.1.toEuclideanLin q₀Next = q₀Next) :
    ∃ (q : ℝ → PlanarConfig n) (qNext : ℝ → PlanarVec),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = q₀ ∧ qNext 0 = q₀Next ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        IsNormalizedBalancedConfig (diagMat2 σ σ) (appendMass m mNext)
          (appendConfig (q mNext) (qNext mNext))) ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        orthoConfig O (appendConfig (q mNext) (qNext mNext)) =
          permuteConfig (liftPerm τ) (appendConfig (q mNext) (qNext mNext))) := by
  have hOS : O.1 * diagMat2 σ σ * O.1ᵀ = diagMat2 σ σ := by
    have hdiag : diagMat2 σ σ = σ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat2_def]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hOO : O.1 * O.1ᵀ = 1 := by have h := O.2; rwa [Matrix.mem_orthogonalGroup_iff] at h
    rw [hOO]
  exact prop4_analyticContinuation_symmetric hσ hσ hm hq₀ hq₀Next O hOS τ hmτ hq₀_sym
    hq₀Next_sym

end SymmetryInheritance

end Papers.arxiv_2207_04413
