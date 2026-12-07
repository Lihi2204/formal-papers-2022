module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Blas, M. Cerna Maguiña, L. F. dos
   Santos, "Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of
   quasi-conservation laws", arXiv:2203.14745 (v2), https://arxiv.org/abs/2203.14745, DOI:
   https://doi.org/10.1142/S0217979222500709. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14745.DualRiccati
import Mathlib.Tactic

/-!
# Section 2: Novel `(ū u)^k`, Kinetic, and Momentum Quasi-Conservation Towers

This module formalizes the novel infinite towers of quasi-conservation laws constructed in Section 2
(`sec:dual1`) of `arXiv:2203.14745v2` from the coupled Riccati (`IsChiRiccatiSystem`) and dual
Riccati (`IsDualRiccatiSystem`) pseudo-potential systems:

* The `(ū u)^k` quasi-conservation tower (`nor1`–`and1`) for all positive integers `k ≥ 1`, its
  shifted-parity oddness (`IsParityOdd`), and its lowest-order MAKNS specializations:
  - `k = 1`, `n = 2` (normalization), `n = 3` (momentum), and `n = 4` (`n4dd`) with its split
    into the integrable-limit anomaly `𝒜_0` and the deformation anomaly `𝒜_X` (vanishing for
    `V = aknsPotential`).
  - `k = 2`, `n = 4` and `n = 5` on `IsMaknsSolution`, with shifted-parity oddness of their
    anomalies.
* The kinetic quasi-conservation tower (`kindual`) for `∂ₜ(∂ₓ ū ∂ₓ u)`, its shifted-parity oddness,
  and its lowest-order (`n = 2`) specialization on `IsMaknsSolution`.
* The `i (ū ∂ₓ u - u ∂ₓ ū)` lowest-order (`n = 2`) momentum density identification and exact
  conservation law on `IsMaknsSolution`.

## Main declarations

* `Papers.arxiv_2203_14745.dualAnomalyBase`, `Papers.arxiv_2203_14745.dualAnomalyPow`,
  `Papers.arxiv_2203_14745.riccati_nor1`, `Papers.arxiv_2203_14745.isParityOdd_dualAnomalyBase`,
  `Papers.arxiv_2203_14745.isParityOdd_dualAnomalyPow`.
* `Papers.arxiv_2203_14745.makns_nor1_k1_n2`, `Papers.arxiv_2203_14745.makns_nor1_k1_n3_raw`,
  `Papers.arxiv_2203_14745.makns_nor1_k1_n3`, `Papers.arxiv_2203_14745.n4ddAnomaly0`,
  `Papers.arxiv_2203_14745.n4ddAnomalyX`, `Papers.arxiv_2203_14745.makns_n4dd`,
  `Papers.arxiv_2203_14745.isParityOdd_n4ddAnomaly0`,
  `Papers.arxiv_2203_14745.isParityOdd_n4ddAnomalyX`,
  `Papers.arxiv_2203_14745.n4ddAnomalyX_aknsPotential`.
* `Papers.arxiv_2203_14745.makns_nor1_k2_n4`, `Papers.arxiv_2203_14745.makns_nor1_k2_n5`,
  `Papers.arxiv_2203_14745.isParityOdd_nor1_k2_n4_rhs`,
  `Papers.arxiv_2203_14745.isParityOdd_nor1_k2_n5_rhs`.
* `Papers.arxiv_2203_14745.kindualAnomaly`, `Papers.arxiv_2203_14745.riccati_kindual`,
  `Papers.arxiv_2203_14745.isParityOdd_kindual_rhs`,
  `Papers.arxiv_2203_14745.makns_kindual_n2`,
  `Papers.arxiv_2203_14745.isParityOdd_kindual_n2_rhs`.
* `Papers.arxiv_2203_14745.uSeq_dualUSeq_momentum_n2`,
  `Papers.arxiv_2203_14745.makns_uSeq_dualUSeq_momentum_n2`.

## Source correspondence

* Section 2 (`sec:dual1`): `(ū u)^k` tower (`nor1`–`and1`), `k = 1` orders `n = 2, 3, 4` (`n4dd`),
  `k = 2` orders `n = 4, 5`, kinetic tower (`kindual`) and `n = 2` law, and `n = 2` momentum remark.

## Formalization Notes

* In (`and1`), the leading spectral term in `𝒜` is `-4 ζ ū u (q̄ u + q ū)` rather than
  `+4 ζ ū u (q̄ u + q ū)` (verified from the coupled Riccati/dual-Riccati system
  (`ricc1n1`–`chi01`) and (`ricc1d`–`chi0d`)).
* In the `k = 2`, `n = 4` specialization of (`nor1`), the time-derivative term carries the factor
  `1/2` from `(1/k) (ū u)^k` and the right-hand side is `-i ((q̄ ∂ₓ q)² - (q ∂ₓ q̄)²)` without an
  extra overall `q̄ q` factor.
* In the `k = 2`, `n = 5` specialization of (`nor1`), the time-derivative term carries the factor
  `1/2` and the quadratic gradient term inside the spatial flux is
  `-((q̄ ∂ₓ q)² + (q ∂ₓ q̄)²)` rather than `-((q̄ ∂ₓ q)² - (q ∂ₓ q̄)²)`.
-/

public section

namespace Papers.arxiv_2203_14745

open Complex

/-! ### Private Spacetime Calculus & Parity Helpers -/

private lemma diffAt_x {F : ℝ × ℝ → ℂ} (hF : Differentiable ℝ F) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ F (y, p.2)) p.1 :=
  (hF p).comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))

private lemma cdiff_x {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialX^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiff_partialX_infty ih

private lemma dx_at {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 := differentiableAt_x_of_contDiff hf p

private lemma dt_at {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 := differentiableAt_t_of_contDiff hf p

private lemma hd_x {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (k : ℕ)
    (p : ℝ × ℝ) :
    HasDerivAt (fun y ↦ (partialX^[k] f) (y, p.2)) ((partialX^[k + 1] f) p) p.1 := by
  rw [Function.iterate_succ_apply', partialX_apply]
  exact (dx_at (cdiff_x hf k) p).hasDerivAt

private lemma hd_t {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (k : ℕ)
    (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ (partialX^[k] f) (p.1, s)) (partialT (partialX^[k] f) p) p.2 := by
  rw [partialT_apply]
  exact (dt_at (cdiff_x hf k) p).hasDerivAt

private lemma hd_pow {g : ℝ → ℂ} {x v : ℂ} {t : ℝ}
    (h : HasDerivAt g v t) (n : ℕ) (hx : g t = x) :
    HasDerivAt (fun y ↦ g y ^ n) ((n : ℂ) * x ^ (n - 1) * v) t := by
  simpa [hx, Pi.pow_def, mul_comm, mul_left_comm, mul_assoc] using h.pow n

private lemma partialX_sq {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) :
    partialX (fun z ↦ f z ^ 2) p = 2 * f p * partialX f p := by rw [partialX_pow hf 2]; norm_num

private lemma makns_t_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT q p = I * (partialX (partialX q) p - V' (qb p * q p) * q p) ∧
      partialT qb p = -I * (partialX (partialX qb) p - V' (qb p * q p) * qb p) := by
  have hm := (isMaknsSolution_iff V' q qb).mp hmakns p
  have hII : (I * I + 1 : ℂ) = 0 := by rw [Complex.I_mul_I]; ring
  exact ⟨by linear_combination (-I) * hm.1 + hII * partialT q p,
    by linear_combination I * hm.2 + hII * partialT qb p⟩

private lemma makns_tx_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (partialX q) p =
        I * (partialX^[3] q p - partialX (fun z ↦ V' (qb z * q z)) p * q p -
          V' (qb p * q p) * partialX q p) ∧
      partialT (partialX qb) p =
        -I * (partialX^[3] qb p - partialX (fun z ↦ V' (qb z * q z)) p * qb p -
          V' (qb p * q p) * partialX qb p) := by
  have hqt : partialT q = fun z ↦ I * (partialX (partialX q) z - V' (qb z * q z) * q z) :=
    funext fun z ↦ (makns_t_eq hmakns z).1
  have hqbt : partialT qb = fun z ↦ -I * (partialX (partialX qb) z - V' (qb z * q z) * qb z) :=
    funext fun z ↦ (makns_t_eq hmakns z).2
  have hV'hd : HasDerivAt (fun y ↦ V' (qb (y, p.2) * q (y, p.2)))
      (partialX (fun z ↦ V' (qb z * q z)) p) p.1 := by
    rw [partialX_apply]; exact (diffAt_x hV' p).hasDerivAt
  refine ⟨?_, ?_⟩
  · have hd := (((hd_x hq 2 p).fun_sub (hV'hd.fun_mul (hd_x hq 0 p))).const_mul I).deriv
    rw [partialT_partialX_eq (hq.of_le (by simp)) p, hqt, partialX_apply]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      Prod.mk.eta] at hd ⊢
    rw [hd]; ring
  · have hd := (((hd_x hqb 2 p).fun_sub (hV'hd.fun_mul (hd_x hqb 0 p))).const_mul (-I)).deriv
    rw [partialT_partialX_eq (hqb.of_le (by simp)) p, hqbt, partialX_apply]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      Prod.mk.eta] at hd ⊢
    rw [hd]; ring

private lemma makns_txx_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (partialX^[2] q) p =
        I * (partialX^[4] q p - partialX^[2] (fun z ↦ V' (qb z * q z)) p * q p -
          2 * partialX (fun z ↦ V' (qb z * q z)) p * partialX q p -
          V' (qb p * q p) * partialX^[2] q p) ∧
      partialT (partialX^[2] qb) p =
        -I * (partialX^[4] qb p - partialX^[2] (fun z ↦ V' (qb z * q z)) p * qb p -
          2 * partialX (fun z ↦ V' (qb z * q z)) p * partialX qb p -
          V' (qb p * q p) * partialX^[2] qb p) := by
  have hV'd := hV'.differentiable (by simp)
  have hqtx : partialT (partialX q) = fun z ↦
      I * (partialX^[3] q z - partialX (fun w ↦ V' (qb w * q w)) z * q z -
        V' (qb z * q z) * partialX q z) := funext fun z ↦ (makns_tx_eq hq hqb hV'd hmakns z).1
  have hqbtx : partialT (partialX qb) = fun z ↦
      -I * (partialX^[3] qb z - partialX (fun w ↦ V' (qb w * q w)) z * qb z -
        V' (qb z * q z) * partialX qb z) := funext fun z ↦ (makns_tx_eq hq hqb hV'd hmakns z).2
  refine ⟨?_, ?_⟩
  · have hstep := (((hd_x hq 3 p).fun_sub ((hd_x hV' 1 p).fun_mul (hd_x hq 0 p))).fun_sub
      ((hd_x hV' 0 p).fun_mul (hd_x hq 1 p))).const_mul I |>.deriv
    rw [show partialT (partialX^[2] q) p = partialX (partialT (partialX q)) p by
        simpa [Function.iterate_succ, Function.iterate_zero, Function.comp_apply] using
          partialT_partialX_eq ((contDiff_partialX_infty hq).of_le (by simp)) p,
      hqtx, partialX_apply]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      Prod.mk.eta] at hstep ⊢
    rw [hstep]; ring
  · have hstep := (((hd_x hqb 3 p).fun_sub ((hd_x hV' 1 p).fun_mul (hd_x hqb 0 p))).fun_sub
      ((hd_x hV' 0 p).fun_mul (hd_x hqb 1 p))).const_mul (-I) |>.deriv
    rw [show partialT (partialX^[2] qb) p = partialX (partialT (partialX qb)) p by
        simpa [Function.iterate_succ, Function.iterate_zero, Function.comp_apply] using
          partialT_partialX_eq ((contDiff_partialX_infty hqb).of_le (by simp)) p,
      hqbtx, partialX_apply]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      Prod.mk.eta] at hstep ⊢
    rw [hstep]; ring

private lemma anomalyX_expand {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p))) (p : ℝ × ℝ) :
    deformationAnomalyX V' q qb p =
      -(1 / 2 : ℂ) * partialX (fun z ↦ V' (qb z * q z)) p -
        (partialX qb p * q p + qb p * partialX q p) := by
  rw [deformationAnomalyX_apply]
  have hVx := diffAt_x hV' p; have hqx := dx_at hq p; have hqbx := dx_at hqb p
  rw [partialX_add (hVx.const_mul (1 / 2 : ℂ)) (hqbx.fun_mul hqx),
    partialX_const_mul (1 / 2 : ℂ) _ p, partialX_mul hqbx hqx]
  ring

private lemma shiftedParity_iter_partialX {x₀ t₀ : ℝ} {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfg : ∀ p : ℝ × ℝ, f (shiftedParity x₀ t₀ p) = g p) (k : ℕ) (p : ℝ × ℝ) :
    (partialX^[k] f) (shiftedParity x₀ t₀ p) = ((-1 : ℂ) ^ k) * (partialX^[k] g) p := by
  induction k generalizing p with
  | zero => simpa using hfg p
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    have hc := partialX_comp_shiftedParity (x₀ := x₀) (t₀ := t₀)
      ((cdiff_x hf k).differentiable (by simp)) p
    rw [funext ih, partialX_const_mul] at hc
    linear_combination hc

private lemma partialX_iter_neg (f : ℝ × ℝ → ℂ) (k : ℕ) (p : ℝ × ℝ) :
    (partialX^[k] (fun z ↦ -f z)) p = -(partialX^[k] f) p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', funext ih, partialX_neg]

private lemma parity_deriv_q {x₀ t₀ : ℝ} {q qb : ℝ × ℝ → ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (p : ℝ × ℝ) :
    partialX q (shiftedParity x₀ t₀ p) = -partialX qb p ∧
      partialX qb (shiftedParity x₀ t₀ p) = -partialX q p ∧
      partialX (partialX q) (shiftedParity x₀ t₀ p) = partialX (partialX qb) p ∧
      partialX (partialX qb) (shiftedParity x₀ t₀ p) = partialX (partialX q) p := by
  have hq1 := shiftedParity_iter_partialX hq ((isParityConjugatePair_iff x₀ t₀ q qb).mp hp) 1 p
  have hqb1 := shiftedParity_iter_partialX hqb hp.qb_apply 1 p
  have hq2 := shiftedParity_iter_partialX hq ((isParityConjugatePair_iff x₀ t₀ q qb).mp hp) 2 p
  have hqb2 := shiftedParity_iter_partialX hqb hp.qb_apply 2 p
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    id_eq] at hq1 hqb1 hq2 hqb2
  exact ⟨by linear_combination hq1, by linear_combination hqb1,
    by linear_combination hq2, by linear_combination hqb2⟩

private lemma parity_neg_pair_derivs {x₀ t₀ : ℝ} {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hfg : ∀ p : ℝ × ℝ, f (shiftedParity x₀ t₀ p) = -g p) (p : ℝ × ℝ) :
    g (shiftedParity x₀ t₀ p) = -f p ∧
      partialX f (shiftedParity x₀ t₀ p) = partialX g p ∧
      partialX g (shiftedParity x₀ t₀ p) = partialX f p ∧
      partialX^[3] f (shiftedParity x₀ t₀ p) = partialX^[3] g p ∧
      partialX^[3] g (shiftedParity x₀ t₀ p) = partialX^[3] f p := by
  have hgf : ∀ z, g (shiftedParity x₀ t₀ z) = -f z := fun z ↦ by
    have h1 := hfg (shiftedParity x₀ t₀ z); rw [shiftedParity_involutive] at h1
    linear_combination h1
  have hf1 := shiftedParity_iter_partialX hf hfg 1 p
  have hg1 := shiftedParity_iter_partialX hg hgf 1 p
  have hf3 := shiftedParity_iter_partialX hf hfg 3 p
  have hg3 := shiftedParity_iter_partialX hg hgf 3 p
  rw [partialX_iter_neg g 1 p] at hf1
  rw [partialX_iter_neg f 1 p] at hg1
  rw [partialX_iter_neg g 3 p] at hf3
  rw [partialX_iter_neg f 3 p] at hg3
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hf1 hg1
  refine ⟨hgf p, by linear_combination hf1, by linear_combination hg1,
    by linear_combination hf3, by linear_combination hg3⟩

/-! ### Section 2.3: The `(ū u)^k` Quasi-Conservation Tower (`nor1`–`and1`) -/

/-- Base anomaly `𝒜` (`and1`, repaired leading spectral sign `-4 ζ`) in the `(ū u)^k`
quasi-conservation tower (`nor1`). -/
noncomputable def dualAnomalyBase (q qb u ub chi chib : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  -4 * ζ * ub p * u p * (qb p * u p + q p * ub p) +
    2 * I * ub p * u p * (ub p * partialX q p - u p * partialX qb p) -
    2 * I * ub p * u p * (qb p ^ 2 * u p ^ 2 - q p ^ 2 * ub p ^ 2) +
    I * (u p * chib p / q p - ub p * chi p / qb p)

/-- Unfolding lemma for `dualAnomalyBase`. -/
theorem dualAnomalyBase_def (q qb u ub chi chib : ℝ × ℝ → ℂ) (ζ : ℂ) :
    dualAnomalyBase q qb u ub chi chib ζ = fun p ↦
      -4 * ζ * ub p * u p * (qb p * u p + q p * ub p) +
        2 * I * ub p * u p * (ub p * partialX q p - u p * partialX qb p) -
        2 * I * ub p * u p * (qb p ^ 2 * u p ^ 2 - q p ^ 2 * ub p ^ 2) +
        I * (u p * chib p / q p - ub p * chi p / qb p) := (rfl)

/-- Pointwise evaluation lemma for `dualAnomalyBase`. -/
@[simp]
theorem dualAnomalyBase_apply (q qb u ub chi chib : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) :
    dualAnomalyBase q qb u ub chi chib ζ p =
      -4 * ζ * ub p * u p * (qb p * u p + q p * ub p) +
        2 * I * ub p * u p * (ub p * partialX q p - u p * partialX qb p) -
        2 * I * ub p * u p * (qb p ^ 2 * u p ^ 2 - q p ^ 2 * ub p ^ 2) +
        I * (u p * chib p / q p - ub p * chi p / qb p) := (rfl)

/-- `k`-th anomaly `𝒜^{(k)}` (`nor1`) in the `(ū u)^k` quasi-conservation tower. -/
noncomputable def dualAnomalyPow (q qb u ub chi chib : ℝ × ℝ → ℂ) (ζ : ℂ) (k : ℕ)
    (p : ℝ × ℝ) : ℂ :=
  (ub p * u p) ^ (k - 1) * dualAnomalyBase q qb u ub chi chib ζ p -
    I * ((k - 1 : ℕ) : ℂ) * (ub p * u p) ^ (k - 2) *
      ((ub p * partialX u p) ^ 2 - (u p * partialX ub p) ^ 2)

/-- Unfolding lemma for `dualAnomalyPow`. -/
theorem dualAnomalyPow_def (q qb u ub chi chib : ℝ × ℝ → ℂ) (ζ : ℂ) (k : ℕ) :
    dualAnomalyPow q qb u ub chi chib ζ k = fun p ↦
      (ub p * u p) ^ (k - 1) * dualAnomalyBase q qb u ub chi chib ζ p -
        I * ((k - 1 : ℕ) : ℂ) * (ub p * u p) ^ (k - 2) *
          ((ub p * partialX u p) ^ 2 - (u p * partialX ub p) ^ 2) := (rfl)

/-- Pointwise evaluation lemma for `dualAnomalyPow`. -/
@[simp]
theorem dualAnomalyPow_apply (q qb u ub chi chib : ℝ × ℝ → ℂ) (ζ : ℂ) (k : ℕ) (p : ℝ × ℝ) :
    dualAnomalyPow q qb u ub chi chib ζ k p =
      (ub p * u p) ^ (k - 1) * dualAnomalyBase q qb u ub chi chib ζ p -
        I * ((k - 1 : ℕ) : ℂ) * (ub p * u p) ^ (k - 2) *
          ((ub p * partialX u p) ^ 2 - (u p * partialX ub p) ^ 2) := (rfl)

private lemma riccati_nor1_base {V' : ℂ → ℂ} {q qb u ub chi chib : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hub : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub)
    (hchi : IsChiRiccatiSystem V' q qb u chi ζ)
    (hdual : IsDualRiccatiSystem V' q qb ub chib ζ)
    {p : ℝ × ℝ} (hq_ne : q p ≠ 0) (hqb_ne : qb p ≠ 0) :
    partialT (fun z ↦ ub z * u z) p -
      partialX (fun z ↦ I * (ub z * partialX u z - u z * partialX ub z)) p =
      dualAnomalyBase q qb u ub chi chib ζ p := by
  have hux_fn : partialX u = fun z ↦ -2 * I * ζ * u z + q z + qb z * u z ^ 2 :=
    funext fun z ↦ ((isChiRiccatiSystem_iff V' q qb u chi ζ).mp hchi z).1
  have hubx_fn : partialX ub = fun z ↦ 2 * I * ζ * ub z + qb z + q z * ub z ^ 2 :=
    funext fun z ↦ ((isDualRiccatiSystem_iff V' q qb ub chib ζ).mp hdual z).1
  have huxx : partialX (partialX u) p =
      -2 * I * ζ * partialX u p + partialX q p +
        (partialX qb p * u p ^ 2 + qb p * (2 * u p * partialX u p)) := by
    have hd := ((((hd_x hu 0 p).const_mul (-2 * I * ζ)).fun_add (hd_x hq 0 p)).fun_add
      ((hd_x hqb 0 p).fun_mul (hd_pow (hd_x hu 0 p) 2 rfl))).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, Prod.mk.eta] at hd
    exact (congrFun (congrArg partialX hux_fn) p).trans ((partialX_apply _ p).trans
      (hd.trans (by ring)))
  have hubxx : partialX (partialX ub) p =
      2 * I * ζ * partialX ub p + partialX qb p +
        (partialX q p * ub p ^ 2 + q p * (2 * ub p * partialX ub p)) := by
    have hd := ((((hd_x hub 0 p).const_mul (2 * I * ζ)).fun_add (hd_x hqb 0 p)).fun_add
      ((hd_x hq 0 p).fun_mul (hd_pow (hd_x hub 0 p) 2 rfl))).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, Prod.mk.eta] at hd
    exact (congrFun (congrArg partialX hubx_fn) p).trans ((partialX_apply _ p).trans
      (hd.trans (by ring)))
  obtain ⟨hu1, hu2, _⟩ := (isChiRiccatiSystem_iff V' q qb u chi ζ).mp hchi p
  obtain ⟨hd1, hd2, _⟩ := (isDualRiccatiSystem_iff V' q qb ub chib ζ).mp hdual p
  simp only [maknsA_apply, maknsB_apply, maknsC_apply] at hu2
  simp only [dualMaknsA_apply, dualMaknsB_apply, dualMaknsC_apply] at hd2
  have hut : partialT u p = (qb p * (2 * (-2 * I * ζ ^ 2 - 1 / 2 * I * V' (qb p * q p)) * u p -
      (-2 * ζ * qb p + I * partialX qb p) * u p ^ 2 + (2 * ζ * q p + I * partialX q p)) -
      I * chi p) / qb p := (eq_div_iff hqb_ne).mpr (by linear_combination hu2)
  have hubt : partialT ub p = (q p * (2 * (2 * I * ζ ^ 2 + 1 / 2 * I * V' (qb p * q p)) * ub p -
      (-2 * ζ * q p - I * partialX q p) * ub p ^ 2 + (2 * ζ * qb p - I * partialX qb p)) +
      I * chib p) / q p := (eq_div_iff hq_ne).mpr (by linear_combination hd2)
  rw [partialT_mul (dt_at hub p) (dt_at hu p), partialX_const_mul,
    partialX_sub ((dx_at hub p).fun_mul (dx_at (contDiff_partialX_infty hu) p))
      ((dx_at hu p).fun_mul (dx_at (contDiff_partialX_infty hub) p)),
    partialX_mul (dx_at hub p) (dx_at (contDiff_partialX_infty hu) p),
    partialX_mul (dx_at hu p) (dx_at (contDiff_partialX_infty hub) p),
    huxx, hubxx, hu1, hd1, hut, hubt, dualAnomalyBase_apply]
  field_simp [hq_ne, hqb_ne]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Novel `(ū u)^k` quasi-conservation tower (`nor1`–`and1`) for every positive integer `k ≥ 1`:
`∂ₜ((1/k)(ū u)^k) - ∂ₓ(i (ū u)^{k-1} (ū ∂ₓ u - u ∂ₓ ū)) = 𝒜^{(k)}`. -/
theorem riccati_nor1 {V' : ℂ → ℂ} {q qb u ub chi chib : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hub : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub)
    (hchi : IsChiRiccatiSystem V' q qb u chi ζ)
    (hdual : IsDualRiccatiSystem V' q qb ub chib ζ)
    {k : ℕ} (hk : 1 ≤ k) {p : ℝ × ℝ} (hq_ne : q p ≠ 0) (hqb_ne : qb p ≠ 0) :
    partialT (fun z ↦ (1 / (k : ℂ)) * (ub z * u z) ^ k) p -
      partialX (fun z ↦ I * (ub z * u z) ^ (k - 1) *
        (ub z * partialX u z - u z * partialX ub z)) p =
      dualAnomalyPow q qb u ub chi chib ζ k p := by
  have hbase := riccati_nor1_base hq hqb hu hub hchi hdual hq_ne hqb_ne
  rcases k with _ | _ | r
  · omega
  · have hfn1 : (fun z ↦ (1 / ((1 : ℕ) : ℂ)) * (ub z * u z) ^ 1) = fun z ↦ ub z * u z := by
      ext z; simp
    have hfn2 : (fun z ↦ I * (ub z * u z) ^ (1 - 1) *
        (ub z * partialX u z - u z * partialX ub z)) =
        fun z ↦ I * (ub z * partialX u z - u z * partialX ub z) := by
      ext z; simp
    rw [hfn1, hfn2, dualAnomalyPow_apply]
    simpa using hbase
  · have hknz : ((r + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : r + 2 ≠ 0)
    have ht_eq : partialT (fun z ↦ (1 / ((r + 2 : ℕ) : ℂ)) * (ub z * u z) ^ (r + 2)) p =
        (ub p * u p) ^ (r + 1) * partialT (fun z ↦ ub z * u z) p := by
      rw [partialT_const_mul, partialT_pow ((dt_at hub p).fun_mul (dt_at hu p)) (r + 2),
        show r + 2 - 1 = r + 1 from rfl]
      field_simp [hknz]
    have hdx_flux : partialX (fun z ↦ I * (ub z * u z) ^ (r + 1) *
        (ub z * partialX u z - u z * partialX ub z)) p =
        ((r + 1 : ℕ) : ℂ) * (ub p * u p) ^ r * (partialX ub p * u p + ub p * partialX u p) *
          (I * (ub p * partialX u p - u p * partialX ub p)) +
        (ub p * u p) ^ (r + 1) *
          partialX (fun z ↦ I * (ub z * partialX u z - u z * partialX ub z)) p := by
      have hfn : (fun z ↦ I * (ub z * u z) ^ (r + 1) *
          (ub z * partialX u z - u z * partialX ub z)) =
          fun z ↦ (ub z * u z) ^ (r + 1) *
            (I * (ub z * partialX u z - u z * partialX ub z)) := by ext z; ring
      have d1 := ((dx_at hub p).fun_mul (dx_at hu p)).pow (r + 1)
      have d2 := (((dx_at hub p).fun_mul (dx_at (contDiff_partialX_infty hu) p)).fun_sub
        ((dx_at hu p).fun_mul (dx_at (contDiff_partialX_infty hub) p))).const_mul I
      rw [hfn, partialX_mul d1 d2, partialX_pow ((dx_at hub p).fun_mul (dx_at hu p)) (r + 1),
        partialX_mul (dx_at hub p) (dx_at hu p), show r + 1 - 1 = r from rfl]
    have hsub : r + 2 - 1 = r + 1 := rfl
    have hsub2 : r + 2 - 2 = r := rfl
    rw [hsub, ht_eq, hdx_flux, dualAnomalyPow_apply, hsub, hsub2, ← hbase]
    ring

/-- Under shifted parity (`par1`, `ubu`, `chibchi`), the base anomaly `dualAnomalyBase` is
parity-odd. -/
theorem isParityOdd_dualAnomalyBase {x₀ t₀ : ℝ} {q qb u ub chi chib : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ∀ p : ℝ × ℝ, u (shiftedParity x₀ t₀ p) = -ub p)
    (hchi : ∀ p : ℝ × ℝ, chi (shiftedParity x₀ t₀ p) = -chib p) :
    IsParityOdd x₀ t₀ (dualAnomalyBase q qb u ub chi chib ζ) := by
  have hub : ∀ p : ℝ × ℝ, ub (shiftedParity x₀ t₀ p) = -u p := fun p ↦ by
    have h := hu (shiftedParity x₀ t₀ p); rw [shiftedParity_involutive] at h; linear_combination h
  have hchib : ∀ p : ℝ × ℝ, chib (shiftedParity x₀ t₀ p) = -chi p := fun p ↦ by
    have h := hchi (shiftedParity x₀ t₀ p); rw [shiftedParity_involutive] at h; linear_combination h
  rw [isParityOdd_iff]; intro p
  obtain ⟨hqx, hqbx, _, _⟩ := parity_deriv_q hp hq hqb p
  simp only [dualAnomalyBase_apply]
  rw [(isParityConjugatePair_iff x₀ t₀ q qb).mp hp p, hp.qb_apply p, hu p, hub p, hchi p, hchib p,
    hqx, hqbx]
  ring

/-- Under shifted parity (`par1`, `ubu`, `chibchi`), the `k`-th anomaly `dualAnomalyPow ... k`
(`nor1`) is parity-odd for every `k : ℕ`. -/
theorem isParityOdd_dualAnomalyPow {x₀ t₀ : ℝ} {q qb u ub chi chib : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hub_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub)
    (hu : ∀ p : ℝ × ℝ, u (shiftedParity x₀ t₀ p) = -ub p)
    (hchi : ∀ p : ℝ × ℝ, chi (shiftedParity x₀ t₀ p) = -chib p)
    (k : ℕ) :
    IsParityOdd x₀ t₀ (dualAnomalyPow q qb u ub chi chib ζ k) := by
  have hbase :=
    (isParityOdd_iff x₀ t₀ _).mp (isParityOdd_dualAnomalyBase (ζ := ζ) hp hq hqb hu hchi)
  rw [isParityOdd_iff]; intro p
  obtain ⟨hubp, hux, hubx, _, _⟩ := parity_neg_pair_derivs hu_cd hub_cd hu p
  simp only [dualAnomalyPow_apply]
  rw [hu p, hubp, hux, hubx, hbase p]
  have hprod : (-u p * -ub p : ℂ) = ub p * u p := by ring
  rw [hprod]; ring

/-! ### Section 2.4: Lowest-Order `k = 1` Laws (`n = 2, 3, 4` and `n4dd`) -/

/-- `k = 1`, `n = 2` specialization of (`nor1`) on `IsMaknsSolution`: exact normalization
conservation law `∂ₜ((1/4) q̄ q) - ∂ₓ((i/4)(q̄ ∂ₓ q - q ∂ₓ q̄)) = 0`. -/
theorem makns_nor1_k1_n2 {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ (1 / 4 : ℂ) * (qb z * q z)) p -
      partialX (fun z ↦ (I / 4 : ℂ) * (qb z * partialX q z - q z * partialX qb z)) p = 0 := by
  rw [partialT_const_mul, partialT_mul (dt_at hqb p) (dt_at hq p), partialX_const_mul,
    partialX_sub ((dx_at hqb p).fun_mul (dx_at (contDiff_partialX_infty hq) p))
      ((dx_at hq p).fun_mul (dx_at (contDiff_partialX_infty hqb) p)),
    partialX_mul (dx_at hqb p) (dx_at (contDiff_partialX_infty hq) p),
    partialX_mul (dx_at hq p) (dx_at (contDiff_partialX_infty hqb) p),
    (makns_t_eq hmakns p).1, (makns_t_eq hmakns p).2]
  ring

/-- `k = 1`, `n = 3` raw momentum identity on `IsMaknsSolution` (before integrating `q̄ q ∂ₓ V'`
against a primitive `V`). -/
theorem makns_nor1_k1_n3_raw {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ (I / 8 : ℂ) * (qb z * partialX q z - q z * partialX qb z)) p -
      partialX (fun z ↦ -(1 / 8 : ℂ) *
        (qb z * partialX (partialX q) z + q z * partialX (partialX qb) z -
          2 * partialX qb z * partialX q z)) p =
      (1 / 4 : ℂ) * qb p * q p * partialX (fun z ↦ V' (qb z * q z)) p := by
  have ht := ((((hd_t hqb 0 p).fun_mul (hd_t hq 1 p)).fun_sub
    ((hd_t hq 0 p).fun_mul (hd_t hqb 1 p))).const_mul (I / 8 : ℂ)).deriv
  have hx := (((((hd_x hqb 0 p).fun_mul (hd_x hq 2 p)).fun_add
    ((hd_x hq 0 p).fun_mul (hd_x hqb 2 p))).fun_sub
    (((hd_x hqb 1 p).const_mul 2).fun_mul (hd_x hq 1 p))).const_mul (-(1 / 8 : ℂ))).deriv
  rw [partialT_apply, partialX_apply]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Prod.mk.eta] at ht hx
  rw [ht, hx, (makns_t_eq hmakns p).1, (makns_t_eq hmakns p).2,
    (makns_tx_eq hq hqb hV' hmakns p).1, (makns_tx_eq hq hqb hV' hmakns p).2]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  ring_nf; simp only [Complex.I_sq]; ring

/-- `k = 1`, `n = 3` specialization of (`nor1`) on `IsMaknsSolution`: exact momentum conservation
law when `V` is a primitive of `V'` along `q̄ q`. -/
theorem makns_nor1_k1_n3 {V V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hVV' : ∀ z : ℝ × ℝ, HasDerivAt V (V' (qb z * q z)) (qb z * q z))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ (I / 8 : ℂ) * (qb z * partialX q z - q z * partialX qb z)) p -
      partialX (fun z ↦ -(1 / 8 : ℂ) *
        (qb z * partialX (partialX q) z + q z * partialX (partialX qb) z -
          2 * partialX qb z * partialX q z) +
        (1 / 4 : ℂ) * (qb z * q z * V' (qb z * q z) - V (qb z * q z))) p = 0 := by
  have hraw := makns_nor1_k1_n3_raw hq hqb hV' hmakns p
  have hVdx : HasDerivAt (fun y ↦ V (qb (y, p.2) * q (y, p.2)))
      ((partialX qb p * q p + qb p * partialX q p) * V' (qb p * q p)) p.1 := by
    have hcomp := (hVV' p).scomp p.1 ((hd_x hqb 0 p).fun_mul (hd_x hq 0 p))
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      Prod.mk.eta, smul_eq_mul] at hcomp
    exact hcomp
  have hpot : partialX (fun z ↦ (1 / 4 : ℂ) * (qb z * q z * V' (qb z * q z) - V (qb z * q z))) p =
      (1 / 4 : ℂ) * qb p * q p * partialX (fun z ↦ V' (qb z * q z)) p := by
    have hV'hd : HasDerivAt (fun y ↦ V' (qb (y, p.2) * q (y, p.2)))
        (partialX (fun z ↦ V' (qb z * q z)) p) p.1 := by
      rw [partialX_apply]; exact (diffAt_x hV' p).hasDerivAt
    have hd := (((((hd_x hqb 0 p).fun_mul (hd_x hq 0 p)).fun_mul hV'hd).fun_sub hVdx).const_mul
      (1 / 4 : ℂ)).deriv
    rw [partialX_apply]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      Prod.mk.eta] at hd
    rw [hd]; ring
  have dflux1 : DifferentiableAt ℝ (fun y ↦ -(1 / 8 : ℂ) *
      (qb (y, p.2) * partialX (partialX q) (y, p.2) + q (y, p.2) * partialX (partialX qb) (y, p.2) -
        2 * partialX qb (y, p.2) * partialX q (y, p.2))) p.1 :=
    ((((dx_at hqb p).fun_mul (dx_at (cdiff_x hq 2) p)).fun_add
      ((dx_at hq p).fun_mul (dx_at (cdiff_x hqb 2) p))).fun_sub
      (((dx_at (contDiff_partialX_infty hqb) p).const_mul 2).fun_mul
        (dx_at (contDiff_partialX_infty hq) p))).const_mul _
  have dflux2 : DifferentiableAt ℝ (fun y ↦ (1 / 4 : ℂ) *
      (qb (y, p.2) * q (y, p.2) * V' (qb (y, p.2) * q (y, p.2)) - V (qb (y, p.2) * q (y, p.2))))
      p.1 :=
    ((((dx_at hqb p).fun_mul (dx_at hq p)).fun_mul (diffAt_x hV' p)).fun_sub
      hVdx.differentiableAt).const_mul _
  rw [partialX_add dflux1 dflux2, hpot]
  linear_combination hraw

/-- Integrable-limit anomaly `𝒜_0` (`n4dd`) at order `k = 1`, `n = 4`. -/
noncomputable def n4ddAnomaly0 (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -2 * I * qb p * q p * (qb p * partialX (partialX q) p - q p * partialX (partialX qb) p) -
    4 * I * ((qb p * partialX q p) ^ 2 - (q p * partialX qb p) ^ 2)

/-- Unfolding lemma for `n4ddAnomaly0`. -/
theorem n4ddAnomaly0_def (q qb : ℝ × ℝ → ℂ) :
    n4ddAnomaly0 q qb = fun p ↦
      -2 * I * qb p * q p * (qb p * partialX (partialX q) p - q p * partialX (partialX qb) p) -
        4 * I * ((qb p * partialX q p) ^ 2 - (q p * partialX qb p) ^ 2) := (rfl)

/-- Pointwise evaluation lemma for `n4ddAnomaly0`. -/
@[simp]
theorem n4ddAnomaly0_apply (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    n4ddAnomaly0 q qb p =
      -2 * I * qb p * q p * (qb p * partialX (partialX q) p - q p * partialX (partialX qb) p) -
        4 * I * ((qb p * partialX q p) ^ 2 - (q p * partialX qb p) ^ 2) := (rfl)

/-- Deformation anomaly `𝒜_X` (`n4dd`) at order `k = 1`, `n = 4`. -/
noncomputable def n4ddAnomalyX (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -6 * I * (qb p * partialX q p - q p * partialX qb p) * deformationAnomalyX V' q qb p

/-- Unfolding lemma for `n4ddAnomalyX`. -/
theorem n4ddAnomalyX_def (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) :
    n4ddAnomalyX V' q qb = fun p ↦
      -6 * I * (qb p * partialX q p - q p * partialX qb p) *
        deformationAnomalyX V' q qb p := (rfl)

/-- Pointwise evaluation lemma for `n4ddAnomalyX`. -/
@[simp]
theorem n4ddAnomalyX_apply (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    n4ddAnomalyX V' q qb p =
      -6 * I * (qb p * partialX q p - q p * partialX qb p) *
        deformationAnomalyX V' q qb p := (rfl)

/-- Exact `k = 1`, `n = 4` quasi-conservation law (`n4dd`) on `IsMaknsSolution`. -/
theorem makns_n4dd {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ partialX qb z * partialX q z - qb z * partialX (partialX q) z -
        q z * partialX (partialX qb) z - 2 * (qb z * q z) ^ 2) p -
      partialX (fun z ↦ I * (2 * (partialX qb z * partialX (partialX q) z -
          partialX q z * partialX (partialX qb) z) -
        (qb z * partialX^[3] q z - q z * partialX^[3] qb z) -
        2 * qb z * q z * (qb z * partialX q z - q z * partialX qb z))) p =
      n4ddAnomaly0 q qb p + n4ddAnomalyX V' q qb p := by
  have ht := (((((hd_t hqb 1 p).fun_mul (hd_t hq 1 p)).fun_sub
    ((hd_t hqb 0 p).fun_mul (hd_t hq 2 p))).fun_sub
    ((hd_t hq 0 p).fun_mul (hd_t hqb 2 p))).fun_sub
    ((hd_pow ((hd_t hqb 0 p).fun_mul (hd_t hq 0 p)) 2 rfl).const_mul 2)).deriv
  have hx := (((((((hd_x hqb 1 p).fun_mul (hd_x hq 2 p)).fun_sub
    ((hd_x hq 1 p).fun_mul (hd_x hqb 2 p))).const_mul 2).fun_sub
    (((hd_x hqb 0 p).fun_mul (hd_x hq 3 p)).fun_sub
      ((hd_x hq 0 p).fun_mul (hd_x hqb 3 p)))).fun_sub
    ((((hd_x hqb 0 p).const_mul 2).fun_mul (hd_x hq 0 p)).fun_mul
      (((hd_x hqb 0 p).fun_mul (hd_x hq 1 p)).fun_sub
        ((hd_x hq 0 p).fun_mul (hd_x hqb 1 p))))).const_mul I).deriv
  have hV'd := hV'.differentiable (by simp)
  rw [partialT_apply, partialX_apply]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Prod.mk.eta] at ht hx ⊢
  rw [ht, hx]
  have hq2 := (makns_txx_eq hq hqb hV' hmakns p).1
  have hqb2 := (makns_txx_eq hq hqb hV' hmakns p).2
  have hq1 := (makns_tx_eq hq hqb hV'd hmakns p).1
  have hqb1 := (makns_tx_eq hq hqb hV'd hmakns p).2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    id_eq] at hq2 hqb2 hq1 hqb1
  rw [hq2, hqb2, hq1, hqb1, (makns_t_eq hmakns p).1, (makns_t_eq hmakns p).2,
    n4ddAnomaly0_apply, n4ddAnomalyX_apply, anomalyX_expand hq hqb hV'd p]
  ring

/-- Shifted-parity oddness of the integrable-limit anomaly `n4ddAnomaly0` (`𝒜_0`). -/
theorem isParityOdd_n4ddAnomaly0 {x₀ t₀ : ℝ} {q qb : ℝ × ℝ → ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) :
    IsParityOdd x₀ t₀ (n4ddAnomaly0 q qb) := by
  rw [isParityOdd_iff]; intro p
  obtain ⟨hqx, hqbx, hqxx, hqbxx⟩ := parity_deriv_q hp hq hqb p
  simp only [n4ddAnomaly0_apply]
  rw [(isParityConjugatePair_iff x₀ t₀ q qb).mp hp p, hp.qb_apply p, hqx, hqbx, hqxx, hqbxx]
  ring

/-- Shifted-parity oddness of the deformation anomaly `n4ddAnomalyX` (`𝒜_X`). -/
theorem isParityOdd_n4ddAnomalyX {x₀ t₀ : ℝ} {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p))) :
    IsParityOdd x₀ t₀ (n4ddAnomalyX V' q qb) := by
  have hdiff : Differentiable ℝ (fun z ↦ (1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) :=
    (hV'.const_mul _).add ((hqb.differentiable (by simp)).mul (hq.differentiable (by simp)))
  have hX_odd := (isParityOdd_iff x₀ t₀ _).mp (hp.deformationAnomalyX_odd hdiff)
  rw [isParityOdd_iff]; intro p
  obtain ⟨hqx, hqbx, _, _⟩ := parity_deriv_q hp hq hqb p
  simp only [n4ddAnomalyX_apply]
  rw [(isParityConjugatePair_iff x₀ t₀ q qb).mp hp p, hp.qb_apply p, hqx, hqbx, hX_odd p]
  ring

/-- In the standard integrable AKNS limit (`V = aknsPotential`), `n4ddAnomalyX` vanishes
identically. -/
theorem n4ddAnomalyX_aknsPotential (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    n4ddAnomalyX (deriv aknsPotential) q qb p = 0 := by
  rw [n4ddAnomalyX_apply, deformationAnomalyX_aknsPotential, mul_zero]

/-! ### Section 2.5: Lowest-Order `k = 2` Laws (`n = 4` and `n = 5`, Repaired) -/

/-- `k = 2`, `n = 4` specialization of (`nor1`) on `IsMaknsSolution` (with repaired `1/2` factor
on `∂ₜ` and repaired anomaly `-i ((q̄ ∂ₓ q)² - (q ∂ₓ q̄)²)`). -/
theorem makns_nor1_k2_n4 {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ (1 / 2 : ℂ) * (qb z * q z) ^ 2) p -
      partialX (fun z ↦ I * qb z * q z * (qb z * partialX q z - q z * partialX qb z)) p =
      -I * ((qb p * partialX q p) ^ 2 - (q p * partialX qb p) ^ 2) := by
  have ht := ((hd_pow ((hd_t hqb 0 p).fun_mul (hd_t hq 0 p)) 2 rfl).const_mul (1 / 2 : ℂ)).deriv
  have hx := ((((hd_x hqb 0 p).const_mul I).fun_mul (hd_x hq 0 p)).fun_mul
    (((hd_x hqb 0 p).fun_mul (hd_x hq 1 p)).fun_sub
      ((hd_x hq 0 p).fun_mul (hd_x hqb 1 p)))).deriv
  rw [partialT_apply, partialX_apply]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Prod.mk.eta] at ht hx
  rw [ht, hx, (makns_t_eq hmakns p).1, (makns_t_eq hmakns p).2]
  ring

/-- Shifted-parity oddness of the `k = 2`, `n = 4` anomaly `-i ((q̄ ∂ₓ q)² - (q ∂ₓ q̄)²)`. -/
theorem isParityOdd_nor1_k2_n4_rhs {x₀ t₀ : ℝ} {q qb : ℝ × ℝ → ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) :
    IsParityOdd x₀ t₀ (fun z ↦ -I * ((qb z * partialX q z) ^ 2 - (q z * partialX qb z) ^ 2)) := by
  rw [isParityOdd_iff]; intro p
  obtain ⟨hqx, hqbx, _, _⟩ := parity_deriv_q hp hq hqb p
  rw [(isParityConjugatePair_iff x₀ t₀ q qb).mp hp p, hp.qb_apply p, hqx, hqbx]
  ring

/-- `k = 2`, `n = 5` specialization of (`nor1`) on `IsMaknsSolution` (with repaired `1/2` factor
on `∂ₜ` and repaired `+` sign inside `-((q̄ ∂ₓ q)² + (q ∂ₓ q̄)²)` in the spatial flux). -/
theorem makns_nor1_k2_n5 {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ (1 / 2 : ℂ) * I * qb z * q z *
        (qb z * partialX q z - q z * partialX qb z)) p -
      partialX (fun z ↦ (1 / 2 : ℂ) *
        (partialX (fun w ↦ q w ^ 2) z * partialX (fun w ↦ qb w ^ 2) z -
          ((qb z * partialX q z) ^ 2 + (q z * partialX qb z) ^ 2) -
          qb z * q z * (qb z * partialX (partialX q) z + q z * partialX (partialX qb) z) -
          (4 / 3 : ℂ) * (qb z * q z) ^ 3)) p =
      (qb p ^ 2 * partialX q p * partialX (partialX q) p +
          q p ^ 2 * partialX qb p * partialX (partialX qb) p) -
        (qb p * partialX q p ^ 2 * partialX qb p + q p * partialX q p * partialX qb p ^ 2) -
        2 * (qb p * q p) ^ 2 * deformationAnomalyX V' q qb p := by
  have hsqq : partialX (fun w ↦ q w ^ 2) = fun z ↦ 2 * q z * partialX q z :=
    funext fun z ↦ partialX_sq (dx_at hq z)
  have hsqqb : partialX (fun w ↦ qb w ^ 2) = fun z ↦ 2 * qb z * partialX qb z :=
    funext fun z ↦ partialX_sq (dx_at hqb z)
  rw [hsqq, hsqqb]
  have ht := (((((hd_t hqb 0 p).const_mul ((1 / 2 : ℂ) * I)).fun_mul (hd_t hq 0 p)).fun_mul
    (((hd_t hqb 0 p).fun_mul (hd_t hq 1 p)).fun_sub
      ((hd_t hq 0 p).fun_mul (hd_t hqb 1 p))))).deriv
  have hx := (((((((hd_x hq 0 p).const_mul 2).fun_mul (hd_x hq 1 p)).fun_mul
    (((hd_x hqb 0 p).const_mul 2).fun_mul (hd_x hqb 1 p))).fun_sub
    ((hd_pow ((hd_x hqb 0 p).fun_mul (hd_x hq 1 p)) 2 rfl).fun_add
      (hd_pow ((hd_x hq 0 p).fun_mul (hd_x hqb 1 p)) 2 rfl))).fun_sub
    (((hd_x hqb 0 p).fun_mul (hd_x hq 0 p)).fun_mul
      (((hd_x hqb 0 p).fun_mul (hd_x hq 2 p)).fun_add
        ((hd_x hq 0 p).fun_mul (hd_x hqb 2 p))))).fun_sub
    ((hd_pow ((hd_x hqb 0 p).fun_mul (hd_x hq 0 p)) 3 rfl).const_mul (4 / 3 : ℂ))
    |>.const_mul (1 / 2 : ℂ)).deriv
  rw [partialT_apply, partialX_apply]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Prod.mk.eta] at ht hx
  rw [ht, hx]
  have hq1 := (makns_tx_eq hq hqb hV' hmakns p).1
  have hqb1 := (makns_tx_eq hq hqb hV' hmakns p).2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hq1 hqb1
  rw [hq1, hqb1, (makns_t_eq hmakns p).1, (makns_t_eq hmakns p).2, anomalyX_expand hq hqb hV' p]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Shifted-parity oddness of the `k = 2`, `n = 5` anomaly. -/
theorem isParityOdd_nor1_k2_n5_rhs {x₀ t₀ : ℝ} {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p))) :
    IsParityOdd x₀ t₀ (fun z ↦
      (qb z ^ 2 * partialX q z * partialX (partialX q) z +
          q z ^ 2 * partialX qb z * partialX (partialX qb) z) -
        (qb z * partialX q z ^ 2 * partialX qb z + q z * partialX q z * partialX qb z ^ 2) -
        2 * (qb z * q z) ^ 2 * deformationAnomalyX V' q qb z) := by
  have hdiff : Differentiable ℝ (fun z ↦ (1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) :=
    (hV'.const_mul _).add ((hqb.differentiable (by simp)).mul (hq.differentiable (by simp)))
  have hX_odd := (isParityOdd_iff x₀ t₀ _).mp (hp.deformationAnomalyX_odd hdiff)
  rw [isParityOdd_iff]; intro p
  obtain ⟨hqx, hqbx, hqxx, hqbxx⟩ := parity_deriv_q hp hq hqb p
  rw [(isParityConjugatePair_iff x₀ t₀ q qb).mp hp p, hp.qb_apply p, hqx, hqbx, hqxx, hqbxx,
    hX_odd p]
  ring

/-! ### Section 2.6: Kinetic Quasi-Conservation Tower (`kindual`) and Momentum Remark -/

/-- Right-hand anomaly of the kinetic quasi-conservation tower (`kindual`). -/
noncomputable def kindualAnomaly (V' : ℂ → ℂ) (q qb u ub chi chib : ℝ × ℝ → ℂ) (ζ : ℂ)
    (p : ℝ × ℝ) : ℂ :=
  2 * ζ * (partialX ub p * partialX q p + partialX u p * partialX qb p) +
    2 * ζ * (ub p ^ 2 * partialX u p * partialX q p + u p ^ 2 * partialX ub p * partialX qb p) +
    2 * ζ * (qb p * partialX ub p * partialX (fun z ↦ u z ^ 2) p +
      q p * partialX u p * partialX (fun z ↦ ub z ^ 2) p) -
    I * (partialX qb p * partialX ub p * partialX (fun z ↦ u z ^ 2) p -
      partialX q p * partialX u p * partialX (fun z ↦ ub z ^ 2) p) -
    I * (partialX (partialX qb) p * partialX u p - partialX (partialX q) p * partialX ub p) -
    I * (partialX (partialX qb) p * u p ^ 2 * partialX ub p -
      partialX (partialX q) p * ub p ^ 2 * partialX u p) -
    I * (u p * partialX ub p - ub p * partialX u p) * partialX (fun z ↦ V' (qb z * q z)) p +
    I * (partialX qb p * partialX ub p * (chi p / qb p ^ 2) -
      partialX q p * partialX u p * (chib p / q p ^ 2)) +
    I * (partialX u p * (partialX chib p / q p) - partialX ub p * (partialX chi p / qb p)) -
    I * (partialX ub p * partialX^[3] u p - partialX u p * partialX^[3] ub p)

/-- Unfolding lemma for `kindualAnomaly`. -/
theorem kindualAnomaly_def (V' : ℂ → ℂ) (q qb u ub chi chib : ℝ × ℝ → ℂ) (ζ : ℂ) :
    kindualAnomaly V' q qb u ub chi chib ζ = fun p ↦
      2 * ζ * (partialX ub p * partialX q p + partialX u p * partialX qb p) +
        2 * ζ * (ub p ^ 2 * partialX u p * partialX q p + u p ^ 2 * partialX ub p * partialX qb p) +
        2 * ζ * (qb p * partialX ub p * partialX (fun z ↦ u z ^ 2) p +
          q p * partialX u p * partialX (fun z ↦ ub z ^ 2) p) -
        I * (partialX qb p * partialX ub p * partialX (fun z ↦ u z ^ 2) p -
          partialX q p * partialX u p * partialX (fun z ↦ ub z ^ 2) p) -
        I * (partialX (partialX qb) p * partialX u p - partialX (partialX q) p * partialX ub p) -
        I * (partialX (partialX qb) p * u p ^ 2 * partialX ub p -
          partialX (partialX q) p * ub p ^ 2 * partialX u p) -
        I * (u p * partialX ub p - ub p * partialX u p) * partialX (fun z ↦ V' (qb z * q z)) p +
        I * (partialX qb p * partialX ub p * (chi p / qb p ^ 2) -
          partialX q p * partialX u p * (chib p / q p ^ 2)) +
        I * (partialX u p * (partialX chib p / q p) - partialX ub p * (partialX chi p / qb p)) -
        I * (partialX ub p * partialX^[3] u p - partialX u p * partialX^[3] ub p) := (rfl)

/-- Pointwise evaluation lemma for `kindualAnomaly`. -/
@[simp]
theorem kindualAnomaly_apply (V' : ℂ → ℂ) (q qb u ub chi chib : ℝ × ℝ → ℂ) (ζ : ℂ)
    (p : ℝ × ℝ) :
    kindualAnomaly V' q qb u ub chi chib ζ p =
      2 * ζ * (partialX ub p * partialX q p + partialX u p * partialX qb p) +
        2 * ζ * (ub p ^ 2 * partialX u p * partialX q p + u p ^ 2 * partialX ub p * partialX qb p) +
        2 * ζ * (qb p * partialX ub p * partialX (fun z ↦ u z ^ 2) p +
          q p * partialX u p * partialX (fun z ↦ ub z ^ 2) p) -
        I * (partialX qb p * partialX ub p * partialX (fun z ↦ u z ^ 2) p -
          partialX q p * partialX u p * partialX (fun z ↦ ub z ^ 2) p) -
        I * (partialX (partialX qb) p * partialX u p - partialX (partialX q) p * partialX ub p) -
        I * (partialX (partialX qb) p * u p ^ 2 * partialX ub p -
          partialX (partialX q) p * ub p ^ 2 * partialX u p) -
        I * (u p * partialX ub p - ub p * partialX u p) * partialX (fun z ↦ V' (qb z * q z)) p +
        I * (partialX qb p * partialX ub p * (chi p / qb p ^ 2) -
          partialX q p * partialX u p * (chib p / q p ^ 2)) +
        I * (partialX u p * (partialX chib p / q p) - partialX ub p * (partialX chi p / qb p)) -
        I * (partialX ub p * partialX^[3] u p - partialX u p * partialX^[3] ub p) := (rfl)

/-- Kinetic quasi-conservation tower (`kindual`) for coupled solutions of `IsChiRiccatiSystem`
and `IsDualRiccatiSystem`. -/
theorem riccati_kindual {V' : ℂ → ℂ} {q qb u ub chi chib : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hub : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub)
    (hchi_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chi)
    (hchib_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chib)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hchi : IsChiRiccatiSystem V' q qb u chi ζ)
    (hdual : IsDualRiccatiSystem V' q qb ub chib ζ)
    {p : ℝ × ℝ} (hq_ne : q p ≠ 0) (hqb_ne : qb p ≠ 0) :
    partialT (fun z ↦ partialX ub z * partialX u z) p -
      partialX (fun z ↦ I * (partialX ub z * partialX (partialX u) z -
        partialX u z * partialX (partialX ub) z)) p =
      kindualAnomaly V' q qb u ub chi chib ζ p := by
  have hV'hd : HasDerivAt (fun y ↦ V' (qb (y, p.2) * q (y, p.2)))
      (partialX (fun z ↦ V' (qb z * q z)) p) p.1 := by
    rw [partialX_apply]; exact (diffAt_x hV' p).hasDerivAt
  have hqbut_fn : (fun z ↦ qb z * partialT u z) = fun z ↦
      qb z * (2 * (-2 * I * ζ ^ 2 - (1 / 2 : ℂ) * I * V' (qb z * q z)) * u z -
        (-2 * ζ * qb z + I * partialX qb z) * u z ^ 2 + (2 * ζ * q z + I * partialX q z)) -
        I * chi z := funext fun z ↦ by
    simpa only [maknsA_apply, maknsB_apply, maknsC_apply] using
      ((isChiRiccatiSystem_iff V' q qb u chi ζ).mp hchi z).2.1
  have hqubt_fn : (fun z ↦ q z * partialT ub z) = fun z ↦
      q z * (2 * (2 * I * ζ ^ 2 + (1 / 2 : ℂ) * I * V' (qb z * q z)) * ub z -
        (-2 * ζ * q z - I * partialX q z) * ub z ^ 2 + (2 * ζ * qb z - I * partialX qb z)) +
        I * chib z := funext fun z ↦ by
    simpa only [dualMaknsA_apply, dualMaknsB_apply, dualMaknsC_apply] using
      ((isDualRiccatiSystem_iff V' q qb ub chib ζ).mp hdual z).2.1
  have hqbut_lhs : partialX (fun z ↦ qb z * partialT u z) p =
      partialX qb p * partialT u p + qb p * partialT (partialX u) p := by
    rw [partialX_mul (dx_at hqb p) (dx_at (contDiff_partialT_infty hu) p),
      partialT_partialX_eq (hu.of_le (by simp)) p]
  have hqubt_lhs : partialX (fun z ↦ q z * partialT ub z) p =
      partialX q p * partialT ub p + q p * partialT (partialX ub) p := by
    rw [partialX_mul (dx_at hq p) (dx_at (contDiff_partialT_infty hub) p),
      partialT_partialX_eq (hub.of_le (by simp)) p]
  have hqbut_rhs := (((hd_x hqb 0 p).fun_mul
    (((((hasDerivAt_const p.1 (-2 * I * ζ ^ 2)).fun_sub
        (hV'hd.const_mul ((1 / 2 : ℂ) * I))).const_mul 2).fun_mul (hd_x hu 0 p)).fun_sub
      ((((hd_x hqb 0 p).const_mul (-2 * ζ)).fun_add ((hd_x hqb 1 p).const_mul I)).fun_mul
        (hd_pow (hd_x hu 0 p) 2 rfl)) |>.fun_add
      (((hd_x hq 0 p).const_mul (2 * ζ)).fun_add ((hd_x hq 1 p).const_mul I)))).fun_sub
    ((hd_x hchi_cd 0 p).const_mul I)).deriv
  have hqubt_rhs := (((hd_x hq 0 p).fun_mul
    (((((hasDerivAt_const p.1 (2 * I * ζ ^ 2)).fun_add
        (hV'hd.const_mul ((1 / 2 : ℂ) * I))).const_mul 2).fun_mul (hd_x hub 0 p)).fun_sub
      ((((hd_x hq 0 p).const_mul (-2 * ζ)).fun_sub ((hd_x hq 1 p).const_mul I)).fun_mul
        (hd_pow (hd_x hub 0 p) 2 rfl)) |>.fun_add
      (((hd_x hqb 0 p).const_mul (2 * ζ)).fun_sub ((hd_x hqb 1 p).const_mul I)))).fun_add
    ((hd_x hchib_cd 0 p).const_mul I)).deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Prod.mk.eta] at hqbut_rhs hqubt_rhs
  have heq_u := hqbut_lhs.symm.trans ((congrFun (congrArg partialX hqbut_fn) p).trans
    ((partialX_apply _ p).trans hqbut_rhs))
  have heq_ub := hqubt_lhs.symm.trans ((congrFun (congrArg partialX hqubt_fn) p).trans
    ((partialX_apply _ p).trans hqubt_rhs))
  obtain ⟨_, hu2, _⟩ := (isChiRiccatiSystem_iff V' q qb u chi ζ).mp hchi p
  obtain ⟨_, hd2, _⟩ := (isDualRiccatiSystem_iff V' q qb ub chib ζ).mp hdual p
  simp only [maknsA_apply, maknsB_apply, maknsC_apply] at hu2
  simp only [dualMaknsA_apply, dualMaknsB_apply, dualMaknsC_apply] at hd2
  have hut : partialT u p = (qb p * (2 * (-2 * I * ζ ^ 2 - 1 / 2 * I * V' (qb p * q p)) * u p -
      (-2 * ζ * qb p + I * partialX qb p) * u p ^ 2 + (2 * ζ * q p + I * partialX q p)) -
      I * chi p) / qb p := (eq_div_iff hqb_ne).mpr (by linear_combination hu2)
  have hubt : partialT ub p = (q p * (2 * (2 * I * ζ ^ 2 + 1 / 2 * I * V' (qb p * q p)) * ub p -
      (-2 * ζ * q p - I * partialX q p) * ub p ^ 2 + (2 * ζ * qb p - I * partialX qb p)) +
      I * chib p) / q p := (eq_div_iff hq_ne).mpr (by linear_combination hd2)
  have huxt := eq_div_of_mul_eq hqb_ne ((mul_comm _ _).trans (eq_sub_of_add_eq' heq_u))
  have hubxt := eq_div_of_mul_eq hq_ne ((mul_comm _ _).trans (eq_sub_of_add_eq' heq_ub))
  have hflux_eq : partialX (fun z ↦ I * (partialX ub z * partialX (partialX u) z -
      partialX u z * partialX (partialX ub) z)) p =
      I * (partialX ub p * partialX^[3] u p - partialX u p * partialX^[3] ub p) := by
    have hflux := ((((hd_x hub 1 p).fun_mul (hd_x hu 2 p)).fun_sub
      ((hd_x hu 1 p).fun_mul (hd_x hub 2 p))).const_mul I).deriv
    rw [partialX_apply]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      Prod.mk.eta] at hflux ⊢
    rw [hflux]; ring
  rw [partialT_mul (dt_at (contDiff_partialX_infty hub) p) (dt_at (contDiff_partialX_infty hu) p),
    hflux_eq, huxt, hubxt, hut, hubt, kindualAnomaly_apply,
    partialX_sq (dx_at hu p), partialX_sq (dx_at hub p)]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  field_simp [hq_ne, hqb_ne]
  ring

/-- Shifted-parity oddness of the kinetic tower anomaly `kindualAnomaly`. -/
theorem isParityOdd_kindual_rhs {x₀ t₀ : ℝ} {V' : ℂ → ℂ} {q qb u ub chi chib : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hub_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub)
    (hchi_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chi)
    (hchib_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chib)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hu : ∀ p : ℝ × ℝ, u (shiftedParity x₀ t₀ p) = -ub p)
    (hchi : ∀ p : ℝ × ℝ, chi (shiftedParity x₀ t₀ p) = -chib p) :
    IsParityOdd x₀ t₀ (kindualAnomaly V' q qb u ub chi chib ζ) := by
  have hV'even : IsParityEven x₀ t₀ (fun z ↦ V' (qb z * q z)) := by
    rw [isParityEven_iff]; intro p
    rw [(isParityConjugatePair_iff x₀ t₀ q qb).mp hp p, hp.qb_apply p, mul_comm]
  have hV'x_odd := (isParityOdd_iff x₀ t₀ _).mp (hV'even.partialX hV')
  rw [isParityOdd_iff]; intro p
  obtain ⟨hqx, hqbx, hqxx, hqbxx⟩ := parity_deriv_q hp hq hqb p
  obtain ⟨hubp, hux, hubx, hu3, hub3⟩ := parity_neg_pair_derivs hu_cd hub_cd hu p
  obtain ⟨hchibp, hchix, hchibx, _, _⟩ := parity_neg_pair_derivs hchi_cd hchib_cd hchi p
  simp only [kindualAnomaly_apply]
  rw [partialX_sq (dx_at hu_cd _), partialX_sq (dx_at hub_cd _),
    partialX_sq (dx_at hu_cd p), partialX_sq (dx_at hub_cd p),
    (isParityConjugatePair_iff x₀ t₀ q qb).mp hp p, hp.qb_apply p,
    hqx, hqbx, hqxx, hqbxx, hu p, hubp, hux, hubx, hu3, hub3,
    hchi p, hchibp, hchix, hchibx, hV'x_odd p]
  ring

/-- Lowest-order (`n = 2`) kinetic quasi-conservation law from (`kindual`) on `IsMaknsSolution`:
`∂ₜ((1/4) ∂ₓ q̄ ∂ₓ q) - ∂ₓ((i/4)(∂ₓ q̄ ∂ₓ² q - ∂ₓ q ∂ₓ² q̄)) =
(i/4)((q̄ ∂ₓ q)² - (q ∂ₓ q̄)²) V''`. -/
theorem makns_kindual_n2 {V' V'' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hV'V'' : ∀ z : ℝ × ℝ, HasDerivAt V' (V'' (qb z * q z)) (qb z * q z))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ (1 / 4 : ℂ) * partialX qb z * partialX q z) p -
      partialX (fun z ↦ (I / 4 : ℂ) *
        (partialX qb z * partialX (partialX q) z - partialX q z * partialX (partialX qb) z)) p =
      (I / 4 : ℂ) * ((qb p * partialX q p) ^ 2 - (q p * partialX qb p) ^ 2) *
        V'' (qb p * q p) := by
  have hV'x : partialX (fun z ↦ V' (qb z * q z)) p =
      V'' (qb p * q p) * (partialX qb p * q p + qb p * partialX q p) := by
    have hcomp := ((hV'V'' p).scomp p.1 ((hd_x hqb 0 p).fun_mul (hd_x hq 0 p))).deriv
    rw [partialX_apply]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      Prod.mk.eta, smul_eq_mul] at hcomp
    have hcomp' : deriv (fun y ↦ V' (qb (y, p.2) * q (y, p.2))) p.1 =
        (partialX qb p * q p + qb p * partialX q p) * V'' (qb p * q p) := hcomp
    rw [hcomp']; ring
  have ht := (((hd_t hqb 1 p).const_mul (1 / 4 : ℂ)).fun_mul (hd_t hq 1 p)).deriv
  have hx := ((((hd_x hqb 1 p).fun_mul (hd_x hq 2 p)).fun_sub
    ((hd_x hq 1 p).fun_mul (hd_x hqb 2 p))).const_mul (I / 4 : ℂ)).deriv
  rw [partialT_apply, partialX_apply]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Prod.mk.eta] at ht hx
  rw [ht, hx]
  have hq1 := (makns_tx_eq hq hqb hV' hmakns p).1
  have hqb1 := (makns_tx_eq hq hqb hV' hmakns p).2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hq1 hqb1
  rw [hq1, hqb1, hV'x]
  ring

/-- Shifted-parity oddness of the `n = 2` kinetic anomaly
`(i/4) ((q̄ ∂ₓ q)² - (q ∂ₓ q̄)²) V''(q̄ q)`. -/
theorem isParityOdd_kindual_n2_rhs {x₀ t₀ : ℝ} {V'' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) :
    IsParityOdd x₀ t₀ (fun z ↦
      (I / 4 : ℂ) * ((qb z * partialX q z) ^ 2 - (q z * partialX qb z) ^ 2) *
        V'' (qb z * q z)) := by
  rw [isParityOdd_iff]; intro p
  obtain ⟨hqx, hqbx, _, _⟩ := parity_deriv_q hp hq hqb p
  rw [(isParityConjugatePair_iff x₀ t₀ q qb).mp hp p, hp.qb_apply p, hqx, hqbx,
    mul_comm (q p) (qb p)]
  ring

/-- Lowest-order (`n = 2`) evaluation of the momentum density polynomial `i (ū ∂ₓ u - u ∂ₓ ū)`
on `(u₁, ū₁)`, yielding `(i/4) (q̄ ∂ₓ q - q ∂ₓ q̄)`. -/
theorem uSeq_dualUSeq_momentum_n2 (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    I * (dualUSeq q qb 1 p * partialX (uSeq q qb 1) p -
        uSeq q qb 1 p * partialX (dualUSeq q qb 1) p) =
      (I / 4 : ℂ) * (qb p * partialX q p - q p * partialX qb p) := by
  rw [show uSeq q qb 1 = fun z ↦ -(1 / 2 : ℂ) * I * q z from funext (uSeq_one q qb),
    show dualUSeq q qb 1 = fun z ↦ (1 / 2 : ℂ) * I * qb z from funext (dualUSeq_one q qb),
    partialX_const_mul, partialX_const_mul]
  have hII : (I ^ 2 + 1 : ℂ) = 0 := by rw [Complex.I_sq]; ring
  linear_combination -(1 / 4 : ℂ) * I * (qb p * partialX q p - q p * partialX qb p) * hII

/-- Local momentum conservation law at lowest order (`n = 2`) for the `i (ū ∂ₓ u - u ∂ₓ ū)`
tower on `IsMaknsSolution` when `V` is a primitive of `V'`. -/
theorem makns_uSeq_dualUSeq_momentum_n2 {V V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hVV' : ∀ z : ℝ × ℝ, HasDerivAt V (V' (qb z * q z)) (qb z * q z))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ I * (dualUSeq q qb 1 z * partialX (uSeq q qb 1) z -
        uSeq q qb 1 z * partialX (dualUSeq q qb 1) z)) p -
      partialX (fun z ↦ -(1 / 4 : ℂ) *
        (qb z * partialX (partialX q) z + q z * partialX (partialX qb) z -
          2 * partialX qb z * partialX q z) +
        (1 / 2 : ℂ) * (qb z * q z * V' (qb z * q z) - V (qb z * q z))) p = 0 := by
  have hmom := makns_nor1_k1_n3 hq hqb hV' hVV' hmakns p
  have hdens : (fun z ↦ I * (dualUSeq q qb 1 z * partialX (uSeq q qb 1) z -
      uSeq q qb 1 z * partialX (dualUSeq q qb 1) z)) =
      fun z ↦ 2 * ((I / 8 : ℂ) * (qb z * partialX q z - q z * partialX qb z)) := by
    ext z; rw [uSeq_dualUSeq_momentum_n2]; ring
  have hflux : (fun z ↦ -(1 / 4 : ℂ) *
      (qb z * partialX (partialX q) z + q z * partialX (partialX qb) z -
        2 * partialX qb z * partialX q z) +
      (1 / 2 : ℂ) * (qb z * q z * V' (qb z * q z) - V (qb z * q z))) =
      fun z ↦ 2 * (-(1 / 8 : ℂ) *
        (qb z * partialX (partialX q) z + q z * partialX (partialX qb) z -
          2 * partialX qb z * partialX q z) +
        (1 / 4 : ℂ) * (qb z * q z * V' (qb z * q z) - V (qb z * q z))) := by
    ext z; ring
  rw [hdens, hflux, partialT_const_mul, partialX_const_mul]
  linear_combination 2 * hmom

end Papers.arxiv_2203_14745
