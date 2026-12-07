module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Luo, Haishan Ye, "Decentralized
   Stochastic Variance Reduced Extragradient Method", arXiv:2202.00509v2,
   https://arxiv.org/abs/2202.00509v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00509.McsvreUnconstrained
public import Papers.arxiv_2202_00509.McegConstrainedLemmas

/-!
# Constrained Lemmas for Multi-Consensus SVRE (`MC-SVRE`)

Section 4.2 and Appendix C.1–C.2 constrained descent, consensus-error invariant, erratum
counterexample, and perturbation bound lemmas for Algorithm 2 (`MC-SVRE`, `\label{alg:dsvre}`) of
Luo and Ye, "Decentralized Stochastic Variance Reduced Extragradient Method" (`arXiv:2202.00509`):

* Projection-averaging discrepancies `mcsvreProjDeltaHalf` (`\Delta_t`), `mcsvreProjDeltaFull`
  (`\Delta_{t+1/2}`), perturbation residual `mcsvreZeta` (`\zeta_t`), and constants `mcsvreC1`
  (`C_1`), `mcsvreCHalf` (`C_{1/2}`).
* General constrained one-step inner-product bound `mcsvre_constrained_inner_upper` and
  strongly-convex-strongly-concave recursion `lem_rel_constrained` (`\label{lem:rel-constrained}`).
* Machine-checked counterexample `erratum_lem_constrained_err_init_counterexample` to the unscaled
  initialization condition in `\label{lem:constrained-err}`, and repaired trajectory consensus
  invariant `lem_constrained_err`.
* Shared projection-perturbation bound `mcsvre_proj_perturbation_bound` and `lem_zeta`
  (`\label{lem:zeta}`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2202_00509

/-! ### 1. Constrained Projection Discrepancies and Constants -/

section ConstrainedDefs

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Midpoint projection-averaging discrepancy `\Delta_t = bz_{t+1/2} - P_Z(bz'_t - η • bs_t)`
(`main.tex:457`, `appendix.tex:789`). -/
noncomputable def mcsvreProjDeltaHalf (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) :
    ZPoint E₁ E₂ :=
  let P := projZ Z hZne hZcomp hZconv
  Matrix.agentMean (mcsvreZHalf P W p η K st) -
    P (Matrix.agentMean (mcsvreZPrime p st) - η • Matrix.agentMean st.vs)

theorem mcsvreProjDeltaHalf_def (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) :
    mcsvreProjDeltaHalf Z hZne hZcomp hZconv W p η K st =
      (let P := projZ Z hZne hZcomp hZconv
       Matrix.agentMean (mcsvreZHalf P W p η K st) -
         P (Matrix.agentMean (mcsvreZPrime p st) - η • Matrix.agentMean st.vs)) := by rfl

/-- Full-step projection-averaging discrepancy
`\Delta_{t+1/2} = bz_{t+1} - P_Z(bz'_t - η • bs_{t+1/2})` (`main.tex:457`, `appendix.tex:797`). -/
noncomputable def mcsvreProjDeltaFull (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) : ZPoint E₁ E₂ :=
  let P := projZ Z hZne hZcomp hZconv
  Matrix.agentMean (mcsvreZNext P gx gy W p η K st j) -
    P (Matrix.agentMean (mcsvreZPrime p st) -
      η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j))

theorem mcsvreProjDeltaFull_def (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) :
    mcsvreProjDeltaFull Z hZne hZcomp hZconv gx gy W p η K st j =
      (let P := projZ Z hZne hZcomp hZconv
       Matrix.agentMean (mcsvreZNext P gx gy W p η K st j) -
         P (Matrix.agentMean (mcsvreZPrime p st) -
           η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j))) := by rfl

/-- Per-step constrained perturbation residual `\zeta_t` (`main.tex:470-475`,
`appendix.tex:856-858`, including the factor `2` from multiplying `(eq:proj-ieq0)` by `2`). -/
noncomputable def mcsvreZeta (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L μ η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) (zStar : ZPoint E₁ E₂) : ℝ :=
  let P := projZ Z hZne hZcomp hZconv
  let μ_step := mcsvreStepMeasure m n hn p hp0 hp1
  let vz_half := mcsvreZHalf P W p η K st
  let bz_half := Matrix.agentMean vz_half
  let bw := Matrix.agentMean st.vw
  let bz_prime := Matrix.agentMean (mcsvreZPrime p st)
  let bs := Matrix.agentMean st.vs
  2 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ) *
      (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) +
    2 * (∫ ξ,
      ‖(Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - bz_prime +
          η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)) +
        (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar)‖ *
        ‖mcsvreProjDeltaFull Z hZne hZcomp hZconv gx gy W p η K st ξ.1‖ ∂μ_step) +
    2 * (∫ ξ,
      ‖(bz_half - bz_prime + η • bs) +
        (bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ *
        ‖mcsvreProjDeltaHalf Z hZne hZcomp hZconv W p η K st‖ ∂μ_step)

theorem mcsvreZeta_def (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L μ η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) (zStar : ZPoint E₁ E₂) :
    mcsvreZeta Z hZne hZcomp hZconv gx gy W hn p hp0 hp1 L μ η K st zStar =
      (let P := projZ Z hZne hZcomp hZconv
       let μ_step := mcsvreStepMeasure m n hn p hp0 hp1
       let vz_half := mcsvreZHalf P W p η K st
       let bz_half := Matrix.agentMean vz_half
       let bw := Matrix.agentMean st.vw
       let bz_prime := Matrix.agentMean (mcsvreZPrime p st)
       let bs := Matrix.agentMean st.vs
       2 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ) *
           (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) +
         2 * (∫ ξ,
           ‖(Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - bz_prime +
               η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)) +
             (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar)‖ *
             ‖mcsvreProjDeltaFull Z hZne hZcomp hZconv gx gy W p η K st ξ.1‖ ∂μ_step) +
         2 * (∫ ξ,
           ‖(bz_half - bz_prime + η • bs) +
             (bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ *
             ‖mcsvreProjDeltaHalf Z hZne hZcomp hZconv W p η K st‖ ∂μ_step)) := by rfl

/-- Domain-and-gradient constant `C_1` for constrained `MC-SVRE` (`main.tex:488`,
`appendix.tex:954-955`). -/
noncomputable def mcsvreC1 (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (n : ℕ) (L D : ℝ) (zStar : ZPoint E₁ E₂) : ℝ :=
  2 * D + (6 * Real.sqrt n * L)⁻¹ *
    Real.sqrt (2 * L ^ 2 * D ^ 2 +
      2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2)

theorem mcsvreC1_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (n : ℕ) (L D : ℝ) (zStar : ZPoint E₁ E₂) :
    mcsvreC1 gx gy n L D zStar =
      2 * D + (6 * Real.sqrt n * L)⁻¹ *
        Real.sqrt (2 * L ^ 2 * D ^ 2 +
          2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by rfl

theorem mcsvreC1_nonneg (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (n : ℕ) {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (zStar : ZPoint E₁ E₂) :
    0 ≤ mcsvreC1 gx gy n L D zStar := by
  rw [mcsvreC1_def]; positivity

/-- Domain-and-gradient constant `C_{1/2}` for constrained `MC-SVRE` (`main.tex:489`). -/
noncomputable def mcsvreCHalf (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (n : ℕ) (L D : ℝ) (zStar : ZPoint E₁ E₂) : ℝ :=
  D + (6 * Real.sqrt n * L)⁻¹ *
    Real.sqrt (6 * L ^ 2 * D ^ 2 +
      3 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2)

theorem mcsvreCHalf_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (n : ℕ) (L D : ℝ) (zStar : ZPoint E₁ E₂) :
    mcsvreCHalf gx gy n L D zStar =
      D + (6 * Real.sqrt n * L)⁻¹ *
        Real.sqrt (6 * L ^ 2 * D ^ 2 +
          3 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by rfl

theorem mcsvreCHalf_nonneg (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (n : ℕ) {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (zStar : ZPoint E₁ E₂) :
    0 ≤ mcsvreCHalf gx gy n L D zStar := by
  rw [mcsvreCHalf_def]; positivity

end ConstrainedDefs

/-! ### 2. Constrained Inner-Product Bound and Lemma 4.5 (`lem:rel-constrained`) -/

section RelConstrained

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Core constrained `MC-SVRE` inner-product upper bound (`eq:proj-ieq0` combined with `(eq:1-1)`,
`(eq:1-2)`, `(eq:1-4)`, `appendix.tex:820-839`), valid under `IsComponentSmooth` without convexity
assumptions (reused in both `lem_rel_constrained` and `thm_cc_constrained`). -/
theorem mcsvre_constrained_inner_upper {L : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hm : 0 < m) (hn : 0 < n)
    {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty) (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 < η) (K : ℕ)
    {st : McsvreState E₁ E₂ m} (hvv : st.vv = aggSaddleGrad gx gy st.vw)
    {zStar : ZPoint E₁ E₂} (hzStar : zStar ∈ Z) :
    let P := projZ Z hZne hZcomp hZconv
    let μ_step := mcsvreStepMeasure m n hn p hp0 hp1
    let bz := Matrix.agentMean st.vz
    let bw := Matrix.agentMean st.vw
    let bz_prime := Matrix.agentMean (mcsvreZPrime p st)
    let bs := Matrix.agentMean st.vs
    let vz_half := mcsvreZHalf P W p η K st
    let bz_half := Matrix.agentMean vz_half
    ∫ ξ, 2 * η * ⟪Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1), bz_half - zStar⟫_ℝ
        ∂μ_step ≤
      (1 - p) * ‖bz - zStar‖ ^ 2 + p * ‖bw - zStar‖ ^ 2 -
        (∫ ξ, ‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) -
        (1 / 2 : ℝ) *
          (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) -
        (p - 6 * L ^ 2 * η ^ 2) * ‖bz_half - bw‖ ^ 2 +
        6 * L ^ 2 * η ^ 2 / (m : ℝ) *
          (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) +
        2 * (∫ ξ,
          ‖(Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - bz_prime +
              η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)) +
            (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar)‖ *
            ‖mcsvreProjDeltaFull Z hZne hZcomp hZconv gx gy W p η K st ξ.1‖ ∂μ_step) +
        2 * (∫ ξ,
          ‖(bz_half - bz_prime + η • bs) +
            (bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ *
            ‖mcsvreProjDeltaHalf Z hZne hZcomp hZconv W p η K st‖ ∂μ_step) := by
  intro P μ_step bz bw bz_prime bs vz_half bz_half
  have hpt : ∀ ξ : StepSample m n,
      let bz_next := Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)
      let bs_half := Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)
      2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ ≤
        (1 - p) * ‖bz - zStar‖ ^ 2 + p * ‖bw - zStar‖ ^ 2 -
          ‖bz_next - zStar‖ ^ 2 - (1 / 2 : ℝ) * ‖bz_half - bz_next‖ ^ 2 -
          (p - 6 * L ^ 2 * η ^ 2) * ‖bz_half - bw‖ ^ 2 +
          6 * L ^ 2 * η ^ 2 / (m : ℝ) *
            (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) +
          2 * (‖(bz_next - bz_prime + η • bs_half) + (bz_next - zStar)‖ *
            ‖mcsvreProjDeltaFull Z hZne hZcomp hZconv gx gy W p η K st ξ.1‖) +
          2 * (‖(bz_half - bz_prime + η • bs) + (bz_half - bz_next)‖ *
            ‖mcsvreProjDeltaHalf Z hZne hZcomp hZconv W p η K st‖) := fun ξ ↦ by
    intro bz_next bs_half
    have hbz_next_mem : bz_next ∈ Z :=
      mcsvreMeanZNext_mem_projZ hm gx gy W hZne hZcomp hZconv p η K st ξ.1
    have hp_full := proj_perturbation_inner_le hZne hZcomp hZconv bz_prime bs_half bz_next η hzStar
    have hp_half :=
      proj_perturbation_inner_le hZne hZcomp hZconv bz_prime bs bz_half η hbz_next_mem
    dsimp only at hp_full hp_half
    rw [show bz_next - P (bz_prime - η • bs_half) =
        mcsvreProjDeltaFull Z hZne hZcomp hZconv gx gy W p η K st ξ.1 from
        (mcsvreProjDeltaFull_def Z hZne hZcomp hZconv gx gy W p η K st ξ.1).symm] at hp_full
    rw [show bz_half - P (bz_prime - η • bs) =
        mcsvreProjDeltaHalf Z hZne hZcomp hZconv W p η K st from
        (mcsvreProjDeltaHalf_def Z hZne hZcomp hZconv W p η K st).symm] at hp_half
    have hsplit : 2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ =
        2 * ⟪η • bs_half, bz_next - zStar⟫_ℝ +
          2 * ⟪η • bs, bz_half - bz_next⟫_ℝ +
          2 * ⟪η • (bs_half - bs), bz_half - bz_next⟫_ℝ := by
      have hz : bz_half - zStar = (bz_next - zStar) + (bz_half - bz_next) := by abel
      have hs : η • bs_half = η • bs + η • (bs_half - bs) := by rw [smul_sub]; abel
      have h1 : 2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ =
          2 * ⟪η • bs_half, bz_next - zStar⟫_ℝ + 2 * ⟪η • bs_half, bz_half - bz_next⟫_ℝ := by
        rw [hz, inner_add_right, real_inner_smul_left, real_inner_smul_left]; ring
      have h2 : 2 * ⟪η • bs_half, bz_half - bz_next⟫_ℝ =
          2 * ⟪η • bs, bz_half - bz_next⟫_ℝ +
            2 * ⟪η • (bs_half - bs), bz_half - bz_next⟫_ℝ := by
        rw [hs, inner_add_left]; ring
      linarith
    have hbz_prime_eq : bz_prime = (1 - p) • bz + (1 - (1 - p)) • bw := by
      rw [show bz_prime = Matrix.agentMean (mcsvreZPrime p st) from rfl,
        agentMean_mcsvreZPrime, sub_sub_cancel]
    have hin1 : 2 * ⟪bz_prime - bz_next, bz_next - zStar⟫_ℝ =
        (1 - p) * ‖bz - zStar‖ ^ 2 + p * ‖bw - zStar‖ ^ 2 - ‖bz_next - zStar‖ ^ 2 -
          (1 - p) * ‖bz - bz_next‖ ^ 2 - p * ‖bw - bz_next‖ ^ 2 := by
      rw [← inner_neg_neg, neg_sub, neg_sub, hbz_prime_eq,
        convex_combo_norm_sq_split (1 - p) bz bw bz_next zStar, sub_sub_cancel,
        norm_sub_rev bz_next bz, norm_sub_rev bz_next bw]
    have hin2 : 2 * ⟪bz_prime - bz_half, bz_half - bz_next⟫_ℝ =
        (1 - p) * ‖bz - bz_next‖ ^ 2 + p * ‖bw - bz_next‖ ^ 2 - ‖bz_half - bz_next‖ ^ 2 -
          (1 - p) * ‖bz_half - bz‖ ^ 2 - p * ‖bz_half - bw‖ ^ 2 := by
      rw [← inner_neg_neg, neg_sub, neg_sub, hbz_prime_eq,
        convex_combo_norm_sq_split (1 - p) bz bw bz_half bz_next, sub_sub_cancel]
    have hy1 : 2 * ⟪η • (bs_half - bs), bz_half - bz_next⟫_ℝ ≤
        2 * (η ^ 2 * ‖bs_half - bs‖ ^ 2) + (1 / 2 : ℝ) * ‖bz_half - bz_next‖ ^ 2 := by
      have hy := two_inner_le_young (by norm_num : (0 : ℝ) < 2) (η • (bs_half - bs))
        (bz_half - bz_next)
      rw [norm_smul, Real.norm_of_nonneg hη.le, mul_pow] at hy; linarith
    have hbs_le : 2 * (η ^ 2 * ‖bs_half - bs‖ ^ 2) ≤
        6 * L ^ 2 * η ^ 2 * ‖bz_half - bw‖ ^ 2 +
          6 * L ^ 2 * η ^ 2 / (m : ℝ) *
            (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) := by
      have hraw : ‖bs_half - bs‖ ^ 2 ≤
          3 * L ^ 2 * ‖bz_half - bw‖ ^ 2 +
            3 * L ^ 2 / (m : ℝ) *
              (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) :=
        mcsvre_step_sHalf_sub_s_sq_le P hsmooth W p η K hvv ξ.1
      have hm_bs := mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ 2 * η ^ 2)
      linarith [show 2 * η ^ 2 *
          (3 * L ^ 2 * ‖bz_half - bw‖ ^ 2 +
            3 * L ^ 2 / (m : ℝ) *
              (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2)) =
        6 * L ^ 2 * η ^ 2 * ‖bz_half - bw‖ ^ 2 +
          6 * L ^ 2 * η ^ 2 / (m : ℝ) *
            (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) by ring,
        show 2 * (η ^ 2 * ‖bs_half - bs‖ ^ 2) = 2 * η ^ 2 * ‖bs_half - bs‖ ^ 2 by ring]
    have hdrop_z : 0 ≤ (1 - p) * ‖bz_half - bz‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg _)
    linarith [show (p - 6 * L ^ 2 * η ^ 2) * ‖bz_half - bw‖ ^ 2 =
      p * ‖bz_half - bw‖ ^ 2 - 6 * L ^ 2 * η ^ 2 * ‖bz_half - bw‖ ^ 2 by ring]
  refine (integral_mcsvreStepMeasure_mono m n hn p hp0 hp1 hpt).trans_eq ?_
  rw [integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
    integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
    integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
    integral_sub (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
    integral_sub (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
    integral_sub (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
    integral_mcsvreStepMeasure_const, integral_mcsvreStepMeasure_const,
    integral_mcsvreStepMeasure_const, integral_const_mul, integral_const_mul, integral_const_mul]

/-- Constrained `MC-SVRE` mean-iterate recursion (`lem:rel-constrained`, `main.tex:461-476`). -/
theorem lem_rel_constrained [CompleteSpace E₁] [CompleteSpace E₂] [Nontrivial (ZPoint E₁ E₂)]
    {L μ D : ℝ} {X : Set E₁} {Y : Set E₂}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hsc : IsGlobalStronglyConvexConcave μ f)
    (hdom : IsCompactConvexDomain D X Y) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hm : 0 < m) (hn : 0 < n)
    {p η : ℝ} (hp : p = (2 * (n : ℝ))⁻¹) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hη : η = (6 * Real.sqrt n * L)⁻¹) (c₁ : ℝ) (K : ℕ)
    {st : McsvreState E₁ E₂ m} (hvv : st.vv = aggSaddleGrad gx gy st.vw)
    (hvs : Matrix.agentMean st.vs = Matrix.agentMean st.vv)
    {zStar : ZPoint E₁ E₂} (hzStar_mem : zStar ∈ Optimization.prodSetLp X Y)
    (hzStar : IsSaddlePointOn X Y (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2) :
    let Z := Optimization.prodSetLp X Y
    let P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
    let μ_step := mcsvreStepMeasure m n hn p hp0 hp1
    (1 + η * μ / 2 - c₁ * p) *
        (∫ ξ, ‖Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vz - zStar‖ ^ 2 ∂μ_step) +
      c₁ * (∫ ξ, ‖Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vw - zStar‖ ^ 2 ∂μ_step) ≤
      (1 - p) * ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
        (p + c₁ * (1 - p)) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 +
        mcsvreZeta Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
          gx gy W hn p hp0 hp1 L μ η K st zStar := by
  intro Z P μ_step
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hμL : μ ≤ L := hsc.mu_le_L hm hn hsmooth
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hn_pos, _, hsn_pos, hsn_ge1⟩ := nat_cast_pos_and_sqrt hn
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hηL : η * L = (6 * Real.sqrt n)⁻¹ := by rw [hη]; field_simp [hL.ne', hsn_pos.ne']
  have hηL_sq : L ^ 2 * η ^ 2 = (36 * (n : ℝ))⁻¹ := by
    have h1 : (η * L) ^ 2 = ((6 * Real.sqrt n)⁻¹) ^ 2 := congrArg (· ^ 2) hηL
    rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt hn_pos.le] at h1
    linarith [show (6 : ℝ) ^ 2 = 36 by norm_num]
  have hημ_le : η * μ ≤ 1 / 6 := by
    have h1 : η * μ ≤ η * L := mul_le_mul_of_nonneg_left hμL hη_pos.le
    rw [hηL] at h1
    have h6 : (6 : ℝ) ≤ 6 * Real.sqrt n := by linarith
    exact (h1.trans ((inv_le_inv₀ (by positivity) (by norm_num)).mpr h6)).trans_eq (by norm_num)
  set vz_half := mcsvreZHalf P W p η K st
  set bz_half := Matrix.agentMean vz_half
  set bw := Matrix.agentMean st.vw
  set bz := Matrix.agentMean st.vz
  set bz_prime := Matrix.agentMean (mcsvreZPrime p st)
  set bs := Matrix.agentMean st.vs
  have h_up : (∫ ξ, 2 * η * ⟪Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1),
        bz_half - zStar⟫_ℝ ∂μ_step) ≤
      (1 - p) * ‖bz - zStar‖ ^ 2 + p * ‖bw - zStar‖ ^ 2 -
        (∫ ξ, ‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) -
        (1 / 2 : ℝ) *
          (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) -
        (p - 6 * L ^ 2 * η ^ 2) * ‖bz_half - bw‖ ^ 2 +
        6 * L ^ 2 * η ^ 2 / (m : ℝ) *
          (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) +
        2 * (∫ ξ,
          ‖(Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - bz_prime +
              η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)) +
            (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar)‖ *
            ‖mcsvreProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
              hdom.convex_prodSetLp gx gy W p η K st ξ.1‖ ∂μ_step) +
        2 * (∫ ξ,
          ‖(bz_half - bz_prime + η • bs) +
            (bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ *
            ‖mcsvreProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
              hdom.convex_prodSetLp W p η K st‖ ∂μ_step) :=
    mcsvre_constrained_inner_upper hsmooth W hm hn hdom.nonempty_prodSetLp
      hdom.isComplete_prodSetLp hdom.convex_prodSetLp hp0 hp1 hη_pos K hvv hzStar_mem
  -- Lower bound `∫ ξ, 2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ ∂μ_step`
  have h_low : (η * μ / 2) *
        (∫ ξ, ‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) -
      (η * μ) *
        (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) -
      (4 * L * η * (L / μ) / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 ≤
      ∫ ξ, 2 * η * ⟪Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1), bz_half - zStar⟫_ℝ
        ∂μ_step := by
    rw [integral_const_mul, integral_inner_mcsvreStepMeasure_left]
    set es_mean := ∫ ξ, Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1) ∂μ_step
    have hbz_half_mem : bz_half ∈ Z :=
      mcsvreMeanZHalf_mem_projZ hm W hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
        hdom.convex_prodSetLp p η K st
    have hopt : 0 ≤ ⟪globalSaddleGrad gx gy zStar, bz_half - zStar⟫_ℝ :=
      lem_optimal hdom.convex_fst hdom.convex_snd hzStar_mem hzStar hsmooth hbz_half_mem
    have hsm := lem_mm_strongly_monotone hsc hsmooth bz_half zStar
    have hmono : μ * ‖bz_half - zStar‖ ^ 2 ≤ ⟪globalSaddleGrad gx gy bz_half, bz_half - zStar⟫_ℝ :=
      by rw [inner_sub_left] at hsm; linarith
    have hy := two_inner_le_young (by positivity : 0 < 4 / μ)
      (globalSaddleGrad gx gy bz_half - es_mean) (bz_half - zStar)
    rw [show (4 / μ)⁻¹ = μ / 4 by field_simp [hμ.ne'],
      norm_sub_rev (globalSaddleGrad gx gy bz_half) es_mean] at hy
    have hgrad_sq : ‖es_mean - globalSaddleGrad gx gy bz_half‖ ^ 2 ≤
        L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (lem_grad_avg_sHalf P hm hn hsmooth W hp0 hp1 η K hvs) 2
      refine h1.trans_eq ?_
      rw [mul_pow, div_pow, Real.sq_sqrt hm_pos.le]
    have hdet : (η * μ) * ‖bz_half - zStar‖ ^ 2 -
        (4 * L * η * (L / μ) / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 ≤
        2 * η * ⟪es_mean, bz_half - zStar⟫_ℝ := by
      have hsp_in : ⟪es_mean, bz_half - zStar⟫_ℝ =
          ⟪globalSaddleGrad gx gy bz_half, bz_half - zStar⟫_ℝ -
            ⟪globalSaddleGrad gx gy bz_half - es_mean, bz_half - zStar⟫_ℝ := by
        rw [← inner_sub_left, sub_sub_cancel]
      have hm_grad := mul_le_mul_of_nonneg_left hgrad_sq (by positivity : 0 ≤ 4 / μ)
      have hraw : μ * ‖bz_half - zStar‖ ^ 2 -
          (4 / μ) * (L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2) ≤
          2 * ⟪es_mean, bz_half - zStar⟫_ℝ := by
        linarith [mul_nonneg hμ.le (sq_nonneg ‖bz_half - zStar‖)]
      have hm_eta := mul_le_mul_of_nonneg_left hraw hη_pos.le
      have halg : η * ((4 / μ) * (L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2)) =
          (4 * L * η * (L / μ) / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 := by
        ring
      linarith
    have htri_int : (η * μ / 2) *
          (∫ ξ, ‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) -
        (η * μ) *
          (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)‖ ^ 2
            ∂μ_step) ≤
        (η * μ) * ‖bz_half - zStar‖ ^ 2 := by
      have hpt_tri : ∀ ξ : StepSample m n,
          (η * μ / 2) * ‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar‖ ^ 2 -
            (η * μ) * ‖bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)‖ ^ 2 ≤
          (η * μ) * ‖bz_half - zStar‖ ^ 2 := fun ξ ↦ by
        set zn := Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)
        have h2 : ‖zn - zStar‖ ^ 2 ≤
            2 * (‖bz_half - zStar‖ ^ 2 + ‖bz_half - zn‖ ^ 2) := by
          calc ‖zn - zStar‖ ^ 2
              = ‖(bz_half - zStar) + -(bz_half - zn)‖ ^ 2 := by congr 2; abel
            _ ≤ 2 * (‖bz_half - zStar‖ ^ 2 + ‖-(bz_half - zn)‖ ^ 2) :=
                norm_add_two_sq_le _ _
            _ = 2 * (‖bz_half - zStar‖ ^ 2 + ‖bz_half - zn‖ ^ 2) := by rw [norm_neg]
        linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η * μ / 2)]
      have hint_tri := integral_mcsvreStepMeasure_mono m n hn p hp0 hp1 hpt_tri
      rw [integral_sub (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
          (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
        integral_const_mul, integral_const_mul, integral_mcsvreStepMeasure_const] at hint_tri
      exact hint_tri
    linarith
  have hdrop_step : 0 ≤ (1 / 2 - η * μ) *
      (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) :=
    mul_nonneg (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hdrop_bw : 0 ≤ (p - 6 * L ^ 2 * η ^ 2) * ‖bz_half - bw‖ ^ 2 := by
    have hp_gap : 0 ≤ p - 6 * L ^ 2 * η ^ 2 := by
      rw [hp, mul_assoc 6, hηL_sq]
      have h1 : (2 * (n : ℝ))⁻¹ - 6 * (36 * (n : ℝ))⁻¹ = (3 * (n : ℝ))⁻¹ := by
        field_simp [hn_pos.ne']; ring
      rw [h1]; positivity
    exact mul_nonneg hp_gap (sq_nonneg _)
  have hcons_comb : (4 * L * η * (L / μ) / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 +
        6 * L ^ 2 * η ^ 2 / (m : ℝ) *
          (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) ≤
      2 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ) *
        (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) := by
    have hextra : 0 ≤ (4 * L * η * (L / μ) / (m : ℝ)) * ‖st.vw - replicateLp bw‖ ^ 2 := by
      positivity
    have hid : (4 * L * η * (L / μ) / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 +
          6 * L ^ 2 * η ^ 2 / (m : ℝ) *
            (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) +
          (4 * L * η * (L / μ) / (m : ℝ)) * ‖st.vw - replicateLp bw‖ ^ 2 =
        2 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ) *
          (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) := by
      field_simp [hm_pos.ne', hμ.ne']; ring
    linarith
  have hw_rec : (∫ ξ, ‖Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vw - zStar‖ ^ 2
        ∂μ_step) =
      p * (∫ ξ, ‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) +
        (1 - p) * ‖bw - zStar‖ ^ 2 :=
    mcsvre_step_w_dist_sq P gx gy W hn hp0 hp1 η K st zStar
  have hvz_step : (∫ ξ, ‖Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vz - zStar‖ ^ 2
        ∂μ_step) =
      ∫ ξ, ‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step := by
    simp_rw [mcsvreStep_vz]
  have hzeta_eq : mcsvreZeta Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
        hdom.convex_prodSetLp gx gy W hn p hp0 hp1 L μ η K st zStar =
      2 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ) *
          (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) +
        2 * (∫ ξ,
          ‖(Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - bz_prime +
              η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)) +
            (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar)‖ *
            ‖mcsvreProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
              hdom.convex_prodSetLp gx gy W p η K st ξ.1‖ ∂μ_step) +
        2 * (∫ ξ,
          ‖(bz_half - bz_prime + η • bs) +
            (bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ *
            ‖mcsvreProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
              hdom.convex_prodSetLp W p η K st‖ ∂μ_step) :=
    mcsvreZeta_def Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
      gx gy W hn p hp0 hp1 L μ η K st zStar
  rw [hvz_step, hw_rec, hzeta_eq]
  generalize
    (∫ ξ, ‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) = I_zn
    at h_up h_low ⊢
  generalize
    (∫ ξ, 2 * η * ⟪Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1), bz_half - zStar⟫_ℝ
      ∂μ_step) = I_in at h_up h_low
  generalize
    (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) =
      I_step at h_up h_low hdrop_step
  generalize
    (∫ ξ, ‖(Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - bz_prime +
          η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)) +
        (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar)‖ *
        ‖mcsvreProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp gx gy W p η K st ξ.1‖ ∂μ_step) = I_p1 at h_up ⊢
  generalize
    (∫ ξ, ‖(bz_half - bz_prime + η • bs) +
        (bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ *
        ‖mcsvreProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp W p η K st‖ ∂μ_step) = I_p2 at h_up ⊢
  linarith [show (1 + η * μ / 2 - c₁ * p) * I_zn + c₁ * (p * I_zn + (1 - p) * ‖bw - zStar‖ ^ 2) =
      (1 + η * μ / 2) * I_zn + c₁ * (1 - p) * ‖bw - zStar‖ ^ 2 by ring,
    show ‖Matrix.agentMean st.vz - zStar‖ ^ 2 = ‖bz - zStar‖ ^ 2 from rfl,
    show ‖Matrix.agentMean st.vw - zStar‖ ^ 2 = ‖bw - zStar‖ ^ 2 from rfl]

end RelConstrained

/-! ### 3. Erratum Counterexample, Repaired `lem:constrained-err`, and `lem:zeta` -/

section ConstrainedErrAndZeta

/-- Counterexample to the literal unscaled initialization condition `‖vs_0 - 1 bs_0‖ ≤ δ'` in
Lemma C.4 (`lem:constrained-err`, `appendix.tex:869-876`): with `m = 2, n = 1, L = 1 / 12` so
`η = (6 * √1 * L)⁻¹ = 2 > 1`, `X = Y = [-1, 1]`, `D = √8`, `δ' = √2`, `K₀ = 0`, and `z₀ = 0`, the
initial state `st₀ = mcsvreInit gx gy W 0 0` satisfies `‖st₀.vs - replicateLp (agentMean st₀.vs)‖
≤ δ'`, whereas `‖st₀.vs - replicateLp (agentMean st₀.vs)‖ ≤ δ' / η` fails at `t = 0`. -/
theorem erratum_lem_constrained_err_init_counterexample :
    let f : Fin 2 → Fin 1 → ℝ → ℝ → ℝ := fun i _ x y ↦
      (1 / 12 : ℝ) * quadSaddle x y + (if i = 0 then x else -x)
    let gx : Fin 2 → Fin 1 → ℝ → ℝ → ℝ := fun i _ x _ ↦
      (1 / 12 : ℝ) * x + (if i = 0 then 1 else -1)
    let gy : Fin 2 → Fin 1 → ℝ → ℝ → ℝ := fun _ _ _ y ↦ -(1 / 12 : ℝ) * y
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 4 / 5 else 1 / 5
    let X : Set ℝ := Set.Icc (-1) 1
    let Y : Set ℝ := Set.Icc (-1) 1
    let L : ℝ := 1 / 12
    let η : ℝ := (6 * Real.sqrt (1 : ℕ) * L)⁻¹
    let δ' : ℝ := Real.sqrt 2
    let st₀ := mcsvreInit gx gy W 0 (0 : ZPoint ℝ ℝ)
    IsComponentSmooth L f gx gy ∧
      IsCompactConvexDomain (Real.sqrt 8) X Y ∧
      Matrix.IsGossipMixing W ∧
      0 < δ' ∧
      ‖st₀.vs - replicateLp (Matrix.agentMean st₀.vs)‖ ≤ δ' ∧
      ¬ (‖st₀.vs - replicateLp (Matrix.agentMean st₀.vs)‖ ≤ δ' / η) := by
  intro f gx gy W X Y L η δ' st₀
  obtain ⟨hsmooth, hdom, hgm, hδ', hK⟩ := erratum_lem_eg_err_init_counterexample
  let P := projZ (Optimization.prodSetLp X Y) hdom.nonempty_prodSetLp
    hdom.isComplete_prodSetLp hdom.convex_prodSetLp
  have hvs_eq : st₀.vs = mcegS P gx gy W (6 * L)⁻¹ 0 0 0 0 := by
    rw [mcsvreInit_vs, mcegS_zero]
  have hmean_eq : Matrix.agentMean st₀.vs = mcegMeanS P gx gy W (6 * L)⁻¹ 0 0 0 0 := by
    rw [mcegMeanS_def, hvs_eq]
  have heta_eq : η = (6 * L)⁻¹ := by simp [η]
  rw [hmean_eq, hvs_eq, heta_eq]
  exact ⟨hsmooth, hdom, hgm, hδ', (hK 0).1, (hK 0).2⟩

section TrajectoryBounds

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Repaired uniform consensus invariant along every trajectory `ω : Fin t → StepSample m n` of
constrained `MC-SVRE` (`lem:constrained-err`, `appendix.tex:869-927`): under
`η * ‖vs_0 - replicateLp bs_0‖ ≤ δ'` and `fastMixBound W K ≤ ρ ≤ δ' / (8 * (√m * D + δ'))`, every
rollout state `st = mcsvreRun P gx gy W p η K₀ K z₀ t ω` satisfies both the paper's uniform bounds
(`ez_t ≤ δ'`, `ez_{t+1/2} ≤ δ'`, `ew_t ≤ δ'`, `es_t ≤ δ' / η`, `es_{t+1/2} ≤ δ' / η`) and the
sharp half-budget/diameter bounds used in `lem_zeta`. -/
theorem lem_constrained_err {L D δ' : ℝ} {X : Set E₁} {Y : Set E₂}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hdom : IsCompactConvexDomain D X Y)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    (hm : 0 < m) (hn : 0 < n) {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hη : η = (6 * Real.sqrt n * L)⁻¹) (K₀ K : ℕ) {ρ : ℝ} (hρ : fastMixBound W K ≤ ρ)
    (hδ' : 0 < δ') (hρ_small : ρ ≤ δ' / (8 * (Real.sqrt m * D + δ')))
    {z₀ : ZPoint E₁ E₂} (hz₀ : z₀ ∈ Optimization.prodSetLp X Y)
    (hs₀ : η * ‖(mcsvreInit gx gy W K₀ z₀).vs -
        replicateLp (Matrix.agentMean (mcsvreInit gx gy W K₀ z₀).vs)‖ ≤ δ')
    (t : ℕ) (ω : Fin t → StepSample m n) :
    let Z := Optimization.prodSetLp X Y
    let P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
    let st := mcsvreRun P gx gy W p η K₀ K z₀ t ω
    let vz_half := mcsvreZHalf P W p η K st
    ‖st.vz - replicateLp (Matrix.agentMean st.vz)‖ ≤ δ' ∧
      ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ ≤ δ' ∧
      ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ≤ δ' ∧
      ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ ≤ δ' / η ∧
      (∀ j, ‖mcsvreSHalf P gx gy W p η K st j -
          replicateLp (Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j))‖ ≤ δ' / η) ∧
      (1 - p) * ‖st.vz - replicateLp (Matrix.agentMean st.vz)‖ +
          p * ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ +
          η * ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ ≤ δ' ∧
      (∀ j, (1 - p) * ‖st.vz - replicateLp (Matrix.agentMean st.vz)‖ +
          p * ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ +
          η * ‖mcsvreSHalf P gx gy W p η K st j -
            replicateLp (Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j))‖ ≤ δ') ∧
      ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ ≤ (1 / 2 : ℝ) * (Real.sqrt m * D) ∧
      ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ≤ (1 / 2 : ℝ) * (Real.sqrt m * D) := by
  intro Z P st vz_half
  have hL : 0 < L := hsmooth.pos
  obtain ⟨_, _, hsn_pos, hsn_ge1⟩ := nat_cast_pos_and_sqrt hn
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hηL_le : η * L ≤ 1 / 6 := by
    have h1 : η * L = (6 * Real.sqrt n)⁻¹ := by rw [hη]; field_simp [hL.ne', hsn_pos.ne']
    rw [h1, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  have hd0 : 0 ≤ Real.sqrt m * D := mul_nonneg (Real.sqrt_nonneg _) hdom.nonneg
  have hden_pos : 0 < 8 * (Real.sqrt m * D + δ') := by linarith
  have hρ_eighth : ρ ≤ 1 / 8 := by
    refine hρ_small.trans ?_
    rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
  have hρ_half : ρ ≤ 1 / 2 := hρ_eighth.trans (by norm_num)
  -- Helper deriving midpoint bounds from outer state bounds
  have hmid : ∀ (k : ℕ) (hist : Fin k → StepSample m n),
      let sk := mcsvreRun P gx gy W p η K₀ K z₀ k hist
      ‖sk.vz - replicateLp (Matrix.agentMean sk.vz)‖ ≤ δ' / 2 →
      ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖ ≤ δ' / 2 →
      ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖ ≤ (1 / 2 : ℝ) * (Real.sqrt m * D) →
      (1 - p) * ‖sk.vz - replicateLp (Matrix.agentMean sk.vz)‖ +
        p * ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖ +
        η * ‖sk.vs - replicateLp (Matrix.agentMean sk.vs)‖ ≤ δ' →
      let zh := mcsvreZHalf P W p η K sk
      ‖zh - replicateLp (Matrix.agentMean zh)‖ ≤ δ' / 2 ∧
        ‖zh - replicateLp (Matrix.agentMean zh)‖ ≤ (1 / 2 : ℝ) * (Real.sqrt m * D) ∧
        ∀ j, η * ‖mcsvreSHalf P gx gy W p η K sk j -
            replicateLp (Matrix.agentMean (mcsvreSHalf P gx gy W p η K sk j))‖ ≤ δ' / 2 := by
    intro k hist sk hez hew hew_d hsum zh
    let u_half := mcsvreZPrime p sk - η • sk.vs
    have hu_half : ‖u_half - replicateLp (Matrix.agentMean u_half)‖ ≤ δ' := by
      have hsp : u_half - replicateLp (Matrix.agentMean u_half) =
          (mcsvreZPrime p sk - replicateLp (Matrix.agentMean (mcsvreZPrime p sk))) -
            η • (sk.vs - replicateLp (Matrix.agentMean sk.vs)) := by
        simp only [u_half, agentMean_sub, agentMean_smul, replicateLp_sub, replicateLp_smul]
        module
      rw [hsp]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      linarith [lem_zpzw hp0 hp1 sk]
    have hb_half := norm_fastMix_projAgg_sub_le hm hdom W K hρ u_half
    have hzh_eq : zh - replicateLp (Matrix.agentMean zh) =
        fastMix W K (projAgg Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp u_half) -
        replicateLp (Matrix.agentMean (projAgg Z hdom.nonempty_prodSetLp
          hdom.isComplete_prodSetLp hdom.convex_prodSetLp u_half)) := by
      rw [show zh = mcsvreZHalf P W p η K sk from rfl, mcsvreZHalf_projZ_eq, agentMean_fastMix]
    have hez_half : ‖zh - replicateLp (Matrix.agentMean zh)‖ ≤ δ' / 2 := by
      rw [hzh_eq]
      calc _ ≤ 2 * ρ * ‖u_half - replicateLp (Matrix.agentMean u_half)‖ := hb_half.1
        _ ≤ (2 * (1 / 8)) * δ' := by
            rw [mul_assoc]
            exact (mul_le_mul_of_nonneg_left
              (mul_le_mul hρ_eighth hu_half (norm_nonneg _) (by norm_num))
              zero_le_two).trans_eq (by ring)
        _ ≤ δ' / 2 := by linarith
    have hez_half_d : ‖zh - replicateLp (Matrix.agentMean zh)‖ ≤
        (1 / 2 : ℝ) * (Real.sqrt m * D) := by
      rw [hzh_eq]
      exact hb_half.2.trans (mul_le_mul_of_nonneg_right hρ_half hd0)
    have hmem := mcsvreRun_mean_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
      hdom.isComplete_prodSetLp hdom.convex_prodSetLp hp0 hp1 η K₀ K hz₀ k hist
    have hd_hw : ‖Matrix.agentMean zh - Matrix.agentMean sk.vw‖ ≤ D :=
      hdom.prod_diam_le hmem.2.2.2.1 hmem.2.1
    have hes_le : η * ‖sk.vs - replicateLp (Matrix.agentMean sk.vs)‖ ≤ δ' := by
      have h1 : 0 ≤ (1 - p) * ‖sk.vz - replicateLp (Matrix.agentMean sk.vz)‖ :=
        mul_nonneg (sub_nonneg.mpr hp1) (norm_nonneg _)
      have h2 : 0 ≤ p * ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖ :=
        mul_nonneg hp0 (norm_nonneg _)
      linarith
    have hvv_k := mcsvreRun_vv_eq P gx gy W p η K₀ K z₀ k hist
    refine ⟨hez_half, hez_half_d, fun j ↦ ?_⟩
    have hsh_raw := mul_le_mul_of_nonneg_left (lem_errs12 P hsmooth W p η hρ hvv_k j) hη_pos.le
    have hlin : η * (ρ * (‖sk.vs - replicateLp (Matrix.agentMean sk.vs)‖ +
          L * ‖zh - replicateLp (Matrix.agentMean zh)‖ +
          L * Real.sqrt m * ‖Matrix.agentMean zh - Matrix.agentMean sk.vw‖ +
          L * ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖)) =
        ρ * (η * ‖sk.vs - replicateLp (Matrix.agentMean sk.vs)‖ +
          (η * L) * (‖zh - replicateLp (Matrix.agentMean zh)‖ +
            Real.sqrt m * ‖Matrix.agentMean zh - Matrix.agentMean sk.vw‖ +
            ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖)) := by ring
    rw [hlin] at hsh_raw
    have hd_sum : ‖zh - replicateLp (Matrix.agentMean zh)‖ +
        Real.sqrt m * ‖Matrix.agentMean zh - Matrix.agentMean sk.vw‖ +
        ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖ ≤ 2 * (Real.sqrt m * D) := by
      linarith [mul_le_mul_of_nonneg_left hd_hw (Real.sqrt_nonneg m)]
    have hinner : η * ‖sk.vs - replicateLp (Matrix.agentMean sk.vs)‖ +
        (η * L) * (‖zh - replicateLp (Matrix.agentMean zh)‖ +
          Real.sqrt m * ‖Matrix.agentMean zh - Matrix.agentMean sk.vw‖ +
          ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖) ≤
        4 * (Real.sqrt m * D + δ') := by
      have hm_etaL := mul_le_mul hηL_le hd_sum (by positivity) (by norm_num)
      linarith
    have hm_rho := (mul_le_mul_of_nonneg_left hinner hρ0).trans
      (mul_le_mul_of_nonneg_right hρ_small (by linarith))
    have hcancel : δ' / (8 * (Real.sqrt m * D + δ')) * (4 * (Real.sqrt m * D + δ')) = δ' / 2 := by
      field_simp [hden_pos.ne']; ring
    linarith
  -- Outer induction on `k`
  have hstate : ∀ (k : ℕ) (hist : Fin k → StepSample m n),
      let sk := mcsvreRun P gx gy W p η K₀ K z₀ k hist
      ‖sk.vz - replicateLp (Matrix.agentMean sk.vz)‖ ≤ δ' / 2 ∧
        ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖ ≤ δ' / 2 ∧
        ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖ ≤ (1 / 2 : ℝ) * (Real.sqrt m * D) ∧
        (1 - p) * ‖sk.vz - replicateLp (Matrix.agentMean sk.vz)‖ +
          p * ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖ +
          η * ‖sk.vs - replicateLp (Matrix.agentMean sk.vs)‖ ≤ δ' := by
    intro k
    induction k with
    | zero =>
      intro hist
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      simp only [mcsvreRun_zero, mcsvreInit_vz, mcsvreInit_vw, agentMean_replicateLp,
        sub_self, norm_zero, mul_zero, add_zero, zero_add]
      exact ⟨by linarith, by linarith, by positivity, hs₀⟩
    | succ k ih =>
      intro hist
      obtain ⟨hez, hew, hew_d, hsum⟩ := ih (Fin.init hist)
      obtain ⟨_, _, hes_half⟩ := hmid k (Fin.init hist) hez hew hew_d hsum
      set sk := mcsvreRun P gx gy W p η K₀ K z₀ k (Fin.init hist)
      set ξ := hist (Fin.last k)
      have hcomb_half : (1 - p) * ‖sk.vz - replicateLp (Matrix.agentMean sk.vz)‖ +
          p * ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖ +
          η * ‖mcsvreSHalf P gx gy W p η K sk ξ.1 -
            replicateLp (Matrix.agentMean (mcsvreSHalf P gx gy W p η K sk ξ.1))‖ ≤ δ' := by
        have h1 := mul_le_mul_of_nonneg_left hez (sub_nonneg.mpr hp1)
        have h2 := mul_le_mul_of_nonneg_left hew hp0
        linarith [hes_half ξ.1]
      let u_full := mcsvreZPrime p sk - η • mcsvreSHalf P gx gy W p η K sk ξ.1
      have hu_full : ‖u_full - replicateLp (Matrix.agentMean u_full)‖ ≤ δ' := by
        have hsp : u_full - replicateLp (Matrix.agentMean u_full) =
            (mcsvreZPrime p sk - replicateLp (Matrix.agentMean (mcsvreZPrime p sk))) -
              η • (mcsvreSHalf P gx gy W p η K sk ξ.1 -
                replicateLp (Matrix.agentMean (mcsvreSHalf P gx gy W p η K sk ξ.1))) := by
          simp only [u_full, agentMean_sub, agentMean_smul, replicateLp_sub, replicateLp_smul]
          module
        rw [hsp]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
        linarith [lem_zpzw hp0 hp1 sk]
      have hb_full := norm_fastMix_projAgg_sub_le hm hdom W K hρ u_full
      have hzn_eq : mcsvreZNext P gx gy W p η K sk ξ.1 -
          replicateLp (Matrix.agentMean (mcsvreZNext P gx gy W p η K sk ξ.1)) =
          fastMix W K (projAgg Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
            hdom.convex_prodSetLp u_full) -
          replicateLp (Matrix.agentMean (projAgg Z hdom.nonempty_prodSetLp
            hdom.isComplete_prodSetLp hdom.convex_prodSetLp u_full)) := by
        rw [mcsvreZNext_projZ_eq, agentMean_fastMix]
      have hez_next : ‖mcsvreZNext P gx gy W p η K sk ξ.1 -
          replicateLp (Matrix.agentMean (mcsvreZNext P gx gy W p η K sk ξ.1))‖ ≤ δ' / 2 := by
        rw [hzn_eq]
        calc _ ≤ 2 * ρ * ‖u_full - replicateLp (Matrix.agentMean u_full)‖ := hb_full.1
          _ ≤ (2 * (1 / 8)) * δ' := by
              rw [mul_assoc]
              exact (mul_le_mul_of_nonneg_left
                (mul_le_mul hρ_eighth hu_full (norm_nonneg _) (by norm_num))
                zero_le_two).trans_eq (by ring)
          _ ≤ δ' / 2 := by linarith
      have hez_next_d : ‖mcsvreZNext P gx gy W p η K sk ξ.1 -
          replicateLp (Matrix.agentMean (mcsvreZNext P gx gy W p η K sk ξ.1))‖ ≤
          (1 / 2 : ℝ) * (Real.sqrt m * D) := by
        rw [hzn_eq]
        exact hb_full.2.trans (mul_le_mul_of_nonneg_right hρ_half hd0)
      have hew_next : ‖(mcsvreStep P gx gy W p η K sk ξ).vw -
          replicateLp (Matrix.agentMean (mcsvreStep P gx gy W p η K sk ξ).vw)‖ ≤ δ' / 2 ∧
        ‖(mcsvreStep P gx gy W p η K sk ξ).vw -
          replicateLp (Matrix.agentMean (mcsvreStep P gx gy W p η K sk ξ).vw)‖ ≤
          (1 / 2 : ℝ) * (Real.sqrt m * D) := by
        rw [mcsvreStep_vw]
        split_ifs
        · exact ⟨hez_next, hez_next_d⟩
        · exact ⟨hew, hew_d⟩
      have hes_le : η * ‖sk.vs - replicateLp (Matrix.agentMean sk.vs)‖ ≤ δ' := by
        have h1 : 0 ≤ (1 - p) * ‖sk.vz - replicateLp (Matrix.agentMean sk.vz)‖ :=
          mul_nonneg (sub_nonneg.mpr hp1) (norm_nonneg _)
        have h2 : 0 ≤ p * ‖sk.vw - replicateLp (Matrix.agentMean sk.vw)‖ :=
          mul_nonneg hp0 (norm_nonneg _)
        linarith
      have hvv_k := mcsvreRun_vv_eq P gx gy W p η K₀ K z₀ k (Fin.init hist)
      have hes_next : η * ‖(mcsvreStep P gx gy W p η K sk ξ).vs -
          replicateLp (Matrix.agentMean (mcsvreStep P gx gy W p η K sk ξ).vs)‖ ≤ δ' / 2 := by
        rcases ξ with ⟨j, b⟩
        cases b with
        | false =>
          have hf := mul_le_mul_of_nonneg_left
            (mcsvre_step_vs_err_false P gx gy W p η hρ hvv_k j) hη_pos.le
          have hlin : η * (ρ * ‖sk.vs - replicateLp (Matrix.agentMean sk.vs)‖) =
              ρ * (η * ‖sk.vs - replicateLp (Matrix.agentMean sk.vs)‖) := by ring
          rw [hlin] at hf
          have hm_false := mul_le_mul hρ_eighth hes_le (by positivity) (by norm_num)
          linarith
        | true =>
          have ht := mul_le_mul_of_nonneg_left
            (mcsvre_step_vs_err_true P hsmooth W p η hρ hvv_k j) hη_pos.le
          let zn := mcsvreZNext P gx gy W p η K sk j
          have hmem := mcsvreRun_mean_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
            hdom.isComplete_prodSetLp hdom.convex_prodSetLp hp0 hp1 η K₀ K hz₀ k (Fin.init hist)
          have hd_nw : ‖Matrix.agentMean zn - Matrix.agentMean sk.vw‖ ≤ D :=
            hdom.prod_diam_le (hmem.2.2.2.2 j) hmem.2.1
          have hvz_tri : ‖zn - sk.vw‖ ≤ 2 * (Real.sqrt m * D) := by
            have hsp : zn - sk.vw =
                (zn - replicateLp (Matrix.agentMean zn)) +
                  (replicateLp (Matrix.agentMean zn - Matrix.agentMean sk.vw) +
                    (replicateLp (Matrix.agentMean sk.vw) - sk.vw)) := by
              rw [replicateLp_sub]; abel
            have h1 : ‖zn - sk.vw‖ ≤ ‖zn - replicateLp (Matrix.agentMean zn)‖ +
                ‖replicateLp (Matrix.agentMean zn - Matrix.agentMean sk.vw) +
                  (replicateLp (Matrix.agentMean sk.vw) - sk.vw)‖ := by
              rw [hsp]; exact norm_add_le _ _
            have h2 := norm_add_le (replicateLp (Matrix.agentMean zn - Matrix.agentMean sk.vw))
              (replicateLp (Matrix.agentMean sk.vw) - sk.vw)
            rw [norm_replicateLp, Fintype.card_fin,
              norm_sub_rev (replicateLp (Matrix.agentMean sk.vw)) sk.vw] at h2
            linarith [mul_le_mul_of_nonneg_left hd_nw (Real.sqrt_nonneg m)]
          have hlin : η * (ρ * (‖sk.vs - replicateLp (Matrix.agentMean sk.vs)‖ +
                L * ‖zn - sk.vw‖)) =
              ρ * (η * ‖sk.vs - replicateLp (Matrix.agentMean sk.vs)‖ +
                (η * L) * ‖zn - sk.vw‖) := by ring
          rw [hlin] at ht
          have hinner : η * ‖sk.vs - replicateLp (Matrix.agentMean sk.vs)‖ +
              (η * L) * ‖zn - sk.vw‖ ≤ 4 * (Real.sqrt m * D + δ') := by
            have hm_etaL := mul_le_mul hηL_le hvz_tri (norm_nonneg _) (by norm_num)
            linarith
          have hm_rho := (mul_le_mul_of_nonneg_left hinner hρ0).trans
            (mul_le_mul_of_nonneg_right hρ_small (by linarith))
          have hcancel : δ' / (8 * (Real.sqrt m * D + δ')) * (4 * (Real.sqrt m * D + δ')) =
              δ' / 2 := by field_simp [hden_pos.ne']; ring
          linarith
      simp only [mcsvreRun_succ]
      rw [mcsvreStep_vz]
      refine ⟨hez_next, hew_next.1, hew_next.2, ?_⟩
      have h1 := mul_le_mul_of_nonneg_left hez_next (sub_nonneg.mpr hp1)
      have h2 := mul_le_mul_of_nonneg_left hew_next.1 hp0
      linarith
  obtain ⟨hez_t, hew_t, hew_d, hsum_t⟩ := hstate t ω
  obtain ⟨hez_half, hez_half_d, hes_half⟩ := hmid t ω hez_t hew_t hew_d hsum_t
  have hes_le : η * ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ ≤ δ' := by
    have h1 : 0 ≤ (1 - p) * ‖st.vz - replicateLp (Matrix.agentMean st.vz)‖ :=
      mul_nonneg (sub_nonneg.mpr hp1) (norm_nonneg _)
    have h2 : 0 ≤ p * ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ :=
      mul_nonneg hp0 (norm_nonneg _)
    linarith
  refine ⟨by linarith, by linarith, by linarith,
    (le_div_iff₀' hη_pos).mpr hes_le,
    fun j ↦ (le_div_iff₀' hη_pos).mpr ((hes_half j).trans (by linarith)),
    hsum_t, fun j ↦ ?_, hez_half_d, hew_d⟩
  have h1 := mul_le_mul_of_nonneg_left hez_t (sub_nonneg.mpr hp1)
  have h2 := mul_le_mul_of_nonneg_left hew_t hp0
  linarith [hes_half j]

/-- Shared projection-perturbation bound (`6 * (mcsvreC1 + mcsvreCHalf) * δ' / √m`), independent of
convexity, used by both `lem_zeta` (SCSC) and `thm_cc_constrained` (CC). -/
theorem mcsvre_proj_perturbation_bound {L D δ' : ℝ} {X : Set E₁} {Y : Set E₂}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hdom : IsCompactConvexDomain D X Y)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    (hm : 0 < m) (hn : 0 < n) {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hη : η = (6 * Real.sqrt n * L)⁻¹) (K₀ K : ℕ) {ρ : ℝ} (hρ : fastMixBound W K ≤ ρ)
    (hδ' : 0 < δ') (hρ_small : ρ ≤ δ' / (8 * (Real.sqrt m * D + δ')))
    {z₀ zStar : ZPoint E₁ E₂} (hz₀ : z₀ ∈ Optimization.prodSetLp X Y)
    (hzStar_mem : zStar ∈ Optimization.prodSetLp X Y)
    (hs₀ : η * ‖(mcsvreInit gx gy W K₀ z₀).vs -
        replicateLp (Matrix.agentMean (mcsvreInit gx gy W K₀ z₀).vs)‖ ≤ δ')
    (t : ℕ) (ω : Fin t → StepSample m n) :
    let Z := Optimization.prodSetLp X Y
    let P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
    let μ_step := mcsvreStepMeasure m n hn p hp0 hp1
    let st := mcsvreRun P gx gy W p η K₀ K z₀ t ω
    let bz_half := Matrix.agentMean (mcsvreZHalf P W p η K st)
    let bz_prime := Matrix.agentMean (mcsvreZPrime p st)
    let bs := Matrix.agentMean st.vs
    2 * (∫ ξ,
        ‖(Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - bz_prime +
            η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)) +
          (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar)‖ *
          ‖mcsvreProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
            hdom.convex_prodSetLp gx gy W p η K st ξ.1‖ ∂μ_step) +
      2 * (∫ ξ,
        ‖(bz_half - bz_prime + η • bs) +
          (bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ *
          ‖mcsvreProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
            hdom.convex_prodSetLp W p η K st‖ ∂μ_step) ≤
      6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' / Real.sqrt m := by
  intro Z P μ_step st bz_half bz_prime bs
  have hL : 0 < L := hsmooth.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hη_pos : 0 < η := by rw [hη]; positivity
  obtain ⟨_, _, _, _, _, hsum_t, hsum_half, hez_half_d, hew_d⟩ :=
    lem_constrained_err hsmooth hdom W hm hn hp0 hp1 hη K₀ K hρ hδ' hρ_small hz₀ hs₀ t ω
  have hmem := mcsvreRun_mean_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
    hdom.isComplete_prodSetLp hdom.convex_prodSetLp hp0 hp1 η K₀ K hz₀ t ω
  -- 1) Bound `‖Δ_t‖ ≤ δ' / √m` and `‖Δ_{t+1/2}(j)‖ ≤ δ' / √m`
  have hΔ_half : ‖mcsvreProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
      hdom.convex_prodSetLp W p η K st‖ ≤ δ' / Real.sqrt m := by
    let u := mcsvreZPrime p st - η • st.vs
    have heq : mcsvreProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
        hdom.convex_prodSetLp W p η K st =
        Matrix.agentMean (projAgg Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp u) - P (Matrix.agentMean u) := by
      rw [mcsvreProjDeltaHalf_def]
      dsimp only
      rw [mcsvreZHalf_projZ_eq, agentMean_fastMix, agentMean_sub, agentMean_smul]
    rw [heq, norm_sub_rev]
    have hp := lem_proj_dc_mean hm hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
      hdom.convex_prodSetLp u
    have hu_le : ‖u - replicateLp (Matrix.agentMean u)‖ ≤ δ' := by
      have hsp : u - replicateLp (Matrix.agentMean u) =
          (mcsvreZPrime p st - replicateLp (Matrix.agentMean (mcsvreZPrime p st))) -
            η • (st.vs - replicateLp (Matrix.agentMean st.vs)) := by
        simp only [u, agentMean_sub, agentMean_smul, replicateLp_sub, replicateLp_smul]
        module
      rw [hsp]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      linarith [lem_zpzw hp0 hp1 st]
    exact hp.trans ((mul_le_mul_of_nonneg_left hu_le (by positivity)).trans_eq
      (div_eq_inv_mul _ _).symm)
  have hΔ_full : ∀ j, ‖mcsvreProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
      hdom.convex_prodSetLp gx gy W p η K st j‖ ≤ δ' / Real.sqrt m := fun j ↦ by
    let u := mcsvreZPrime p st - η • mcsvreSHalf P gx gy W p η K st j
    have heq : mcsvreProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
        hdom.convex_prodSetLp gx gy W p η K st j =
        Matrix.agentMean (projAgg Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp u) - P (Matrix.agentMean u) := by
      rw [mcsvreProjDeltaFull_def]
      dsimp only
      rw [mcsvreZNext_projZ_eq, agentMean_fastMix, agentMean_sub, agentMean_smul]
    rw [heq, norm_sub_rev]
    have hp := lem_proj_dc_mean hm hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
      hdom.convex_prodSetLp u
    have hu_le : ‖u - replicateLp (Matrix.agentMean u)‖ ≤ δ' := by
      have hsp : u - replicateLp (Matrix.agentMean u) =
          (mcsvreZPrime p st - replicateLp (Matrix.agentMean (mcsvreZPrime p st))) -
            η • (mcsvreSHalf P gx gy W p η K st j -
              replicateLp (Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j))) := by
        simp only [u, agentMean_sub, agentMean_smul, replicateLp_sub, replicateLp_smul]
        module
      rw [hsp]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      linarith [lem_zpzw hp0 hp1 st, hsum_half j]
    exact hp.trans ((mul_le_mul_of_nonneg_left hu_le (by positivity)).trans_eq
      (div_eq_inv_mul _ _).symm)
  -- 2) Bound `‖st.vw - replicateLp zStar‖^2 ≤ 2 * m * D^2` and `‖bs‖`
  have hvw_star_sq : ‖st.vw - replicateLp zStar‖ ^ 2 ≤ 2 * (m : ℝ) * D ^ 2 := by
    rw [norm_sub_replicateLp_sq_eq, Fintype.card_fin]
    have h1 : ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2 ≤ (m : ℝ) * D ^ 2 := by
      have hd_le : ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ≤ Real.sqrt m * D :=
        hew_d.trans (by linarith [mul_nonneg (Real.sqrt_nonneg m) hdom.nonneg])
      refine (pow_le_pow_left₀ (norm_nonneg _) hd_le 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt hm_pos.le]
    have h2 : ‖Matrix.agentMean st.vw - zStar‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdom.prod_diam_le hmem.2.1 hzStar_mem) 2
    have hm2 := mul_le_mul_of_nonneg_left h2 hm_pos.le
    linarith
  have hbs_norm : η * ‖bs‖ ≤
      2 * (6 * Real.sqrt n * L)⁻¹ *
        Real.sqrt (2 * L ^ 2 * D ^ 2 +
          2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by
    have hbs_eq : bs = Matrix.agentMean (aggSaddleGrad gx gy st.vw) :=
      lem_stst12_s P gx gy W p η K₀ K z₀ t ω
    have hg_sq : ‖Matrix.agentMean (aggSaddleGrad gx gy st.vw)‖ ^ 2 ≤
        4 * (2 * L ^ 2 * D ^ 2 +
          2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by
      rw [Matrix.agentMean_def, Fintype.card_fin]
      refine (lem_norm _).trans ?_
      have hterm : ∀ i : Fin m, ‖aggSaddleGrad gx gy st.vw i‖ ^ 2 ≤
          2 * (L ^ 2 * ‖st.vw i - zStar‖ ^ 2 + ‖localSaddleGrad gx gy i zStar‖ ^ 2) := fun i ↦ by
        rw [aggSaddleGrad_apply]
        have h2 : ‖localSaddleGrad gx gy i (st.vw i)‖ ^ 2 ≤
            2 * (‖localSaddleGrad gx gy i (st.vw i) - localSaddleGrad gx gy i zStar‖ ^ 2 +
              ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by
          calc ‖localSaddleGrad gx gy i (st.vw i)‖ ^ 2
              = ‖(localSaddleGrad gx gy i (st.vw i) - localSaddleGrad gx gy i zStar) +
                  localSaddleGrad gx gy i zStar‖ ^ 2 := by congr 2; abel
            _ ≤ _ := norm_add_two_sq_le _ _
        have hlip := pow_le_pow_left₀ (norm_nonneg _)
          (hsmooth.localSaddleGrad_lipschitz i (st.vw i) zStar) 2
        rw [mul_pow] at hlip; linarith
      have hsum := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i)
        (inv_nonneg.mpr hm_pos.le)
      have hsum_eq : (m : ℝ)⁻¹ * ∑ i : Fin m,
            (2 * (L ^ 2 * ‖st.vw i - zStar‖ ^ 2 + ‖localSaddleGrad gx gy i zStar‖ ^ 2)) =
          2 * L ^ 2 * ((m : ℝ)⁻¹ * ‖st.vw - replicateLp zStar‖ ^ 2) +
            2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp_rw [PiLp.sub_apply, replicateLp_apply, mul_add, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        ring
      rw [hsum_eq] at hsum
      have hvw_div : (m : ℝ)⁻¹ * ‖st.vw - replicateLp zStar‖ ^ 2 ≤ 2 * D ^ 2 := by
        have hm_le := mul_le_mul_of_nonneg_left hvw_star_sq (inv_nonneg.mpr hm_pos.le)
        have hc : (m : ℝ)⁻¹ * (2 * (m : ℝ) * D ^ 2) = 2 * D ^ 2 := by field_simp [hm_pos.ne']
        linarith
      have hmul_L := mul_le_mul_of_nonneg_left hvw_div (by positivity : 0 ≤ 2 * L ^ 2)
      have hgs_nn : 0 ≤ 2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [sq_nonneg (L * D)]
    have hg_n : ‖bs‖ ≤ 2 * Real.sqrt (2 * L ^ 2 * D ^ 2 +
        2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by
      rw [hbs_eq]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    rw [hη]
    exact (mul_le_mul_of_nonneg_left hg_n (by positivity)).trans_eq (by ring)
  -- 3) Pointwise bound on `η * ‖bs_half(j)‖` for each `j`
  have hbs_half_norm : ∀ j, η * ‖Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j)‖ ≤
      2 * (6 * Real.sqrt n * L)⁻¹ *
        Real.sqrt (6 * L ^ 2 * D ^ 2 +
          3 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := fun j ↦ by
    let vz_half := mcsvreZHalf P W p η K st
    have hvs_eq : Matrix.agentMean st.vs = Matrix.agentMean st.vv := by
      rw [mcsvreRun_vv_eq]; exact lem_stst12_s P gx gy W p η K₀ K z₀ t ω
    have hsh_eq := mcsvreMeanSHalf_eq_agentMean_vHalf P gx gy W p η K hvs_eq j
    have hvz_vw_sq : ‖vz_half - st.vw‖ ^ 2 ≤ 4 * (m : ℝ) * D ^ 2 := by
      have hd_hw : ‖Matrix.agentMean vz_half - Matrix.agentMean st.vw‖ ≤ D :=
        hdom.prod_diam_le hmem.2.2.2.1 hmem.2.1
      have hsp : vz_half - st.vw =
          (vz_half - replicateLp (Matrix.agentMean vz_half)) +
            (replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw) +
              (replicateLp (Matrix.agentMean st.vw) - st.vw)) := by
        rw [replicateLp_sub]; abel
      have h1 : ‖vz_half - st.vw‖ ≤ ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
          ‖replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw) +
            (replicateLp (Matrix.agentMean st.vw) - st.vw)‖ := by
        rw [hsp]; exact norm_add_le _ _
      have h2 := norm_add_le (replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw))
        (replicateLp (Matrix.agentMean st.vw) - st.vw)
      rw [norm_replicateLp, Fintype.card_fin,
        norm_sub_rev (replicateLp (Matrix.agentMean st.vw)) st.vw] at h2
      have htri : ‖vz_half - st.vw‖ ≤ 2 * (Real.sqrt m * D) := by
        linarith [mul_le_mul_of_nonneg_left hd_hw (Real.sqrt_nonneg m)]
      refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    have hvh_sq : ‖Matrix.agentMean (mcsvreVHalf P gx gy W p η K st j)‖ ^ 2 ≤
        4 * (6 * L ^ 2 * D ^ 2 +
          3 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by
      rw [Matrix.agentMean_def, Fintype.card_fin]
      refine (lem_norm _).trans ?_
      have hterm : ∀ i : Fin m, ‖mcsvreVHalf P gx gy W p η K st j i‖ ^ 2 ≤
          3 * (L ^ 2 * ‖st.vw i - zStar‖ ^ 2 + L ^ 2 * ‖vz_half i - st.vw i‖ ^ 2 +
            ‖localSaddleGrad gx gy i zStar‖ ^ 2) := fun i ↦ by
        rw [mcsvreVHalf_apply]
        have h3 : ‖localSaddleGrad gx gy i (st.vw i) +
              compSaddleGrad gx gy i (j i) (vz_half i) -
              compSaddleGrad gx gy i (j i) (st.vw i)‖ ^ 2 ≤
            3 * (‖localSaddleGrad gx gy i (st.vw i) - localSaddleGrad gx gy i zStar‖ ^ 2 +
              ‖compSaddleGrad gx gy i (j i) (vz_half i) -
                compSaddleGrad gx gy i (j i) (st.vw i)‖ ^ 2 +
              ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by
          calc ‖localSaddleGrad gx gy i (st.vw i) +
                compSaddleGrad gx gy i (j i) (vz_half i) -
                compSaddleGrad gx gy i (j i) (st.vw i)‖ ^ 2
              = ‖(localSaddleGrad gx gy i (st.vw i) - localSaddleGrad gx gy i zStar) +
                  (compSaddleGrad gx gy i (j i) (vz_half i) -
                    compSaddleGrad gx gy i (j i) (st.vw i)) +
                  localSaddleGrad gx gy i zStar‖ ^ 2 := by congr 2; abel
            _ ≤ _ := norm_add_three_sq_le _ _ _
        have hlip1 := pow_le_pow_left₀ (norm_nonneg _)
          (hsmooth.localSaddleGrad_lipschitz i (st.vw i) zStar) 2
        have hlip2 := pow_le_pow_left₀ (norm_nonneg _)
          (hsmooth.compSaddleGrad_lipschitz i (j i) (vz_half i) (st.vw i)) 2
        rw [mul_pow] at hlip1 hlip2; linarith
      have hsum := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i)
        (inv_nonneg.mpr hm_pos.le)
      have hsum_eq : (m : ℝ)⁻¹ * ∑ i : Fin m,
            (3 * (L ^ 2 * ‖st.vw i - zStar‖ ^ 2 + L ^ 2 * ‖vz_half i - st.vw i‖ ^ 2 +
              ‖localSaddleGrad gx gy i zStar‖ ^ 2)) =
          3 * L ^ 2 * ((m : ℝ)⁻¹ * ‖st.vw - replicateLp zStar‖ ^ 2 +
            (m : ℝ)⁻¹ * ‖vz_half - st.vw‖ ^ 2) +
            3 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        simp_rw [PiLp.sub_apply, replicateLp_apply, mul_add, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        ring
      rw [hsum_eq] at hsum
      have hdiv_sum : (m : ℝ)⁻¹ * ‖st.vw - replicateLp zStar‖ ^ 2 +
          (m : ℝ)⁻¹ * ‖vz_half - st.vw‖ ^ 2 ≤ 6 * D ^ 2 := by
        have hm1 := mul_le_mul_of_nonneg_left hvw_star_sq (inv_nonneg.mpr hm_pos.le)
        have hm2 := mul_le_mul_of_nonneg_left hvz_vw_sq (inv_nonneg.mpr hm_pos.le)
        have hc1 : (m : ℝ)⁻¹ * (2 * (m : ℝ) * D ^ 2) = 2 * D ^ 2 := by field_simp [hm_pos.ne']
        have hc2 : (m : ℝ)⁻¹ * (4 * (m : ℝ) * D ^ 2) = 4 * D ^ 2 := by field_simp [hm_pos.ne']
        linarith
      have hmul_L := mul_le_mul_of_nonneg_left hdiv_sum (by positivity : 0 ≤ 3 * L ^ 2)
      have hgs_nn : 0 ≤ 3 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [sq_nonneg (L * D)]
    have hvh_n : ‖Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j)‖ ≤
        2 * Real.sqrt (6 * L ^ 2 * D ^ 2 +
          3 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by
      rw [hsh_eq]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    calc η * ‖Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j)‖
        ≤ η * (2 * Real.sqrt (6 * L ^ 2 * D ^ 2 +
            3 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hvh_n hη_pos.le
      _ = 2 * (6 * Real.sqrt n * L)⁻¹ *
            Real.sqrt (6 * L ^ 2 * D ^ 2 +
              3 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by
          rw [hη]; ring
  -- 4) Integrate pointwise bounds over `μ_step`
  have hpt1 : ∀ ξ : StepSample m n,
      ‖(Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - bz_prime +
          η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)) +
        (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar)‖ *
        ‖mcsvreProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp gx gy W p η K st ξ.1‖ ≤
      2 * mcsvreCHalf gx gy n L D zStar * (δ' / Real.sqrt m) := fun ξ ↦ by
    set zn := Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)
    set sh := Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)
    have h1 := norm_add_le (zn - bz_prime + η • sh) (zn - zStar)
    have h2 := norm_add_le (zn - bz_prime) (η • sh)
    rw [norm_smul, Real.norm_of_nonneg hη_pos.le] at h2
    have hd1 : ‖zn - bz_prime‖ ≤ D := hdom.prod_diam_le (hmem.2.2.2.2 ξ.1) hmem.2.2.1
    have hd2 : ‖zn - zStar‖ ≤ D := hdom.prod_diam_le (hmem.2.2.2.2 ξ.1) hzStar_mem
    have hsh : η * ‖sh‖ ≤ 2 * (6 * Real.sqrt n * L)⁻¹ *
        Real.sqrt (6 * L ^ 2 * D ^ 2 +
          3 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := hbs_half_norm ξ.1
    have hc : ‖(zn - bz_prime + η • sh) + (zn - zStar)‖ ≤ 2 * mcsvreCHalf gx gy n L D zStar := by
      rw [mcsvreCHalf_def]; linarith
    have hch_nn := mcsvreCHalf_nonneg gx gy n hL hdom.nonneg zStar
    exact mul_le_mul hc (hΔ_full ξ.1) (norm_nonneg _) (by positivity)
  have hpt2 : ∀ ξ : StepSample m n,
      ‖(bz_half - bz_prime + η • bs) +
        (bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ *
        ‖mcsvreProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp W p η K st‖ ≤
      2 * mcsvreC1 gx gy n L D zStar * (δ' / Real.sqrt m) := fun ξ ↦ by
    set zn := Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)
    have h1 := norm_add_le (bz_half - bz_prime + η • bs) (bz_half - zn)
    have h2 := norm_add_le (bz_half - bz_prime) (η • bs)
    rw [norm_smul, Real.norm_of_nonneg hη_pos.le] at h2
    have hd1 : ‖bz_half - bz_prime‖ ≤ D := hdom.prod_diam_le hmem.2.2.2.1 hmem.2.2.1
    have hd2 : ‖bz_half - zn‖ ≤ D := hdom.prod_diam_le hmem.2.2.2.1 (hmem.2.2.2.2 ξ.1)
    have hc : ‖(bz_half - bz_prime + η • bs) + (bz_half - zn)‖ ≤
        2 * mcsvreC1 gx gy n L D zStar := by
      rw [mcsvreC1_def]; linarith [hbs_norm, hdom.nonneg]
    have hc1_nn := mcsvreC1_nonneg gx gy n hL hdom.nonneg zStar
    exact mul_le_mul hc hΔ_half (norm_nonneg _) (by positivity)
  have hint1 := (integral_mcsvreStepMeasure_mono m n hn p hp0 hp1 hpt1).trans_eq
    (integral_mcsvreStepMeasure_const m n hn p hp0 hp1 _)
  have hint2 := (integral_mcsvreStepMeasure_mono m n hn p hp0 hp1 hpt2).trans_eq
    (integral_mcsvreStepMeasure_const m n hn p hp0 hp1 _)
  have hc1_nn := mcsvreC1_nonneg gx gy n hL hdom.nonneg zStar
  have hch_nn := mcsvreCHalf_nonneg gx gy n hL hdom.nonneg zStar
  have hextra : 0 ≤ 2 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' /
      Real.sqrt m := by positivity
  linarith [show 2 * (2 * mcsvreCHalf gx gy n L D zStar * (δ' / Real.sqrt m)) +
      2 * (2 * mcsvreC1 gx gy n L D zStar * (δ' / Real.sqrt m)) +
      2 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' / Real.sqrt m =
    6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' / Real.sqrt m by ring]

/-- Uniform upper bound on `\zeta_t` (`lem:zeta`, `main.tex:480-490`):
`\zeta_t ≤ 4 * L * η * (2 * κ + 3 * L * η) * δ'^2 / m + 6 * (C_1 + C_{1/2}) * δ' / √m`. -/
theorem lem_zeta {L μ D δ' : ℝ} {X : Set E₁} {Y : Set E₂}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hsc : IsGlobalStronglyConvexConcave μ f)
    (hdom : IsCompactConvexDomain D X Y) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hm : 0 < m) (hn : 0 < n)
    {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : η = (6 * Real.sqrt n * L)⁻¹)
    (K₀ K : ℕ) {ρ : ℝ} (hρ : fastMixBound W K ≤ ρ) (hδ' : 0 < δ')
    (hρ_small : ρ ≤ δ' / (8 * (Real.sqrt m * D + δ')))
    {z₀ zStar : ZPoint E₁ E₂} (hz₀ : z₀ ∈ Optimization.prodSetLp X Y)
    (hzStar_mem : zStar ∈ Optimization.prodSetLp X Y)
    (hs₀ : η * ‖(mcsvreInit gx gy W K₀ z₀).vs -
        replicateLp (Matrix.agentMean (mcsvreInit gx gy W K₀ z₀).vs)‖ ≤ δ')
    (t : ℕ) (ω : Fin t → StepSample m n) :
    let Z := Optimization.prodSetLp X Y
    let P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
    let st := mcsvreRun P gx gy W p η K₀ K z₀ t ω
    mcsvreZeta Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
        gx gy W hn p hp0 hp1 L μ η K st zStar ≤
      4 * L * η * (2 * (L / μ) + 3 * L * η) * δ' ^ 2 / (m : ℝ) +
        6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' / Real.sqrt m := by
  intro Z P st
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hη_pos : 0 < η := by rw [hη]; positivity
  obtain ⟨_, hez_half, hew, _, _, _, _, _, _⟩ :=
    lem_constrained_err hsmooth hdom W hm hn hp0 hp1 hη K₀ K hρ hδ' hρ_small hz₀ hs₀ t ω
  have hproj := mcsvre_proj_perturbation_bound hsmooth hdom W hm hn hp0 hp1 hη K₀ K hρ hδ'
    hρ_small hz₀ hzStar_mem hs₀ t ω
  have hcons_sq : ‖mcsvreZHalf P W p η K st -
        replicateLp (Matrix.agentMean (mcsvreZHalf P W p η K st))‖ ^ 2 +
      ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2 ≤ 2 * δ' ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hez_half 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hew 2
    linarith
  have hm_cons := mul_le_mul_of_nonneg_left hcons_sq
    (by positivity : 0 ≤ 2 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ))
  rw [mcsvreZeta_def]
  dsimp only at hproj ⊢
  linarith [show 2 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ) * (2 * δ' ^ 2) =
    4 * L * η * (2 * (L / μ) + 3 * L * η) * δ' ^ 2 / (m : ℝ) by ring]

end TrajectoryBounds

end ConstrainedErrAndZeta

end Papers.arxiv_2202_00509
