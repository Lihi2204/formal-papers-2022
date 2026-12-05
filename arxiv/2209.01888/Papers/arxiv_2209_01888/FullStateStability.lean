module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerald Gebhardt, Hamideh Saadabadi, Herbert
   Werner, "Event-Triggered l2-Optimal Formation Control with State-Estimation for Agents
   Modeled as LPV Systems", arXiv:2209.01888 (v1), https://arxiv.org/abs/2209.01888. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01888.ModalStability

/-!
# Full-State Exponential Stability under Assumption 1 ($k \ge 1$)

This module completes Theorem 1 of Gebhardt, Saadabadi, and Werner (`arXiv:2209.01888v1`) by
deriving the agreement-sector and full-state exponential stability theorem
`full_state_exp_stability_of_synthesisLMI`:

- `alpha_z_sq_lt_one_of_cert`: when $n_y > 0$ and $\sigma > 0$, any `SynthesisLMICertificate`
  automatically enforces $|\alpha_z| < 1$ via strict mode dissipation on the pure-filter vector.
- `full_state_exp_stability_of_synthesisLMI`: under Assumption 1 ($k \ge 1$ homogeneous
  scheduling), `SynthesisLMICertificate` (which also enforces $\sigma \lambda_{\max}^2 < 1$
  when $n_y > 0$), zero-mean integrator initialization $\zeta_0^\parallel = 0$, and a common
  agreement Stein matrix $P_x > 0$ for $A_l + B_u F_x^l$, the full stacked state
  $(x_k, \zeta_k, \tilde{z}_k)$ decays exponentially to $0$.

## Main declarations

- `full_state_exp_stability_of_synthesisLMI`.

## Source correspondence

Corresponds to `sample.tex` (`arXiv:2209.01888v1`), Section IV
(Assumption 1, lines 603–604; Theorem 1, lines 685–695) and Appendix (`Proof of Theorem 1`,
lines 1244–1268).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2209_01888/WitnessAndErrata.lean` for
Erratum 2 (zero-mean integrator initialization $\zeta_0^\parallel = 0$ and agreement plant Stein
matrix $P_x > 0$) and Erratum 4 ($k = 0$ vs $k \ge 1$ homogeneous scheduling).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2209_01888

section FullStateStability

private lemma alpha_z_sq_lt_one_of_cert {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {nθ nx nw nu ny s : ℕ} [NeZero s]
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ : ℝ}
    (hny : 0 < ny) (hσ : 0 < σ)
    (cert : SynthesisLMICertificate plant αz βz σ γ
      G.algebraicConnectivity G.maxLapEigenvalue) :
    αz ^ 2 < 1 := by
  classical
  obtain ⟨μ, hμ_pos, hmode_strict⟩ :=
    exists_strict_mode_dissipation_of_certificate (nw := nw) hσ cert
      G.laplacianDisagreeEigenvalues G.mem_Icc_laplacianDisagreeEigenvalues
  let i₀ : Fin (SimpleGraph.laplacianDisagreeDim V) :=
    ⟨0, SimpleGraph.pos_laplacianDisagreeDim V⟩
  let c₀ : Fin ny := ⟨0, hny⟩
  let e₀ : Fin ny → ℝ := Pi.single c₀ 1
  let ψ : AgentStateIdx nx ny → ℝ := Sum.elim 0 (Sum.elim 0 e₀)
  let α₀ : Fin s → ℝ := Pi.single 0 1
  have hα₀ : IsSimplexCoord α₀ :=
    ⟨fun j ↦ by by_cases h : j = 0 <;> simp [α₀, h], by simp [α₀]⟩
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hc := congr_fun h0 (Sum.inr (Sum.inr c₀))
    simp [ψ, e₀] at hc
  have hψ_dot : ψ ⬝ᵥ ψ = 1 := by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [ψ, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add]
    exact (Finset.sum_eq_single c₀
      (fun j _ hj ↦ by simp [e₀, Pi.single_eq_of_ne hj])
      (fun hc ↦ absurd (Finset.mem_univ c₀) hc)).trans (by simp [e₀])
  have hp_pos : 0 < ψ ⬝ᵥ (cert.lyapunovP *ᵥ ψ) := by
    simpa [star_trivial] using cert.lyapunovP_posDef.dotProduct_mulVec_pos hψ_ne
  have htr := modeTransition_mulVec plant cert.controller α₀ αz βz
    (G.laplacianDisagreeEigenvalues i₀) 0 0 e₀ 0 0 0
  have hf0 : (Sum.elim (0 : Fin ny → ℝ) (0 : Fin nw → ℝ) : AgentExogIdx ny nw → ℝ) = 0 := by
    ext x; rcases x with x | x <;> rfl
  have hψ_eq : (Sum.elim (0 : Fin nx → ℝ)
      (Sum.elim (0 : Fin ny → ℝ) e₀) : AgentStateIdx nx ny → ℝ) = ψ := rfl
  have hstep := hmode_strict i₀ hα₀ ψ 0
  dsimp only at htr hstep
  have htr1 := htr.1
  have htr2 := htr.2.1
  simp only [hf0, hψ_eq, Matrix.mulVec_zero, add_zero, smul_zero, sub_zero]
    at htr1 htr2 hstep
  have hψNext : modeACL plant cert.controller α₀ αz βz
      (G.laplacianDisagreeEigenvalues i₀) *ᵥ ψ = (-αz) • ψ := by
    rw [htr1]
    ext idx
    rcases idx with c | (c | c) <;> simp [ψ]
  rw [hψNext, htr2, dotProduct_zero, mul_zero, sub_zero, hψ_dot, mul_one] at hstep
  have hquad : ((-αz) • ψ) ⬝ᵥ (cert.lyapunovP *ᵥ ((-αz) • ψ)) =
      αz ^ 2 * (ψ ⬝ᵥ (cert.lyapunovP *ᵥ ψ)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [hquad] at hstep
  nlinarith

private lemma vecNormSq_mulVec_le_frob {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (u : n → ℝ) :
    vecNormSq (M *ᵥ u) ≤ (∑ r : m, ∑ c : n, M r c ^ 2) * vecNormSq u := by
  rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simpa [Matrix.mulVec, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c : n ↦ M r c) u

private lemma frob_convex_le {m n : Type*} [Fintype m] [Fintype n] {s : ℕ}
    (M : Fin s → Matrix m n ℝ) {α : Fin s → ℝ} (hα : IsSimplexCoord α) :
    (∑ r : m, ∑ c : n, (∑ l : Fin s, α l • M l) r c ^ 2) ≤
      (s : ℝ) * ∑ l : Fin s, ∑ r : m, ∑ c : n, M l r c ^ 2 := by
  have hle_rc : ∀ r : m, ∀ c : n,
      (∑ l : Fin s, α l • M l) r c ^ 2 ≤ (s : ℝ) * ∑ l : Fin s, M l r c ^ 2 := by
    intro r c
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin s ↦ (1 : ℝ)) (fun l ↦ α l * M l r c)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, one_mul] at hcs
    have hsum_eq : (∑ l : Fin s, α l • M l) r c = ∑ l : Fin s, α l * M l r c := by
      simp [Matrix.sum_apply]
    have hterm : ∑ l : Fin s, (α l * M l r c) ^ 2 ≤ ∑ l : Fin s, M l r c ^ 2 := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hα1 : α l ≤ 1 := by
        rw [← hα.2]
        exact Finset.single_le_sum (fun j _ ↦ hα.1 j) (Finset.mem_univ l)
      have hsq1 : α l ^ 2 ≤ 1 := by nlinarith [hα.1 l]
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq1
    rw [hsum_eq]
    exact hcs.trans (mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg s))
  calc ∑ r : m, ∑ c : n, (∑ l : Fin s, α l • M l) r c ^ 2
      ≤ ∑ r : m, ∑ c : n, (s : ℝ) * ∑ l : Fin s, M l r c ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ hle_rc r c
    _ = (s : ℝ) * ∑ l : Fin s, ∑ r : m, ∑ c : n, M l r c ^ 2 := by
        simp_rw [← Finset.mul_sum]
        congr 1
        have hswap : ∀ r : m, (∑ c : n, ∑ l : Fin s, M l r c ^ 2) =
            ∑ l : Fin s, ∑ c : n, M l r c ^ 2 := fun r ↦ Finset.sum_comm
        simp_rw [hswap]
        exact Finset.sum_comm

private theorem full_state_exp_stability_hom_all {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ : ℝ}
    (hσ : 0 < σ)
    (cert : SynthesisLMICertificate plant αz βz σ γ
      G.algebraicConnectivity G.maxLapEigenvalue)
    {Px : Matrix (Fin nx) (Fin nx) ℝ} (hPx : Px.PosDef)
    (hStein_x : ∀ l : Fin s,
      let A0 := plant.A l + cert.Bu0 * cert.controller.Fx l
      (Px - A0ᵀ * Px * A0).PosDef)
    (traj : ClosedLoopTrajectory V G plant cert.controller αz βz)
    (hhom : IsHomogeneousScheduling traj.alpha)
    (het : ∀ k, SatisfiesEventTrigger G σ (traj.r k) (traj.y k) (traj.yhat k))
    (hr : ∀ k, traj.r k = 0) (hw : ∀ k, traj.w k = 0)
    (hzeta_init : SimpleGraph.agreeModalCoord (traj.zeta 0) = 0) :
    ∃ (C ρ : ℝ), 0 < C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ k : ℕ,
        agentVecNormSq (traj.x k) + agentVecNormSq (traj.zeta k) +
            agentVecNormSq (traj.ztilde k) ≤
          C * ρ ^ k *
            (agentVecNormSq (traj.x 0) + agentVecNormSq (traj.zeta 0) +
              agentVecNormSq (traj.ztilde 0)) := by
  classical
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  have hs_pos : 0 < s := by
    by_contra hs0
    have h0 : s = 0 := Nat.eq_zero_of_not_pos hs0
    subst h0
    have h1 := (traj.alpha_simplex 0 v₀).2
    simp at h1
  have hNeZero_s : NeZero s := ⟨Nat.ne_of_gt hs_pos⟩
  obtain ⟨C_dis, ρ_dis, hC_dis, hρ_dis0, hρ_dis1, hdis_dec⟩ :=
    disagreement_exp_stability_of_synthesisLMI hσ cert traj hhom het hr hw
  have hzeta_par : ∀ k : ℕ, SimpleGraph.agreeModalCoord (traj.zeta k) = 0 := fun k ↦ by
    rw [agreeModalCoord_zeta_eq_init traj k, hzeta_init]
  obtain ⟨ρ_x, hρ_x0, hρ_x1, hcontr_x⟩ :=
    Matrix.exists_contraction_rate_of_forall_stein_posDef hPx
      (fun l : Fin s ↦ plant.A l + cert.Bu0 * cert.controller.Fx l) hStein_x
  have hx_par_step : ∀ k : ℕ,
      let xk := SimpleGraph.agreeModalCoord (traj.x k)
      let xnext := SimpleGraph.agreeModalCoord (traj.x (k + 1))
      xnext ⬝ᵥ (Px *ᵥ xnext) ≤ ρ_x * (xk ⬝ᵥ (Px *ᵥ xk)) := by
    intro k xk xnext
    have hstep := agreeModalCoord_x_step traj hhom v₀ k
    dsimp only at hstep
    rw [hzeta_par k, hw k, Matrix.mulVec_zero, add_zero] at hstep
    have hw0 : SimpleGraph.agreeModalCoord (0 : V → Fin nw → ℝ) = 0 := by
      ext j; simp [SimpleGraph.agreeModalCoord_apply]
    rw [hw0, Matrix.mulVec_zero, add_zero] at hstep
    have hα := traj.alpha_simplex k v₀
    have hBu_eq : plant.evalBu (traj.alpha k v₀) = cert.Bu0 := by
      rw [PolytopicLPVAgent.evalBu_def]
      simp [cert.Bu_const, ← Finset.sum_smul, hα.2]
    have hconv : (plant.evalA (traj.alpha k v₀) +
        plant.evalBu (traj.alpha k v₀) * cert.controller.evalFx (traj.alpha k v₀)) *ᵥ xk =
        ∑ l : Fin s, traj.alpha k v₀ l •
          ((plant.A l + cert.Bu0 * cert.controller.Fx l) *ᵥ xk) := by
      rw [hBu_eq, PolytopicLPVAgent.evalA_def, GainScheduledController.evalFx_def,
        Matrix.mul_sum, ← Finset.sum_add_distrib, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mul_smul, ← smul_add, Matrix.smul_mulVec]
    change xnext ⬝ᵥ (Px *ᵥ xnext) ≤ _
    rw [show xnext = SimpleGraph.agreeModalCoord (traj.x (k + 1)) from rfl, hstep, hconv]
    have hjensen := Matrix.dotProduct_mulVec_sum_smul_le hPx.posSemidef
      (fun l : Fin s ↦ (plant.A l + cert.Bu0 * cert.controller.Fx l) *ᵥ xk) hα.1 hα.2
    have hsum_le : ∑ l : Fin s, traj.alpha k v₀ l *
        (((plant.A l + cert.Bu0 * cert.controller.Fx l) *ᵥ xk) ⬝ᵥ
          (Px *ᵥ ((plant.A l + cert.Bu0 * cert.controller.Fx l) *ᵥ xk))) ≤
        ∑ l : Fin s, traj.alpha k v₀ l * (ρ_x * (xk ⬝ᵥ (Px *ᵥ xk))) :=
      Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hcontr_x l xk) (hα.1 l)
    rw [← Finset.sum_mul, hα.2, one_mul] at hsum_le
    exact hjensen.trans hsum_le
  obtain ⟨C_x, hC_x, hx_par_dec⟩ :=
    Matrix.exists_norm_sq_exp_decay_of_quadratic_lyapunov hPx hρ_x0
      (fun k ↦ SimpleGraph.agreeModalCoord (traj.x k)) hx_par_step
  by_cases hny : 0 < ny
  · have hαz_sq_lt : αz ^ 2 < 1 := alpha_z_sq_lt_one_of_cert hny hσ cert
    let cyAbs : Fin s → Fin ny → Fin nx → ℝ := fun l r c ↦ |βz * plant.Cy l r c|
    have hcyAbs_nn : ∀ l r c, 0 ≤ cyAbs l r c := fun l r c ↦ abs_nonneg _
    let M_Cy : ℝ := ∑ l : Fin s, ∑ r : Fin ny, ∑ c : Fin nx, cyAbs l r c
    have hMCy_nn : 0 ≤ M_Cy := Finset.sum_nonneg fun l _ ↦
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦ hcyAbs_nn l r c
    have hCy_bound : ∀ (α : Fin s → ℝ), IsSimplexCoord α → ∀ (u : Fin nx → ℝ),
        vecNormSq ((-βz) • (plant.evalCy α *ᵥ u)) ≤ (M_Cy + 1) ^ 2 * vecNormSq u := by
      intro α hα u
      have hcoord : ∀ r : Fin ny,
          |((-βz) • (plant.evalCy α *ᵥ u)) r| ≤
            (∑ l : Fin s, α l * ∑ c : Fin nx, cyAbs l r c) * Real.sqrt (vecNormSq u) := by
        intro r
        have heq : ((-βz) • (plant.evalCy α *ᵥ u)) r =
            ∑ l : Fin s, α l * ∑ c : Fin nx, (-βz * plant.Cy l r c) * u c := by
          simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, PolytopicLPVAgent.evalCy_apply,
            smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
        rw [heq]
        calc |∑ l : Fin s, α l * ∑ c : Fin nx, (-βz * plant.Cy l r c) * u c|
            ≤ ∑ l : Fin s, |α l * ∑ c : Fin nx, (-βz * plant.Cy l r c) * u c| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l : Fin s, α l * (∑ c : Fin nx, cyAbs l r c * Real.sqrt (vecNormSq u)) := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hα.1 l)]
              refine mul_le_mul_of_nonneg_left ?_ (hα.1 l)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
              rw [abs_mul, neg_mul, abs_neg]
              refine mul_le_mul_of_nonneg_left ?_ (hcyAbs_nn l r c)
              have huc : u c ^ 2 ≤ vecNormSq u := by
                rw [vecNormSq_eq_sum_sq]
                exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ c)
              simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt huc
          _ = (∑ l : Fin s, α l * ∑ c : Fin nx, cyAbs l r c) * Real.sqrt (vecNormSq u) := by
              simp_rw [← Finset.sum_mul, ← mul_assoc, ← Finset.sum_mul]
      rw [vecNormSq_eq_sum_sq]
      have hsum_le : ∑ r : Fin ny, ((-βz) • (plant.evalCy α *ᵥ u)) r ^ 2 ≤
          ∑ r : Fin ny, ((∑ l : Fin s, ∑ c : Fin nx, cyAbs l r c) *
            Real.sqrt (vecNormSq u)) ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hr_le : ∑ l : Fin s, α l * ∑ c : Fin nx, cyAbs l r c ≤
            ∑ l : Fin s, ∑ c : Fin nx, cyAbs l r c := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have h1 : α l ≤ 1 := by
            rw [← hα.2]
            exact Finset.single_le_sum (fun j _ ↦ hα.1 j) (Finset.mem_univ l)
          exact mul_le_of_le_one_left (Finset.sum_nonneg fun c _ ↦ hcyAbs_nn l r c) h1
        have h_abs := (hcoord r).trans (mul_le_mul_of_nonneg_right hr_le (Real.sqrt_nonneg _))
        have hsq := mul_self_le_mul_self (abs_nonneg _) h_abs
        rwa [← sq, sq_abs, ← sq] at hsq
      have htot : ∑ r : Fin ny, ((∑ l : Fin s, ∑ c : Fin nx, cyAbs l r c) *
          Real.sqrt (vecNormSq u)) ^ 2 ≤ (M_Cy + 1) ^ 2 * vecNormSq u := by
        have heach : ∀ r : Fin ny, (∑ l : Fin s, ∑ c : Fin nx, cyAbs l r c) ≤ M_Cy := by
          intro r
          have hsum_swap : (∑ l : Fin s, ∑ c : Fin nx, cyAbs l r c) ≤
              ∑ r' : Fin ny, ∑ l : Fin s, ∑ c : Fin nx, cyAbs l r' c :=
            Finset.single_le_sum
              (fun r' _ ↦ Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun c _ ↦ hcyAbs_nn l r' c)
              (Finset.mem_univ r)
          have hM_swap : M_Cy = ∑ r' : Fin ny, ∑ l : Fin s, ∑ c : Fin nx, cyAbs l r' c :=
            Finset.sum_comm
          exact hM_swap ▸ hsum_swap
        calc ∑ r : Fin ny, ((∑ l : Fin s, ∑ c : Fin nx, cyAbs l r c) *
                Real.sqrt (vecNormSq u)) ^ 2
            = ∑ r : Fin ny, (∑ l : Fin s, ∑ c : Fin nx, cyAbs l r c) ^ 2 * vecNormSq u := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [mul_pow, Real.sq_sqrt (vecNormSq_nonneg u)]
          _ = (∑ r : Fin ny, (∑ l : Fin s, ∑ c : Fin nx, cyAbs l r c) ^ 2) * vecNormSq u :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (M_Cy ^ 2) * vecNormSq u := by
              refine mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg u)
              have hsum_r : ∑ r : Fin ny, (∑ l : Fin s, ∑ c : Fin nx, cyAbs l r c) ^ 2 ≤
                  ∑ r : Fin ny, M_Cy * (∑ l : Fin s, ∑ c : Fin nx, cyAbs l r c) := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                rw [sq]
                exact mul_le_mul_of_nonneg_right (heach r)
                  (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun c _ ↦ hcyAbs_nn l r c)
              have hM_eq : ∑ r : Fin ny, (∑ l : Fin s, ∑ c : Fin nx, cyAbs l r c) = M_Cy :=
                Finset.sum_comm
              rw [← Finset.mul_sum, hM_eq, ← sq] at hsum_r
              exact hsum_r
          _ ≤ (M_Cy + 1) ^ 2 * vecNormSq u :=
              mul_le_mul_of_nonneg_right (by nlinarith) (vecNormSq_nonneg u)
      exact hsum_le.trans htot
    let ρ_base : ℝ := max (αz ^ 2) (max ρ_x ρ_dis)
    have hρ_base0 : 0 ≤ ρ_base := le_max_of_le_left (sq_nonneg αz)
    have hρ_base1 : ρ_base < 1 := max_lt hαz_sq_lt (max_lt hρ_x1 hρ_dis1)
    let ρ : ℝ := (1 + ρ_base) / 2
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith
    have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
    have hρ_gt_base : ρ_base < ρ := by dsimp only [ρ]; linarith
    have hαz_lt_ρ : αz ^ 2 < ρ := (le_max_left _ _).trans_lt hρ_gt_base
    have hρx_lt_ρ : ρ_x < ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hρ_gt_base
    have hρdis_lt_ρ : ρ_dis ≤ ρ :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans hρ_gt_base.le)
    let r_mid : ℝ := (αz ^ 2 + ρ) / 2
    have hrmid0 : 0 < r_mid := by dsimp only [r_mid]; nlinarith [sq_nonneg αz]
    have hrmid_lt_ρ : r_mid < ρ := by dsimp only [r_mid]; linarith
    let δ : ℝ := ρ - r_mid
    have hδ_pos : 0 < δ := sub_pos.mpr hrmid_lt_ρ
    let K_w : ℝ := 1 + 2 * αz ^ 2 / (ρ - αz ^ 2)
    have hKw_pos : 0 < K_w := by
      dsimp only [K_w]
      have hden : 0 < ρ - αz ^ 2 := sub_pos.mpr hαz_lt_ρ
      positivity
    let K_x : ℝ := K_w * (M_Cy + 1) ^ 2
    have hKx_pos : 0 < K_x := by
      dsimp only [K_x]
      have : 0 < (M_Cy + 1) ^ 2 := by nlinarith
      positivity
    have hzt_step : ∀ k : ℕ,
        vecNormSq (SimpleGraph.agreeModalCoord (traj.ztilde (k + 1))) ≤
          r_mid * vecNormSq (SimpleGraph.agreeModalCoord (traj.ztilde k)) +
            K_x * vecNormSq (SimpleGraph.agreeModalCoord (traj.x k)) := by
      intro k
      have hst := agreeModalCoord_ztilde_step traj hhom v₀ k
      dsimp only at hst
      have hr0 : SimpleGraph.agreeModalCoord (traj.r k) = 0 := by
        rw [hr k]; ext j; simp [SimpleGraph.agreeModalCoord_apply]
      rw [hr0, smul_zero, add_zero] at hst
      let u := SimpleGraph.agreeModalCoord (traj.ztilde k)
      let wv := (-βz) • (plant.evalCy (traj.alpha k v₀) *ᵥ SimpleGraph.agreeModalCoord (traj.x k))
      have hyoung : vecNormSq ((-αz) • u + wv) ≤ r_mid * vecNormSq u + K_w * vecNormSq wv := by
        rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hαz0 : αz = 0
        · subst hαz0
          have : (1 : ℝ) ≤ K_w := by dsimp only [K_w]; simp
          nlinarith [sq_nonneg (u j), sq_nonneg (wv j), hrmid0]
        · have hden : 0 < ρ - αz ^ 2 := sub_pos.mpr hαz_lt_ρ
          have hdiff : r_mid * u j ^ 2 + K_w * wv j ^ 2 - (-αz * u j + wv j) ^ 2 =
              ((ρ - αz ^ 2) / 2) * (u j + (2 * αz / (ρ - αz ^ 2)) * wv j) ^ 2 := by
            dsimp only [r_mid, K_w]
            field_simp [hden.ne']
            ring
          have hsq_nn : 0 ≤ ((ρ - αz ^ 2) / 2) * (u j + (2 * αz / (ρ - αz ^ 2)) * wv j) ^ 2 :=
            mul_nonneg (by linarith) (sq_nonneg _)
          linarith
      rw [hst]
      have hbd := mul_le_mul_of_nonneg_left
        (hCy_bound _ (traj.alpha_simplex k v₀) (SimpleGraph.agreeModalCoord (traj.x k))) hKw_pos.le
      dsimp only [K_x]
      linarith [hyoung, hbd]
    let C_zt : ℝ := K_x * C_x / δ
    have hCzt_pos : 0 < C_zt := div_pos (mul_pos hKx_pos hC_x) hδ_pos
    have hzt_bound : ∀ k : ℕ,
        vecNormSq (SimpleGraph.agreeModalCoord (traj.ztilde k)) ≤
          ρ ^ k * (vecNormSq (SimpleGraph.agreeModalCoord (traj.ztilde 0)) +
            C_zt * vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0))) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, one_mul, le_add_iff_nonneg_right]
        exact mul_nonneg hCzt_pos.le (vecNormSq_nonneg _)
      | succ k ih =>
        have hx_k : vecNormSq (SimpleGraph.agreeModalCoord (traj.x k)) ≤
            C_x * ρ ^ k * vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0)) := by
          rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq]
          exact (hx_par_dec k).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hρ_x0 hρx_lt_ρ.le k) hC_x.le)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hstep := hzt_step k
        have h1 := mul_le_mul_of_nonneg_left ih hrmid0.le
        have h2 := mul_le_mul_of_nonneg_left hx_k hKx_pos.le
        have hCzt_eq : K_x * C_x = δ * C_zt := by
          dsimp only [C_zt]
          field_simp [hδ_pos.ne']
        have hzt0_nn : 0 ≤ (ρ - r_mid) * ρ ^ k *
            vecNormSq (SimpleGraph.agreeModalCoord (traj.ztilde 0)) :=
          mul_nonneg (mul_nonneg hδ_pos.le (pow_nonneg hρ0 k)) (vecNormSq_nonneg _)
        have hdiff : ρ ^ (k + 1) * (vecNormSq (SimpleGraph.agreeModalCoord (traj.ztilde 0)) +
              C_zt * vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0))) -
            (r_mid * (ρ ^ k * (vecNormSq (SimpleGraph.agreeModalCoord (traj.ztilde 0)) +
                C_zt * vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0)))) +
              K_x * (C_x * ρ ^ k * vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0)))) =
            (ρ - r_mid) * ρ ^ k * vecNormSq (SimpleGraph.agreeModalCoord (traj.ztilde 0)) +
              (δ * C_zt - K_x * C_x) * ρ ^ k *
                vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0)) := by
          rw [pow_succ']
          dsimp only [δ]
          ring
        rw [hCzt_eq, sub_self, zero_mul, zero_mul, add_zero] at hdiff
        linarith [hstep, h1, h2, hdiff, hzt0_nn]
    let C_tot : ℝ := C_dis + C_x + C_zt + 1
    have hC_tot : 0 < C_tot := by dsimp only [C_tot]; positivity
    refine ⟨C_tot, ρ, hC_tot, hρ0, hρ1, fun k ↦ ?_⟩
    have hparseval_tot : ∀ kk : ℕ,
        agentVecNormSq (traj.x kk) + agentVecNormSq (traj.zeta kk) +
          agentVecNormSq (traj.ztilde kk) =
        vecNormSq (SimpleGraph.agreeModalCoord (traj.x kk)) +
          vecNormSq (SimpleGraph.agreeModalCoord (traj.ztilde kk)) +
          (agentVecNormSq (SimpleGraph.disagreePart (traj.x kk)) +
            agentVecNormSq (SimpleGraph.disagreePart (traj.zeta kk)) +
            agentVecNormSq (SimpleGraph.disagreePart (traj.ztilde kk))) := by
      intro kk
      have hx := G.sum_sq_eq_agree_add_sum_disagree (traj.x kk)
      have hz := G.sum_sq_eq_agree_add_sum_disagree (traj.zeta kk)
      have hzt := G.sum_sq_eq_agree_add_sum_disagree (traj.ztilde kk)
      have hxd := G.sum_sq_disagreePart_eq (traj.x kk)
      have hzd := G.sum_sq_disagreePart_eq (traj.zeta kk)
      have hztd := G.sum_sq_disagreePart_eq (traj.ztilde kk)
      rw [agentVecNormSq_eq_sum_sq, agentVecNormSq_eq_sum_sq, agentVecNormSq_eq_sum_sq,
        agentVecNormSq_eq_sum_sq, agentVecNormSq_eq_sum_sq, agentVecNormSq_eq_sum_sq,
        vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, hx, hz, hzt, hxd, hzd, hztd,
        hzeta_par kk]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_add]
      ring
    rw [hparseval_tot k, hparseval_tot 0]
    have hx_k : vecNormSq (SimpleGraph.agreeModalCoord (traj.x k)) ≤
        C_x * ρ ^ k * vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0)) := by
      rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq]
      exact (hx_par_dec k).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_x0 hρx_lt_ρ.le k) hC_x.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hzt_k := hzt_bound k
    let D0 := agentVecNormSq (SimpleGraph.disagreePart (traj.x 0)) +
      agentVecNormSq (SimpleGraph.disagreePart (traj.zeta 0)) +
      agentVecNormSq (SimpleGraph.disagreePart (traj.ztilde 0))
    have hD0_nn : 0 ≤ D0 := add_nonneg (add_nonneg (agentVecNormSq_nonneg _)
      (agentVecNormSq_nonneg _)) (agentVecNormSq_nonneg _)
    have hdis_k : agentVecNormSq (SimpleGraph.disagreePart (traj.x k)) +
        agentVecNormSq (SimpleGraph.disagreePart (traj.zeta k)) +
        agentVecNormSq (SimpleGraph.disagreePart (traj.ztilde k)) ≤
        C_dis * ρ ^ k * D0 :=
      (hdis_dec k).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_dis0 hρdis_lt_ρ k) hC_dis.le) hD0_nn)
    let X0 := vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0))
    let ZT0 := vecNormSq (SimpleGraph.agreeModalCoord (traj.ztilde 0))
    have hX0_nn : 0 ≤ X0 := vecNormSq_nonneg _
    have hZT0_nn : 0 ≤ ZT0 := vecNormSq_nonneg _
    have hρk_nn : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
    have hmargin : (C_x + C_zt) * ρ ^ k * X0 + 1 * ρ ^ k * ZT0 + C_dis * ρ ^ k * D0 ≤
        C_tot * ρ ^ k * (X0 + ZT0 + D0) := by
      have hdiff : C_tot * ρ ^ k * (X0 + ZT0 + D0) -
          ((C_x + C_zt) * ρ ^ k * X0 + 1 * ρ ^ k * ZT0 + C_dis * ρ ^ k * D0) =
          (C_dis + 1) * (ρ ^ k * X0) + (C_dis + C_x + C_zt) * (ρ ^ k * ZT0) +
            (C_x + C_zt + 1) * (ρ ^ k * D0) := by
        dsimp only [C_tot]
        ring
      have hnn : 0 ≤ (C_dis + 1) * (ρ ^ k * X0) + (C_dis + C_x + C_zt) * (ρ ^ k * ZT0) +
          (C_x + C_zt + 1) * (ρ ^ k * D0) := by positivity
      linarith
    linarith [hx_k, hzt_k, hdis_k, hmargin]
  · have hny0 : ny = 0 := Nat.eq_zero_of_not_pos hny
    subst hny0
    let ρ : ℝ := max ρ_x ρ_dis
    have hρ0 : 0 ≤ ρ := le_max_of_le_left hρ_x0
    have hρ1 : ρ < 1 := max_lt hρ_x1 hρ_dis1
    let C_tot : ℝ := C_x + C_dis + 1
    have hC_tot : 0 < C_tot := by dsimp only [C_tot]; positivity
    refine ⟨C_tot, ρ, hC_tot, hρ0, hρ1, fun k ↦ ?_⟩
    have h0y : ∀ u : V → Fin 0 → ℝ, agentVecNormSq u = 0 := fun u ↦ by
      simp [agentVecNormSq_eq_sum_sq]
    have hx_split : ∀ kk : ℕ, agentVecNormSq (traj.x kk) =
        vecNormSq (SimpleGraph.agreeModalCoord (traj.x kk)) +
          agentVecNormSq (SimpleGraph.disagreePart (traj.x kk)) := fun kk ↦ by
      rw [agentVecNormSq_eq_sum_sq, G.sum_sq_eq_agree_add_sum_disagree (traj.x kk),
        ← G.sum_sq_disagreePart_eq (traj.x kk), agentVecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq]
    rw [h0y, h0y, h0y, h0y, add_zero, add_zero, add_zero, add_zero, hx_split k, hx_split 0]
    have hx_k : vecNormSq (SimpleGraph.agreeModalCoord (traj.x k)) ≤
        C_x * ρ ^ k * vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0)) := by
      rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq]
      exact (hx_par_dec k).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_x0 (le_max_left _ _) k) hC_x.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hdis_k : agentVecNormSq (SimpleGraph.disagreePart (traj.x k)) ≤
        C_dis * ρ ^ k * agentVecNormSq (SimpleGraph.disagreePart (traj.x 0)) := by
      have hk := hdis_dec k
      simp only [h0y, add_zero] at hk
      exact hk.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_dis0 (le_max_right _ _) k) hC_dis.le)
        (agentVecNormSq_nonneg _))
    have hX0 : 0 ≤ vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0)) := vecNormSq_nonneg _
    have hD0 : 0 ≤ agentVecNormSq (SimpleGraph.disagreePart (traj.x 0)) := agentVecNormSq_nonneg _
    have hρk : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
    have hmargin : C_x * ρ ^ k * vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0)) +
          C_dis * ρ ^ k * agentVecNormSq (SimpleGraph.disagreePart (traj.x 0)) ≤
        C_tot * ρ ^ k *
          (vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0)) +
            agentVecNormSq (SimpleGraph.disagreePart (traj.x 0))) := by
      have hdiff : C_tot * ρ ^ k * (vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0)) +
            agentVecNormSq (SimpleGraph.disagreePart (traj.x 0))) -
          (C_x * ρ ^ k * vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0)) +
            C_dis * ρ ^ k * agentVecNormSq (SimpleGraph.disagreePart (traj.x 0))) =
          (C_dis + 1) * (ρ ^ k * vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0))) +
            (C_x + 1) * (ρ ^ k * agentVecNormSq (SimpleGraph.disagreePart (traj.x 0))) := by
        dsimp only [C_tot]; ring
      have hnn : 0 ≤ (C_dis + 1) * (ρ ^ k * vecNormSq (SimpleGraph.agreeModalCoord (traj.x 0))) +
          (C_x + 1) * (ρ ^ k * agentVecNormSq (SimpleGraph.disagreePart (traj.x 0))) := by
        positivity
      linarith
    linarith [hx_k, hdis_k, hmargin]

/-- **Full-State Exponential Stability with Zero-Mean Integrator Initialization**: on a nontrivial
finite graph $G$, under Assumption 1 ($k \ge 1$ homogeneous scheduling), a `SynthesisLMICertificate`
over `[G.algebraicConnectivity, G.maxLapEigenvalue]`, local event-trigger satisfaction
($\sigma > 0$), zero exogenous inputs ($r \equiv 0, w \equiv 0$), zero-mean integrator
initialization $\zeta_0^\parallel = 0$ (`SimpleGraph.agreeModalCoord (traj.zeta 0) = 0`), and a
common Stein Lyapunov matrix $P_x > 0$ for the agreement state matrices $A_l + B_u F_x^l$, the
full stacked network state $(x_k, \zeta_k, \tilde{z}_k)$ decays exponentially to $0$. (When
$n_y > 0$, both $|\alpha_z| < 1$ and $\sigma \lambda_{\max}(G)^2 < 1$ follow automatically from the
synthesis LMI.)
-/
theorem full_state_exp_stability_of_synthesisLMI {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ : ℝ}
    (hσ : 0 < σ)
    (cert : SynthesisLMICertificate plant αz βz σ γ
      G.algebraicConnectivity G.maxLapEigenvalue)
    {Px : Matrix (Fin nx) (Fin nx) ℝ} (hPx : Px.PosDef)
    (hStein_x : ∀ l : Fin s,
      let A0 := plant.A l + cert.Bu0 * cert.controller.Fx l
      (Px - A0ᵀ * Px * A0).PosDef)
    (traj : ClosedLoopTrajectory V G plant cert.controller αz βz)
    (hhom : ∀ k : ℕ, 1 ≤ k → ∀ u v : V, traj.alpha k u = traj.alpha k v)
    (het : ∀ k, SatisfiesEventTrigger G σ (traj.r k) (traj.y k) (traj.yhat k))
    (hr : ∀ k, traj.r k = 0) (hw : ∀ k, traj.w k = 0)
    (hzeta_init : SimpleGraph.agreeModalCoord (traj.zeta 0) = 0) :
    ∃ (C ρ : ℝ), 0 < C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ k : ℕ,
        agentVecNormSq (traj.x k) + agentVecNormSq (traj.zeta k) +
            agentVecNormSq (traj.ztilde k) ≤
          C * ρ ^ k *
            (agentVecNormSq (traj.x 0) + agentVecNormSq (traj.zeta 0) +
              agentVecNormSq (traj.ztilde 0)) := by
  classical
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  have hs_pos : 0 < s := by
    by_contra hs0
    have h0 : s = 0 := Nat.eq_zero_of_not_pos hs0
    subst h0
    have h1 := (traj.alpha_simplex 0 v₀).2
    simp at h1
  have hNeZero_s : NeZero s := ⟨Nat.ne_of_gt hs_pos⟩
  let traj1 : ClosedLoopTrajectory V G plant cert.controller αz βz :=
    { alpha := fun k ↦ traj.alpha (k + 1)
      alpha_simplex := fun k v ↦ traj.alpha_simplex (k + 1) v
      x := fun k ↦ traj.x (k + 1)
      zeta := fun k ↦ traj.zeta (k + 1)
      ztilde := fun k ↦ traj.ztilde (k + 1)
      yhat := fun k ↦ traj.yhat (k + 1)
      r := fun k ↦ traj.r (k + 1)
      w := fun k ↦ traj.w (k + 1)
      x_step := fun k v ↦ traj.x_step (k + 1) v
      zeta_step := fun k v ↦ traj.zeta_step (k + 1) v
      ztilde_step := fun k v ↦ traj.ztilde_step (k + 1) v }
  have hhom1 : IsHomogeneousScheduling traj1.alpha := by
    rw [isHomogeneousScheduling_def]
    intro k u v
    exact hhom (k + 1) (Nat.succ_pos k) u v
  have het1 : ∀ k, SatisfiesEventTrigger G σ (traj1.r k) (traj1.y k) (traj1.yhat k) :=
    fun k ↦ het (k + 1)
  have hzeta1 : SimpleGraph.agreeModalCoord (traj1.zeta 0) = 0 := by
    change SimpleGraph.agreeModalCoord (traj.zeta 1) = 0
    rw [agreeModalCoord_zeta_step traj 0, hzeta_init]
  obtain ⟨C₁, ρ₁, hC₁, hρ₁0, hρ₁1, hdec1⟩ :=
    full_state_exp_stability_hom_all hσ cert hPx hStein_x traj1 hhom1 het1
      (fun k ↦ hr (k + 1)) (fun k ↦ hw (k + 1)) hzeta1
  let K_Cy : ℝ := (s : ℝ) * ∑ l : Fin s, ∑ r : Fin ny, ∑ c : Fin nx, plant.Cy l r c ^ 2
  have hKCy_nn : 0 ≤ K_Cy := by positivity
  have hy0_bd : agentVecNormSq (traj.y 0) ≤ K_Cy * agentVecNormSq (traj.x 0) := by
    rw [agentVecNormSq_def, agentVecNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hm := vecNormSq_mulVec_le_frob (plant.evalCy (traj.alpha 0 v)) (traj.x 0 v)
    have hfrob : ∑ r : Fin ny, ∑ c : Fin nx, plant.evalCy (traj.alpha 0 v) r c ^ 2 ≤ K_Cy := by
      rw [PolytopicLPVAgent.evalCy_def]
      exact frob_convex_le plant.Cy (traj.alpha_simplex 0 v)
    exact hm.trans (mul_le_mul_of_nonneg_right hfrob (vecNormSq_nonneg _))
  have heta0_bd : ∃ C_η : ℝ, 0 ≤ C_η ∧
      agentVecNormSq (traj.etaHat 0) ≤ C_η * agentVecNormSq (traj.y 0) := by
    by_cases hny : 0 < ny
    · by_cases hlam0 : G.maxLapEigenvalue = 0
      · refine ⟨0, le_rfl, ?_⟩
        rw [zero_mul, ← sum_disagree_dotProduct_eq_agentVecNormSq_of_agree_zero G
          (agreeModalCoord_etaHat_eq_zero traj 0)]
        refine (Finset.sum_eq_zero fun i _ ↦ ?_).le
        have hdis0 : G.disagreeModalCoord i (traj.etaHat 0) = 0 := by
          have h1 : traj.etaHat 0 = fun v ↦ ∑ u : V, G.lapMatrix ℝ v u •
              ((1 : Matrix (Fin ny) (Fin ny) ℝ) *ᵥ (traj.r 0 u - traj.yhat 0 u)) := by
            ext v c
            have h := congr_fun (estFormationError_eq_kronEye_mulVec G (traj.r 0)
              (traj.yhat 0)) (v, c)
            rw [Function.uncurry_apply_pair, kronEye_mulVec_uncurry] at h
            rw [ClosedLoopTrajectory.etaHat_def, h]
            simp [Finset.sum_apply]
          rw [h1, G.disagreeModalCoord_lapMulVec]
          have hlam_i0 : G.laplacianDisagreeEigenvalues i = 0 := le_antisymm
            ((G.laplacianDisagreeEigenvalues_le_max i).trans hlam0.le)
            (G.algebraicConnectivity_nonneg.trans
              (G.algebraicConnectivity_le_laplacianDisagreeEigenvalues i))
          rw [hlam_i0, zero_smul]
        rw [hdis0, dotProduct_zero]
      · have hlam_pos : 0 < G.maxLapEigenvalue :=
          lt_of_le_of_ne G.maxLapEigenvalue_nonneg (Ne.symm hlam0)
        let lamMax := G.maxLapEigenvalue
        have hσlam : σ * lamMax ^ 2 < 1 := sigma_mul_lamMax_sq_lt_one_of_certificate hny hσ cert
        let δ : ℝ := 1 - σ * lamMax ^ 2
        have hδ_pos : 0 < δ := sub_pos.mpr hσlam
        let ε : ℝ := δ / (2 * σ * lamMax ^ 2)
        have hε_pos : 0 < ε := by positivity
        let C_η : ℝ := 2 * lamMax ^ 2 * (1 + ε⁻¹) / δ
        refine ⟨C_η, by positivity, ?_⟩
        have hmod_le : ∀ i : Fin (SimpleGraph.laplacianDisagreeDim V),
            G.disagreeModalCoord i (traj.etaHat 0) ⬝ᵥ
                G.disagreeModalCoord i (traj.etaHat 0) ≤
              lamMax ^ 2 * ((1 + ε⁻¹) *
                  (G.disagreeModalCoord i (traj.y 0) ⬝ᵥ G.disagreeModalCoord i (traj.y 0)) +
                (1 + ε) * (G.disagreeModalCoord i (traj.err 0) ⬝ᵥ
                  G.disagreeModalCoord i (traj.err 0))) := by
          intro i
          have heta_lap : traj.etaHat 0 = fun v ↦ ∑ u : V, G.lapMatrix ℝ v u •
              ((1 : Matrix (Fin ny) (Fin ny) ℝ) *ᵥ
                (((-1 : ℝ) • (traj.y 0 + traj.err 0)) u)) := by
            ext v c
            have h := congr_fun (estFormationError_eq_kronEye_mulVec G (traj.r 0)
              (traj.yhat 0)) (v, c)
            rw [Function.uncurry_apply_pair, kronEye_mulVec_uncurry] at h
            rw [ClosedLoopTrajectory.etaHat_def, h]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_mulVec,
              Pi.add_apply, Pi.neg_apply, ClosedLoopTrajectory.err_def, estError_apply,
              hr 0, zero_sub]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
          have hdis_eta : G.disagreeModalCoord i (traj.etaHat 0) =
              (-G.laplacianDisagreeEigenvalues i) •
                (G.disagreeModalCoord i (traj.y 0) + G.disagreeModalCoord i (traj.err 0)) := by
            rw [heta_lap, G.disagreeModalCoord_lapMulVec, Matrix.one_mulVec,
              G.disagreeModalCoord_smul, G.disagreeModalCoord_add, smul_smul]
            ext c
            simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            ring
          rw [hdis_eta, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          have hlam_sq : (-G.laplacianDisagreeEigenvalues i) *
              (-G.laplacianDisagreeEigenvalues i) ≤ lamMax ^ 2 := by
            have h0 : 0 ≤ G.laplacianDisagreeEigenvalues i :=
              G.algebraicConnectivity_nonneg.trans
                (G.algebraicConnectivity_le_laplacianDisagreeEigenvalues i)
            have h1 := G.laplacianDisagreeEigenvalues_le_max i
            nlinarith
          have hyoung : (G.disagreeModalCoord i (traj.y 0) + G.disagreeModalCoord i (traj.err 0)) ⬝ᵥ
              (G.disagreeModalCoord i (traj.y 0) + G.disagreeModalCoord i (traj.err 0)) ≤
              (1 + ε⁻¹) * (G.disagreeModalCoord i (traj.y 0) ⬝ᵥ
                  G.disagreeModalCoord i (traj.y 0)) +
                (1 + ε) * (G.disagreeModalCoord i (traj.err 0) ⬝ᵥ
                  G.disagreeModalCoord i (traj.err 0)) := by
            simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hdiff : (1 + ε⁻¹) * (G.disagreeModalCoord i (traj.y 0) j *
                  G.disagreeModalCoord i (traj.y 0) j) +
                (1 + ε) * (G.disagreeModalCoord i (traj.err 0) j *
                  G.disagreeModalCoord i (traj.err 0) j) -
                (G.disagreeModalCoord i (traj.y 0) j + G.disagreeModalCoord i (traj.err 0) j) *
                  (G.disagreeModalCoord i (traj.y 0) j + G.disagreeModalCoord i (traj.err 0) j) =
                ε⁻¹ * (G.disagreeModalCoord i (traj.y 0) j -
                  ε * G.disagreeModalCoord i (traj.err 0) j) ^ 2 := by
              field_simp [hε_pos.ne']; ring
            have hnn : 0 ≤ ε⁻¹ * (G.disagreeModalCoord i (traj.y 0) j -
                ε * G.disagreeModalCoord i (traj.err 0) j) ^ 2 :=
              mul_nonneg (inv_nonneg.mpr hε_pos.le) (sq_nonneg _)
            linarith
          have hnn_d : 0 ≤ (G.disagreeModalCoord i (traj.y 0) +
              G.disagreeModalCoord i (traj.err 0)) ⬝ᵥ
              (G.disagreeModalCoord i (traj.y 0) + G.disagreeModalCoord i (traj.err 0)) :=
            vecNormSq_nonneg _
          have h1 := mul_le_mul_of_nonneg_right hlam_sq hnn_d
          have h2 := mul_le_mul_of_nonneg_left hyoung (sq_nonneg lamMax)
          linarith
        have hsum_bd := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hmod_le i
        rw [sum_disagree_dotProduct_eq_agentVecNormSq_of_agree_zero G
            (agreeModalCoord_etaHat_eq_zero traj 0)] at hsum_bd
        have hy_sum := sum_disagree_dotProduct_le_agentVecNormSq G (traj.y 0)
        have he_sum := (sum_disagree_dotProduct_le_agentVecNormSq G (traj.err 0)).trans
          (agentVecNormSq_estError_le G (het 0))
        rw [← ClosedLoopTrajectory.etaHat_def] at he_sum
        have hsplit : ∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
            lamMax ^ 2 * ((1 + ε⁻¹) *
                (G.disagreeModalCoord i (traj.y 0) ⬝ᵥ G.disagreeModalCoord i (traj.y 0)) +
              (1 + ε) *
                (G.disagreeModalCoord i (traj.err 0) ⬝ᵥ G.disagreeModalCoord i (traj.err 0))) =
            lamMax ^ 2 * (1 + ε⁻¹) * (∑ i, G.disagreeModalCoord i (traj.y 0) ⬝ᵥ
                G.disagreeModalCoord i (traj.y 0)) +
              lamMax ^ 2 * (1 + ε) * (∑ i, G.disagreeModalCoord i (traj.err 0) ⬝ᵥ
                G.disagreeModalCoord i (traj.err 0)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        rw [hsplit] at hsum_bd
        have h1 : lamMax ^ 2 * (1 + ε⁻¹) * (∑ i, G.disagreeModalCoord i (traj.y 0) ⬝ᵥ
              G.disagreeModalCoord i (traj.y 0)) ≤
            lamMax ^ 2 * (1 + ε⁻¹) * agentVecNormSq (traj.y 0) :=
          mul_le_mul_of_nonneg_left hy_sum (by positivity)
        have h2 : lamMax ^ 2 * (1 + ε) * (∑ i, G.disagreeModalCoord i (traj.err 0) ⬝ᵥ
              G.disagreeModalCoord i (traj.err 0)) ≤
            (lamMax ^ 2 * (1 + ε) * σ) * agentVecNormSq (traj.etaHat 0) :=
          (mul_le_mul_of_nonneg_left he_sum (by positivity)).trans_eq (mul_assoc _ _ _).symm
        have hcoef : lamMax ^ 2 * (1 + ε) * σ = 1 - δ / 2 := by
          dsimp only [ε, δ]
          have hσlam_ne : σ * lamMax ^ 2 ≠ 0 := mul_ne_zero hσ.ne' (pow_ne_zero 2 hlam_pos.ne')
          calc lamMax ^ 2 * (1 + (1 - σ * lamMax ^ 2) / (2 * σ * lamMax ^ 2)) * σ
              = σ * lamMax ^ 2 +
                  ((1 - σ * lamMax ^ 2) * (σ * lamMax ^ 2)) / (2 * (σ * lamMax ^ 2)) := by ring
            _ = σ * lamMax ^ 2 + (1 - σ * lamMax ^ 2) / 2 := by
                  rw [mul_div_mul_right _ _ hσlam_ne]
            _ = 1 - (1 - σ * lamMax ^ 2) / 2 := by ring
        rw [hcoef] at h2
        have hlin : (δ / 2) * agentVecNormSq (traj.etaHat 0) ≤
            lamMax ^ 2 * (1 + ε⁻¹) * agentVecNormSq (traj.y 0) := by
          linarith [hsum_bd, h1, h2]
        have hdiv := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ (δ / 2)⁻¹)
        have hL : (δ / 2)⁻¹ * (δ / 2 * agentVecNormSq (traj.etaHat 0)) =
            agentVecNormSq (traj.etaHat 0) := by
          rw [← mul_assoc, inv_mul_cancel₀ (div_ne_zero hδ_pos.ne' (by norm_num)), one_mul]
        have hR : (δ / 2)⁻¹ * (lamMax ^ 2 * (1 + ε⁻¹) * agentVecNormSq (traj.y 0)) =
            C_η * agentVecNormSq (traj.y 0) := by
          dsimp only [C_η]; rw [inv_div]; ring
        rwa [hL, hR] at hdiv
    · refine ⟨0, le_rfl, ?_⟩
      have hny0 : ny = 0 := Nat.eq_zero_of_not_pos hny
      subst hny0
      simp [agentVecNormSq_eq_sum_sq]
  obtain ⟨C_η, hCη_nn, heta_bd⟩ := heta0_bd
  let K_A : ℝ := (s : ℝ) * ∑ l : Fin s, ∑ r : Fin nx, ∑ c : Fin nx, plant.A l r c ^ 2
  let K_BFx : ℝ := (s : ℝ) * ∑ l : Fin s, ∑ r : Fin nx, ∑ c : Fin nx,
    (cert.Bu0 * cert.controller.Fx l) r c ^ 2
  let K_BFz : ℝ := (s : ℝ) * ∑ l : Fin s, ∑ r : Fin nx, ∑ c : Fin ny,
    (cert.Bu0 * cert.controller.Fzeta l) r c ^ 2
  have hKA_nn : 0 ≤ K_A := by positivity
  have hKBFx_nn : 0 ≤ K_BFx := by positivity
  have hKBFz_nn : 0 ≤ K_BFz := by positivity
  have hx1_bd : agentVecNormSq (traj.x 1) ≤
      (3 * K_A + 3 * K_BFx) * agentVecNormSq (traj.x 0) +
        (3 * K_BFz) * agentVecNormSq (traj.zeta 0) := by
    rw [agentVecNormSq_def, agentVecNormSq_def, agentVecNormSq_def]
    have hv : ∀ v : V, vecNormSq (traj.x 1 v) ≤
        (3 * K_A + 3 * K_BFx) * vecNormSq (traj.x 0 v) +
          (3 * K_BFz) * vecNormSq (traj.zeta 0 v) := by
      intro v
      have hst := traj.x_step 0 v
      rw [hw 0, Pi.zero_apply, Matrix.mulVec_zero, add_zero, agentControlInput_def] at hst
      have hαv := traj.alpha_simplex 0 v
      have hBu_eq : plant.evalBu (traj.alpha 0 v) = cert.Bu0 := by
        rw [PolytopicLPVAgent.evalBu_def]
        simp [cert.Bu_const, ← Finset.sum_smul, hαv.2]
      rw [hst, hBu_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      let u1 := plant.evalA (traj.alpha 0 v) *ᵥ traj.x 0 v
      let u2 := (cert.Bu0 * cert.controller.evalFzeta (traj.alpha 0 v)) *ᵥ traj.zeta 0 v
      let u3 := (cert.Bu0 * cert.controller.evalFx (traj.alpha 0 v)) *ᵥ traj.x 0 v
      have htri : vecNormSq (u1 + (u2 + u3)) ≤
          3 * vecNormSq u1 + 3 * vecNormSq u2 + 3 * vecNormSq u3 := by
        simp only [vecNormSq_eq_sum_sq, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        nlinarith [sq_nonneg (u1 i - u2 i), sq_nonneg (u1 i - u3 i), sq_nonneg (u2 i - u3 i)]
      have h1 : vecNormSq u1 ≤ K_A * vecNormSq (traj.x 0 v) := by
        refine (vecNormSq_mulVec_le_frob _ _).trans (mul_le_mul_of_nonneg_right ?_
          (vecNormSq_nonneg _))
        rw [PolytopicLPVAgent.evalA_def]
        exact frob_convex_le plant.A hαv
      have h2 : vecNormSq u2 ≤ K_BFz * vecNormSq (traj.zeta 0 v) := by
        refine (vecNormSq_mulVec_le_frob _ _).trans (mul_le_mul_of_nonneg_right ?_
          (vecNormSq_nonneg _))
        rw [GainScheduledController.evalFzeta_def, Matrix.mul_sum]
        have hsmul : (∑ l : Fin s, cert.Bu0 * (traj.alpha 0 v l • cert.controller.Fzeta l)) =
            ∑ l : Fin s, traj.alpha 0 v l • (cert.Bu0 * cert.controller.Fzeta l) :=
          Finset.sum_congr rfl fun l _ ↦ Matrix.mul_smul _ _ _
        rw [hsmul]
        exact frob_convex_le (fun l ↦ cert.Bu0 * cert.controller.Fzeta l) hαv
      have h3 : vecNormSq u3 ≤ K_BFx * vecNormSq (traj.x 0 v) := by
        refine (vecNormSq_mulVec_le_frob _ _).trans (mul_le_mul_of_nonneg_right ?_
          (vecNormSq_nonneg _))
        rw [GainScheduledController.evalFx_def, Matrix.mul_sum]
        have hsmul : (∑ l : Fin s, cert.Bu0 * (traj.alpha 0 v l • cert.controller.Fx l)) =
            ∑ l : Fin s, traj.alpha 0 v l • (cert.Bu0 * cert.controller.Fx l) :=
          Finset.sum_congr rfl fun l _ ↦ Matrix.mul_smul _ _ _
        rw [hsmul]
        exact frob_convex_le (fun l ↦ cert.Bu0 * cert.controller.Fx l) hαv
      dsimp only [u1, u2, u3] at htri h1 h2 h3
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hv v
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  have hzeta1_bd : agentVecNormSq (traj.zeta 1) ≤
      (2 * C_η * K_Cy) * agentVecNormSq (traj.x 0) + 2 * agentVecNormSq (traj.zeta 0) := by
    have h1 : agentVecNormSq (traj.zeta 1) ≤
        2 * agentVecNormSq (traj.zeta 0) + 2 * agentVecNormSq (traj.etaHat 0) := by
      rw [agentVecNormSq_def, agentVecNormSq_def, agentVecNormSq_def,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hz := traj.zeta_step 0 v
      change vecNormSq (traj.zeta 1 v) ≤ _
      rw [hz, vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      change (traj.zeta 0 v c + traj.etaHat 0 v c) ^ 2 ≤ _
      nlinarith [sq_nonneg (traj.zeta 0 v c - traj.etaHat 0 v c)]
    have heta_x : agentVecNormSq (traj.etaHat 0) ≤ C_η * K_Cy * agentVecNormSq (traj.x 0) := by
      rw [mul_assoc]
      exact heta_bd.trans (mul_le_mul_of_nonneg_left hy0_bd hCη_nn)
    linarith
  have hzt1_bd : agentVecNormSq (traj.ztilde 1) ≤
      (2 * βz ^ 2 * K_Cy) * agentVecNormSq (traj.x 0) +
        (2 * αz ^ 2) * agentVecNormSq (traj.ztilde 0) := by
    have h1 : agentVecNormSq (traj.ztilde 1) ≤
        2 * αz ^ 2 * agentVecNormSq (traj.ztilde 0) +
          2 * βz ^ 2 * agentVecNormSq (traj.y 0) := by
      rw [agentVecNormSq_def, agentVecNormSq_def, agentVecNormSq_def,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hzt := traj.ztilde_step 0 v
      rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have hval : traj.ztilde 1 v c = (-αz) * traj.ztilde 0 v c + (-βz) * traj.y 0 v c := by
        rw [hzt, filterStateNext_def, hr 0, ClosedLoopTrajectory.y_def]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          mul_zero, add_zero]
        ring
      rw [hval]
      nlinarith [sq_nonneg ((-αz) * traj.ztilde 0 v c - (-βz) * traj.y 0 v c)]
    have hy_x : 2 * βz ^ 2 * agentVecNormSq (traj.y 0) ≤
        2 * βz ^ 2 * K_Cy * agentVecNormSq (traj.x 0) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hy0_bd (mul_nonneg (by norm_num) (sq_nonneg βz))
    linarith
  let C₀ : ℝ := max 1 (3 * K_A + 3 * K_BFx + 2 * C_η * K_Cy + 2 * βz ^ 2 * K_Cy +
    3 * K_BFz + 2 + 2 * αz ^ 2)
  have hC₀_pos : 0 < C₀ := by positivity
  have hstep0 : agentVecNormSq (traj.x 1) + agentVecNormSq (traj.zeta 1) +
      agentVecNormSq (traj.ztilde 1) ≤
      C₀ * (agentVecNormSq (traj.x 0) + agentVecNormSq (traj.zeta 0) +
        agentVecNormSq (traj.ztilde 0)) := by
    have hsum := add_le_add (add_le_add hx1_bd hzeta1_bd) hzt1_bd
    have hcx : 3 * K_A + 3 * K_BFx + 2 * C_η * K_Cy + 2 * βz ^ 2 * K_Cy ≤ C₀ := by
      refine le_max_of_le_right ?_
      linarith [show 0 ≤ 3 * K_BFz + 2 + 2 * αz ^ 2 by positivity]
    have hcz : 3 * K_BFz + 2 ≤ C₀ := by
      refine le_max_of_le_right ?_
      linarith [show 0 ≤ 3 * K_A + 3 * K_BFx + 2 * C_η * K_Cy + 2 * βz ^ 2 * K_Cy + 2 * αz ^ 2 by
        positivity]
    have hczt : 2 * αz ^ 2 ≤ C₀ := by
      refine le_max_of_le_right ?_
      linarith [show 0 ≤ 3 * K_A + 3 * K_BFx + 2 * C_η * K_Cy + 2 * βz ^ 2 * K_Cy +
        3 * K_BFz + 2 by positivity]
    have hbound : (3 * K_A + 3 * K_BFx + 2 * C_η * K_Cy + 2 * βz ^ 2 * K_Cy) *
          agentVecNormSq (traj.x 0) +
        (3 * K_BFz + 2) * agentVecNormSq (traj.zeta 0) +
        (2 * αz ^ 2) * agentVecNormSq (traj.ztilde 0) ≤
        C₀ * (agentVecNormSq (traj.x 0) + agentVecNormSq (traj.zeta 0) +
          agentVecNormSq (traj.ztilde 0)) := by
      have hx_le := mul_le_mul_of_nonneg_right hcx (agentVecNormSq_nonneg (traj.x 0))
      have hz_le := mul_le_mul_of_nonneg_right hcz (agentVecNormSq_nonneg (traj.zeta 0))
      have hzt_le := mul_le_mul_of_nonneg_right hczt (agentVecNormSq_nonneg (traj.ztilde 0))
      linarith
    linarith
  let ρ : ℝ := max ρ₁ (1 / 2)
  have hρ0 : 0 ≤ ρ := le_max_of_le_right (by norm_num)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt hρ₁1 (by norm_num)
  let C : ℝ := max 1 (C₁ * C₀ / ρ)
  have hC_pos : 0 < C := by positivity
  have hN0_nn : 0 ≤ agentVecNormSq (traj.x 0) + agentVecNormSq (traj.zeta 0) +
      agentVecNormSq (traj.ztilde 0) :=
    add_nonneg (add_nonneg (agentVecNormSq_nonneg _) (agentVecNormSq_nonneg _))
      (agentVecNormSq_nonneg _)
  refine ⟨C, ρ, hC_pos, hρ0, hρ1, fun k ↦ ?_⟩
  rcases k with _ | k
  · simp only [pow_zero, mul_one]
    exact le_mul_of_one_le_left hN0_nn (le_max_left _ _)
  · have h1 := hdec1 k
    change agentVecNormSq (traj.x (k + 1)) + agentVecNormSq (traj.zeta (k + 1)) +
        agentVecNormSq (traj.ztilde (k + 1)) ≤
      C₁ * ρ₁ ^ k * (agentVecNormSq (traj.x 1) + agentVecNormSq (traj.zeta 1) +
        agentVecNormSq (traj.ztilde 1)) at h1
    have hpow : ρ₁ ^ k ≤ ρ ^ k := pow_le_pow_left₀ hρ₁0 (le_max_left _ _) k
    have hN1_nn : 0 ≤ agentVecNormSq (traj.x 1) + agentVecNormSq (traj.zeta 1) +
        agentVecNormSq (traj.ztilde 1) :=
      add_nonneg (add_nonneg (agentVecNormSq_nonneg _) (agentVecNormSq_nonneg _))
        (agentVecNormSq_nonneg _)
    have h2 : C₁ * ρ₁ ^ k * (agentVecNormSq (traj.x 1) + agentVecNormSq (traj.zeta 1) +
          agentVecNormSq (traj.ztilde 1)) ≤
        C₁ * ρ ^ k * (C₀ * (agentVecNormSq (traj.x 0) + agentVecNormSq (traj.zeta 0) +
          agentVecNormSq (traj.ztilde 0))) := by
      calc C₁ * ρ₁ ^ k * (agentVecNormSq (traj.x 1) + agentVecNormSq (traj.zeta 1) +
              agentVecNormSq (traj.ztilde 1))
          ≤ C₁ * ρ ^ k * (agentVecNormSq (traj.x 1) + agentVecNormSq (traj.zeta 1) +
              agentVecNormSq (traj.ztilde 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC₁.le) hN1_nn
        _ ≤ C₁ * ρ ^ k * (C₀ * (agentVecNormSq (traj.x 0) + agentVecNormSq (traj.zeta 0) +
              agentVecNormSq (traj.ztilde 0))) :=
            mul_le_mul_of_nonneg_left hstep0 (by positivity)
    have hC_ge : C₁ * C₀ / ρ ≤ C := le_max_right _ _
    have h3 : C₁ * ρ ^ k * (C₀ * (agentVecNormSq (traj.x 0) + agentVecNormSq (traj.zeta 0) +
          agentVecNormSq (traj.ztilde 0))) =
        (C₁ * C₀ / ρ) * ρ ^ (k + 1) * (agentVecNormSq (traj.x 0) +
          agentVecNormSq (traj.zeta 0) + agentVecNormSq (traj.ztilde 0)) := by
      rw [pow_succ']
      field_simp [hρ_pos.ne']
    have h4 : (C₁ * C₀ / ρ) * ρ ^ (k + 1) * (agentVecNormSq (traj.x 0) +
          agentVecNormSq (traj.zeta 0) + agentVecNormSq (traj.ztilde 0)) ≤
        C * ρ ^ (k + 1) * (agentVecNormSq (traj.x 0) + agentVecNormSq (traj.zeta 0) +
          agentVecNormSq (traj.ztilde 0)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hρ0 _)) hN0_nn
    exact h1.trans (h2.trans (h3 ▸ h4))

end FullStateStability

end Papers.arxiv_2209_01888
