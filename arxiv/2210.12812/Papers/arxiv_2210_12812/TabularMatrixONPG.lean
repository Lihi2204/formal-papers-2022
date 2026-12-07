module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812v2, https://arxiv.org/abs/2210.12812. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12812.Defs
public import Papers.arxiv_2210_12812.TabularMatrixMWU

/-!
# Symmetric Optimistic NPG for Tabular Matrix Games

Formalization of Section 3.2 and Appendix B.2 of Pattathil, Zhang, and Ozdaglar, *Symmetric
(Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter Convergence*
(`arXiv:2210.12812v2`).

## Main declarations

* `ONPGState`, `onpgStep`, `onpgIter`, `onpgPolicy`, `onpgBarPolicy`: Algorithm 1 (Symmetric
  Optimistic NPG) for tabular two-player zero-sum matrix games.
* `onpg_omwu_thetaBar`, `onpg_omwu_theta`, `onpg_omwu_nuBar`, `onpg_omwu_nu`: exact policy-space
  equivalence between Algorithm 1 and regularized Optimistic Multiplicative Weights Update (OMWU).
* `mirror_step_three_point_kl`: exact three-point KL identity for entropy-regularized softmax
  mirror updates.
* `lemma_distribution_con_cen_bound`, `lemma_distribution_con_cen`: self-contained proof of last-
  iterate KL convergence of Algorithm 1 (Cen et al. 2021, Theorem 1; Lemma B.7 / Appendix B.2).
* `onpg_single_player_contraction`: warm-up exact linear parameter contraction when the opponent
  plays the equilibrium strategy.
* `thm_param_con_frob`, `thm_param_con_dim`, `thm_param_con_linf`: last-iterate parameter
  convergence of Algorithm 1 (Theorem 3.4), both the Frobenius/dimension-corrected `ℓ²` bounds and
  the exact dimension-free `ℓ∞` bound.
* `IsEpsMatrixNE`, `isEpsMatrixNE_of_regSaddle`, `cor_tab_matrix_connect_unreg`,
  `cor_tab_matrix_connect_unreg_log`, `cor_tab_matrix_connect_unreg_mwu`,
  `cor_tab_matrix_connect_unreg_mwu_log`: reduction from both regularized ONPG and non-optimistic
  regularized NPG/MWU to an `ε`-Nash equilibrium of the unregularized zero-sum matrix game
  (Corollary 3.5).

## Source correspondence

`Tabular_Matrix.tex` (Section 3.2: `thm:param_con`,
`cor:tab_matrix_connect_unreg`) and `Appendix.tex` (Appendix B.2:
`alg:optimistic_npg`, `lemma:distribution_con_cen`, proof of `thm:param_con`).

## Formalization Notes

In the proof of Theorem 3.4 (`Appendix.tex` line 414), the `ℓ²` norm of `Q (h* - h̄_{t+1})` is
bounded by `‖Q‖_∞ · ‖h* - h̄_{t+1}‖₁`, which omits a factor of `√|A|` (or replacing `‖Q‖_∞` by the
Frobenius norm `‖Q‖_F`). We prove both the repaired `ℓ²` bounds (`thm_param_con_frob`,
`thm_param_con_dim`) and the exact `ℓ∞` bound (`thm_param_con_linf`) where `‖Q‖_∞` holds without
any dimension factor. See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology ProbabilityTheory MeasureTheory InformationTheory GameTheory
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

/-! ### 1. Algorithm 1: Symmetric Optimistic NPG for tabular matrix games -/

section ONPGDef
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Coupled parameter state `(θ, θ̄, ν, ν̄)` of Symmetric Optimistic NPG (Algorithm 1). -/
structure ONPGState (A B : Type*) where
  /-- Player 1 main parameter `θ_t`. -/
  θ : A → ℝ
  /-- Player 1 optimistic (extrapolated) parameter `θ̄_t`. -/
  θBar : A → ℝ
  /-- Player 2 main parameter `ν_t`. -/
  ν : B → ℝ
  /-- Player 2 optimistic (extrapolated) parameter `ν̄_t`. -/
  νBar : B → ℝ

/-- One iteration of Algorithm 1 (`alg:optimistic_npg`, `Tabular_Matrix.tex` Section 3.2):
```
θ̄_{t+1} = (1 - η τ) θ_t - η Q h_{ν̄_t},       ν̄_{t+1} = (1 - η τ) ν_t + η Qᵀ g_{θ̄_t},
θ_{t+1} = (1 - η τ) θ_t - η Q h_{ν̄_{t+1}},   ν_{t+1} = (1 - η τ) ν_t + η Qᵀ g_{θ̄_{t+1}}.
``` -/
@[expose]
noncomputable def onpgStep (Q : Matrix A B ℝ) (η τ : ℝ) (s : ONPGState A B) : ONPGState A B :=
  let θBar' : A → ℝ := (1 - η * τ) • s.θ - η • (Q *ᵥ softmax s.νBar)
  let νBar' : B → ℝ := (1 - η * τ) • s.ν + η • (Qᵀ *ᵥ softmax s.θBar)
  let θ' : A → ℝ := (1 - η * τ) • s.θ - η • (Q *ᵥ softmax νBar')
  let ν' : B → ℝ := (1 - η * τ) • s.ν + η • (Qᵀ *ᵥ softmax θBar')
  ⟨θ', θBar', ν', νBar'⟩

/-- Iterates of Algorithm 1 initialized with `θ̄₀ = θ₀` and `ν̄₀ = ν₀`
(`Tabular_Matrix.tex` Section 3.2; Algorithm 1 uses `θ₀ = 0, ν₀ = 0`). -/
@[expose] noncomputable def onpgIter (Q : Matrix A B ℝ) (η τ : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) :
    ℕ → ONPGState A B
  | 0 => ⟨θ₀, θ₀, ν₀, ν₀⟩
  | t + 1 => onpgStep Q η τ (onpgIter Q η τ θ₀ ν₀ t)

/-- Main softmax policy pair `z_t = (g_{θ_t}, h_{ν_t})` associated with an `ONPGState`. -/
@[expose] noncomputable def onpgPolicy (s : ONPGState A B) : (A → ℝ) × (B → ℝ) :=
  (softmax s.θ, softmax s.ν)

/-- Optimistic softmax policy pair `z̄_t = (g_{θ̄_t}, h_{ν̄_t})` associated with an `ONPGState`. -/
@[expose] noncomputable def onpgBarPolicy (s : ONPGState A B) : (A → ℝ) × (B → ℝ) :=
  (softmax s.θBar, softmax s.νBar)

/-- Initial state of `onpgIter` satisfies `θ̄₀ = θ₀` and `ν̄₀ = ν₀`. -/
@[simp] theorem onpgIter_zero (Q : Matrix A B ℝ) (η τ : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) :
    onpgIter Q η τ θ₀ ν₀ 0 = ⟨θ₀, θ₀, ν₀, ν₀⟩ := rfl

/-- Recursive step equation for `onpgIter`. -/
theorem onpgIter_succ (Q : Matrix A B ℝ) (η τ : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    onpgIter Q η τ θ₀ ν₀ (t + 1) = onpgStep Q η τ (onpgIter Q η τ θ₀ ν₀ t) := rfl

/-- Explicit `θ̄` update formula for `onpgIter`. -/
theorem onpgIter_thetaBar_succ (Q : Matrix A B ℝ) (η τ : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    (onpgIter Q η τ θ₀ ν₀ (t + 1)).θBar =
      (1 - η * τ) • (onpgIter Q η τ θ₀ ν₀ t).θ -
        η • (Q *ᵥ softmax (onpgIter Q η τ θ₀ ν₀ t).νBar) := rfl

/-- Explicit `ν̄` update formula for `onpgIter`. -/
theorem onpgIter_nuBar_succ (Q : Matrix A B ℝ) (η τ : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    (onpgIter Q η τ θ₀ ν₀ (t + 1)).νBar =
      (1 - η * τ) • (onpgIter Q η τ θ₀ ν₀ t).ν +
        η • (Qᵀ *ᵥ softmax (onpgIter Q η τ θ₀ ν₀ t).θBar) := rfl

/-- Explicit `θ` update formula for `onpgIter`. -/
theorem onpgIter_theta_succ (Q : Matrix A B ℝ) (η τ : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    (onpgIter Q η τ θ₀ ν₀ (t + 1)).θ =
      (1 - η * τ) • (onpgIter Q η τ θ₀ ν₀ t).θ -
        η • (Q *ᵥ softmax (onpgIter Q η τ θ₀ ν₀ (t + 1)).νBar) := rfl

/-- Explicit `ν` update formula for `onpgIter`. -/
theorem onpgIter_nu_succ (Q : Matrix A B ℝ) (η τ : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    (onpgIter Q η τ θ₀ ν₀ (t + 1)).ν =
      (1 - η * τ) • (onpgIter Q η τ θ₀ ν₀ t).ν +
        η • (Qᵀ *ᵥ softmax (onpgIter Q η τ θ₀ ν₀ (t + 1)).θBar) := rfl

end ONPGDef

/-! ### 2. Policy-space OMWU equivalence and three-point KL identity -/

section OMWUAndThreePoint
variable {A B : Type*} [Fintype A] [Fintype B]

/-- General softmax proportionality for a damped-exponential parameter update `θ⁺ = r • θ + c`:
`softmax (r • θ + c) a = Z * (softmax θ a) ^ r * exp (c a)` for a positive constant `Z`. -/
theorem softmax_damped_add_proportional [Nonempty A] (r : ℝ) (θ c : A → ℝ) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ a : A,
      softmax (r • θ + c) a = Z * (softmax θ a) ^ r * Real.exp (c a) := by
  have hZ1 : 0 < ∑ b : A, Real.exp (θ b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZ2 : 0 < ∑ b : A, Real.exp ((r • θ + c) b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine ⟨(∑ b : A, Real.exp (θ b)) ^ r / ∑ b : A, Real.exp ((r • θ + c) b),
    div_pos (Real.rpow_pos_of_pos hZ1 r) hZ2, fun a ↦ ?_⟩
  rw [softmax_apply, softmax_apply, Real.div_rpow (Real.exp_pos (θ a)).le hZ1.le,
    ← Real.exp_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add]
  have hpow_ne : (∑ b : A, Real.exp (θ b)) ^ r ≠ 0 := (Real.rpow_pos_of_pos hZ1 r).ne'
  field_simp [hZ2.ne', hpow_ne]

/-- Policy-space OMWU proportionality for `ḡ_{t+1}` (`Appendix.tex` lines 326–337):
`ḡ_{t+1}(a) ∝ g_t(a)^{1 - η τ} exp(-η [Q h̄_t]_a)`. -/
theorem onpg_omwu_thetaBar [Nonempty A] (Q : Matrix A B ℝ) (η τ : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ a : A,
      softmax (onpgIter Q η τ θ₀ ν₀ (t + 1)).θBar a =
        Z * (softmax (onpgIter Q η τ θ₀ ν₀ t).θ a) ^ (1 - η * τ) *
          Real.exp (-η * (Q *ᵥ softmax (onpgIter Q η τ θ₀ ν₀ t).νBar) a) := by
  rw [onpgIter_thetaBar_succ, sub_eq_add_neg]
  simpa [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul] using
    softmax_damped_add_proportional (1 - η * τ) (onpgIter Q η τ θ₀ ν₀ t).θ
      (-(η • (Q *ᵥ softmax (onpgIter Q η τ θ₀ ν₀ t).νBar)))

/-- Policy-space OMWU proportionality for `g_{t+1}` (`Appendix.tex` line 340):
`g_{t+1}(a) ∝ g_t(a)^{1 - η τ} exp(-η [Q h̄_{t+1}]_a)`. -/
theorem onpg_omwu_theta [Nonempty A] (Q : Matrix A B ℝ) (η τ : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ a : A,
      softmax (onpgIter Q η τ θ₀ ν₀ (t + 1)).θ a =
        Z * (softmax (onpgIter Q η τ θ₀ ν₀ t).θ a) ^ (1 - η * τ) *
          Real.exp (-η * (Q *ᵥ softmax (onpgIter Q η τ θ₀ ν₀ (t + 1)).νBar) a) := by
  rw [onpgIter_theta_succ, sub_eq_add_neg]
  simpa [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul] using
    softmax_damped_add_proportional (1 - η * τ) (onpgIter Q η τ θ₀ ν₀ t).θ
      (-(η • (Q *ᵥ softmax (onpgIter Q η τ θ₀ ν₀ (t + 1)).νBar)))

/-- Policy-space OMWU proportionality for `h̄_{t+1}` (`Appendix.tex` line 341):
`h̄_{t+1}(b) ∝ h_t(b)^{1 - η τ} exp(η [Qᵀ ḡ_t]_b)`. -/
theorem onpg_omwu_nuBar [Nonempty B] (Q : Matrix A B ℝ) (η τ : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ b : B,
      softmax (onpgIter Q η τ θ₀ ν₀ (t + 1)).νBar b =
        Z * (softmax (onpgIter Q η τ θ₀ ν₀ t).ν b) ^ (1 - η * τ) *
          Real.exp (η * (Qᵀ *ᵥ softmax (onpgIter Q η τ θ₀ ν₀ t).θBar) b) := by
  rw [onpgIter_nuBar_succ]
  simpa [Pi.smul_apply, smul_eq_mul] using
    softmax_damped_add_proportional (1 - η * τ) (onpgIter Q η τ θ₀ ν₀ t).ν
      (η • (Qᵀ *ᵥ softmax (onpgIter Q η τ θ₀ ν₀ t).θBar))

/-- Policy-space OMWU proportionality for `h_{t+1}` (`Appendix.tex` line 342):
`h_{t+1}(b) ∝ h_t(b)^{1 - η τ} exp(η [Qᵀ ḡ_{t+1}]_b)`. -/
theorem onpg_omwu_nu [Nonempty B] (Q : Matrix A B ℝ) (η τ : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ b : B,
      softmax (onpgIter Q η τ θ₀ ν₀ (t + 1)).ν b =
        Z * (softmax (onpgIter Q η τ θ₀ ν₀ t).ν b) ^ (1 - η * τ) *
          Real.exp (η * (Qᵀ *ᵥ softmax (onpgIter Q η τ θ₀ ν₀ (t + 1)).θBar) b) := by
  rw [onpgIter_nu_succ]
  simpa [Pi.smul_apply, smul_eq_mul] using
    softmax_damped_add_proportional (1 - η * τ) (onpgIter Q η τ θ₀ ν₀ t).ν
      (η • (Qᵀ *ᵥ softmax (onpgIter Q η τ θ₀ ν₀ (t + 1)).θBar))

/-- **Exact three-point KL identity** for an entropy-regularized softmax mirror step
`θ⁺ = (1 - η τ) • θ - η • c`: for any probability distribution `q`,
```
η ⟨c, p⁺ - q⟩ + η τ (H(q) - H(p⁺))
  = (1 - η τ) KL(q ‖ p) - KL(q ‖ p⁺) - (1 - η τ) KL(p⁺ ‖ p),
```
where `p = softmax θ` and `p⁺ = softmax θ⁺`. -/
theorem mirror_step_three_point_kl [Nonempty A] (η τ : ℝ) (θ c : A → ℝ)
    {q : A → ℝ} (hq : IsProbDist q) :
    let p := softmax θ
    let p' := softmax ((1 - η * τ) • θ - η • c)
    η * vecInner c (p' - q) + η * τ * (shannonEntropy q - shannonEntropy p') =
      (1 - η * τ) * discreteKLDiv q p - discreteKLDiv q p' -
        (1 - η * τ) * discreteKLDiv p' p := by
  intro p p'
  have hp' : IsProbDist p' := isProbDist_softmax _
  have hlog_p : ∀ a, Real.log (p a) = θ a - Real.log (∑ b, Real.exp (θ b)) :=
    fun a ↦ log_softmax θ a
  have hlog_p' : ∀ a, Real.log (p' a) =
      (1 - η * τ) * θ a - η * c a - Real.log (∑ b, Real.exp (((1 - η * τ) • θ - η • c) b)) :=
    fun a ↦ log_softmax ((1 - η * τ) • θ - η • c) a
  set K : ℝ := (1 - η * τ) * Real.log (∑ b, Real.exp (θ b)) -
      Real.log (∑ b, Real.exp (((1 - η * τ) • θ - η • c) b))
  have hcomb : ∀ a, Real.log (p' a) - (1 - η * τ) * Real.log (p a) = -η * c a + K := fun a ↦ by
    rw [hlog_p' a, hlog_p a]; simp only [K]; ring
  have hinner : vecInner (fun a ↦ Real.log (p' a) - (1 - η * τ) * Real.log (p a)) (p' - q) =
      -η * vecInner c (p' - q) := by
    have hconst := vecInner_const_sub_eq_zero K hp' hq
    have hfun : (fun a ↦ Real.log (p' a) - (1 - η * τ) * Real.log (p a)) =
        (-η) • c + fun _ ↦ K := funext fun a ↦ by simp [hcomb a]
    rw [hfun, vecInner_add_left, vecInner_smul_left, hconst, add_zero]
  have hexpand : vecInner (fun a ↦ Real.log (p' a) - (1 - η * τ) * Real.log (p a)) (p' - q) =
      -shannonEntropy p' - vecInner q (fun a ↦ Real.log (p' a)) -
        (1 - η * τ) * vecInner p' (fun a ↦ Real.log (p a)) +
        (1 - η * τ) * vecInner q (fun a ↦ Real.log (p a)) := by
    rw [shannonEntropy_eq_neg_sum_mul_log, neg_neg]
    simp only [vecInner_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [discreteKLDiv_eq_neg_shannonEntropy_sub (softmax_pos θ),
    discreteKLDiv_eq_neg_shannonEntropy_sub (softmax_pos _),
    discreteKLDiv_eq_neg_shannonEntropy_sub (softmax_pos θ)]
  linarith

/-- Difference of KL divergences to two softmax policies:
`KL(q ‖ softmax θ₁) - KL(q ‖ softmax θ₂) + KL(softmax θ₁ ‖ softmax θ₂)
  = vecInner (q - softmax θ₁) (θ₂ - θ₁)`. -/
theorem discreteKLDiv_softmax_sub_eq [Nonempty A] (θ₁ θ₂ : A → ℝ) {q : A → ℝ} (hq : IsProbDist q) :
    discreteKLDiv q (softmax θ₁) - discreteKLDiv q (softmax θ₂) +
        discreteKLDiv (softmax θ₁) (softmax θ₂) =
      vecInner (q - softmax θ₁) (θ₂ - θ₁) := by
  have hp1 : IsProbDist (softmax θ₁) := isProbDist_softmax θ₁
  set C : ℝ := Real.log (∑ b, Real.exp (θ₁ b)) - Real.log (∑ b, Real.exp (θ₂ b))
  have hlog : ∀ a, Real.log (softmax θ₂ a) - Real.log (softmax θ₁ a) = (θ₂ a - θ₁ a) + C := by
    intro a; rw [log_softmax θ₂ a, log_softmax θ₁ a]; simp only [C]; ring
  rw [discreteKLDiv_eq_neg_shannonEntropy_sub (softmax_pos θ₁),
    discreteKLDiv_eq_neg_shannonEntropy_sub (softmax_pos θ₂),
    discreteKLDiv_eq_neg_shannonEntropy_sub (softmax_pos θ₂)]
  have hconst := vecInner_const_sub_eq_zero C hq hp1
  rw [vecInner_comm] at hconst
  have hlhs : (-shannonEntropy q - vecInner q (fun a ↦ Real.log (softmax θ₁ a))) -
      (-shannonEntropy q - vecInner q (fun a ↦ Real.log (softmax θ₂ a))) +
      (-shannonEntropy (softmax θ₁) - vecInner (softmax θ₁) (fun a ↦ Real.log (softmax θ₂ a))) =
      vecInner (q - softmax θ₁) (fun a ↦ Real.log (softmax θ₂ a) - Real.log (softmax θ₁ a)) := by
    rw [shannonEntropy_eq_neg_sum_mul_log (softmax θ₁), neg_neg]
    simp only [vecInner_apply, Pi.sub_apply]
    have h1 : (-shannonEntropy q - ∑ a, q a * Real.log (softmax θ₁ a)) -
        (-shannonEntropy q - ∑ a, q a * Real.log (softmax θ₂ a)) +
        (∑ a, softmax θ₁ a * Real.log (softmax θ₁ a) -
          ∑ a, softmax θ₁ a * Real.log (softmax θ₂ a)) =
        (∑ a, q a * Real.log (softmax θ₂ a) - ∑ a, q a * Real.log (softmax θ₁ a)) +
        (∑ a, softmax θ₁ a * Real.log (softmax θ₁ a) -
          ∑ a, softmax θ₁ a * Real.log (softmax θ₂ a)) := by ring
    rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hlhs]
  have hfun : (fun a ↦ Real.log (softmax θ₂ a) - Real.log (softmax θ₁ a)) =
      (θ₂ - θ₁) + fun _ ↦ C := funext fun a ↦ by simp [hlog a]
  rw [hfun, vecInner_add_right, hconst, add_zero]

end OMWUAndThreePoint

/-! ### 3. Last-iterate policy KL convergence (Cen et al. 2021, Theorem 1 / Lemma B.7) -/

section PolicyConvergence
variable {A B : Type*} [Fintype A] [Fintype B]

private lemma onpg_one_step_kl_identity [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) (η : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    {gStar : A → ℝ} {hStar : B → ℝ} (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) (t : ℕ) :
    let s := onpgIter Q η τ θ₀ ν₀ t
    let s' := onpgIter Q η τ θ₀ ν₀ (t + 1)
    let zStar := (gStar, hStar)
    let z := onpgPolicy s
    let z' := onpgPolicy s'
    let zBar := onpgBarPolicy s
    let zBar' := onpgBarPolicy s'
    pairKL zStar z' + pairKL z' zBar' + (1 - η * τ) * pairKL zBar' z +
        η * τ * pairKL zBar' zStar =
      (1 - η * τ) * pairKL zStar z +
        η * (vecInner (zBar'.1 - z'.1) (Q *ᵥ (zBar'.2 - zBar.2)) +
          vecInner (z'.2 - zBar'.2) (Qᵀ *ᵥ (zBar'.1 - zBar.1))) := by
  intro s s' zStar z z' zBar zBar'
  have hg1 := mirror_step_three_point_kl η τ s.θ (Q *ᵥ zBar.2) (isProbDist_softmax s'.θ)
  have hg2 := mirror_step_three_point_kl η τ s.θ (Q *ᵥ zBar'.2) hgStar
  have hh1 := mirror_step_three_point_kl η τ s.ν (-(Qᵀ *ᵥ zBar.1)) (isProbDist_softmax s'.ν)
  have hh2 := mirror_step_three_point_kl η τ s.ν (-(Qᵀ *ᵥ zBar'.1)) hhStar
  have hθBar : (1 - η * τ) • s.θ - η • (Q *ᵥ zBar.2) = s'.θBar := rfl
  have hθ : (1 - η * τ) • s.θ - η • (Q *ᵥ zBar'.2) = s'.θ := rfl
  have hνBar : (1 - η * τ) • s.ν - η • (-(Qᵀ *ᵥ zBar.1)) = s'.νBar := by
    rw [smul_neg, sub_neg_eq_add]; rfl
  have hν : (1 - η * τ) • s.ν - η • (-(Qᵀ *ᵥ zBar'.1)) = s'.ν := by
    rw [smul_neg, sub_neg_eq_add]; rfl
  rw [hθBar] at hg1; rw [hθ] at hg2; rw [hνBar] at hh1; rw [hν] at hh2
  dsimp only at hg1 hg2 hh1 hh2
  have hneg_inner : ∀ (u v : B → ℝ), vecInner (-u) v = -vecInner u v := fun u v ↦ by
    simp [vecInner_apply, Finset.sum_neg_distrib]
  rw [hneg_inner] at hh1 hh2
  have hgap1 := entrRegMatrixPayoff_sub_saddle_eq Q hτ hgStar hhStar
    (isProbDist_softmax s'.θBar) hhStar hs
  have hgap2 := entrRegMatrixPayoff_sub_saddle_eq Q hτ hgStar hhStar
    hgStar (isProbDist_softmax s'.νBar) hs
  have hzero1 : matrixPayoff Q (softmax s'.θBar - gStar) (hStar - hStar) = 0 := by
    simp [matrixPayoff_def]
  have hzero2 : matrixPayoff Q (gStar - gStar) (softmax s'.νBar - hStar) = 0 := by
    simp [matrixPayoff_def]
  rw [hzero1, discreteKLDiv_self, mul_zero, zero_add, sub_zero] at hgap1
  rw [hzero2, discreteKLDiv_self, mul_zero, zero_add, zero_sub] at hgap2
  have hcross_g : vecInner (Q *ᵥ zBar.2) (zBar'.1 - z'.1) +
      vecInner (Q *ᵥ zBar'.2) (z'.1 - gStar) =
      vecInner (Q *ᵥ zBar'.2) (zBar'.1 - gStar) -
        vecInner (zBar'.1 - z'.1) (Q *ᵥ (zBar'.2 - zBar.2)) := by
    rw [vecInner_comm (zBar'.1 - z'.1), Matrix.mulVec_sub, vecInner_sub_left]
    simp only [vecInner_sub_right]
    ring
  have hcross_h : -(vecInner (Qᵀ *ᵥ zBar.1) (zBar'.2 - z'.2) +
      vecInner (Qᵀ *ᵥ zBar'.1) (z'.2 - hStar)) =
      -vecInner (Qᵀ *ᵥ zBar'.1) (zBar'.2 - hStar) -
        vecInner (z'.2 - zBar'.2) (Qᵀ *ᵥ (zBar'.1 - zBar.1)) := by
    rw [vecInner_comm (z'.2 - zBar'.2), Matrix.mulVec_sub, vecInner_sub_left]
    simp only [vecInner_sub_right]
    ring
  have hbilin : vecInner (Q *ᵥ zBar'.2) (zBar'.1 - gStar) -
      vecInner (Qᵀ *ᵥ zBar'.1) (zBar'.2 - hStar) =
      matrixPayoff Q zBar'.1 hStar - matrixPayoff Q gStar zBar'.2 := by
    rw [vecInner_sub_right, vecInner_sub_right, vecInner_comm (Q *ᵥ zBar'.2),
      vecInner_comm (Q *ᵥ zBar'.2), ← matrixPayoff_eq_vecInner_mulVec,
      ← matrixPayoff_eq_vecInner_mulVec, ← matrixPayoff_eq_vecInner_transpose_mulVec,
      ← matrixPayoff_eq_vecInner_transpose_mulVec]
    ring
  have hsaddle_sum :
      (matrixPayoff Q zBar'.1 hStar - matrixPayoff Q gStar zBar'.2) +
        τ * (shannonEntropy gStar - shannonEntropy zBar'.1) +
        τ * (shannonEntropy hStar - shannonEntropy zBar'.2) =
      τ * pairKL zBar' zStar := by
    simp only [entrRegMatrixPayoff_def] at hgap1 hgap2
    simp only [pairKL_def, zBar', zStar, onpgBarPolicy]
    linarith
  have hcomb : η * (vecInner (Q *ᵥ zBar.2) (zBar'.1 - z'.1) +
      vecInner (Q *ᵥ zBar'.2) (z'.1 - gStar) -
      vecInner (Qᵀ *ᵥ zBar.1) (zBar'.2 - z'.2) -
      vecInner (Qᵀ *ᵥ zBar'.1) (z'.2 - hStar) +
      τ * (shannonEntropy gStar - shannonEntropy zBar'.1) +
      τ * (shannonEntropy hStar - shannonEntropy zBar'.2)) =
      η * (τ * pairKL zBar' zStar -
        vecInner (zBar'.1 - z'.1) (Q *ᵥ (zBar'.2 - zBar.2)) -
        vecInner (z'.2 - zBar'.2) (Qᵀ *ᵥ (zBar'.1 - zBar.1))) := by
    congr 1; linarith
  simp only [pairKL_def] at hcomb ⊢
  dsimp only [zStar, z, z', zBar, zBar', onpgPolicy, onpgBarPolicy] at hg1 hg2 hh1 hh2 hcomb ⊢
  linarith

private lemma cross_term_young_kl (Q : Matrix A B ℝ)
    {M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hQb : ∀ p q : B → ℝ, IsProbDist p → IsProbDist q →
      ‖Q *ᵥ (p - q)‖ ≤ M * GameTheory.l1NormVec (p - q))
    {g₁ g₂ : A → ℝ} {h₁ h₂ h₃ : B → ℝ}
    (hg₁ : IsProbDist g₁) (hg₂ : IsProbDist g₂)
    (hh₁ : IsProbDist h₁) (hh₂ : IsProbDist h₂) (hh₃ : IsProbDist h₃)
    (hsupp_g : ∀ a, g₁ a = 0 → g₂ a = 0)
    (hsupp_h1 : ∀ b, h₂ b = 0 → h₁ b = 0)
    (hsupp_h2 : ∀ b, h₃ b = 0 → h₂ b = 0) :
    η * vecInner (g₁ - g₂) (Q *ᵥ (h₁ - h₃)) ≤
      (1 / 2 : ℝ) * discreteKLDiv g₂ g₁ +
        4 * (η * M) ^ 2 * (discreteKLDiv h₁ h₂ + discreteKLDiv h₂ h₃) := by
  have hholder : |vecInner (g₁ - g₂) (Q *ᵥ (h₁ - h₃))| ≤
      GameTheory.l1NormVec (g₁ - g₂) * ‖Q *ᵥ (h₁ - h₃)‖ :=
    GameTheory.abs_sum_mul_le_l1NormVec_mul_norm (g₁ - g₂) (Q *ᵥ (h₁ - h₃))
  have hQ_le := hQb h₁ h₃ hh₁ hh₃
  have htri : GameTheory.l1NormVec (h₁ - h₃) ≤
      GameTheory.l1NormVec (h₁ - h₂) + GameTheory.l1NormVec (h₂ - h₃) := by
    have hrew : h₁ - h₃ = (h₁ - h₂) + (h₂ - h₃) := by ext b; simp
    rw [hrew]; exact GameTheory.l1NormVec_add_le _ _
  have hpin_g : GameTheory.l1NormVec (g₁ - g₂) ^ 2 ≤ 2 * discreteKLDiv g₂ g₁ := by
    rw [GameTheory.l1NormVec_sub_comm]
    exact l1NormVec_sq_le_two_mul_discreteKLDiv hg₂ hg₁ hsupp_g
  have hpin_h1 : GameTheory.l1NormVec (h₁ - h₂) ^ 2 ≤ 2 * discreteKLDiv h₁ h₂ :=
    l1NormVec_sq_le_two_mul_discreteKLDiv hh₁ hh₂ hsupp_h1
  have hpin_h2 : GameTheory.l1NormVec (h₂ - h₃) ^ 2 ≤ 2 * discreteKLDiv h₂ h₃ :=
    l1NormVec_sq_le_two_mul_discreteKLDiv hh₂ hh₃ hsupp_h2
  set x := GameTheory.l1NormVec (g₁ - g₂)
  set y := GameTheory.l1NormVec (h₁ - h₂)
  set z := GameTheory.l1NormVec (h₂ - h₃)
  have hx : 0 ≤ x := GameTheory.l1NormVec_nonneg _
  have h1 : η * vecInner (g₁ - g₂) (Q *ᵥ (h₁ - h₃)) ≤ η * M * x * (y + z) := by
    have hle1 : vecInner (g₁ - g₂) (Q *ᵥ (h₁ - h₃)) ≤ x * (M * GameTheory.l1NormVec (h₁ - h₃)) :=
      (le_abs_self _).trans (hholder.trans (mul_le_mul_of_nonneg_left hQ_le hx))
    have hle2 : x * (M * GameTheory.l1NormVec (h₁ - h₃)) ≤ x * (M * (y + z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hM) hx
    calc η * vecInner (g₁ - g₂) (Q *ᵥ (h₁ - h₃))
        ≤ η * (x * (M * (y + z))) := mul_le_mul_of_nonneg_left (hle1.trans hle2) hη
      _ = η * M * x * (y + z) := by ring
  have h2 : η * M * x * (y + z) ≤ (1 / 4 : ℝ) * x ^ 2 + (η * M) ^ 2 * (y + z) ^ 2 := by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * x - η * M * (y + z))]
  have h3 : (y + z) ^ 2 ≤ 2 * (y ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (y - z)]
  nlinarith [sq_nonneg (η * M)]

/-- **Parameterized policy KL convergence (Cen et al. 2021, Theorem 1 / Lemma B.7)**:
for any constant `M ≥ 0` bounding `Q` and `Qᵀ` on probability-distribution differences (covering
both `M = ‖Q‖` and any shifted matrix `M = ‖Q - c 1 1ᵀ‖`), if `0 < η`, `0 < τ`,
`2 * η * (τ + M) ≤ 1`, and `4 * η * M ≤ 1`, then Algorithm 1 satisfies:
```
pairKL z* z_t + (1/2) * pairKL z_t z̄_t ≤ (1 - η τ)^t * pairKL z* z_0
```
and
```
max { pairKL z* z_t, (1/2) * pairKL z* z̄_{t+1} } ≤ (1 - η τ)^t * pairKL z* z_0.
``` -/
theorem lemma_distribution_con_cen_bound [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ η M : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hM : 0 ≤ M)
    (hstep1 : 2 * η * (τ + M) ≤ 1) (hstep2 : 4 * η * M ≤ 1)
    (hQb : ∀ p q : B → ℝ, IsProbDist p → IsProbDist q →
      ‖Q *ᵥ (p - q)‖ ≤ M * GameTheory.l1NormVec (p - q))
    (hQa : ∀ p q : A → ℝ, IsProbDist p → IsProbDist q →
      ‖Qᵀ *ᵥ (p - q)‖ ≤ M * GameTheory.l1NormVec (p - q))
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    {gStar : A → ℝ} {hStar : B → ℝ} (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) :
    let zStar := (gStar, hStar)
    let z0 := onpgPolicy (onpgIter Q η τ θ₀ ν₀ 0)
    ∀ t : ℕ,
      let s := onpgIter Q η τ θ₀ ν₀ t
      let s' := onpgIter Q η τ θ₀ ν₀ (t + 1)
      pairKL zStar (onpgPolicy s) + (1 / 2 : ℝ) * pairKL (onpgPolicy s) (onpgBarPolicy s) ≤
        (1 - η * τ) ^ t * pairKL zStar z0 ∧
      pairKL zStar (onpgPolicy s) ≤ (1 - η * τ) ^ t * pairKL zStar z0 ∧
      (1 / 2 : ℝ) * pairKL zStar (onpgBarPolicy s') ≤ (1 - η * τ) ^ t * pairKL zStar z0 := by
  intro zStar z0
  have hηM_nn : 0 ≤ η * M := mul_nonneg hη.le hM
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have h1m_nn : 0 ≤ 1 - η * τ := by nlinarith
  have hcoeff1 : 8 * (η * M) ^ 2 ≤ 1 - η * τ := by nlinarith
  have hcoeff2 : 8 * (η * M) ^ 2 ≤ (1 / 2 : ℝ) := by nlinarith
  have hcoeff3 : 4 * (η * M) ^ 2 ≤ (1 - η * τ) / 2 := by linarith
  have hstep_full : ∀ t : ℕ,
      let s := onpgIter Q η τ θ₀ ν₀ t
      let s' := onpgIter Q η τ θ₀ ν₀ (t + 1)
      pairKL zStar (onpgPolicy s') + (1 / 2 : ℝ) * pairKL (onpgPolicy s') (onpgBarPolicy s') +
          (1 - η * τ - 4 * (η * M) ^ 2) * pairKL (onpgBarPolicy s') (onpgPolicy s) ≤
        (1 - η * τ) * pairKL zStar (onpgPolicy s) +
          4 * (η * M) ^ 2 * pairKL (onpgPolicy s) (onpgBarPolicy s) := by
    intro t s s'
    have hid := onpg_one_step_kl_identity Q hτ η θ₀ ν₀ hgStar hhStar hs t
    dsimp only [] at hid
    have hc1 := cross_term_young_kl Q hM hη.le hQb
      (isProbDist_softmax s'.θBar) (isProbDist_softmax s'.θ)
      (isProbDist_softmax s'.νBar) (isProbDist_softmax s.ν) (isProbDist_softmax s.νBar)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
    have hc2_raw := cross_term_young_kl Qᵀ hM hη.le hQa
      (isProbDist_softmax s'.νBar) (isProbDist_softmax s'.ν)
      (isProbDist_softmax s'.θBar) (isProbDist_softmax s.θ) (isProbDist_softmax s.θBar)
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
    have hflip : vecInner (softmax s'.ν - softmax s'.νBar)
        (Qᵀ *ᵥ (softmax s'.θBar - softmax s.θBar)) =
        -vecInner (softmax s'.νBar - softmax s'.ν)
          (Qᵀ *ᵥ (softmax s'.θBar - softmax s.θBar)) := by
      simp only [vecInner_apply, Pi.sub_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hc2 : η * vecInner (softmax s'.ν - softmax s'.νBar)
        (Qᵀ *ᵥ (softmax s'.θBar - softmax s.θBar)) ≤
        (1 / 2 : ℝ) * discreteKLDiv (softmax s'.ν) (softmax s'.νBar) +
          4 * (η * M) ^ 2 * (discreteKLDiv (softmax s'.θBar) (softmax s.θ) +
            discreteKLDiv (softmax s.θ) (softmax s.θBar)) := by
      have hneg := cross_term_young_kl (-Qᵀ) hM hη.le
        (fun p q hp hq ↦ by simpa [Matrix.neg_mulVec, norm_neg] using hQa p q hp hq)
        (isProbDist_softmax s'.νBar) (isProbDist_softmax s'.ν)
        (isProbDist_softmax s'.θBar) (isProbDist_softmax s.θ) (isProbDist_softmax s.θBar)
        (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      have heq : vecInner (softmax s'.νBar - softmax s'.ν)
          ((-Qᵀ) *ᵥ (softmax s'.θBar - softmax s.θBar)) =
          vecInner (softmax s'.ν - softmax s'.νBar)
            (Qᵀ *ᵥ (softmax s'.θBar - softmax s.θBar)) := by
        rw [Matrix.neg_mulVec, hflip]; simp [vecInner_apply, Finset.sum_neg_distrib]
      rwa [heq] at hneg
    have hkl_bar_nn : 0 ≤ pairKL (onpgBarPolicy s') zStar :=
      pairKL_nonneg (isProbDist_softmax _) (isProbDist_softmax _) hgStar hhStar
        (fun a ha ↦ by
          dsimp only [zStar] at ha
          obtain ⟨hg_sm, _⟩ := (entrRegMatrixPayoff_saddle_iff_softmax Q hτ hgStar hhStar).mp hs
          rw [hg_sm] at ha; exact absurd ha (softmax_pos _ a).ne')
        (fun b hb ↦ by
          dsimp only [zStar] at hb
          obtain ⟨_, hh_sm⟩ := (entrRegMatrixPayoff_saddle_iff_softmax Q hτ hgStar hhStar).mp hs
          rw [hh_sm] at hb; exact absurd hb (softmax_pos _ b).ne')
    simp only [pairKL_def, onpgPolicy, onpgBarPolicy] at hid hkl_bar_nn ⊢
    nlinarith
  have hpot : ∀ t : ℕ,
      let s := onpgIter Q η τ θ₀ ν₀ t
      pairKL zStar (onpgPolicy s) + (1 / 2 : ℝ) * pairKL (onpgPolicy s) (onpgBarPolicy s) ≤
        (1 - η * τ) ^ t * pairKL zStar z0 := by
    intro t
    induction t with
    | zero =>
      simp only [pow_zero, one_mul, onpgIter_zero, onpgPolicy, onpgBarPolicy, z0, pairKL_self,
        mul_zero, add_zero, le_refl]
    | succ t ih =>
      set s := onpgIter Q η τ θ₀ ν₀ t
      set s' := onpgIter Q η τ θ₀ ν₀ (t + 1)
      have hsf := hstep_full t
      have hkl_nn1 : 0 ≤ pairKL (onpgBarPolicy s') (onpgPolicy s) :=
        pairKL_nonneg (isProbDist_softmax _) (isProbDist_softmax _)
          (isProbDist_softmax _) (isProbDist_softmax _)
          (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
          (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
      have hkl_nn2 : 0 ≤ pairKL (onpgPolicy s) (onpgBarPolicy s) :=
        pairKL_nonneg (isProbDist_softmax _) (isProbDist_softmax _)
          (isProbDist_softmax _) (isProbDist_softmax _)
          (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
          (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
      have h1 : pairKL zStar (onpgPolicy s') +
          (1 / 2 : ℝ) * pairKL (onpgPolicy s') (onpgBarPolicy s') ≤
          (1 - η * τ) * (pairKL zStar (onpgPolicy s) +
            (1 / 2 : ℝ) * pairKL (onpgPolicy s) (onpgBarPolicy s)) := by
        nlinarith
      calc pairKL zStar (onpgPolicy s') +
            (1 / 2 : ℝ) * pairKL (onpgPolicy s') (onpgBarPolicy s')
          ≤ (1 - η * τ) * (pairKL zStar (onpgPolicy s) +
              (1 / 2 : ℝ) * pairKL (onpgPolicy s) (onpgBarPolicy s)) := h1
        _ ≤ (1 - η * τ) * ((1 - η * τ) ^ t * pairKL zStar z0) :=
            mul_le_mul_of_nonneg_left ih h1m_nn
        _ = (1 - η * τ) ^ (t + 1) * pairKL zStar z0 := by rw [pow_succ]; ring
  intro t s s'
  have hpt := hpot t
  have hkl_self_nn : 0 ≤ pairKL (onpgPolicy s) (onpgBarPolicy s) :=
    pairKL_nonneg (isProbDist_softmax _) (isProbDist_softmax _)
      (isProbDist_softmax _) (isProbDist_softmax _)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
  have hhalf : (1 / 2 : ℝ) * pairKL zStar (onpgBarPolicy s') ≤
      pairKL zStar (onpgPolicy s) + (1 / 2 : ℝ) * pairKL (onpgPolicy s) (onpgBarPolicy s) := by
    have hdiff_g := discreteKLDiv_softmax_sub_eq s'.θBar s'.θ hgStar
    have hdiff_h := discreteKLDiv_softmax_sub_eq s'.νBar s'.ν hhStar
    have hθ_sub : s'.θ - s'.θBar = -(η • (Q *ᵥ (softmax s'.νBar - softmax s.νBar))) := by
      change ((1 - η * τ) • s.θ - η • (Q *ᵥ softmax s'.νBar)) -
          ((1 - η * τ) • s.θ - η • (Q *ᵥ softmax s.νBar)) = _
      rw [Matrix.mulVec_sub, smul_sub]; abel
    have hν_sub : s'.ν - s'.νBar = η • (Qᵀ *ᵥ (softmax s'.θBar - softmax s.θBar)) := by
      change ((1 - η * τ) • s.ν + η • (Qᵀ *ᵥ softmax s'.θBar)) -
          ((1 - η * τ) • s.ν + η • (Qᵀ *ᵥ softmax s.θBar)) = _
      rw [Matrix.mulVec_sub, smul_sub]; abel
    rw [hθ_sub] at hdiff_g
    rw [hν_sub] at hdiff_h
    have hb_g := cross_term_young_kl Q hM hη.le hQb
      (isProbDist_softmax s'.θBar) hgStar
      (isProbDist_softmax s'.νBar) (isProbDist_softmax s.ν) (isProbDist_softmax s.νBar)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
    have hb_h := cross_term_young_kl (-Qᵀ) hM hη.le
      (fun p q hp hq ↦ by simpa [Matrix.neg_mulVec, norm_neg] using hQa p q hp hq)
      (isProbDist_softmax s'.νBar) hhStar
      (isProbDist_softmax s'.θBar) (isProbDist_softmax s.θ) (isProbDist_softmax s.θBar)
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
    have heq_g : vecInner (gStar - softmax s'.θBar)
        (-(η • (Q *ᵥ (softmax s'.νBar - softmax s.νBar)))) =
        η * vecInner (softmax s'.θBar - gStar)
          (Q *ᵥ (softmax s'.νBar - softmax s.νBar)) := by
      rw [← neg_smul, vecInner_smul_right]
      simp only [vecInner_apply, Pi.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have heq_h : vecInner (hStar - softmax s'.νBar)
        (η • (Qᵀ *ᵥ (softmax s'.θBar - softmax s.θBar))) =
        η * vecInner (softmax s'.νBar - hStar)
          ((-Qᵀ) *ᵥ (softmax s'.θBar - softmax s.θBar)) := by
      rw [Matrix.neg_mulVec, vecInner_smul_right]
      simp only [vecInner_apply, Pi.sub_apply, Pi.neg_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [heq_g] at hdiff_g
    rw [heq_h] at hdiff_h
    have hkl_bar_z'_nn : 0 ≤ discreteKLDiv (softmax s'.θBar) (softmax s'.θ) ∧
        0 ≤ discreteKLDiv (softmax s'.νBar) (softmax s'.ν) :=
      ⟨discreteKLDiv_nonneg (softmax_nonneg _) (softmax_nonneg _) (sum_softmax _) (sum_softmax _)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne'),
       discreteKLDiv_nonneg (softmax_nonneg _) (softmax_nonneg _) (sum_softmax _) (sum_softmax _)
        (fun b hb ↦ absurd hb (softmax_pos _ b).ne')⟩
    have hsf := hstep_full t
    have hkl_nn_bar_s : 0 ≤ pairKL (onpgBarPolicy s') (onpgPolicy s) :=
      pairKL_nonneg (isProbDist_softmax _) (isProbDist_softmax _)
        (isProbDist_softmax _) (isProbDist_softmax _)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
        (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
    have hkl_nn_s'_bar : 0 ≤ pairKL (onpgPolicy s') (onpgBarPolicy s') :=
      pairKL_nonneg (isProbDist_softmax _) (isProbDist_softmax _)
        (isProbDist_softmax _) (isProbDist_softmax _)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
        (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
    have hkl_nn_star_s : 0 ≤ pairKL zStar (onpgPolicy s) :=
      pairKL_nonneg hgStar hhStar (isProbDist_softmax _) (isProbDist_softmax _)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
        (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
    simp only [pairKL_def, onpgPolicy, onpgBarPolicy, zStar] at hsf
    simp only [pairKL_def, onpgPolicy, onpgBarPolicy, s, s'] at hkl_nn_bar_s hkl_nn_s'_bar
    simp only [pairKL_def, onpgPolicy, onpgBarPolicy, zStar, s] at hkl_nn_star_s hkl_self_nn
    simp only [s, s'] at hdiff_g hdiff_h hb_g hb_h hkl_bar_z'_nn
    simp only [pairKL_def, onpgPolicy, onpgBarPolicy, zStar, s, s']
    nlinarith
  exact ⟨hpt, by linarith, hhalf.trans hpt⟩

/-- Elementwise max-norm invariance under matrix transposition: `‖Qᵀ‖ = ‖Q‖`. -/
theorem matrixMaxNorm_transpose (Q : Matrix A B ℝ) : ‖Qᵀ‖ = ‖Q‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun b ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun a ↦ ?_
    simpa [Real.norm_eq_abs] using abs_matrix_entry_le_norm Q a b
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg Qᵀ)).mpr fun a ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg Qᵀ)).mpr fun b ↦ ?_
    simpa [Real.norm_eq_abs] using abs_matrix_entry_le_norm Qᵀ b a

/-- **Lemma `lemma:distribution_con_cen`** (Cen et al. 2021, Theorem 1; `Appendix.tex` lines
308–322): for stepsize `0 < η` satisfying `2 * η * (τ + ‖Q‖) ≤ 1` and `4 * η * ‖Q‖ ≤ 1` (which
is equivalent to `η ≤ min (1 / (2 * τ + 2 * ‖Q‖)) (1 / (4 * ‖Q‖))` whenever `Q ≠ 0`), Algorithm 1
satisfies
```
max { pairKL z* z_t, (1/2) * pairKL z* z̄_{t+1} } ≤ (1 - η τ)^t * pairKL z* z_0.
``` -/
theorem lemma_distribution_con_cen [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hstep1 : 2 * η * (τ + ‖Q‖) ≤ 1) (hstep2 : 4 * η * ‖Q‖ ≤ 1)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    {gStar : A → ℝ} {hStar : B → ℝ} (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) (t : ℕ) :
    max (pairKL (gStar, hStar) (onpgPolicy (onpgIter Q η τ θ₀ ν₀ t)))
      ((1 / 2 : ℝ) * pairKL (gStar, hStar) (onpgBarPolicy (onpgIter Q η τ θ₀ ν₀ (t + 1)))) ≤
      (1 - η * τ) ^ t * pairKL (gStar, hStar) (onpgPolicy (onpgIter Q η τ θ₀ ν₀ 0)) := by
  have h := lemma_distribution_con_cen_bound Q hτ hη (norm_nonneg Q) hstep1 hstep2
    (fun p q _ _ ↦ pi_norm_mulVec_le Q (p - q))
    (fun p q _ _ ↦ by simpa [matrixMaxNorm_transpose] using pi_norm_mulVec_le Qᵀ (p - q))
    θ₀ ν₀ hgStar hhStar hs t
  exact max_le h.2.1 h.2.2

/-- Exact `min` stepsize form of `lemma_distribution_con_cen` when `0 < ‖Q‖`
(`Tabular_Matrix.tex` Theorem 3.4, `Appendix.tex` eq. (313)). -/
theorem lemma_distribution_con_cen_of_le_min [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hQ : 0 < ‖Q‖)
    (hstep : η ≤ min (1 / (2 * τ + 2 * ‖Q‖)) (1 / (4 * ‖Q‖)))
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    {gStar : A → ℝ} {hStar : B → ℝ} (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) (t : ℕ) :
    max (pairKL (gStar, hStar) (onpgPolicy (onpgIter Q η τ θ₀ ν₀ t)))
      ((1 / 2 : ℝ) * pairKL (gStar, hStar) (onpgBarPolicy (onpgIter Q η τ θ₀ ν₀ (t + 1)))) ≤
      (1 - η * τ) ^ t * pairKL (gStar, hStar) (onpgPolicy (onpgIter Q η τ θ₀ ν₀ 0)) := by
  have h1 : η ≤ 1 / (2 * τ + 2 * ‖Q‖) := hstep.trans (min_le_left _ _)
  have h2 : η ≤ 1 / (4 * ‖Q‖) := hstep.trans (min_le_right _ _)
  have hstep1 : 2 * η * (τ + ‖Q‖) ≤ 1 := by
    have hpos : 0 < 2 * τ + 2 * ‖Q‖ := by linarith
    have hmul := (le_div_iff₀ hpos).mp h1
    linarith
  have hstep2 : 4 * η * ‖Q‖ ≤ 1 := by
    have hpos : 0 < 4 * ‖Q‖ := by linarith
    have hmul := (le_div_iff₀ hpos).mp h2
    linarith
  exact lemma_distribution_con_cen Q hτ hη hstep1 hstep2 θ₀ ν₀ hgStar hhStar hs t

end PolicyConvergence

/-! ### 4. Parameter convergence: Theorem 3.4 (`thm:param_con`) -/

section ParameterConvergence
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Canonical limit parameter `θ* = -(1 / τ) • (Q *ᵥ h*)` of Player 1 in Theorem 3.4. -/
@[expose] noncomputable def onpgLimitTheta (Q : Matrix A B ℝ) (τ : ℝ) (hStar : B → ℝ) : A → ℝ :=
  fun a ↦ -(Q *ᵥ hStar) a / τ

/-- Canonical limit parameter `ν* = (1 / τ) • (Qᵀ *ᵥ g*)` of Player 2 in Theorem 3.4. -/
@[expose] noncomputable def onpgLimitNu (Q : Matrix A B ℝ) (τ : ℝ) (gStar : A → ℝ) : B → ℝ :=
  fun b ↦ (Qᵀ *ᵥ gStar) b / τ

/-- The canonical limit parameters `(θ*, ν*)` realize the unique regularized saddle point
`(g*, h*)` via softmax. -/
theorem softmax_onpgLimit_eq [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) {gStar : A → ℝ} {hStar : B → ℝ}
    (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) :
    softmax (onpgLimitTheta Q τ hStar) = gStar ∧ softmax (onpgLimitNu Q τ gStar) = hStar := by
  obtain ⟨hg_sm, hh_sm⟩ := (entrRegMatrixPayoff_saddle_iff_softmax Q hτ hgStar hhStar).mp hs
  exact ⟨hg_sm.symm, hh_sm.symm⟩

/-- Warm-up single-player fixed-opponent contraction (`Appendix.tex` lines 350–385):
when Player 2 plays `h*`, `θ_{t+1} = (1 - η τ) θ_t - η Q h*` satisfies
`θ_{t+1} - θ* = (1 - η τ) • (θ_t - θ*)` and `‖θ_{t+1} - θ*‖₂² = (1 - η τ)² ‖θ_t - θ*‖₂²`. -/
theorem onpg_single_player_contraction (Q : Matrix A B ℝ) {τ : ℝ} (hτ : τ ≠ 0) (η : ℝ)
    (θ : A → ℝ) (hStar : B → ℝ) :
    let θStar := onpgLimitTheta Q τ hStar
    let θNext := (1 - η * τ) • θ - η • (Q *ᵥ hStar)
    θNext - θStar = (1 - η * τ) • (θ - θStar) ∧
      l2NormSq (θNext - θStar) = (1 - η * τ) ^ 2 * l2NormSq (θ - θStar) := by
  intro θStar θNext
  have hvec : θNext - θStar = (1 - η * τ) • (θ - θStar) := by
    ext a
    simp only [θNext, θStar, onpgLimitTheta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hτ]
    ring
  exact ⟨hvec, by rw [hvec, l2NormSq_smul]⟩

/-- Exact one-step linear error recursion for `(θ_t - θ*, ν_t - ν*)` under Algorithm 1
(`Appendix.tex` lines 389–404). -/
theorem onpg_param_error_recursion (Q : Matrix A B ℝ) {τ : ℝ} (hτ : τ ≠ 0) (η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (gStar : A → ℝ) (hStar : B → ℝ) (t : ℕ) :
    let s := onpgIter Q η τ θ₀ ν₀ t
    let s' := onpgIter Q η τ θ₀ ν₀ (t + 1)
    let θStar := onpgLimitTheta Q τ hStar
    let νStar := onpgLimitNu Q τ gStar
    s'.θ - θStar = (1 - η * τ) • (s.θ - θStar) +
        η • (Q *ᵥ (hStar - softmax s'.νBar)) ∧
    s'.ν - νStar = (1 - η * τ) • (s.ν - νStar) +
        η • (Qᵀ *ᵥ (softmax s'.θBar - gStar)) := by
  intro s s' θStar νStar
  constructor
  · ext a
    simp only [s', onpgIter_theta_succ, θStar, onpgLimitTheta, Matrix.mulVec_sub,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hτ]
    ring
  · ext b
    simp only [s', onpgIter_nu_succ, νStar, onpgLimitNu, Matrix.mulVec_sub,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hτ]
    ring

private lemma thm_param_con_l2_aux [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ η K : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hK : 0 ≤ K)
    (hstep1 : 2 * η * (τ + ‖Q‖) ≤ 1) (hstep2 : 4 * η * ‖Q‖ ≤ 1)
    (hQb : ∀ v : B → ℝ, l2NormSq (Q *ᵥ v) ≤ K * GameTheory.l1NormVec v ^ 2)
    (hQa : ∀ u : A → ℝ, l2NormSq (Qᵀ *ᵥ u) ≤ K * GameTheory.l1NormVec u ^ 2)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    {gStar : A → ℝ} {hStar : B → ℝ} (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) (t : ℕ) :
    let θStar := onpgLimitTheta Q τ hStar
    let νStar := onpgLimitNu Q τ gStar
    let z0 := onpgPolicy (onpgIter Q η τ θ₀ ν₀ 0)
    let C := (1 + (1 - η * τ) ^ 2 / (η * τ)) * (4 * η ^ 2 * K * pairKL (gStar, hStar) z0)
    let V0 := l2NormSq (θ₀ - θStar) + l2NormSq (ν₀ - νStar) + 2 * C / (η * τ)
    l2NormSq ((onpgIter Q η τ θ₀ ν₀ (t + 1)).θ - θStar) +
        l2NormSq ((onpgIter Q η τ θ₀ ν₀ (t + 1)).ν - νStar) ≤
      (1 - η * τ / 2) ^ t * V0 := by
  intro θStar νStar z0 C V0
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hητ_le : η * τ ≤ 1 / 2 := by nlinarith [norm_nonneg Q]
  have hkl0_nn : 0 ≤ pairKL (gStar, hStar) z0 :=
    pairKL_nonneg hgStar hhStar (isProbDist_softmax _) (isProbDist_softmax _)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
  have hC_nn : 0 ≤ C := by
    apply mul_nonneg
    · exact add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hητ_pos.le)
    · exact mul_nonneg (mul_nonneg (by positivity) hK) hkl0_nn
  let a : ℕ → ℝ := fun k ↦
    l2NormSq ((onpgIter Q η τ θ₀ ν₀ k).θ - θStar) +
      l2NormSq ((onpgIter Q η τ θ₀ ν₀ k).ν - νStar)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ add_nonneg (l2NormSq_nonneg _) (l2NormSq_nonneg _)
  have hstep_a : ∀ k, a (k + 1) ≤ (1 - η * τ / 2) * a k + C * (1 - η * τ) ^ k := by
    intro k
    set s := onpgIter Q η τ θ₀ ν₀ k
    set s' := onpgIter Q η τ θ₀ ν₀ (k + 1)
    obtain ⟨hrec_θ, hrec_ν⟩ := onpg_param_error_recursion Q hτ.ne' η θ₀ ν₀ gStar hStar k
    have hly_θ := lyapunov_param_step_half hητ_pos (s.θ - θStar)
      (η • (Q *ᵥ (hStar - softmax s'.νBar)))
    have hly_ν := lyapunov_param_step_half hητ_pos (s.ν - νStar)
      (η • (Qᵀ *ᵥ (softmax s'.θBar - gStar)))
    rw [← hrec_θ] at hly_θ; rw [← hrec_ν] at hly_ν
    have herr_θ : l2NormSq (η • (Q *ᵥ (hStar - softmax s'.νBar))) ≤
        2 * η ^ 2 * K * discreteKLDiv hStar (softmax s'.νBar) := by
      rw [l2NormSq_smul]
      have h1 := hQb (hStar - softmax s'.νBar)
      have h2 := l1NormVec_sq_le_two_mul_discreteKLDiv hhStar (isProbDist_softmax s'.νBar)
        (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
      calc η ^ 2 * l2NormSq (Q *ᵥ (hStar - softmax s'.νBar))
          ≤ η ^ 2 * (K * GameTheory.l1NormVec (hStar - softmax s'.νBar) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        _ ≤ η ^ 2 * (K * (2 * discreteKLDiv hStar (softmax s'.νBar))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hK) (sq_nonneg η)
        _ = 2 * η ^ 2 * K * discreteKLDiv hStar (softmax s'.νBar) := by ring
    have herr_ν : l2NormSq (η • (Qᵀ *ᵥ (softmax s'.θBar - gStar))) ≤
        2 * η ^ 2 * K * discreteKLDiv gStar (softmax s'.θBar) := by
      rw [l2NormSq_smul]
      have h1 := hQa (softmax s'.θBar - gStar)
      rw [GameTheory.l1NormVec_sub_comm] at h1
      have h2 := l1NormVec_sq_le_two_mul_discreteKLDiv hgStar (isProbDist_softmax s'.θBar)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      calc η ^ 2 * l2NormSq (Qᵀ *ᵥ (softmax s'.θBar - gStar))
          ≤ η ^ 2 * (K * GameTheory.l1NormVec (gStar - softmax s'.θBar) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        _ ≤ η ^ 2 * (K * (2 * discreteKLDiv gStar (softmax s'.θBar))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hK) (sq_nonneg η)
        _ = 2 * η ^ 2 * K * discreteKLDiv gStar (softmax s'.θBar) := by ring
    have hcen := lemma_distribution_con_cen Q hτ hη hstep1 hstep2 θ₀ ν₀ hgStar hhStar hs k
    have hbar_kl : pairKL (gStar, hStar) (onpgBarPolicy s') ≤
        2 * (1 - η * τ) ^ k * pairKL (gStar, hStar) z0 := by
      have hle := (le_max_right _ _).trans hcen; linarith
    have hcoeff_nn : 0 ≤ 1 + (1 - η * τ) ^ 2 / (η * τ) :=
      add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hητ_pos.le)
    have hquad : 1 - η * τ + (η * τ) ^ 2 ≤ 1 - η * τ / 2 := by nlinarith
    have hsum_err : l2NormSq (η • (Q *ᵥ (hStar - softmax s'.νBar))) +
        l2NormSq (η • (Qᵀ *ᵥ (softmax s'.θBar - gStar))) ≤
        4 * η ^ 2 * K * (1 - η * τ) ^ k * pairKL (gStar, hStar) z0 := by
      have hfac_nn : 0 ≤ 2 * η ^ 2 * K := by positivity
      calc l2NormSq (η • (Q *ᵥ (hStar - softmax s'.νBar))) +
            l2NormSq (η • (Qᵀ *ᵥ (softmax s'.θBar - gStar)))
          ≤ 2 * η ^ 2 * K * pairKL (gStar, hStar) (onpgBarPolicy s') := by
            simp only [pairKL_def, onpgBarPolicy]; linarith
        _ ≤ 2 * η ^ 2 * K * (2 * (1 - η * τ) ^ k * pairKL (gStar, hStar) z0) :=
            mul_le_mul_of_nonneg_left hbar_kl hfac_nn
        _ = 4 * η ^ 2 * K * (1 - η * τ) ^ k * pairKL (gStar, hStar) z0 := by ring
    have hmul_err : (1 + (1 - η * τ) ^ 2 / (η * τ)) *
        (l2NormSq (η • (Q *ᵥ (hStar - softmax s'.νBar))) +
          l2NormSq (η • (Qᵀ *ᵥ (softmax s'.θBar - gStar)))) ≤ C * (1 - η * τ) ^ k := by
      have := mul_le_mul_of_nonneg_left hsum_err hcoeff_nn
      linarith
    have ha_k_nn : 0 ≤ a k := ha_nn k
    dsimp only [a] at ha_k_nn ⊢
    nlinarith
  have hdec := (lyapunov_seq_decay (a := a) (α := η * τ / 2) (C := C)
    (half_pos hητ_pos) (by linarith) hC_nn ha_nn
    (fun k ↦ by simpa [show 2 * (η * τ / 2) = η * τ by ring] using hstep_a k) t).2
  have hV0_eq : a 0 + C / (η * τ / 2) = V0 := by
    simp only [a, onpgIter_zero, V0]; ring
  rw [hV0_eq] at hdec
  exact hdec

/-- **Theorem 3.4 (`thm:param_con`, repaired `ℓ²` Frobenius form)**:
under stepsize `0 < η`, `2 * η * (τ + ‖Q‖) ≤ 1`, and `4 * η * ‖Q‖ ≤ 1`, Algorithm 1 converges
linearly in last-iterate `ℓ²` parameter distance to `(θ*, ν*)`:
```
‖θ_{t+1} - θ*‖₂² + ‖ν_{t+1} - ν*‖₂² ≤ (1 - η τ / 2)^t * V₀,
```
with `C = (1 + (1 - η τ)² / (η τ)) * 4 η² ‖Q‖_F² KL(z* ‖ z₀)` and
`V₀ = ‖θ₀ - θ*‖₂² + ‖ν₀ - ν*‖₂² + 2 C / (η τ)`. Replacing `‖Q‖_∞²` in `Appendix.tex` (414) by
`‖Q‖_F²` repairs the missing action-space dimension factor in the `ℓ²` bound. -/
theorem thm_param_con_frob [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hstep1 : 2 * η * (τ + ‖Q‖) ≤ 1) (hstep2 : 4 * η * ‖Q‖ ≤ 1)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    {gStar : A → ℝ} {hStar : B → ℝ} (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) (t : ℕ) :
    let θStar := onpgLimitTheta Q τ hStar
    let νStar := onpgLimitNu Q τ gStar
    let z0 := onpgPolicy (onpgIter Q η τ θ₀ ν₀ 0)
    let C := (1 + (1 - η * τ) ^ 2 / (η * τ)) *
        (4 * η ^ 2 * matrixFrobSq Q * pairKL (gStar, hStar) z0)
    let V0 := l2NormSq (θ₀ - θStar) + l2NormSq (ν₀ - νStar) + 2 * C / (η * τ)
    l2NormSq ((onpgIter Q η τ θ₀ ν₀ (t + 1)).θ - θStar) +
        l2NormSq ((onpgIter Q η τ θ₀ ν₀ (t + 1)).ν - νStar) ≤
      (1 - η * τ / 2) ^ t * V0 :=
  thm_param_con_l2_aux Q hτ hη (matrixFrobSq_nonneg Q) hstep1 hstep2
    (l2NormSq_mulVec_le_frobSq_mul_l1 Q)
    (fun u ↦ by simpa [matrixFrobSq_transpose] using l2NormSq_mulVec_le_frobSq_mul_l1 Qᵀ u)
    θ₀ ν₀ hgStar hhStar hs t

/-- **Theorem 3.4 (`thm:param_con`, repaired `ℓ²` dimension-factor form)**:
bounding `‖Q *ᵥ v‖₂² ≤ |A| ‖Q‖² ‖v‖₁²` and `‖Qᵀ *ᵥ u‖₂² ≤ |B| ‖Q‖² ‖u‖₁²` gives the `ℓ²` bound
with `max(|A|, |B|) * ‖Q‖²`. -/
theorem thm_param_con_dim [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hstep1 : 2 * η * (τ + ‖Q‖) ≤ 1) (hstep2 : 4 * η * ‖Q‖ ≤ 1)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    {gStar : A → ℝ} {hStar : B → ℝ} (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) (t : ℕ) :
    let θStar := onpgLimitTheta Q τ hStar
    let νStar := onpgLimitNu Q τ gStar
    let z0 := onpgPolicy (onpgIter Q η τ θ₀ ν₀ 0)
    let D := max (Fintype.card A : ℝ) (Fintype.card B : ℝ)
    let C := (1 + (1 - η * τ) ^ 2 / (η * τ)) *
        (4 * η ^ 2 * D * ‖Q‖ ^ 2 * pairKL (gStar, hStar) z0)
    let V0 := l2NormSq (θ₀ - θStar) + l2NormSq (ν₀ - νStar) + 2 * C / (η * τ)
    l2NormSq ((onpgIter Q η τ θ₀ ν₀ (t + 1)).θ - θStar) +
        l2NormSq ((onpgIter Q η τ θ₀ ν₀ (t + 1)).ν - νStar) ≤
      (1 - η * τ / 2) ^ t * V0 := by
  set D := max (Fintype.card A : ℝ) (Fintype.card B : ℝ)
  have hD_nn : 0 ≤ D := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have h := thm_param_con_l2_aux Q hτ hη (mul_nonneg hD_nn (sq_nonneg ‖Q‖)) hstep1 hstep2
    (fun v ↦ (l2NormSq_mulVec_le_card_mul_maxNorm_sq Q v).trans <| by
      gcongr; exact le_max_left _ _)
    (fun u ↦ (l2NormSq_mulVec_le_card_mul_maxNorm_sq Qᵀ u).trans <| by
      rw [matrixMaxNorm_transpose]; gcongr; exact le_max_right _ _)
    θ₀ ν₀ hgStar hhStar hs t
  simpa only [mul_assoc] using h

/-- **Theorem 3.4 (`thm:param_con`, exact dimension-free `ℓ∞` form)**:
measuring parameter error in the sup norm `‖·‖` yields the exact constant
`C = (1 + (1 - η τ)² / (η τ)) * 4 η² ‖Q‖² KL(z* ‖ z₀)` of `Tabular_Matrix.tex` eq. (3.7) with no
action-space dimension factor. -/
theorem thm_param_con_linf [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hstep1 : 2 * η * (τ + ‖Q‖) ≤ 1) (hstep2 : 4 * η * ‖Q‖ ≤ 1)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    {gStar : A → ℝ} {hStar : B → ℝ} (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) (t : ℕ) :
    let θStar := onpgLimitTheta Q τ hStar
    let νStar := onpgLimitNu Q τ gStar
    let z0 := onpgPolicy (onpgIter Q η τ θ₀ ν₀ 0)
    let C := (1 + (1 - η * τ) ^ 2 / (η * τ)) *
        (4 * η ^ 2 * ‖Q‖ ^ 2 * pairKL (gStar, hStar) z0)
    let V0 := ‖θ₀ - θStar‖ ^ 2 + ‖ν₀ - νStar‖ ^ 2 + 2 * C / (η * τ)
    ‖(onpgIter Q η τ θ₀ ν₀ (t + 1)).θ - θStar‖ ^ 2 +
        ‖(onpgIter Q η τ θ₀ ν₀ (t + 1)).ν - νStar‖ ^ 2 ≤
      (1 - η * τ / 2) ^ t * V0 := by
  intro θStar νStar z0 C V0
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hητ_le : η * τ ≤ 1 / 2 := by nlinarith [norm_nonneg Q]
  have hkl0_nn : 0 ≤ pairKL (gStar, hStar) z0 :=
    pairKL_nonneg hgStar hhStar (isProbDist_softmax _) (isProbDist_softmax _)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
  have hC_nn : 0 ≤ C := by
    apply mul_nonneg
    · exact add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hητ_pos.le)
    · exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hkl0_nn
  let a : ℕ → ℝ := fun k ↦
    ‖(onpgIter Q η τ θ₀ ν₀ k).θ - θStar‖ ^ 2 + ‖(onpgIter Q η τ θ₀ ν₀ k).ν - νStar‖ ^ 2
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hstep_a : ∀ k, a (k + 1) ≤ (1 - η * τ / 2) * a k + C * (1 - η * τ) ^ k := by
    intro k
    set s := onpgIter Q η τ θ₀ ν₀ k
    set s' := onpgIter Q η τ θ₀ ν₀ (k + 1)
    obtain ⟨hrec_θ, hrec_ν⟩ := onpg_param_error_recursion Q hτ.ne' η θ₀ ν₀ gStar hStar k
    have hly_θ := lyapunov_linf_step hητ_pos (by linarith) (s.θ - θStar)
      (η • (Q *ᵥ (hStar - softmax s'.νBar)))
    have hly_ν := lyapunov_linf_step hητ_pos (by linarith) (s.ν - νStar)
      (η • (Qᵀ *ᵥ (softmax s'.θBar - gStar)))
    rw [← hrec_θ] at hly_θ; rw [← hrec_ν] at hly_ν
    have herr_θ : ‖η • (Q *ᵥ (hStar - softmax s'.νBar))‖ ^ 2 ≤
        2 * η ^ 2 * ‖Q‖ ^ 2 * discreteKLDiv hStar (softmax s'.νBar) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]
      have h1 : ‖Q *ᵥ (hStar - softmax s'.νBar)‖ ^ 2 ≤
          ‖Q‖ ^ 2 * GameTheory.l1NormVec (hStar - softmax s'.νBar) ^ 2 := by
        calc ‖Q *ᵥ (hStar - softmax s'.νBar)‖ ^ 2
            ≤ (‖Q‖ * GameTheory.l1NormVec (hStar - softmax s'.νBar)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (pi_norm_mulVec_le Q _) 2
          _ = ‖Q‖ ^ 2 * GameTheory.l1NormVec (hStar - softmax s'.νBar) ^ 2 := mul_pow _ _ 2
      have h2 := l1NormVec_sq_le_two_mul_discreteKLDiv hhStar (isProbDist_softmax s'.νBar)
        (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
      calc η ^ 2 * ‖Q *ᵥ (hStar - softmax s'.νBar)‖ ^ 2
          ≤ η ^ 2 * (‖Q‖ ^ 2 * GameTheory.l1NormVec (hStar - softmax s'.νBar) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        _ ≤ η ^ 2 * (‖Q‖ ^ 2 * (2 * discreteKLDiv hStar (softmax s'.νBar))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖Q‖)) (sq_nonneg η)
        _ = 2 * η ^ 2 * ‖Q‖ ^ 2 * discreteKLDiv hStar (softmax s'.νBar) := by ring
    have herr_ν : ‖η • (Qᵀ *ᵥ (softmax s'.θBar - gStar))‖ ^ 2 ≤
        2 * η ^ 2 * ‖Q‖ ^ 2 * discreteKLDiv gStar (softmax s'.θBar) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]
      have h1 : ‖Qᵀ *ᵥ (softmax s'.θBar - gStar)‖ ^ 2 ≤
          ‖Q‖ ^ 2 * GameTheory.l1NormVec (gStar - softmax s'.θBar) ^ 2 := by
        calc ‖Qᵀ *ᵥ (softmax s'.θBar - gStar)‖ ^ 2
            ≤ (‖Qᵀ‖ * GameTheory.l1NormVec (softmax s'.θBar - gStar)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (pi_norm_mulVec_le Qᵀ _) 2
          _ = ‖Q‖ ^ 2 * GameTheory.l1NormVec (gStar - softmax s'.θBar) ^ 2 := by
              rw [matrixMaxNorm_transpose, GameTheory.l1NormVec_sub_comm, mul_pow]
      have h2 := l1NormVec_sq_le_two_mul_discreteKLDiv hgStar (isProbDist_softmax s'.θBar)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      calc η ^ 2 * ‖Qᵀ *ᵥ (softmax s'.θBar - gStar)‖ ^ 2
          ≤ η ^ 2 * (‖Q‖ ^ 2 * GameTheory.l1NormVec (gStar - softmax s'.θBar) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        _ ≤ η ^ 2 * (‖Q‖ ^ 2 * (2 * discreteKLDiv gStar (softmax s'.θBar))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖Q‖)) (sq_nonneg η)
        _ = 2 * η ^ 2 * ‖Q‖ ^ 2 * discreteKLDiv gStar (softmax s'.θBar) := by ring
    have hcen := lemma_distribution_con_cen Q hτ hη hstep1 hstep2 θ₀ ν₀ hgStar hhStar hs k
    have hbar_kl : pairKL (gStar, hStar) (onpgBarPolicy s') ≤
        2 * (1 - η * τ) ^ k * pairKL (gStar, hStar) z0 := by
      have hle := (le_max_right _ _).trans hcen; linarith
    have hcoeff_nn : 0 ≤ 1 + (1 - η * τ) ^ 2 / (η * τ) :=
      add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hητ_pos.le)
    have hquad : 1 - η * τ + (η * τ) ^ 2 ≤ 1 - η * τ / 2 := by nlinarith
    have hsum_err : ‖η • (Q *ᵥ (hStar - softmax s'.νBar))‖ ^ 2 +
        ‖η • (Qᵀ *ᵥ (softmax s'.θBar - gStar))‖ ^ 2 ≤
        4 * η ^ 2 * ‖Q‖ ^ 2 * (1 - η * τ) ^ k * pairKL (gStar, hStar) z0 := by
      have hfac_nn : 0 ≤ 2 * η ^ 2 * ‖Q‖ ^ 2 := by positivity
      calc ‖η • (Q *ᵥ (hStar - softmax s'.νBar))‖ ^ 2 +
            ‖η • (Qᵀ *ᵥ (softmax s'.θBar - gStar))‖ ^ 2
          ≤ 2 * η ^ 2 * ‖Q‖ ^ 2 * pairKL (gStar, hStar) (onpgBarPolicy s') := by
            simp only [pairKL_def, onpgBarPolicy]; linarith
        _ ≤ 2 * η ^ 2 * ‖Q‖ ^ 2 * (2 * (1 - η * τ) ^ k * pairKL (gStar, hStar) z0) :=
            mul_le_mul_of_nonneg_left hbar_kl hfac_nn
        _ = 4 * η ^ 2 * ‖Q‖ ^ 2 * (1 - η * τ) ^ k * pairKL (gStar, hStar) z0 := by ring
    have hmul_err : (1 + (1 - η * τ) ^ 2 / (η * τ)) *
        (‖η • (Q *ᵥ (hStar - softmax s'.νBar))‖ ^ 2 +
          ‖η • (Qᵀ *ᵥ (softmax s'.θBar - gStar))‖ ^ 2) ≤ C * (1 - η * τ) ^ k := by
      have := mul_le_mul_of_nonneg_left hsum_err hcoeff_nn
      linarith
    have ha_k_nn : 0 ≤ a k := ha_nn k
    dsimp only [a] at ha_k_nn ⊢
    nlinarith
  have hdec := (lyapunov_seq_decay (a := a) (α := η * τ / 2) (C := C)
    (half_pos hητ_pos) (by linarith) hC_nn ha_nn
    (fun k ↦ by simpa [show 2 * (η * τ / 2) = η * τ by ring] using hstep_a k) t).2
  have hV0_eq : a 0 + C / (η * τ / 2) = V0 := by
    simp only [a, onpgIter_zero, V0]; ring
  rw [hV0_eq] at hdec
  exact hdec

end ParameterConvergence

/-! ### 5. Connection to unregularized matrix games: Corollary 3.5 -/

section UnregularizedConnection
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Policy-space `ε`-Nash equilibrium of the unregularized zero-sum matrix game `matrixPayoff Q`:
for all `g' ∈ Δ(A)` and `h' ∈ Δ(B)`,
`gᵀ Q h' - ε ≤ gᵀ Q h ≤ (g')ᵀ Q h + ε`. -/
@[expose] def IsEpsMatrixNE (Q : Matrix A B ℝ) (ε : ℝ) (g : A → ℝ) (h : B → ℝ) : Prop :=
  IsProbDist g ∧ IsProbDist h ∧
    ∀ g' : A → ℝ, IsProbDist g' → ∀ h' : B → ℝ, IsProbDist h' →
      matrixPayoff Q g h' - ε ≤ matrixPayoff Q g h ∧
        matrixPayoff Q g h ≤ matrixPayoff Q g' h + ε

/-- Parameter-space `ε`-Nash equilibrium of the unregularized tabular zero-sum matrix game
(`Formulation.tex`, Eq. (2.3); `Tabular_Matrix.tex`, Corollary 3.5). -/
@[expose] def IsEpsParamMatrixNE (Q : Matrix A B ℝ) (ε : ℝ) (θ : A → ℝ) (ν : B → ℝ) : Prop :=
  ∀ (θ' : A → ℝ) (ν' : B → ℝ),
    matrixPayoff Q (softmax θ) (softmax ν') - ε ≤ matrixPayoff Q (softmax θ) (softmax ν) ∧
      matrixPayoff Q (softmax θ) (softmax ν) ≤ matrixPayoff Q (softmax θ') (softmax ν) + ε

/-- Any policy-space `ε`-NE realized by `(softmax θ, softmax ν)` is a parameter-space `ε`-NE. -/
theorem isEpsParamMatrixNE_of_isEpsMatrixNE [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {ε : ℝ} {θ : A → ℝ} {ν : B → ℝ}
    (h : IsEpsMatrixNE Q ε (softmax θ) (softmax ν)) :
    IsEpsParamMatrixNE Q ε θ ν := fun θ' ν' ↦
  h.2.2 (softmax θ') (isProbDist_softmax θ') (softmax ν') (isProbDist_softmax ν')

/-- **Regularization-to-unregularized `ε`-NE transfer**: if `(g*, h*)` is the `τ`-regularized
saddle point of `entrRegMatrixPayoff Q τ` (`τ ≥ 0`) and `(g, h)` is any policy pair, then `(g, h)`
is an `ε`-NE of the unregularized game `matrixPayoff Q` for
`ε = τ * (log |A| + log |B|) + ‖Q‖ * (‖g - g*‖₁ + ‖h - h*‖₁)`. -/
theorem isEpsMatrixNE_of_regSaddle (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {gStar g : A → ℝ} {hStar h : B → ℝ}
    (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hg : IsProbDist g) (hh : IsProbDist h)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) :
    IsEpsMatrixNE Q
      (τ * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) +
        ‖Q‖ * (GameTheory.l1NormVec (g - gStar) + GameTheory.l1NormVec (h - hStar))) g h := by
  refine ⟨hg, hh, fun g' hg' h' hh' ↦ ?_⟩
  have hQ_left : ∀ (p₁ p₂ : A → ℝ) (q : B → ℝ), IsProbDist q →
      |matrixPayoff Q p₁ q - matrixPayoff Q p₂ q| ≤ ‖Q‖ * GameTheory.l1NormVec (p₁ - p₂) := by
    intro p₁ p₂ q hq
    have hrew : matrixPayoff Q p₁ q - matrixPayoff Q p₂ q =
        ∑ a, ∑ b, (p₁ a - p₂ a) * Q a b * q b := by
      simp only [matrixPayoff_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrew]
    exact GameTheory.abs_bilin_sub_left_le Q p₁ p₂ hq
  have hQ_right : ∀ (p : A → ℝ) (q₁ q₂ : B → ℝ), IsProbDist p →
      |matrixPayoff Q p q₁ - matrixPayoff Q p q₂| ≤ ‖Q‖ * GameTheory.l1NormVec (q₁ - q₂) := by
    intro p q₁ q₂ hp
    have hrew : matrixPayoff Q p q₁ - matrixPayoff Q p q₂ =
        ∑ a, ∑ b, p a * Q a b * (q₁ b - q₂ b) := by
      simp only [matrixPayoff_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrew]
    exact GameTheory.abs_bilin_sub_right_le Q hp q₁ q₂
  have hs_max : ∀ q : B → ℝ, IsProbDist q →
      matrixPayoff Q gStar q - matrixPayoff Q gStar hStar ≤ τ * Real.log (Fintype.card B) := by
    intro q hq
    have h1 := hs gStar hgStar q hq
    simp only [entrRegMatrixPayoff_def] at h1
    have hHb1 : 0 ≤ shannonEntropy q := shannonEntropy_nonneg hq
    have hHb2 : shannonEntropy hStar ≤ Real.log (Fintype.card B) :=
      shannonEntropy_le_log_card hhStar
    nlinarith
  have hs_min : ∀ p : A → ℝ, IsProbDist p →
      matrixPayoff Q gStar hStar - matrixPayoff Q p hStar ≤ τ * Real.log (Fintype.card A) := by
    intro p hp
    have h1 := hs p hp hStar hhStar
    simp only [entrRegMatrixPayoff_def] at h1
    have hHa1 : 0 ≤ shannonEntropy p := shannonEntropy_nonneg hp
    have hHa2 : shannonEntropy gStar ≤ Real.log (Fintype.card A) :=
      shannonEntropy_le_log_card hgStar
    nlinarith
  constructor
  · have h1 := (le_abs_self _).trans (hQ_left g gStar h' hh')
    have h2 := hs_max h' hh'
    have h3 := hs_min g hg
    have h4 := (le_abs_self _).trans (hQ_right g hStar h hg)
    rw [GameTheory.l1NormVec_sub_comm hStar h] at h4
    linarith
  · have h1 := (le_abs_self _).trans (hQ_left g gStar h hh)
    have h2 := hs_max h hh
    have h3 := hs_min g' hg'
    have h4 := (le_abs_self _).trans (hQ_right g' hStar h hg')
    rw [GameTheory.l1NormVec_sub_comm hStar h] at h4
    linarith

private lemma tau_pos_of_card_le {ε : ℝ}
    (hε : 0 < ε) (hcard : 2 ≤ max (Fintype.card A) (Fintype.card B)) :
    0 < Real.log (max (Fintype.card A) (Fintype.card B) : ℕ) ∧
      0 < ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ)) := by
  have hn_gt1 : (1 : ℝ) < (max (Fintype.card A) (Fintype.card B) : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hcard)
  have hlogn : 0 < Real.log (max (Fintype.card A) (Fintype.card B) : ℕ) :=
    Real.log_pos hn_gt1
  exact ⟨hlogn, div_pos hε (by positivity)⟩

private lemma unreg_ne_of_pairKL_bound [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {ε Bnd : ℝ} (hε : 0 < ε) (hBnd : 0 ≤ Bnd)
    (hcard : 2 ≤ max (Fintype.card A) (Fintype.card B)) (θ : A → ℝ) (ν : B → ℝ)
    (hkl : pairKL (entrRegMatrixSaddle Q
        (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ))))
        (softmax θ, softmax ν) ≤ Bnd)
    (hBnd_le : 2 * ‖Q‖ * Real.sqrt Bnd ≤ ε / 2) :
    IsEpsMatrixNE Q ε (softmax θ) (softmax ν) ∧ IsEpsParamMatrixNE Q ε θ ν := by
  set n : ℕ := max (Fintype.card A) (Fintype.card B)
  obtain ⟨hlogn, hτ⟩ := tau_pos_of_card_le (A := A) (B := B) hε hcard
  set τ : ℝ := ε / (8 * Real.log (n : ℝ))
  set zStar := entrRegMatrixSaddle Q τ
  obtain ⟨hgStar, hhStar, hs⟩ := entrRegMatrixSaddle_spec Q hτ.le
  have hl1_sq : (GameTheory.l1NormVec (softmax θ - zStar.1) +
      GameTheory.l1NormVec (softmax ν - zStar.2)) ^ 2 ≤
      4 * pairKL zStar (softmax θ, softmax ν) := by
    have hp1 : GameTheory.l1NormVec (softmax θ - zStar.1) ^ 2 ≤
        2 * discreteKLDiv zStar.1 (softmax θ) := by
      rw [GameTheory.l1NormVec_sub_comm]
      exact l1NormVec_sq_le_two_mul_discreteKLDiv hgStar (isProbDist_softmax _)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
    have hp2 : GameTheory.l1NormVec (softmax ν - zStar.2) ^ 2 ≤
        2 * discreteKLDiv zStar.2 (softmax ν) := by
      rw [GameTheory.l1NormVec_sub_comm]
      exact l1NormVec_sq_le_two_mul_discreteKLDiv hhStar (isProbDist_softmax _)
        (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
    simp only [pairKL_def]
    nlinarith [sq_nonneg (GameTheory.l1NormVec (softmax θ - zStar.1) -
      GameTheory.l1NormVec (softmax ν - zStar.2))]
  have hl1_sum : GameTheory.l1NormVec (softmax θ - zStar.1) +
      GameTheory.l1NormVec (softmax ν - zStar.2) ≤ 2 * Real.sqrt Bnd := by
    have hnn : 0 ≤ GameTheory.l1NormVec (softmax θ - zStar.1) +
        GameTheory.l1NormVec (softmax ν - zStar.2) :=
      add_nonneg (GameTheory.l1NormVec_nonneg _) (GameTheory.l1NormVec_nonneg _)
    have hsq : (GameTheory.l1NormVec (softmax θ - zStar.1) +
        GameTheory.l1NormVec (softmax ν - zStar.2)) ^ 2 ≤ (2 * Real.sqrt Bnd) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hBnd]
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hnn, Real.sqrt_sq (mul_nonneg zero_le_two (Real.sqrt_nonneg _))] at hsqrt
  have hlogA : Real.log (Fintype.card A : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast le_max_left _ _)
  have hlogB : Real.log (Fintype.card B : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast le_max_right _ _)
  have htau_term : τ * (Real.log (Fintype.card A : ℝ) + Real.log (Fintype.card B : ℝ)) ≤
      ε / 4 := by
    have h1 : τ * (Real.log (Fintype.card A : ℝ) + Real.log (Fintype.card B : ℝ)) ≤
        τ * (2 * Real.log (n : ℝ)) := by nlinarith
    have h2 : τ * (2 * Real.log (n : ℝ)) = ε / 4 := by
      have hlogn' : Real.log (n : ℝ) ≠ 0 := hlogn.ne'
      dsimp only [τ]; field_simp [hlogn']; ring
    linarith
  have hQ_term : ‖Q‖ * (GameTheory.l1NormVec (softmax θ - zStar.1) +
      GameTheory.l1NormVec (softmax ν - zStar.2)) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hl1_sum (norm_nonneg Q)).trans
      ((le_of_eq (by ring)).trans hBnd_le)
  have hne_base := isEpsMatrixNE_of_regSaddle Q hτ.le hgStar hhStar
    (isProbDist_softmax θ) (isProbDist_softmax ν) hs
  have hne : IsEpsMatrixNE Q ε (softmax θ) (softmax ν) := by
    refine ⟨hne_base.1, hne_base.2.1, fun g' hg' h' hh' ↦ ?_⟩
    obtain ⟨hl, hr⟩ := hne_base.2.2 g' hg' h' hh'
    exact ⟨by linarith, by linarith⟩
  exact ⟨hne, isEpsParamMatrixNE_of_isEpsMatrixNE Q hne⟩

private lemma cor_tab_matrix_iter_bound {Q_norm kl0 ε α : ℝ} (hQ : 0 ≤ Q_norm) (hkl : 0 ≤ kl0)
    (hε : 0 < ε) (hα0 : 0 < α) (hα1 : α ≤ 1) {T : ℕ}
    (hT : (1 / α) * Real.log (max 1 (16 * Q_norm ^ 2 * kl0 / ε ^ 2)) ≤ (T : ℝ)) :
    2 * Q_norm * Real.sqrt ((1 - α) ^ T * kl0) ≤ ε / 2 := by
  have hexp_bound : 16 * Q_norm ^ 2 * kl0 / ε ^ 2 ≤ Real.exp (α * (T : ℝ)) := by
    have hlog : Real.log (max 1 (16 * Q_norm ^ 2 * kl0 / ε ^ 2)) ≤ α * (T : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hT hα0.le
      rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul] at hm
    have hpos : (0 : ℝ) < max 1 (16 * Q_norm ^ 2 * kl0 / ε ^ 2) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact (le_max_right _ _).trans (by rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hlog)
  have h1m : 1 - α ≤ Real.exp (-α) := by
    have := Real.add_one_le_exp (-α); linarith
  have hpow : (1 - α) ^ T ≤ Real.exp (-(α * (T : ℝ))) := by
    calc (1 - α) ^ T ≤ Real.exp (-α) ^ T := pow_le_pow_left₀ (by linarith) h1m T
      _ = Real.exp ((T : ℝ) * (-α)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(α * (T : ℝ))) := by ring_nf
  have hprod : 16 * Q_norm ^ 2 * ((1 - α) ^ T * kl0) ≤ ε ^ 2 := by
    have hinv : Real.exp (-(α * (T : ℝ))) = (Real.exp (α * (T : ℝ)))⁻¹ := Real.exp_neg _
    have hexp_pos : 0 < Real.exp (α * (T : ℝ)) := Real.exp_pos _
    have hdiv : 16 * Q_norm ^ 2 * kl0 ≤ Real.exp (α * (T : ℝ)) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).mp hexp_bound
    have hmul : 16 * Q_norm ^ 2 * kl0 * (Real.exp (α * (T : ℝ)))⁻¹ ≤ ε ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hdiv (inv_pos.mpr hexp_pos).le
      have h2 : Real.exp (α * (T : ℝ)) * ε ^ 2 * (Real.exp (α * (T : ℝ)))⁻¹ = ε ^ 2 := by
        field_simp [hexp_pos.ne']
      linarith
    calc 16 * Q_norm ^ 2 * ((1 - α) ^ T * kl0)
        ≤ 16 * Q_norm ^ 2 * (Real.exp (-(α * (T : ℝ))) * kl0) := by gcongr
      _ = 16 * Q_norm ^ 2 * kl0 * (Real.exp (α * (T : ℝ)))⁻¹ := by rw [hinv]; ring
      _ ≤ ε ^ 2 := hmul
  have hsq : (2 * Q_norm * Real.sqrt ((1 - α) ^ T * kl0)) ^ 2 ≤ (ε / 2) ^ 2 := by
    have hnn : 0 ≤ (1 - α) ^ T * kl0 := mul_nonneg (pow_nonneg (by linarith) T) hkl
    rw [mul_pow, mul_pow, Real.sq_sqrt hnn, div_pow]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt

private lemma two_mul_tau_le_of_lip_card [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ L : ℝ} (hτ : 0 < τ) (hcard : 2 ≤ max (Fintype.card A) (Fintype.card B))
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hL : IsRegGameOperatorLip Q τ (regNPGDelta Q τ θ₀ ν₀) L) : 2 * τ ≤ L := by
  by_cases hA : 2 ≤ Fintype.card A
  · have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact two_mul_tau_le_of_isRegGameOperatorLip Q hτ (regNPGDelta_pos Q τ θ₀ ν₀)
      (regNPGDelta_lt_inv_card_fst Q τ θ₀ ν₀) (regNPGDelta_lt_inv_card_snd Q τ θ₀ ν₀).le hL
  · have hB : 2 ≤ Fintype.card B := by omega
    have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hΔ : regNPGDelta (-Qᵀ) τ ν₀ θ₀ = regNPGDelta Q τ θ₀ ν₀ := by
      change min (Real.exp (-2 * max ‖ν₀‖ (‖-Qᵀ‖ / τ)) / (2 * (Fintype.card B : ℝ)))
          (Real.exp (-2 * max ‖θ₀‖ (‖-Qᵀ‖ / τ)) / (2 * (Fintype.card A : ℝ))) =
        min (Real.exp (-2 * max ‖θ₀‖ (‖Q‖ / τ)) / (2 * (Fintype.card A : ℝ)))
          (Real.exp (-2 * max ‖ν₀‖ (‖Q‖ / τ)) / (2 * (Fintype.card B : ℝ)))
      rw [norm_neg, matrixMaxNorm_transpose]
      exact min_comm _ _
    have hL' : IsRegGameOperatorLip (-Qᵀ) τ (regNPGDelta (-Qᵀ) τ ν₀ θ₀) L := by
      intro w₁ w₂ hw11 hw12 hw21 hw22
      rw [hΔ] at hw11 hw12 hw21 hw22
      have hlip := hL (w₁.2, w₁.1) (w₂.2, w₂.1) hw12 hw11 hw22 hw21
      have hswap_op : pairL2Norm (regGameOperator (-Qᵀ) τ w₁ - regGameOperator (-Qᵀ) τ w₂) =
          pairL2Norm (regGameOperator Q τ (w₁.2, w₁.1) - regGameOperator Q τ (w₂.2, w₂.1)) := by
        have h1 : (regGameOperator (-Qᵀ) τ w₁ - regGameOperator (-Qᵀ) τ w₂).1 =
            (regGameOperator Q τ (w₁.2, w₁.1) - regGameOperator Q τ (w₂.2, w₂.1)).2 := by
          ext b
          change ((-Qᵀ *ᵥ w₁.2 + τ • negEntropyGrad w₁.1) -
              (-Qᵀ *ᵥ w₂.2 + τ • negEntropyGrad w₂.1)) b =
            ((-(Qᵀ *ᵥ w₁.2) + τ • negEntropyGrad w₁.1) -
              (-(Qᵀ *ᵥ w₂.2) + τ • negEntropyGrad w₂.1)) b
          simp only [Matrix.neg_mulVec]
        have h2 : (regGameOperator (-Qᵀ) τ w₁ - regGameOperator (-Qᵀ) τ w₂).2 =
            (regGameOperator Q τ (w₁.2, w₁.1) - regGameOperator Q τ (w₂.2, w₂.1)).1 := by
          ext a
          change ((-((-Qᵀ)ᵀ *ᵥ w₁.1) + τ • negEntropyGrad w₁.2) -
              (-((-Qᵀ)ᵀ *ᵥ w₂.1) + τ • negEntropyGrad w₂.2)) a =
            ((Q *ᵥ w₁.1 + τ • negEntropyGrad w₁.2) -
              (Q *ᵥ w₂.1 + τ • negEntropyGrad w₂.2)) a
          simp only [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mulVec, neg_neg]
        change Real.sqrt (l2NormSq (regGameOperator (-Qᵀ) τ w₁ - regGameOperator (-Qᵀ) τ w₂).1 +
            l2NormSq (regGameOperator (-Qᵀ) τ w₁ - regGameOperator (-Qᵀ) τ w₂).2) =
          Real.sqrt (l2NormSq (regGameOperator Q τ (w₁.2, w₁.1) -
              regGameOperator Q τ (w₂.2, w₂.1)).1 +
            l2NormSq (regGameOperator Q τ (w₁.2, w₁.1) -
              regGameOperator Q τ (w₂.2, w₂.1)).2)
        rw [h1, h2, add_comm]
      have hswap_arg : pairL2Norm ((w₁.2, w₁.1) - (w₂.2, w₂.1)) = pairL2Norm (w₁ - w₂) := by
        change Real.sqrt (l2NormSq (w₁.2 - w₂.2) + l2NormSq (w₁.1 - w₂.1)) =
          Real.sqrt (l2NormSq (w₁.1 - w₂.1) + l2NormSq (w₁.2 - w₂.2))
        rw [add_comm]
      rwa [hswap_op, ← hswap_arg]
    exact two_mul_tau_le_of_isRegGameOperatorLip (-Qᵀ) hτ (regNPGDelta_pos _ _ _ _)
      (regNPGDelta_lt_inv_card_fst _ _ _ _) (regNPGDelta_lt_inv_card_snd _ _ _ _).le hL'

/-- **Corollary 3.5 (`cor:tab_matrix_connect_unreg`, ONPG branch)**: setting `τ = ε / (8 * log n)`
(where `n = max(|A|, |B|) ≥ 2`), running Algorithm 1 with stepsize `0 < η`,
`2 * η * (τ + ‖Q‖) ≤ 1`, `4 * η * ‖Q‖ ≤ 1` for `T` iterations satisfying
`2 * ‖Q‖ * √((1 - η τ)^T * pairKL z* z₀) ≤ ε / 2` produces an `ε`-Nash equilibrium `(θ_T, ν_T)`
of the unregularized zero-sum matrix game. -/
theorem cor_tab_matrix_connect_unreg [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hcard : 2 ≤ max (Fintype.card A) (Fintype.card B))
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hstep1 : 2 * η * (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ)) + ‖Q‖) ≤ 1)
    (hstep2 : 4 * η * ‖Q‖ ≤ 1)
    {T : ℕ}
    (hT : 2 * ‖Q‖ * Real.sqrt
      ((1 - η * (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ)))) ^ T *
      pairKL (entrRegMatrixSaddle Q
        (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ))))
        (onpgPolicy (onpgIter Q η
          (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ))) θ₀ ν₀ 0))) ≤
      ε / 2) :
    let τ := ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ))
    let sT := onpgIter Q η τ θ₀ ν₀ T
    IsEpsMatrixNE Q ε (softmax sT.θ) (softmax sT.ν) ∧
      IsEpsParamMatrixNE Q ε sT.θ sT.ν := by
  set n : ℕ := max (Fintype.card A) (Fintype.card B)
  obtain ⟨_, hτ⟩ := tau_pos_of_card_le (A := A) (B := B) hε hcard
  set τ : ℝ := ε / (8 * Real.log (n : ℝ))
  set zStar := entrRegMatrixSaddle Q τ
  obtain ⟨hgStar, hhStar, hs⟩ := entrRegMatrixSaddle_spec Q hτ.le
  set sT := onpgIter Q η τ θ₀ ν₀ T
  set z0 := onpgPolicy (onpgIter Q η τ θ₀ ν₀ 0)
  have hcen := lemma_distribution_con_cen Q hτ hη hstep1 hstep2 θ₀ ν₀ hgStar hhStar hs T
  have hkl_T : pairKL zStar (onpgPolicy sT) ≤ (1 - η * τ) ^ T * pairKL zStar z0 :=
    (le_max_left _ _).trans hcen
  have hBnd : 0 ≤ (1 - η * τ) ^ T * pairKL zStar z0 := by
    have h1m : 0 ≤ 1 - η * τ := by nlinarith [norm_nonneg Q]
    exact mul_nonneg (pow_nonneg h1m T)
      (pairKL_nonneg hgStar hhStar (isProbDist_softmax _) (isProbDist_softmax _)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
        (fun b hb ↦ absurd hb (softmax_pos _ b).ne'))
  exact unreg_ne_of_pairKL_bound Q hε hBnd hcard sT.θ sT.ν hkl_T hT

/-- **Corollary 3.5 (`cor:tab_matrix_connect_unreg`, explicit ONPG iteration complexity)**:
for `T₀ ≤ (8 * log n / (η * ε)) * log (max 1 (16 * ‖Q‖² * pairKL z* z₀ / ε²)) + 1`, every
`T ≥ T₀` iterations of Algorithm 1 with `τ = ε / (8 * log n)` yields an unregularized `ε`-Nash
equilibrium. -/
theorem cor_tab_matrix_connect_unreg_log [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hcard : 2 ≤ max (Fintype.card A) (Fintype.card B))
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hstep1 : 2 * η * (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ)) + ‖Q‖) ≤ 1)
    (hstep2 : 4 * η * ‖Q‖ ≤ 1) :
    let n : ℕ := max (Fintype.card A) (Fintype.card B)
    let τ := ε / (8 * Real.log (n : ℝ))
    let kl0 := pairKL (entrRegMatrixSaddle Q τ) (onpgPolicy (onpgIter Q η τ θ₀ ν₀ 0))
    ∃ T₀ : ℕ,
      (T₀ : ℝ) ≤ (8 * Real.log (n : ℝ) / (η * ε)) *
          Real.log (max 1 (16 * ‖Q‖ ^ 2 * kl0 / ε ^ 2)) + 1 ∧
      ∀ T ≥ T₀,
        let sT := onpgIter Q η τ θ₀ ν₀ T
        IsEpsMatrixNE Q ε (softmax sT.θ) (softmax sT.ν) ∧
          IsEpsParamMatrixNE Q ε sT.θ sT.ν := by
  intro n τ kl0
  obtain ⟨hlogn, hτ⟩ := tau_pos_of_card_le (A := A) (B := B) hε hcard
  have hητ0 : 0 < η * τ := mul_pos hη hτ
  have hητ1 : η * τ ≤ 1 := by nlinarith [norm_nonneg Q]
  obtain ⟨hgStar, hhStar, _⟩ := entrRegMatrixSaddle_spec Q hτ.le
  have hkl0_nn : 0 ≤ kl0 :=
    pairKL_nonneg hgStar hhStar (isProbDist_softmax _) (isProbDist_softmax _)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
  let x : ℝ := (8 * Real.log (n : ℝ) / (η * ε)) * Real.log (max 1 (16 * ‖Q‖ ^ 2 * kl0 / ε ^ 2))
  have hx_nn : 0 ≤ x :=
    mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))
  refine ⟨Nat.ceil x, (Nat.ceil_lt_add_one hx_nn).le, fun T hT ↦ ?_⟩
  have hxT : (1 / (η * τ)) * Real.log (max 1 (16 * ‖Q‖ ^ 2 * kl0 / ε ^ 2)) ≤ (T : ℝ) := by
    have h1 : 1 / (η * τ) = 8 * Real.log (n : ℝ) / (η * ε) := by
      dsimp only [τ]; field_simp [hlogn.ne', hη.ne', hε.ne']
    rw [h1]
    exact (Nat.le_ceil x).trans (by exact_mod_cast hT)
  exact cor_tab_matrix_connect_unreg Q hε hη hcard θ₀ ν₀ hstep1 hstep2
    (cor_tab_matrix_iter_bound (norm_nonneg Q) hkl0_nn hε hητ0 hητ1 hxT)

/-- **Corollary 3.5 (`cor:tab_matrix_connect_unreg`, non-optimistic MWU branch)**: setting
`τ = ε / (8 * log n)` (`n = max(|A|, |B|) ≥ 2`), running non-optimistic regularized NPG/MWU
(`regNPGSeq`) with `0 < η ≤ τ / L²` for `T` iterations satisfying
`2 * ‖Q‖ * √((1 - η τ / 2)^T * pairKL z* z₀) ≤ ε / 2` produces an `ε`-Nash equilibrium of the
unregularized zero-sum matrix game. -/
theorem cor_tab_matrix_connect_unreg_mwu [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {ε L η : ℝ} (hε : 0 < ε) (hη0 : 0 < η)
    (hcard : 2 ≤ max (Fintype.card A) (Fintype.card B))
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hL : IsRegGameOperatorLip Q
      (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ)))
      (regNPGDelta Q (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ))) θ₀ ν₀) L)
    (hη : η ≤ (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ))) / L ^ 2)
    {T : ℕ}
    (hT : 2 * ‖Q‖ * Real.sqrt
      ((1 - η * (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ))) / 2) ^ T *
      pairKL (entrRegMatrixSaddle Q
        (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ))))
        (regNPGPolicy Q
          (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ))) η θ₀ ν₀ 0)) ≤
      ε / 2) :
    let τ := ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ))
    let zT := regNPGSeq Q τ η θ₀ ν₀ T
    IsEpsMatrixNE Q ε (softmax zT.1) (softmax zT.2) ∧
      IsEpsParamMatrixNE Q ε zT.1 zT.2 := by
  set n : ℕ := max (Fintype.card A) (Fintype.card B)
  obtain ⟨_, hτ⟩ := tau_pos_of_card_le (A := A) (B := B) hε hcard
  set τ : ℝ := ε / (8 * Real.log (n : ℝ))
  have hL_ge : 2 * τ ≤ L := two_mul_tau_le_of_lip_card Q hτ hcard θ₀ ν₀ hL
  have hL_pos : 0 < L := by linarith
  have hητ : η * τ ≤ 1 / 4 := by
    calc η * τ ≤ (τ / L ^ 2) * τ := mul_le_mul_of_nonneg_right hη hτ.le
      _ = τ ^ 2 / L ^ 2 := by ring
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) (by norm_num)]; nlinarith
  obtain ⟨hgStar, hhStar, _⟩ := entrRegMatrixSaddle_spec Q hτ.le
  have hkl_T := thm_Policy_conv_MWU_iter Q hτ hL_ge θ₀ ν₀ hL hη0 hη T
  have hBnd : 0 ≤ (1 - η * τ / 2) ^ T * pairKL (entrRegMatrixSaddle Q τ)
      (regNPGPolicy Q τ η θ₀ ν₀ 0) :=
    mul_nonneg (pow_nonneg (by linarith) T)
      (pairKL_nonneg hgStar hhStar (isProbDist_softmax _) (isProbDist_softmax _)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
        (fun b hb ↦ absurd hb (softmax_pos _ b).ne'))
  exact unreg_ne_of_pairKL_bound Q hε hBnd hcard (regNPGSeq Q τ η θ₀ ν₀ T).1
    (regNPGSeq Q τ η θ₀ ν₀ T).2 hkl_T hT

/-- **Corollary 3.5 (`cor:tab_matrix_connect_unreg`, explicit MWU iteration complexity)**:
for `T₀ ≤ (16 * log n / (η * ε)) * log (max 1 (16 * ‖Q‖² * pairKL z* z₀ / ε²)) + 1`, every
`T ≥ T₀` iterations of non-optimistic regularized NPG/MWU with `τ = ε / (8 * log n)` yields an
unregularized `ε`-Nash equilibrium. -/
theorem cor_tab_matrix_connect_unreg_mwu_log [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {ε L η : ℝ} (hε : 0 < ε) (hη0 : 0 < η)
    (hcard : 2 ≤ max (Fintype.card A) (Fintype.card B))
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hL : IsRegGameOperatorLip Q
      (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ)))
      (regNPGDelta Q (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ))) θ₀ ν₀) L)
    (hη : η ≤ (ε / (8 * Real.log (max (Fintype.card A) (Fintype.card B) : ℕ))) / L ^ 2) :
    let n : ℕ := max (Fintype.card A) (Fintype.card B)
    let τ := ε / (8 * Real.log (n : ℝ))
    let kl0 := pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ 0)
    ∃ T₀ : ℕ,
      (T₀ : ℝ) ≤ (16 * Real.log (n : ℝ) / (η * ε)) *
          Real.log (max 1 (16 * ‖Q‖ ^ 2 * kl0 / ε ^ 2)) + 1 ∧
      ∀ T ≥ T₀,
        let zT := regNPGSeq Q τ η θ₀ ν₀ T
        IsEpsMatrixNE Q ε (softmax zT.1) (softmax zT.2) ∧
          IsEpsParamMatrixNE Q ε zT.1 zT.2 := by
  intro n τ kl0
  obtain ⟨hlogn, hτ⟩ := tau_pos_of_card_le (A := A) (B := B) hε hcard
  have hL_ge : 2 * τ ≤ L := two_mul_tau_le_of_lip_card Q hτ hcard θ₀ ν₀ hL
  have hL_pos : 0 < L := by linarith
  have hητ : η * τ ≤ 1 / 4 := by
    calc η * τ ≤ (τ / L ^ 2) * τ := mul_le_mul_of_nonneg_right hη hτ.le
      _ = τ ^ 2 / L ^ 2 := by ring
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) (by norm_num)]; nlinarith
  have hα0 : 0 < η * τ / 2 := half_pos (mul_pos hη0 hτ)
  have hα1 : η * τ / 2 ≤ 1 := by linarith
  obtain ⟨hgStar, hhStar, _⟩ := entrRegMatrixSaddle_spec Q hτ.le
  have hkl0_nn : 0 ≤ kl0 :=
    pairKL_nonneg hgStar hhStar (isProbDist_softmax _) (isProbDist_softmax _)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
  let x : ℝ := (16 * Real.log (n : ℝ) / (η * ε)) * Real.log (max 1 (16 * ‖Q‖ ^ 2 * kl0 / ε ^ 2))
  have hx_nn : 0 ≤ x := mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))
  refine ⟨Nat.ceil x, (Nat.ceil_lt_add_one hx_nn).le, fun T hT ↦ ?_⟩
  have hxT : (1 / (η * τ / 2)) * Real.log (max 1 (16 * ‖Q‖ ^ 2 * kl0 / ε ^ 2)) ≤ (T : ℝ) := by
    have h1 : 1 / (η * τ / 2) = 16 * Real.log (n : ℝ) / (η * ε) := by
      dsimp only [τ]; field_simp [hlogn.ne', hη0.ne', hε.ne']; ring
    rw [h1]
    exact (Nat.le_ceil x).trans (by exact_mod_cast hT)
  exact cor_tab_matrix_connect_unreg_mwu Q hε hη0 hcard θ₀ ν₀ hL hη
    (cor_tab_matrix_iter_bound (norm_nonneg Q) hkl0_nn hε hα0 hα1 hxT)

end UnregularizedConnection

end Papers.arxiv_2210_12812
