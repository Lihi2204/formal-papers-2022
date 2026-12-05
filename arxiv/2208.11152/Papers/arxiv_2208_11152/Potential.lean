module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11152.StandardProtocol
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential Functions and Main Induction Reduction (`setup.tex`)

This module formalizes Section 4 (`setup.tex`) of Huacheng Yu, *Strong XOR Lemma for Communication
with Bounded Rounds* (`arXiv:2208.11152`):

* Definition `def_potential`: potential functions `phiCost`, `phiAdv`, `phi`, `phiPtAdv`, and
  `phiPt` ($\phi_n^{\mathrm{cost}}$, $\phi_n^{\mathrm{adv}}$, $\phi_n$, $\phi_{n,\mathrm{pt}}$).
* Support positivity lemmas showing that `HasRectProp` forces `thetaCostAt`, `chiSqCostAAt`, and
  `chiSqCostBAt` to be strictly positive on the support of `π`.
* Lemma `lem_potential_low_bound`: $\phi_n(\pi \mid W) \ge -3 \log_2(1 / \pi(W))$.
* Lemma `lem_potential_standard`: upper bound on $\phi_n(\pi)$ for deterministic standard
  protocols.
* `thm_main_of_induction`: derivation of Theorem 2 (`thm_main`) from `lem_potential_low_bound`,
  `lem_potential_standard`, and the induction step (`lem_induction`).
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Support positivity under the rectangle property -/

section SupportPos

variable {Ω X Y : Type*} {r : ℕ} {Msg : Fin (r + 1) → Type*}

/-- Any element in the support of `π` has strictly positive `probEq` for any observable `φ`. -/
theorem probEq_pos_of_mem_support [Fintype Ω] {p : PMF Ω} {ω : Ω} (hω : ω ∈ p.support)
    {α : Type*} (φ : Ω → α) : 0 < probEq p φ (φ ω) := by
  rw [probEq_eq_evProb, evProb_pos_iff]
  exact ⟨ω, rfl, hω⟩

/-- Any element in the support of `π` has strictly positive `condProbEq`. -/
theorem condProbEq_pos_of_mem_support [Fintype Ω] {p : PMF Ω} {ω : Ω} (hω : ω ∈ p.support)
    {α β : Type*} (ψ : Ω → β) (φ : Ω → α) : 0 < condProbEq p ψ φ (ψ ω) (φ ω) := by
  rw [condProbEq_eq_div]
  exact div_pos (probEq_pos_of_mem_support hω fun z => (ψ z, φ z)) (probEq_pos_of_mem_support hω φ)

/-- Under `HasRectProp`, `standardizeWeight` is strictly positive on `π.support`. -/
theorem standardizeWeight_pos_of_mem_support [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    {π : GenProtocol X Y r Msg} {μ : PMF (X × Y)} (hrect : HasRectProp π μ)
    {p : X × Y × Transcript r Msg} (hp : p ∈ π.support) :
    0 < standardizeWeight π μ p.1 p.2.1 p.2.2 := by
  have hp_pos : 0 < (π p).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff π p).mp hp) (π.apply_ne_top p)
  have hμ_pos : 0 < (μ (p.1, p.2.1)).toReal := hrect.pos_input_of_pos hp_pos
  rw [standardizeWeight_eq]
  refine mul_pos (mul_pos (probEq_pos_of_mem_support hp (fun q => q.2.2 0)) hμ_pos)
    (Finset.prod_pos fun i _ => ?_)
  split_ifs
  · exact condProbEq_pos_of_mem_support hp (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
  · exact condProbEq_pos_of_mem_support hp (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
  · exact zero_lt_one

/-- Under `HasRectProp`, `thetaCostAt` is strictly positive on `π.support`. -/
theorem thetaCostAt_pos_of_mem_support [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    {π : GenProtocol X Y r Msg} {μ : PMF (X × Y)} (hrect : HasRectProp π μ)
    {p : X × Y × Transcript r Msg} (hp : p ∈ π.support) :
    0 < thetaCostAt π μ p.1 p.2.1 p.2.2 := by
  rw [thetaCostAt_eq]
  exact div_pos (ENNReal.toReal_pos ((PMF.mem_support_iff π p).mp hp) (π.apply_ne_top p))
    (standardizeWeight_pos_of_mem_support hrect hp)

/-- Under `HasRectProp`, `chiSqCostAAt` is strictly positive on `π.support`. -/
theorem chiSqCostAAt_pos_of_mem_support [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    {π : GenProtocol X Y r Msg} {μ : PMF (X × Y)} (hrect : HasRectProp π μ)
    {p : X × Y × Transcript r Msg} (hp : p ∈ π.support) :
    0 < chiSqCostAAt π μ p.1 p.2.1 p.2.2 := by
  have hp_pos : 0 < (π p).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff π p).mp hp) (π.apply_ne_top p)
  have hμ_supp : (p.1, p.2.1) ∈ μ.support := by
    rw [PMF.mem_support_iff]
    intro h0
    have := hrect.pos_input_of_pos hp_pos
    simp [h0] at this
  rw [chiSqCostAAt_eq]
  exact div_pos (condProbEq_pos_of_mem_support hp Prod.fst (fun q => (q.2.1, q.2.2)))
    (condProbEq_pos_of_mem_support hμ_supp Prod.fst Prod.snd)

/-- Under `HasRectProp`, `chiSqCostBAt` is strictly positive on `π.support`. -/
theorem chiSqCostBAt_pos_of_mem_support [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    {π : GenProtocol X Y r Msg} {μ : PMF (X × Y)} (hrect : HasRectProp π μ)
    {p : X × Y × Transcript r Msg} (hp : p ∈ π.support) :
    0 < chiSqCostBAt π μ p.1 p.2.1 p.2.2 := by
  have hp_pos : 0 < (π p).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff π p).mp hp) (π.apply_ne_top p)
  have hμ_supp : (p.1, p.2.1) ∈ μ.support := by
    rw [PMF.mem_support_iff]
    intro h0
    have := hrect.pos_input_of_pos hp_pos
    simp [h0] at this
  rw [chiSqCostBAt_eq]
  exact div_pos (condProbEq_pos_of_mem_support hp (fun q => q.2.1) (fun q => (q.1, q.2.2)))
    (condProbEq_pos_of_mem_support hμ_supp Prod.snd Prod.fst)

/-- Conditional `thetaCostView` is at least `evProb π W` (lower bound via Jensen +
`prop_expect_theta_inv_le`). -/
theorem evProb_le_thetaCostView [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    {π : GenProtocol X Y r Msg} {μ : PMF (X × Y)} (hrect : HasRectProp π μ)
    {W : Set (X × Y × Transcript r Msg)} (hW : 0 < evProb π W) :
    evProb π W ≤ thetaCostView π.toView μ W := by
  have h1 : (thetaCostView π.toView μ W)⁻¹ ≤ (evProb π W)⁻¹ := by
    rw [thetaCostView_eq, GenProtocol.toView_toGenProtocol]
    calc
      (expectCond π W fun p => thetaCostAt π μ p.1 p.2.1 p.2.2)⁻¹
        ≤ expectCond π W fun p => (thetaCostAt π μ p.1 p.2.1 p.2.2)⁻¹ :=
          inv_expectCond_le_expectCond_inv π W hW
            (fun p _ hp => thetaCostAt_pos_of_mem_support hrect hp)
      _ ≤ (evProb π W)⁻¹ * expect π (fun p => (thetaCostAt π μ p.1 p.2.1 p.2.2)⁻¹) :=
          expectCond_le_inv_mul_expect π W (fun p => inv_nonneg.mpr (thetaCostAt_nonneg ..)) hW
      _ ≤ (evProb π W)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (prop_expect_theta_inv_le π μ) (inv_nonneg.mpr hW.le)
      _ = (evProb π W)⁻¹ := mul_one _
  have hpos : 0 < thetaCostView π.toView μ W := by
    rw [thetaCostView_eq, GenProtocol.toView_toGenProtocol]
    obtain ⟨p₀, hp₀W, hp₀s⟩ := (evProb_pos_iff π W).mp hW
    classical
    rw [expectCond_eq_sum]
    refine div_pos ?_ hW
    have hterm : 0 < (π p₀).toReal * thetaCostAt π μ p₀.1 p₀.2.1 p₀.2.2 :=
      mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff π p₀).mp hp₀s) (π.apply_ne_top p₀))
        (thetaCostAt_pos_of_mem_support hrect hp₀s)
    refine lt_of_lt_of_le hterm ?_
    have hle := Finset.single_le_sum
      (f := fun p => if p ∈ W then (π p).toReal * thetaCostAt π μ p.1 p.2.1 p.2.2 else 0)
      (fun p _ => by split_ifs <;> simp [mul_nonneg ENNReal.toReal_nonneg (thetaCostAt_nonneg ..)])
      (Finset.mem_univ p₀)
    simpa [hp₀W, GenProtocol.toView_law, GenProtocol.toView_xOf, GenProtocol.toView_yOf,
      GenProtocol.toView_mOf] using hle
  exact (inv_le_inv₀ hpos hW).mp h1

/-- Conditional `chiSqCostAView` is at least `evProb π W`. -/
theorem evProb_le_chiSqCostAView [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    {π : GenProtocol X Y r Msg} {μ : PMF (X × Y)} (hrect : HasRectProp π μ)
    {W : Set (X × Y × Transcript r Msg)} (hW : 0 < evProb π W) :
    evProb π W ≤ chiSqCostAView π.toView μ W := by
  have h1 : (chiSqCostAView π.toView μ W)⁻¹ ≤ (evProb π W)⁻¹ := by
    rw [chiSqCostAView_eq, GenProtocol.toView_toGenProtocol]
    calc
      (expectCond π W fun p => chiSqCostAAt π μ p.1 p.2.1 p.2.2)⁻¹
        ≤ expectCond π W fun p => (chiSqCostAAt π μ p.1 p.2.1 p.2.2)⁻¹ :=
          inv_expectCond_le_expectCond_inv π W hW
            (fun p _ hp => chiSqCostAAt_pos_of_mem_support hrect hp)
      _ ≤ (evProb π W)⁻¹ * expect π (fun p => (chiSqCostAAt π μ p.1 p.2.1 p.2.2)⁻¹) :=
          expectCond_le_inv_mul_expect π W (fun p => inv_nonneg.mpr (chiSqCostAAt_nonneg ..)) hW
      _ ≤ (evProb π W)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (prop_expect_chis_inv_A_le π μ) (inv_nonneg.mpr hW.le)
      _ = (evProb π W)⁻¹ := mul_one _
  have hpos : 0 < chiSqCostAView π.toView μ W := by
    rw [chiSqCostAView_eq, GenProtocol.toView_toGenProtocol]
    obtain ⟨p₀, hp₀W, hp₀s⟩ := (evProb_pos_iff π W).mp hW
    classical
    rw [expectCond_eq_sum]
    refine div_pos ?_ hW
    have hterm : 0 < (π p₀).toReal * chiSqCostAAt π μ p₀.1 p₀.2.1 p₀.2.2 :=
      mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff π p₀).mp hp₀s) (π.apply_ne_top p₀))
        (chiSqCostAAt_pos_of_mem_support hrect hp₀s)
    refine lt_of_lt_of_le hterm ?_
    have hle := Finset.single_le_sum
      (f := fun p => if p ∈ W then (π p).toReal * chiSqCostAAt π μ p.1 p.2.1 p.2.2 else 0)
      (fun p _ => by split_ifs <;> simp [mul_nonneg ENNReal.toReal_nonneg (chiSqCostAAt_nonneg ..)])
      (Finset.mem_univ p₀)
    simpa [hp₀W, GenProtocol.toView_law, GenProtocol.toView_xOf, GenProtocol.toView_yOf,
      GenProtocol.toView_mOf] using hle
  exact (inv_le_inv₀ hpos hW).mp h1

/-- Conditional `chiSqCostBView` is at least `evProb π W`. -/
theorem evProb_le_chiSqCostBView [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    {π : GenProtocol X Y r Msg} {μ : PMF (X × Y)} (hrect : HasRectProp π μ)
    {W : Set (X × Y × Transcript r Msg)} (hW : 0 < evProb π W) :
    evProb π W ≤ chiSqCostBView π.toView μ W := by
  have h1 : (chiSqCostBView π.toView μ W)⁻¹ ≤ (evProb π W)⁻¹ := by
    rw [chiSqCostBView_eq, GenProtocol.toView_toGenProtocol]
    calc
      (expectCond π W fun p => chiSqCostBAt π μ p.1 p.2.1 p.2.2)⁻¹
        ≤ expectCond π W fun p => (chiSqCostBAt π μ p.1 p.2.1 p.2.2)⁻¹ :=
          inv_expectCond_le_expectCond_inv π W hW
            (fun p _ hp => chiSqCostBAt_pos_of_mem_support hrect hp)
      _ ≤ (evProb π W)⁻¹ * expect π (fun p => (chiSqCostBAt π μ p.1 p.2.1 p.2.2)⁻¹) :=
          expectCond_le_inv_mul_expect π W (fun p => inv_nonneg.mpr (chiSqCostBAt_nonneg ..)) hW
      _ ≤ (evProb π W)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (prop_expect_chis_inv_B_le π μ) (inv_nonneg.mpr hW.le)
      _ = (evProb π W)⁻¹ := mul_one _
  have hpos : 0 < chiSqCostBView π.toView μ W := by
    rw [chiSqCostBView_eq, GenProtocol.toView_toGenProtocol]
    obtain ⟨p₀, hp₀W, hp₀s⟩ := (evProb_pos_iff π W).mp hW
    classical
    rw [expectCond_eq_sum]
    refine div_pos ?_ hW
    have hterm : 0 < (π p₀).toReal * chiSqCostBAt π μ p₀.1 p₀.2.1 p₀.2.2 :=
      mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff π p₀).mp hp₀s) (π.apply_ne_top p₀))
        (chiSqCostBAt_pos_of_mem_support hrect hp₀s)
    refine lt_of_lt_of_le hterm ?_
    have hle := Finset.single_le_sum
      (f := fun p => if p ∈ W then (π p).toReal * chiSqCostBAt π μ p.1 p.2.1 p.2.2 else 0)
      (fun p _ => by split_ifs <;> simp [mul_nonneg ENNReal.toReal_nonneg (chiSqCostBAt_nonneg ..)])
      (Finset.mem_univ p₀)
    simpa [hp₀W, GenProtocol.toView_law, GenProtocol.toView_xOf, GenProtocol.toView_yOf,
      GenProtocol.toView_mOf] using hle
  exact (inv_le_inv₀ hpos hW).mp h1

end SupportPos

/-! ### Potential functions (`def_potential`) and `lem_potential_low_bound` -/

section PotentialDefs

variable {Ω X Y : Type*} {r n : ℕ} {Msg : Fin (r + 1) → Type*}

/-- Normalized cost potential $\phi_n^{\mathrm{cost}}(\pi \mid W)$ (`setup.tex:38`). -/
noncomputable def phiCost [Fintype Ω] [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (C_A C_B α c : ℝ) (v : ProtocolView Ω (Fin n → X) (Fin n → Y) r Msg)
    (μ : PMF (X × Y)) (W : Set Ω) : ℝ :=
  Real.logb 2 (thetaCostView v (prodDist μ n) W) +
    (Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) *
      Real.logb 2 (chiSqCostAView v (prodDist μ n) W) +
    (Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) *
      Real.logb 2 (chiSqCostBView v (prodDist μ n) W)

/-- Advantage potential $\phi_n^{\mathrm{adv}}(\pi \mid W)$ (`setup.tex:39`). -/
noncomputable def phiAdv [Fintype Ω] [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω (Fin n → X) (Fin n → Y) r Msg) (f : X → Y → Bool) (W : Set Ω) : ℝ :=
  32 * Real.logb 2
    ((expectedAdvOn v.law (fun ω => xorFun f n (v.xOf ω) (v.yOf ω)) v.mOf W)⁻¹)

/-- Full potential $\phi_n(\pi \mid W) = \phi_n^{\mathrm{cost}} + \phi_n^{\mathrm{adv}}$
(`setup.tex:38-40`). -/
noncomputable def phi [Fintype Ω] [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (C_A C_B α c : ℝ) (v : ProtocolView Ω (Fin n → X) (Fin n → Y) r Msg)
    (μ : PMF (X × Y)) (f : X → Y → Bool) (W : Set Ω) : ℝ :=
  phiCost C_A C_B α c v μ W + phiAdv v f W

/-- Partial advantage potential $\phi_{k+1,\mathrm{pt}}^{\mathrm{adv}}(\pi \mid W)$
(`setup.tex:44`), conditioning on `(X_{k+1}, Y_{<k+1}, M, W)`. -/
noncomputable def phiPtAdv {k : ℕ} [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (f : X → Y → Bool) (W : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) : ℝ :=
  32 * Real.logb 2
    ((expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) W)⁻¹)

/-- Partial potential $\phi_{k+1,\mathrm{pt}}(\pi \mid W)$ (`setup.tex:43-45`). -/
noncomputable def phiPt {k : ℕ} [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (C_A C_B α c : ℝ) (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (μ : PMF (X × Y)) (f : X → Y → Bool)
    (W : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) : ℝ :=
  phiCost C_A C_B α c π.toView μ W + phiPtAdv π f W

/-- Unfolding equation for `phiCost`. -/
theorem phiCost_eq [Fintype Ω] [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (C_A C_B α c : ℝ) (v : ProtocolView Ω (Fin n → X) (Fin n → Y) r Msg)
    (μ : PMF (X × Y)) (W : Set Ω) :
    phiCost C_A C_B α c v μ W =
      Real.logb 2 (thetaCostView v (prodDist μ n) W) +
        (Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) *
          Real.logb 2 (chiSqCostAView v (prodDist μ n) W) +
        (Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) *
          Real.logb 2 (chiSqCostBView v (prodDist μ n) W) := by rfl

/-- Unfolding equation for `phiAdv`. -/
theorem phiAdv_eq [Fintype Ω] [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω (Fin n → X) (Fin n → Y) r Msg) (f : X → Y → Bool) (W : Set Ω) :
    phiAdv v f W =
      32 * Real.logb 2
        ((expectedAdvOn v.law (fun ω => xorFun f n (v.xOf ω) (v.yOf ω)) v.mOf W)⁻¹) := by rfl

/-- Unfolding equation for `phi`. -/
theorem phi_eq [Fintype Ω] [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (C_A C_B α c : ℝ) (v : ProtocolView Ω (Fin n → X) (Fin n → Y) r Msg)
    (μ : PMF (X × Y)) (f : X → Y → Bool) (W : Set Ω) :
    phi C_A C_B α c v μ f W = phiCost C_A C_B α c v μ W + phiAdv v f W := by rfl

/-- Unfolding equation for `phiPtAdv`. -/
theorem phiPtAdv_eq {k : ℕ} [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (f : X → Y → Bool) (W : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) :
    phiPtAdv π f W =
      32 * Real.logb 2
        ((expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) W)⁻¹) := by rfl

/-- Unfolding equation for `phiPt`. -/
theorem phiPt_eq {k : ℕ} [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (C_A C_B α c : ℝ) (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (μ : PMF (X × Y)) (f : X → Y → Bool)
    (W : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) :
    phiPt C_A C_B α c π μ f W = phiCost C_A C_B α c π.toView μ W + phiPtAdv π f W := by rfl

/-- `phiAdv` is always nonnegative. -/
theorem phiAdv_nonneg [Fintype Ω] [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω (Fin n → X) (Fin n → Y) r Msg) (f : X → Y → Bool) (W : Set Ω) :
    0 ≤ phiAdv v f W := by
  unfold phiAdv
  have hle := expectedAdvOn_le_one v.law (fun ω => xorFun f n (v.xOf ω) (v.yOf ω)) v.mOf W
  have hnn := expectedAdvOn_nonneg v.law (fun ω => xorFun f n (v.xOf ω) (v.yOf ω)) v.mOf W
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · simp [← h0]
  · have h1 : 1 ≤ (expectedAdvOn v.law (fun ω => xorFun f n (v.xOf ω) (v.yOf ω)) v.mOf W)⁻¹ :=
      one_le_inv₀ hpos |>.mpr hle
    exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) h1)

/-- Lemma `lem_potential_low_bound` (`setup.tex:61-87`): for any protocol `π` with the rectangle
property with respect to `μ^n` and event `W` with `π(W) > 0`,
`φ_n(π | W) ≥ -3 log₂(1 / π(W))`. -/
theorem lem_potential_low_bound [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    {C_A C_B α c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hCA : Real.logb 2 (1 / α) ≤ C_A - c * Real.logb 2 ((r : ℝ) / α))
    (hCB : Real.logb 2 (1 / α) ≤ C_B - c * Real.logb 2 ((r : ℝ) / α))
    (π : GenProtocol (Fin n → X) (Fin n → Y) r Msg) (μ : PMF (X × Y)) (f : X → Y → Bool)
    (hrect : HasRectProp π (prodDist μ n))
    {W : Set ((Fin n → X) × (Fin n → Y) × Transcript r Msg)} (hW : 0 < evProb π W) :
    -3 * Real.logb 2 (1 / evProb π W) ≤ phi C_A C_B α c π.toView μ f W := by
  have hlogα : 0 < Real.logb 2 (1 / α) :=
    Real.logb_pos (by norm_num) (by rw [one_lt_div hα0]; exact hα1)
  have hCA_pos : 0 < C_A - c * Real.logb 2 ((r : ℝ) / α) := lt_of_lt_of_le hlogα hCA
  have hCB_pos : 0 < C_B - c * Real.logb 2 ((r : ℝ) / α) := lt_of_lt_of_le hlogα hCB
  have hwA0 : 0 ≤ Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α)) :=
    div_nonneg hlogα.le hCA_pos.le
  have hwA1 : Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α)) ≤ 1 :=
    (div_le_one hCA_pos).mpr hCA
  have hwB0 : 0 ≤ Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α)) :=
    div_nonneg hlogα.le hCB_pos.le
  have hwB1 : Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α)) ≤ 1 :=
    (div_le_one hCB_pos).mpr hCB
  have hlogW : Real.logb 2 (evProb π W) = -Real.logb 2 (1 / evProb π W) := by
    rw [one_div, Real.logb_inv, neg_neg]
  have hlogW_nn : 0 ≤ Real.logb 2 (1 / evProb π W) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hW).mpr (evProb_le_one π W))
  have hth : -Real.logb 2 (1 / evProb π W) ≤
      Real.logb 2 (thetaCostView π.toView (prodDist μ n) W) := by
    rw [← hlogW]
    exact Real.logb_le_logb_of_le (by norm_num) hW (evProb_le_thetaCostView hrect hW)
  have hchA : -Real.logb 2 (1 / evProb π W) ≤
      Real.logb 2 (chiSqCostAView π.toView (prodDist μ n) W) := by
    rw [← hlogW]
    exact Real.logb_le_logb_of_le (by norm_num) hW (evProb_le_chiSqCostAView hrect hW)
  have hchB : -Real.logb 2 (1 / evProb π W) ≤
      Real.logb 2 (chiSqCostBView π.toView (prodDist μ n) W) := by
    rw [← hlogW]
    exact Real.logb_le_logb_of_le (by norm_num) hW (evProb_le_chiSqCostBView hrect hW)
  have hA_term : -Real.logb 2 (1 / evProb π W) ≤
      (Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostAView π.toView (prodDist μ n) W) := by
    calc
      -Real.logb 2 (1 / evProb π W)
        ≤ (Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) *
            (-Real.logb 2 (1 / evProb π W)) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hchA hwA0
  have hB_term : -Real.logb 2 (1 / evProb π W) ≤
      (Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostBView π.toView (prodDist μ n) W) := by
    calc
      -Real.logb 2 (1 / evProb π W)
        ≤ (Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) *
            (-Real.logb 2 (1 / evProb π W)) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hchB hwB0
  have hadv := phiAdv_nonneg π.toView f W
  unfold phi phiCost
  linarith

end PotentialDefs

/-! ### Lemma `lem_potential_standard` (`setup.tex:91-132`) -/

section PotentialStandard

variable {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ}

omit [Fintype Y] in
/-- For a fixed `y`, a deterministic $r$-round protocol with `HasRoundCost T_A T_B` produces at
most `2 ^ (⌈r / 2⌉ * T_A)` distinct transcripts as `x` ranges over `X`. -/
private theorem card_transcripts_fixed_y (p : DetRoundProtocol X Y r) {T_A T_B : ℝ}
    (hTA : 0 ≤ T_A) (hcost : p.HasRoundCost T_A T_B) (y : Y) :
    ((Finset.univ.image fun x : X => p.transcript x y).card : ℝ) ≤
      (2 : ℝ) ^ (((r + 1) / 2 : ℕ) * T_A) := by
  classical
  let TSet (k : ℕ) (hk : k ≤ r) : Finset (Fin k → List Bool) :=
    Finset.univ.image fun x : X => p.transcriptPrefix x y k hk
  suffices h : ∀ (k : ℕ) (hk : k ≤ r),
      ((TSet k hk).card : ℝ) ≤ (2 : ℝ) ^ (((k + 1) / 2 : ℕ) * T_A) from h r le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    have hle : (TSet 0 (Nat.zero_le r)).card ≤ 1 := by
      have : (TSet 0 (Nat.zero_le r)).card ≤ Fintype.card (Fin 0 → List Bool) :=
        Finset.card_le_univ _
      simpa using this
    simpa using (show ((TSet 0 (Nat.zero_le r)).card : ℝ) ≤ 1 by exact_mod_cast hle)
  | succ k ih =>
    intro hk
    let proj : (Fin (k + 1) → List Bool) → Fin k → List Bool :=
      fun t j => t ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hmaps : ∀ t ∈ TSet (k + 1) hk, proj t ∈ TSet k (Nat.le_of_succ_le hk) := by
      intro t ht
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ht
      refine Finset.mem_image.mpr ⟨x, Finset.mem_univ x, ?_⟩
      funext j
      exact (p.transcriptPrefix_eq_restrict x y (Nat.le_succ k) hk j).symm
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    by_cases hodd : k % 2 = 0
    · have hfib : ∀ h ∈ TSet k (Nat.le_of_succ_le hk),
          (((TSet (k + 1) hk).filter fun t => proj t = h).card : ℝ) ≤ (2 : ℝ) ^ T_A := by
        intro h _
        let S : Finset (List Bool) :=
          ((TSet (k + 1) hk).filter fun t => proj t = h).image fun t => t (Fin.last k)
        have hcardEq : ((TSet (k + 1) hk).filter fun t => proj t = h).card = S.card := by
          refine (Finset.card_image_of_injOn ?_).symm
          intro t₁ ht₁ t₂ ht₂ hlast
          have h1 : proj t₁ = h := (Finset.mem_filter.mp ht₁).2
          have h2 : proj t₂ = h := (Finset.mem_filter.mp ht₂).2
          funext j
          refine Fin.lastCases hlast (fun j' => (congrFun h1 j').trans (congrFun h2 j').symm) j
        rw [hcardEq]
        refine card_le_rpow_two_of_isPrefixFree S hTA ?_ ?_
        · refine (p.alphabet_isPrefixFree ⟨k, hk⟩ h).anti ?_
          intro w hw
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨htT, htproj⟩ := Finset.mem_filter.mp ht
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp htT
          have hxpref : p.transcriptPrefix x y k (Nat.le_of_succ_le hk) = h := by
            rw [← htproj]; funext j
            exact (p.transcriptPrefix_eq_restrict x y (Nat.le_succ k) hk j).symm
          rw [DetRoundProtocol.transcriptPrefix_succ_last]
          simp only [hxpref, hodd, ↓reduceIte]
          exact p.aliceSend_mem ⟨k, hk⟩ h x hodd
        · intro w hw
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨htT, htproj⟩ := Finset.mem_filter.mp ht
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp htT
          have hxpref : p.transcriptPrefix x y k (Nat.le_of_succ_le hk) = h := by
            rw [← htproj]; funext j
            exact (p.transcriptPrefix_eq_restrict x y (Nat.le_succ k) hk j).symm
          rw [DetRoundProtocol.transcriptPrefix_succ_last]
          simp only [hxpref, hodd, ↓reduceIte]
          exact hcost.1 ⟨k, hk⟩ hodd h x
      calc
        ∑ h ∈ TSet k (Nat.le_of_succ_le hk),
            (((TSet (k + 1) hk).filter fun t => proj t = h).card : ℝ)
          ≤ ((TSet k (Nat.le_of_succ_le hk)).card : ℝ) * (2 : ℝ) ^ T_A := by
            simpa using Finset.sum_le_sum hfib
        _ ≤ (2 : ℝ) ^ (((k + 1) / 2 : ℕ) * T_A) * (2 : ℝ) ^ T_A :=
            mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk)) (by positivity)
        _ = (2 : ℝ) ^ (((k + 1 + 1) / 2 : ℕ) * T_A) := by
            rw [← Real.rpow_add two_pos]
            congr 1
            have h1 : (k + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
            rw [h1]; push_cast; ring
    · -- Even 1-based round (Bob's turn): message is uniquely determined by `y` and `h`!
      have hfib : ∀ h ∈ TSet k (Nat.le_of_succ_le hk),
          (((TSet (k + 1) hk).filter fun t => proj t = h).card : ℝ) ≤ 1 := by
        intro h _
        have hle1 : ((TSet (k + 1) hk).filter fun t => proj t = h).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
          obtain ⟨ht₁T, hp₁⟩ := Finset.mem_filter.mp ht₁
          obtain ⟨ht₂T, hp₂⟩ := Finset.mem_filter.mp ht₂
          obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp ht₁T
          obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp ht₂T
          have hx₁ : p.transcriptPrefix x₁ y k (Nat.le_of_succ_le hk) = h := by
            rw [← hp₁]; funext j
            exact (p.transcriptPrefix_eq_restrict x₁ y (Nat.le_succ k) hk j).symm
          have hx₂ : p.transcriptPrefix x₂ y k (Nat.le_of_succ_le hk) = h := by
            rw [← hp₂]; funext j
            exact (p.transcriptPrefix_eq_restrict x₂ y (Nat.le_succ k) hk j).symm
          funext j
          refine Fin.lastCases ?_ (fun j' => (congrFun hp₁ j').trans (congrFun hp₂ j').symm) j
          rw [DetRoundProtocol.transcriptPrefix_succ_last,
            DetRoundProtocol.transcriptPrefix_succ_last]
          simp only [hx₁, hx₂, hodd, ↓reduceIte]
        exact_mod_cast hle1
      calc
        ∑ h ∈ TSet k (Nat.le_of_succ_le hk),
            (((TSet (k + 1) hk).filter fun t => proj t = h).card : ℝ)
          ≤ ((TSet k (Nat.le_of_succ_le hk)).card : ℝ) := by
            simpa using Finset.sum_le_sum hfib
        _ ≤ (2 : ℝ) ^ (((k + 1) / 2 : ℕ) * T_A) := ih (Nat.le_of_succ_le hk)
        _ = (2 : ℝ) ^ (((k + 1 + 1) / 2 : ℕ) * T_A) := by
            have h1 : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
            rw [h1]

omit [Fintype X] in
/-- For a fixed `x`, a deterministic $r$-round protocol with `HasRoundCost T_A T_B` produces at
most `2 ^ (⌊r / 2⌋ * T_B)` distinct transcripts as `y` ranges over `Y`. -/
private theorem card_transcripts_fixed_x (p : DetRoundProtocol X Y r) {T_A T_B : ℝ}
    (hTB : 0 ≤ T_B) (hcost : p.HasRoundCost T_A T_B) (x : X) :
    ((Finset.univ.image fun y : Y => p.transcript x y).card : ℝ) ≤
      (2 : ℝ) ^ ((r / 2 : ℕ) * T_B) := by
  classical
  let TSet (k : ℕ) (hk : k ≤ r) : Finset (Fin k → List Bool) :=
    Finset.univ.image fun y : Y => p.transcriptPrefix x y k hk
  suffices h : ∀ (k : ℕ) (hk : k ≤ r),
      ((TSet k hk).card : ℝ) ≤ (2 : ℝ) ^ ((k / 2 : ℕ) * T_B) from h r le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    have hle : (TSet 0 (Nat.zero_le r)).card ≤ 1 := by
      have : (TSet 0 (Nat.zero_le r)).card ≤ Fintype.card (Fin 0 → List Bool) :=
        Finset.card_le_univ _
      simpa using this
    simpa using (show ((TSet 0 (Nat.zero_le r)).card : ℝ) ≤ 1 by exact_mod_cast hle)
  | succ k ih =>
    intro hk
    let proj : (Fin (k + 1) → List Bool) → Fin k → List Bool :=
      fun t j => t ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hmaps : ∀ t ∈ TSet (k + 1) hk, proj t ∈ TSet k (Nat.le_of_succ_le hk) := by
      intro t ht
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ht
      refine Finset.mem_image.mpr ⟨y, Finset.mem_univ y, ?_⟩
      funext j
      exact (p.transcriptPrefix_eq_restrict x y (Nat.le_succ k) hk j).symm
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    by_cases hodd : k % 2 = 0
    · have hfib : ∀ h ∈ TSet k (Nat.le_of_succ_le hk),
          (((TSet (k + 1) hk).filter fun t => proj t = h).card : ℝ) ≤ 1 := by
        intro h _
        have hle1 : ((TSet (k + 1) hk).filter fun t => proj t = h).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
          obtain ⟨ht₁T, hp₁⟩ := Finset.mem_filter.mp ht₁
          obtain ⟨ht₂T, hp₂⟩ := Finset.mem_filter.mp ht₂
          obtain ⟨y₁, -, rfl⟩ := Finset.mem_image.mp ht₁T
          obtain ⟨y₂, -, rfl⟩ := Finset.mem_image.mp ht₂T
          have hy₁ : p.transcriptPrefix x y₁ k (Nat.le_of_succ_le hk) = h := by
            rw [← hp₁]; funext j
            exact (p.transcriptPrefix_eq_restrict x y₁ (Nat.le_succ k) hk j).symm
          have hy₂ : p.transcriptPrefix x y₂ k (Nat.le_of_succ_le hk) = h := by
            rw [← hp₂]; funext j
            exact (p.transcriptPrefix_eq_restrict x y₂ (Nat.le_succ k) hk j).symm
          funext j
          refine Fin.lastCases ?_ (fun j' => (congrFun hp₁ j').trans (congrFun hp₂ j').symm) j
          rw [DetRoundProtocol.transcriptPrefix_succ_last,
            DetRoundProtocol.transcriptPrefix_succ_last]
          simp only [hy₁, hy₂, hodd, ↓reduceIte]
        exact_mod_cast hle1
      calc
        ∑ h ∈ TSet k (Nat.le_of_succ_le hk),
            (((TSet (k + 1) hk).filter fun t => proj t = h).card : ℝ)
          ≤ ((TSet k (Nat.le_of_succ_le hk)).card : ℝ) := by
            simpa using Finset.sum_le_sum hfib
        _ ≤ (2 : ℝ) ^ ((k / 2 : ℕ) * T_B) := ih (Nat.le_of_succ_le hk)
        _ = (2 : ℝ) ^ (((k + 1) / 2 : ℕ) * T_B) := by
            have h1 : (k + 1) / 2 = k / 2 := by omega
            rw [h1]
    · have heven : k % 2 = 1 := by omega
      have hfib : ∀ h ∈ TSet k (Nat.le_of_succ_le hk),
          (((TSet (k + 1) hk).filter fun t => proj t = h).card : ℝ) ≤ (2 : ℝ) ^ T_B := by
        intro h _
        let S : Finset (List Bool) :=
          ((TSet (k + 1) hk).filter fun t => proj t = h).image fun t => t (Fin.last k)
        have hcardEq : ((TSet (k + 1) hk).filter fun t => proj t = h).card = S.card := by
          refine (Finset.card_image_of_injOn ?_).symm
          intro t₁ ht₁ t₂ ht₂ hlast
          have h1 : proj t₁ = h := (Finset.mem_filter.mp ht₁).2
          have h2 : proj t₂ = h := (Finset.mem_filter.mp ht₂).2
          funext j
          refine Fin.lastCases hlast (fun j' => (congrFun h1 j').trans (congrFun h2 j').symm) j
        rw [hcardEq]
        refine card_le_rpow_two_of_isPrefixFree S hTB ?_ ?_
        · refine (p.alphabet_isPrefixFree ⟨k, hk⟩ h).anti ?_
          intro w hw
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨htT, htproj⟩ := Finset.mem_filter.mp ht
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp htT
          have hypref : p.transcriptPrefix x y k (Nat.le_of_succ_le hk) = h := by
            rw [← htproj]; funext j
            exact (p.transcriptPrefix_eq_restrict x y (Nat.le_succ k) hk j).symm
          rw [DetRoundProtocol.transcriptPrefix_succ_last]
          simp only [hypref, hodd, ↓reduceIte]
          exact p.bobSend_mem ⟨k, hk⟩ h y heven
        · intro w hw
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨htT, htproj⟩ := Finset.mem_filter.mp ht
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp htT
          have hypref : p.transcriptPrefix x y k (Nat.le_of_succ_le hk) = h := by
            rw [← htproj]; funext j
            exact (p.transcriptPrefix_eq_restrict x y (Nat.le_succ k) hk j).symm
          rw [DetRoundProtocol.transcriptPrefix_succ_last]
          simp only [hypref, hodd, ↓reduceIte]
          exact hcost.2 ⟨k, hk⟩ heven h y
      calc
        ∑ h ∈ TSet k (Nat.le_of_succ_le hk),
            (((TSet (k + 1) hk).filter fun t => proj t = h).card : ℝ)
          ≤ ((TSet k (Nat.le_of_succ_le hk)).card : ℝ) * (2 : ℝ) ^ T_B := by
            simpa using Finset.sum_le_sum hfib
        _ ≤ (2 : ℝ) ^ ((k / 2 : ℕ) * T_B) * (2 : ℝ) ^ T_B :=
            mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk)) (by positivity)
        _ = (2 : ℝ) ^ (((k + 1) / 2 : ℕ) * T_B) := by
            rw [← Real.rpow_add two_pos]
            congr 1
            have h1 : (k + 1) / 2 = k / 2 + 1 := by omega
            rw [h1]; push_cast; ring

/-- The `θ`-cost of `p.toGenProtocolBoolLast μ` is `1`. -/
theorem thetaCost_toGenProtocolBoolLast (p : DetRoundProtocol X Y r) (μ : PMF (X × Y)) :
    thetaCost (p.toGenProtocolBoolLast μ) μ = 1 := by
  classical
  set π := p.toGenProtocolBoolLast μ
  have hpt : ∀ q ∈ π.support, thetaCostAt π μ q.1 q.2.1 q.2.2 = 1 := by
    rintro ⟨x, y, m⟩ hq
    obtain ⟨⟨x', y'⟩, hμ', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hμpos : 0 < (μ (x', y')).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff μ _).mp hμ') (μ.apply_ne_top _)
    have hpi_eq : (π (x', y', p.detTranscriptBoolLast x' y')).toReal = (μ (x', y')).toReal := by
      dsimp only [π]
      rw [DetRoundProtocol.toGenProtocolBoolLast_eq_map]
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (x', y')]
      · simp
      · intro z _ hz
        have hne : (x', y', p.detTranscriptBoolLast x' y') ≠
            (z.1, z.2, p.detTranscriptBoolLast z.1 z.2) :=
          fun h => hz (Prod.ext (congrArg Prod.fst h).symm (congrArg (fun u => u.2.1) h).symm)
        simp [hne]
      · simp
    have hsw_eq : standardizeWeight π μ x' y' (p.detTranscriptBoolLast x' y') =
        (μ (x', y')).toReal := by
      rw [standardizeWeight_eq]
      have hm0 : probEq π (fun z => z.2.2 0) (p.detTranscriptBoolLast x' y' 0) = 1 := by
        change probEq (μ.map fun q => (q.1, q.2, p.detTranscriptBoolLast q.1 q.2)) _ _ = 1
        rw [probEq_map, probEq_eq_evProb]
        have : ∀ z : X × Y, p.detTranscriptBoolLast z.1 z.2 0 = p.detTranscriptBoolLast x' y' 0 :=
          fun _ => rfl
        simpa [this] using evProb_univ μ
      have hprod : ∀ i : Fin (r + 1),
          (if isOddRound i then
            condProbEq π (fun z => z.2.2 i) (fun z => (z.1, msgLt z.2.2 i))
              (p.detTranscriptBoolLast x' y' i) (x', msgLt (p.detTranscriptBoolLast x' y') i)
          else if isEvenRound i then
            condProbEq π (fun z => z.2.2 i) (fun z => (z.2.1, msgLt z.2.2 i))
              (p.detTranscriptBoolLast x' y' i) (y', msgLt (p.detTranscriptBoolLast x' y') i)
          else 1) = 1 := by
        intro i
        cases i with
        | mk t ht =>
          cases t with
          | zero => simp [isOddRound_eq_decide, isEvenRound_eq_decide]
          | succ n =>
            have hn : n < r := Nat.lt_of_succ_lt_succ ht
            have hprefix_eq : ∀ (a : X) (b : Y),
                msgLt (p.detTranscriptBoolLast a b) ⟨n + 1, ht⟩ =
                  msgLt (p.detTranscriptBoolLast x' y') ⟨n + 1, ht⟩ →
                ∀ j : Fin n, p.transcript a b ⟨j.val, Nat.lt_trans j.isLt hn⟩ =
                  p.transcript x' y' ⟨j.val, Nat.lt_trans j.isLt hn⟩ := fun _ _ hlt =>
              p.transcript_eq_of_msgLt_detTranscriptBoolLast ht hlt
            by_cases hodd : isOddRound ⟨n + 1, ht⟩
            · rw [ite_eq_left hodd]
              have hn_even : n % 2 = 0 := by simp [isOddRound_eq_decide] at hodd; omega
              rw [condProbEq_eq_div]
              change probEq (μ.map fun q => (q.1, q.2, p.detTranscriptBoolLast q.1 q.2)) _ _ /
                  probEq (μ.map fun q => (q.1, q.2, p.detTranscriptBoolLast q.1 q.2)) _ _ = 1
              rw [probEq_map, probEq_map]
              have hden_pos : 0 < probEq μ (fun q : X × Y =>
                  (q.1, msgLt (p.detTranscriptBoolLast q.1 q.2) ⟨n + 1, ht⟩))
                  (x', msgLt (p.detTranscriptBoolLast x' y') ⟨n + 1, ht⟩) :=
                probEq_pos_of_mem_support hμ' _
              have hset : {q : X × Y | (p.detTranscriptBoolLast q.1 q.2 ⟨n + 1, ht⟩,
                  (q.1, msgLt (p.detTranscriptBoolLast q.1 q.2) ⟨n + 1, ht⟩)) =
                  (p.detTranscriptBoolLast x' y' ⟨n + 1, ht⟩,
                  (x', msgLt (p.detTranscriptBoolLast x' y') ⟨n + 1, ht⟩))} =
                  {q : X × Y | (q.1, msgLt (p.detTranscriptBoolLast q.1 q.2) ⟨n + 1, ht⟩) =
                  (x', msgLt (p.detTranscriptBoolLast x' y') ⟨n + 1, ht⟩)} := by
                ext ⟨a, b⟩
                simp only [Set.mem_ofPred_eq, Prod.mk.injEq, and_iff_right_iff_imp]
                rintro ⟨rfl, hlt⟩
                have hpv := hprefix_eq a b hlt
                have htr_n : p.transcript a b ⟨n, hn⟩ = p.transcript a y' ⟨n, hn⟩ := by
                  rw [DetRoundProtocol.transcript_apply, DetRoundProtocol.transcript_apply,
                    ite_eq_left hn_even, ite_eq_left hn_even]
                  congr 1; funext j; exact hpv j
                by_cases hlast : n + 1 = r
                · have htr_all : p.transcript a b = p.transcript a y' := by
                    funext u
                    by_cases hu : u.val < n
                    · exact hpv ⟨u.val, hu⟩
                    · have hun : u = ⟨n, hn⟩ := Fin.ext (by dsimp; omega)
                      subst hun; exact htr_n
                  rw [DetRoundProtocol.detTranscriptBoolLast_succ_eq _ _ _ ht hlast,
                    DetRoundProtocol.detTranscriptBoolLast_succ_eq _ _ _ ht hlast,
                    DetRoundProtocol.run_eq, DetRoundProtocol.run_eq, htr_all]
                · rw [DetRoundProtocol.detTranscriptBoolLast_succ_ne _ _ _ ht hlast,
                    DetRoundProtocol.detTranscriptBoolLast_succ_ne _ _ _ ht hlast]
                  congr 1; exact Subtype.ext htr_n
              rw [probEq_eq_evProb, probEq_eq_evProb]
              change evProb μ {q : X × Y | (p.detTranscriptBoolLast q.1 q.2 ⟨n + 1, ht⟩,
                  (q.1, msgLt (p.detTranscriptBoolLast q.1 q.2) ⟨n + 1, ht⟩)) =
                  (p.detTranscriptBoolLast x' y' ⟨n + 1, ht⟩,
                  (x', msgLt (p.detTranscriptBoolLast x' y') ⟨n + 1, ht⟩))} /
                evProb μ {q : X × Y | (q.1, msgLt (p.detTranscriptBoolLast q.1 q.2) ⟨n + 1, ht⟩) =
                  (x', msgLt (p.detTranscriptBoolLast x' y') ⟨n + 1, ht⟩)} = 1
              rw [hset, ← probEq_eq_evProb]
              exact div_self hden_pos.ne'
            · have heven : isEvenRound ⟨n + 1, ht⟩ = true := by
                simp [isOddRound_eq_decide] at hodd; simp [isEvenRound_eq_decide]; omega
              rw [ite_eq_right hodd, ite_eq_left heven]
              have hn_odd : ¬ (n % 2 = 0) := by simp [isOddRound_eq_decide] at hodd; omega
              rw [condProbEq_eq_div]
              change probEq (μ.map fun q => (q.1, q.2, p.detTranscriptBoolLast q.1 q.2)) _ _ /
                  probEq (μ.map fun q => (q.1, q.2, p.detTranscriptBoolLast q.1 q.2)) _ _ = 1
              rw [probEq_map, probEq_map]
              have hden_pos : 0 < probEq μ (fun q : X × Y =>
                  (q.2, msgLt (p.detTranscriptBoolLast q.1 q.2) ⟨n + 1, ht⟩))
                  (y', msgLt (p.detTranscriptBoolLast x' y') ⟨n + 1, ht⟩) :=
                probEq_pos_of_mem_support hμ' _
              have hset : {q : X × Y | (p.detTranscriptBoolLast q.1 q.2 ⟨n + 1, ht⟩,
                  (q.2, msgLt (p.detTranscriptBoolLast q.1 q.2) ⟨n + 1, ht⟩)) =
                  (p.detTranscriptBoolLast x' y' ⟨n + 1, ht⟩,
                  (y', msgLt (p.detTranscriptBoolLast x' y') ⟨n + 1, ht⟩))} =
                  {q : X × Y | (q.2, msgLt (p.detTranscriptBoolLast q.1 q.2) ⟨n + 1, ht⟩) =
                  (y', msgLt (p.detTranscriptBoolLast x' y') ⟨n + 1, ht⟩)} := by
                ext ⟨a, b⟩
                simp only [Set.mem_ofPred_eq, Prod.mk.injEq, and_iff_right_iff_imp]
                rintro ⟨rfl, hlt⟩
                have hpv := hprefix_eq a b hlt
                have htr_n : p.transcript a b ⟨n, hn⟩ = p.transcript x' b ⟨n, hn⟩ := by
                  rw [DetRoundProtocol.transcript_apply, DetRoundProtocol.transcript_apply,
                    ite_eq_right hn_odd, ite_eq_right hn_odd]
                  congr 1; funext j; exact hpv j
                by_cases hlast : n + 1 = r
                · have htr_all : p.transcript a b = p.transcript x' b := by
                    funext u
                    by_cases hu : u.val < n
                    · exact hpv ⟨u.val, hu⟩
                    · have hun : u = ⟨n, hn⟩ := Fin.ext (by dsimp; omega)
                      subst hun; exact htr_n
                  rw [DetRoundProtocol.detTranscriptBoolLast_succ_eq _ _ _ ht hlast,
                    DetRoundProtocol.detTranscriptBoolLast_succ_eq _ _ _ ht hlast,
                    DetRoundProtocol.run_eq, DetRoundProtocol.run_eq, htr_all]
                · rw [DetRoundProtocol.detTranscriptBoolLast_succ_ne _ _ _ ht hlast,
                    DetRoundProtocol.detTranscriptBoolLast_succ_ne _ _ _ ht hlast]
                  congr 1; exact Subtype.ext htr_n
              rw [probEq_eq_evProb, probEq_eq_evProb]
              change evProb μ {q : X × Y | (p.detTranscriptBoolLast q.1 q.2 ⟨n + 1, ht⟩,
                  (q.2, msgLt (p.detTranscriptBoolLast q.1 q.2) ⟨n + 1, ht⟩)) =
                  (p.detTranscriptBoolLast x' y' ⟨n + 1, ht⟩,
                  (y', msgLt (p.detTranscriptBoolLast x' y') ⟨n + 1, ht⟩))} /
                evProb μ {q : X × Y | (q.2, msgLt (p.detTranscriptBoolLast q.1 q.2) ⟨n + 1, ht⟩) =
                  (y', msgLt (p.detTranscriptBoolLast x' y') ⟨n + 1, ht⟩)} = 1
              rw [hset, ← probEq_eq_evProb]
              exact div_self hden_pos.ne'
      simp [hm0, hprod]
    rw [thetaCostAt_eq, hpi_eq, hsw_eq, div_self hμpos.ne']
  rw [thetaCost_eq, expect_eq_sum]
  rw [← Cslib.Probability.PMF.sum_toReal π]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ π.support
  · rw [hpt q hq, mul_one]
  · simp [(PMF.apply_eq_zero_iff π q).mpr hq]

/-- Alice's `χ²`-cost of `p.toGenProtocolBoolLast μ` is at most `2 ^ (⌈r / 2⌉ * T_A)`. -/
theorem chiSqCostA_toGenProtocolBoolLast_le (p : DetRoundProtocol X Y r) (μ : PMF (X × Y))
    {T_A T_B : ℝ} (hTA : 0 ≤ T_A) (hcost : p.HasRoundCost T_A T_B) :
    chiSqCostA (p.toGenProtocolBoolLast μ) μ ≤ (2 : ℝ) ^ (((r + 1) / 2 : ℕ) * T_A) := by
  classical
  set π := p.toGenProtocolBoolLast μ
  have hpi_apply : ∀ x y m, (π (x, y, m)).toReal =
      if p.detTranscriptBoolLast x y = m then (μ (x, y)).toReal else 0 := by
    intro x y m
    dsimp only [π]
    rw [DetRoundProtocol.toGenProtocolBoolLast_eq_map]
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (x, y)]
    · by_cases h : p.detTranscriptBoolLast x y = m
      · simp [h]
      · simp [h, Ne.symm h]
    · intro q _ hq
      have hne : (x, y, m) ≠ (q.1, q.2, p.detTranscriptBoolLast q.1 q.2) := fun heq =>
        hq (Prod.ext (congrArg Prod.fst heq).symm (congrArg (fun z => z.2.1) heq).symm)
      simp [hne]
    · simp
  rw [chiSqCostA_eq, expect_eq_sum]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hrow : ∀ y : Y,
      (∑ x : X, ∑ m : Transcript r p.msgTypeBoolLast,
        (π (x, y, m)).toReal * chiSqCostAAt π μ x y m) ≤
      probEq μ Prod.snd y * (2 : ℝ) ^ (((r + 1) / 2 : ℕ) * T_A) := by
    intro y
    rw [Finset.sum_comm]
    let MSet : Finset (Transcript r p.msgTypeBoolLast) :=
      Finset.univ.image fun x : X => p.detTranscriptBoolLast x y
    have hcard_le : (MSet.card : ℝ) ≤ (2 : ℝ) ^ (((r + 1) / 2 : ℕ) * T_A) := by
      have hsurj : MSet.card ≤ (Finset.univ.image fun x : X => p.transcript x y).card := by
        by_cases hX : Nonempty X
        · obtain ⟨x₀⟩ := hX
          let lift : (Fin r → List Bool) → Transcript r p.msgTypeBoolLast := fun tr idx =>
            match idx with
            | ⟨0, _⟩ => ()
            | ⟨m + 1, hm⟩ =>
              if h : m + 1 = r then
                cast (p.msgTypeBoolLast_succ_eq hm h).symm (p.output tr)
              else
                if hmem : tr ⟨m, Nat.lt_of_succ_lt_succ hm⟩ ∈
                    p.reachableMsg ⟨m, Nat.lt_of_succ_lt_succ hm⟩ then
                  cast (p.msgTypeBoolLast_succ_ne hm h).symm
                    (⟨tr ⟨m, Nat.lt_of_succ_lt_succ hm⟩, hmem⟩ :
                      {w : List Bool // w ∈ p.reachableMsg ⟨m, Nat.lt_of_succ_lt_succ hm⟩})
                else
                  cast (p.msgTypeBoolLast_succ_ne hm h).symm
                    (⟨p.transcript x₀ y ⟨m, Nat.lt_of_succ_lt_succ hm⟩,
                      p.transcript_mem_reachableMsg x₀ y ⟨m, Nat.lt_of_succ_lt_succ hm⟩⟩ :
                      {w : List Bool // w ∈ p.reachableMsg ⟨m, Nat.lt_of_succ_lt_succ hm⟩})
          have hsub : MSet ⊆ (Finset.univ.image fun x : X => p.transcript x y).image lift := by
            intro m hm
            obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hm
            refine Finset.mem_image.mpr ⟨p.transcript x y,
              Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, ?_⟩
            funext idx
            cases idx with
            | mk t ht =>
              cases t with
              | zero => rfl
              | succ n =>
                have hmem : p.transcript x y ⟨n, Nat.lt_of_succ_lt_succ ht⟩ ∈
                    p.reachableMsg ⟨n, Nat.lt_of_succ_lt_succ ht⟩ :=
                  p.transcript_mem_reachableMsg x y ⟨n, Nat.lt_of_succ_lt_succ ht⟩
                by_cases hlast : n + 1 = r
                · rw [DetRoundProtocol.detTranscriptBoolLast_succ_eq _ _ _ ht hlast,
                    DetRoundProtocol.run_eq]
                  simp [lift, hlast]
                · rw [DetRoundProtocol.detTranscriptBoolLast_succ_ne _ _ _ ht hlast]
                  simp [lift, hlast, hmem]
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        · have hemp : MSet = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro m hm
            obtain ⟨x, -, -⟩ := Finset.mem_image.mp hm
            exact hX ⟨x⟩
          simp [hemp]
      exact (Nat.cast_le.mpr hsurj).trans (card_transcripts_fixed_y p hTA hcost y)
    have hm_bound : ∀ m : Transcript r p.msgTypeBoolLast,
        (∑ x : X, (π (x, y, m)).toReal * chiSqCostAAt π μ x y m) ≤
          if m ∈ MSet then probEq μ Prod.snd y else 0 := by
      intro m
      by_cases hm : m ∈ MSet
      · rw [ite_eq_left hm]
        by_cases hden : probEq π (fun q => (q.2.1, q.2.2)) (y, m) = 0
        · have h0 : ∀ x : X, (π (x, y, m)).toReal = 0 := fun x => by
            have hle : (π (x, y, m)).toReal ≤ probEq π (fun q => (q.2.1, q.2.2)) (y, m) := by
              rw [probEq_eq_evProb, ← evProb_singleton π (x, y, m)]
              exact evProb_mono π (by rintro _ rfl; rfl)
            exact le_antisymm (hden ▸ hle) ENNReal.toReal_nonneg
          simp [h0, probEq_nonneg]
        · have hterm : ∀ x : X, (π (x, y, m)).toReal * chiSqCostAAt π μ x y m =
              probEq μ Prod.snd y *
                (probEq π (fun q => (q.1, (q.2.1, q.2.2))) (x, (y, m)) /
                  probEq π (fun q => (q.2.1, q.2.2)) (y, m)) := by
            intro x
            by_cases hμ0 : (μ (x, y)).toReal = 0
            · have hpi0 : (π (x, y, m)).toReal = 0 := by rw [hpi_apply]; split_ifs <;> simp [hμ0]
              have hnum0 : probEq π (fun q => (q.1, (q.2.1, q.2.2))) (x, (y, m)) = 0 := by
                have heq : probEq π (fun q => (q.1, (q.2.1, q.2.2))) (x, (y, m)) =
                    (π (x, y, m)).toReal := by
                  rw [← probEq_id π (x, y, m)]
                  exact probEq_congr π fun ⟨a, b, c⟩ => by simp
                rw [heq, hpi0]
              simp [hpi0, hnum0]
            · by_cases htr : p.detTranscriptBoolLast x y = m
              · have hpi : (π (x, y, m)).toReal = (μ (x, y)).toReal := by
                  rw [hpi_apply, ite_eq_left htr]
                have hnum : probEq π (fun q => (q.1, (q.2.1, q.2.2))) (x, (y, m)) =
                    (μ (x, y)).toReal := by
                  have heq : probEq π (fun q => (q.1, (q.2.1, q.2.2))) (x, (y, m)) =
                      (π (x, y, m)).toReal := by
                    rw [← probEq_id π (x, y, m)]
                    exact probEq_congr π fun ⟨a, b, c⟩ => by simp
                  rw [heq, hpi]
                have hμnum : probEq μ (fun q => (q.1, q.2)) (x, y) = (μ (x, y)).toReal := by
                  rw [← probEq_id μ (x, y)]
                  exact probEq_congr μ fun ⟨a, b⟩ => by simp
                have hy_ne : probEq μ Prod.snd y ≠ 0 := by
                  intro hy0
                  have hle : (μ (x, y)).toReal ≤ probEq μ Prod.snd y := by
                    rw [probEq_eq_evProb, ← evProb_singleton μ (x, y)]
                    exact evProb_mono μ (by rintro _ rfl; rfl)
                  exact hμ0 (le_antisymm (hy0 ▸ hle) ENNReal.toReal_nonneg)
                rw [chiSqCostAAt_eq, condProbEq_eq_div, condProbEq_eq_div, hpi, hnum, hμnum]
                field_simp [hμ0, hden, hy_ne]
              · have hpi0 : (π (x, y, m)).toReal = 0 := by rw [hpi_apply, ite_eq_right htr]
                have hnum0 : probEq π (fun q => (q.1, (q.2.1, q.2.2))) (x, (y, m)) = 0 := by
                  have heq : probEq π (fun q => (q.1, (q.2.1, q.2.2))) (x, (y, m)) =
                      (π (x, y, m)).toReal := by
                    rw [← probEq_id π (x, y, m)]
                    exact probEq_congr π fun ⟨a, b, c⟩ => by simp
                  rw [heq, hpi0]
                simp [hpi0, hnum0]
          simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_div, sum_probEq_pair, div_self hden,
            mul_one]
          exact le_rfl
      · rw [ite_eq_right hm]
        have h0 : ∀ x : X, (π (x, y, m)).toReal = 0 := fun x => by
          rw [hpi_apply,
            ite_eq_right (fun h => hm (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, h⟩))]
        simp [h0]
    calc
      ∑ m : Transcript r p.msgTypeBoolLast, ∑ x : X, (π (x, y, m)).toReal * chiSqCostAAt π μ x y m
        ≤ ∑ m : Transcript r p.msgTypeBoolLast, if m ∈ MSet then probEq μ Prod.snd y else 0 :=
          Finset.sum_le_sum fun m _ => hm_bound m
      _ = (MSet.card : ℝ) * probEq μ Prod.snd y := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (((r + 1) / 2 : ℕ) * T_A) * probEq μ Prod.snd y :=
          mul_le_mul_of_nonneg_right hcard_le (probEq_nonneg ..)
      _ = probEq μ Prod.snd y * (2 : ℝ) ^ (((r + 1) / 2 : ℕ) * T_A) := mul_comm _ _
  calc
    ∑ y : Y, ∑ x : X, ∑ m : Transcript r p.msgTypeBoolLast,
        (π (x, y, m)).toReal * chiSqCostAAt π μ x y m
      ≤ ∑ y : Y, probEq μ Prod.snd y * (2 : ℝ) ^ (((r + 1) / 2 : ℕ) * T_A) :=
        Finset.sum_le_sum fun y _ => hrow y
    _ = (2 : ℝ) ^ (((r + 1) / 2 : ℕ) * T_A) := by rw [← Finset.sum_mul, sum_probEq, one_mul]

/-- Bob's `χ²`-cost of `p.toGenProtocolBoolLast μ` is at most `2 ^ (⌊r / 2⌋ * T_B)`. -/
theorem chiSqCostB_toGenProtocolBoolLast_le (p : DetRoundProtocol X Y r) (μ : PMF (X × Y))
    {T_A T_B : ℝ} (hTB : 0 ≤ T_B) (hcost : p.HasRoundCost T_A T_B) :
    chiSqCostB (p.toGenProtocolBoolLast μ) μ ≤ (2 : ℝ) ^ ((r / 2 : ℕ) * T_B) := by
  classical
  set π := p.toGenProtocolBoolLast μ
  have hpi_apply : ∀ x y m, (π (x, y, m)).toReal =
      if p.detTranscriptBoolLast x y = m then (μ (x, y)).toReal else 0 := by
    intro x y m
    dsimp only [π]
    rw [DetRoundProtocol.toGenProtocolBoolLast_eq_map]
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (x, y)]
    · by_cases h : p.detTranscriptBoolLast x y = m
      · simp [h]
      · simp [h, Ne.symm h]
    · intro q _ hq
      have hne : (x, y, m) ≠ (q.1, q.2, p.detTranscriptBoolLast q.1 q.2) := fun heq =>
        hq (Prod.ext (congrArg Prod.fst heq).symm (congrArg (fun z => z.2.1) heq).symm)
      simp [hne]
    · simp
  rw [chiSqCostB_eq, expect_eq_sum]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hrow : ∀ x : X,
      (∑ y : Y, ∑ m : Transcript r p.msgTypeBoolLast,
        (π (x, y, m)).toReal * chiSqCostBAt π μ x y m) ≤
      probEq μ Prod.fst x * (2 : ℝ) ^ ((r / 2 : ℕ) * T_B) := by
    intro x
    rw [Finset.sum_comm]
    let MSet : Finset (Transcript r p.msgTypeBoolLast) :=
      Finset.univ.image fun y : Y => p.detTranscriptBoolLast x y
    have hcard_le : (MSet.card : ℝ) ≤ (2 : ℝ) ^ ((r / 2 : ℕ) * T_B) := by
      have hsurj : MSet.card ≤ (Finset.univ.image fun y : Y => p.transcript x y).card := by
        by_cases hY : Nonempty Y
        · obtain ⟨y₀⟩ := hY
          let lift : (Fin r → List Bool) → Transcript r p.msgTypeBoolLast := fun tr idx =>
            match idx with
            | ⟨0, _⟩ => ()
            | ⟨m + 1, hm⟩ =>
              if h : m + 1 = r then
                cast (p.msgTypeBoolLast_succ_eq hm h).symm (p.output tr)
              else
                if hmem : tr ⟨m, Nat.lt_of_succ_lt_succ hm⟩ ∈
                    p.reachableMsg ⟨m, Nat.lt_of_succ_lt_succ hm⟩ then
                  cast (p.msgTypeBoolLast_succ_ne hm h).symm
                    (⟨tr ⟨m, Nat.lt_of_succ_lt_succ hm⟩, hmem⟩ :
                      {w : List Bool // w ∈ p.reachableMsg ⟨m, Nat.lt_of_succ_lt_succ hm⟩})
                else
                  cast (p.msgTypeBoolLast_succ_ne hm h).symm
                    (⟨p.transcript x y₀ ⟨m, Nat.lt_of_succ_lt_succ hm⟩,
                      p.transcript_mem_reachableMsg x y₀ ⟨m, Nat.lt_of_succ_lt_succ hm⟩⟩ :
                      {w : List Bool // w ∈ p.reachableMsg ⟨m, Nat.lt_of_succ_lt_succ hm⟩})
          have hsub : MSet ⊆ (Finset.univ.image fun y : Y => p.transcript x y).image lift := by
            intro m hm
            obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hm
            refine Finset.mem_image.mpr ⟨p.transcript x y,
              Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩, ?_⟩
            funext idx
            cases idx with
            | mk t ht =>
              cases t with
              | zero => rfl
              | succ n =>
                have hmem : p.transcript x y ⟨n, Nat.lt_of_succ_lt_succ ht⟩ ∈
                    p.reachableMsg ⟨n, Nat.lt_of_succ_lt_succ ht⟩ :=
                  p.transcript_mem_reachableMsg x y ⟨n, Nat.lt_of_succ_lt_succ ht⟩
                by_cases hlast : n + 1 = r
                · rw [DetRoundProtocol.detTranscriptBoolLast_succ_eq _ _ _ ht hlast,
                    DetRoundProtocol.run_eq]
                  simp [lift, hlast]
                · rw [DetRoundProtocol.detTranscriptBoolLast_succ_ne _ _ _ ht hlast]
                  simp [lift, hlast, hmem]
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        · have hemp : MSet = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro m hm
            obtain ⟨y, -, -⟩ := Finset.mem_image.mp hm
            exact hY ⟨y⟩
          simp [hemp]
      exact (Nat.cast_le.mpr hsurj).trans (card_transcripts_fixed_x p hTB hcost x)
    have hm_bound : ∀ m : Transcript r p.msgTypeBoolLast,
        (∑ y : Y, (π (x, y, m)).toReal * chiSqCostBAt π μ x y m) ≤
          if m ∈ MSet then probEq μ Prod.fst x else 0 := by
      intro m
      by_cases hm : m ∈ MSet
      · rw [ite_eq_left hm]
        by_cases hden : probEq π (fun q => (q.1, q.2.2)) (x, m) = 0
        · have h0 : ∀ y : Y, (π (x, y, m)).toReal = 0 := fun y => by
            have hle : (π (x, y, m)).toReal ≤ probEq π (fun q => (q.1, q.2.2)) (x, m) := by
              rw [probEq_eq_evProb, ← evProb_singleton π (x, y, m)]
              exact evProb_mono π (by rintro _ rfl; rfl)
            exact le_antisymm (hden ▸ hle) ENNReal.toReal_nonneg
          simp [h0, probEq_nonneg]
        · have hterm : ∀ y : Y, (π (x, y, m)).toReal * chiSqCostBAt π μ x y m =
              probEq μ Prod.fst x *
                (probEq π (fun q => (q.2.1, (q.1, q.2.2))) (y, (x, m)) /
                  probEq π (fun q => (q.1, q.2.2)) (x, m)) := by
            intro y
            have hpair_eq : probEq π (fun q => (q.2.1, (q.1, q.2.2))) (y, (x, m)) =
                (π (x, y, m)).toReal := by
              rw [← probEq_id π (x, y, m)]
              exact probEq_congr π fun ⟨a, b, c⟩ => by simp only [Prod.mk.injEq, id_eq]; tauto
            by_cases hμ0 : (μ (x, y)).toReal = 0
            · have hpi0 : (π (x, y, m)).toReal = 0 := by rw [hpi_apply]; split_ifs <;> simp [hμ0]
              simp [hpi0, hpair_eq]
            · by_cases htr : p.detTranscriptBoolLast x y = m
              · have hpi : (π (x, y, m)).toReal = (μ (x, y)).toReal := by
                  rw [hpi_apply, ite_eq_left htr]
                have hμnum : probEq μ (fun q => (q.2, q.1)) (y, x) = (μ (x, y)).toReal := by
                  rw [← probEq_id μ (x, y)]
                  exact probEq_congr μ fun ⟨a, b⟩ => by simp only [Prod.mk.injEq, id_eq]; tauto
                have hx_ne : probEq μ Prod.fst x ≠ 0 := by
                  intro hx0
                  have hle : (μ (x, y)).toReal ≤ probEq μ Prod.fst x := by
                    rw [probEq_eq_evProb, ← evProb_singleton μ (x, y)]
                    exact evProb_mono μ (by rintro _ rfl; rfl)
                  exact hμ0 (le_antisymm (hx0 ▸ hle) ENNReal.toReal_nonneg)
                rw [chiSqCostBAt_eq, condProbEq_eq_div, condProbEq_eq_div, hpair_eq, hpi, hμnum]
                field_simp [hμ0, hden, hx_ne]
              · have hpi0 : (π (x, y, m)).toReal = 0 := by rw [hpi_apply, ite_eq_right htr]
                simp [hpi0, hpair_eq]
          simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_div, sum_probEq_pair, div_self hden,
            mul_one]
          exact le_rfl
      · rw [ite_eq_right hm]
        have h0 : ∀ y : Y, (π (x, y, m)).toReal = 0 := fun y => by
          rw [hpi_apply,
            ite_eq_right (fun h => hm (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, h⟩))]
        simp [h0]
    calc
      ∑ m : Transcript r p.msgTypeBoolLast, ∑ y : Y, (π (x, y, m)).toReal * chiSqCostBAt π μ x y m
        ≤ ∑ m : Transcript r p.msgTypeBoolLast, if m ∈ MSet then probEq μ Prod.fst x else 0 :=
          Finset.sum_le_sum fun m _ => hm_bound m
      _ = (MSet.card : ℝ) * probEq μ Prod.fst x := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ ((r / 2 : ℕ) * T_B) * probEq μ Prod.fst x :=
          mul_le_mul_of_nonneg_right hcard_le (probEq_nonneg ..)
      _ = probEq μ Prod.fst x * (2 : ℝ) ^ ((r / 2 : ℕ) * T_B) := mul_comm _ _
  calc
    ∑ x : X, ∑ y : Y, ∑ m : Transcript r p.msgTypeBoolLast,
        (π (x, y, m)).toReal * chiSqCostBAt π μ x y m
      ≤ ∑ x : X, probEq μ Prod.fst x * (2 : ℝ) ^ ((r / 2 : ℕ) * T_B) :=
        Finset.sum_le_sum fun x _ => hrow x
    _ = (2 : ℝ) ^ ((r / 2 : ℕ) * T_B) := by rw [← Finset.sum_mul, sum_probEq, one_mul]

/-- The expected transcript advantage of `p.toGenProtocolBoolLast μ` is at least
`2 * p.sucProb μ f - 1` whenever `1 ≤ r`. -/
theorem two_mul_sucProb_sub_one_le_expectedAdv (p : DetRoundProtocol X Y r) (hr : 1 ≤ r)
    (μ : PMF (X × Y)) (f : X → Y → Bool) :
    2 * p.sucProb μ f - 1 ≤
      expectedAdvOn (p.toGenProtocolBoolLast μ)
        (fun q => f q.1 q.2.1) (fun q => q.2.2) Set.univ := by
  classical
  set π := p.toGenProtocolBoolLast μ
  have hrew : expectedAdvOn π (fun q => f q.1 q.2.1) (fun q => q.2.2) Set.univ =
      weightedAdvOn π (fun q => f q.1 q.2.1) (fun q => q.2.2) Set.univ := by
    rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn, evProb_univ, one_mul]
  rw [hrew, weightedAdvOn_eq_sum_abs]
  -- Output bit is `outBit m := cast (p.msgTypeBoolLast_last hr) (m (Fin.last r))`.
  let outBit (m : Transcript r p.msgTypeBoolLast) : Bool :=
    cast (p.msgTypeBoolLast_last hr) (m (Fin.last r))
  have hout : ∀ x y, outBit (p.detTranscriptBoolLast x y) = p.run x y :=
    fun x y => p.detTranscriptBoolLast_last hr x y
  have hsuc : 2 * p.sucProb μ f - 1 =
      ∑ m : Transcript r p.msgTypeBoolLast,
        (if outBit m = true then
          2 * probEqOn π Set.univ (fun q => (f q.1 q.2.1, q.2.2)) (true, m) -
            probEqOn π Set.univ (fun q => q.2.2) m
        else
          -(2 * probEqOn π Set.univ (fun q => (f q.1 q.2.1, q.2.2)) (true, m) -
            probEqOn π Set.univ (fun q => q.2.2) m)) := by
    have hprob_true : ∀ m, probEqOn π Set.univ (fun q => (f q.1 q.2.1, q.2.2)) (true, m) =
        ∑ q : X × Y, if f q.1 q.2 = true ∧ p.detTranscriptBoolLast q.1 q.2 = m then
          (μ q).toReal else 0 := by
      intro m
      rw [probEqOn_univ]
      change probEq (μ.map fun q => (q.1, q.2, p.detTranscriptBoolLast q.1 q.2)) _ _ = _
      rw [probEq_map, probEq_eq_sum]
      exact Finset.sum_congr rfl fun q _ => by simp
    have hprob_m : ∀ m, probEqOn π Set.univ (fun q => q.2.2) m =
        ∑ q : X × Y, if p.detTranscriptBoolLast q.1 q.2 = m then (μ q).toReal else 0 := by
      intro m
      rw [probEqOn_univ]
      change probEq (μ.map fun q => (q.1, q.2, p.detTranscriptBoolLast q.1 q.2)) _ _ = _
      rw [probEq_map, probEq_eq_sum]
      rfl
    simp_rw [hprob_true, hprob_m]
    have hcombine : ∀ m,
        (if outBit m = true then
          2 * (∑ q : X × Y, if f q.1 q.2 = true ∧ p.detTranscriptBoolLast q.1 q.2 = m then
              (μ q).toReal else 0) -
            (∑ q : X × Y, if p.detTranscriptBoolLast q.1 q.2 = m then (μ q).toReal else 0)
        else
          -(2 * (∑ q : X × Y, if f q.1 q.2 = true ∧ p.detTranscriptBoolLast q.1 q.2 = m then
              (μ q).toReal else 0) -
            (∑ q : X × Y, if p.detTranscriptBoolLast q.1 q.2 = m then (μ q).toReal else 0))) =
        ∑ q : X × Y, if p.detTranscriptBoolLast q.1 q.2 = m then
          (if p.run q.1 q.2 = f q.1 q.2 then (μ q).toReal else -(μ q).toReal) else 0 := by
      intro m
      by_cases ho : outBit m = true
      · rw [ite_eq_left ho, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases htr : p.detTranscriptBoolLast q.1 q.2 = m
        · have hrq : p.run q.1 q.2 = true := by rw [← hout, htr, ho]
          cases f q.1 q.2 <;> simp [htr, hrq]
          ring
        · simp [htr]
      · rw [ite_eq_right ho, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases htr : p.detTranscriptBoolLast q.1 q.2 = m
        · have hrq : p.run q.1 q.2 = false := by
            rw [← hout, htr]; cases hb : outBit m <;> simp_all
          cases f q.1 q.2 <;> simp [htr, hrq]
          ring
        · simp [htr]
    simp_rw [hcombine]
    rw [Finset.sum_comm, DetRoundProtocol.sucProb_eq_evProb]
    rw [evProb_eq_sum, ← Cslib.Probability.PMF.sum_toReal μ, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (p.detTranscriptBoolLast q.1 q.2)]
    · simp only [↓reduceIte, Set.mem_ofPred_eq]
      split_ifs <;> ring
    · intro m _ hm; simp [Ne.symm hm]
    · simp
  rw [hsuc]
  refine Finset.sum_le_sum fun m _ => ?_
  split_ifs
  · exact le_abs_self _
  · exact neg_le_abs _

/-- Lemma `lem_potential_standard` (`setup.tex:91-132`): upper bound on `phi` for a deterministic
standard $r$-round protocol (`r ≥ 1`) with per-round bounds `T_A, T_B ≥ 0` and advantage `σ > 0`. -/
theorem lem_potential_standard {n : ℕ} (p : DetRoundProtocol (Fin n → X) (Fin n → Y) r)
    (hr : 1 ≤ r) (μ : PMF (X × Y)) (f : X → Y → Bool)
    {C_A C_B α c T_A T_B σ : ℝ} (hTA : 0 ≤ T_A) (hTB : 0 ≤ T_B)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hCA : 0 < C_A - c * Real.logb 2 ((r : ℝ) / α))
    (hCB : 0 < C_B - c * Real.logb 2 ((r : ℝ) / α))
    (hcost : p.HasRoundCost T_A T_B) (hσ : 0 < σ)
    (hsuc : 1 / 2 + σ / 2 ≤ p.sucProb (prodDist μ n) (xorFun f n)) :
    phi C_A C_B α c (p.toGenProtocolBoolLast (prodDist μ n)).toView μ f Set.univ ≤
      ((r + 1) / 2 : ℕ) * (T_A * Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) +
      (r / 2 : ℕ) * (T_B * Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) +
      32 * Real.logb 2 (1 / σ) := by
  set π := p.toGenProtocolBoolLast (prodDist μ n)
  have hlogα : 0 ≤ Real.logb 2 (1 / α) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hα0).mpr hα1.le)
  have hrect := p.toGenProtocolBoolLast_hasRectProp (prodDist μ n)
  have hth : Real.logb 2 (thetaCostView π.toView (prodDist μ n) Set.univ) = 0 := by
    have heq : thetaCostView π.toView (prodDist μ n) Set.univ = thetaCost π (prodDist μ n) := by
      rw [thetaCostView_eq, thetaCost_eq, GenProtocol.toView_toGenProtocol, expectCond_univ]
      rfl
    rw [heq, thetaCost_toGenProtocolBoolLast, Real.logb_one]
  have hchA_pos : 0 < chiSqCostAView π.toView (prodDist μ n) Set.univ := by
    have := evProb_le_chiSqCostAView hrect (by rw [evProb_univ]; exact zero_lt_one)
    rw [evProb_univ] at this
    linarith
  have hchB_pos : 0 < chiSqCostBView π.toView (prodDist μ n) Set.univ := by
    have := evProb_le_chiSqCostBView hrect (by rw [evProb_univ]; exact zero_lt_one)
    rw [evProb_univ] at this
    linarith
  have hchA : Real.logb 2 (chiSqCostAView π.toView (prodDist μ n) Set.univ) ≤
      ((r + 1) / 2 : ℕ) * T_A := by
    have heq : chiSqCostAView π.toView (prodDist μ n) Set.univ = chiSqCostA π (prodDist μ n) := by
      rw [chiSqCostAView_eq, chiSqCostA_eq, GenProtocol.toView_toGenProtocol, expectCond_univ]
      rfl
    calc
      Real.logb 2 (chiSqCostAView π.toView (prodDist μ n) Set.univ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (((r + 1) / 2 : ℕ) * T_A)) :=
          Real.logb_le_logb_of_le (by norm_num) hchA_pos
            (heq ▸ chiSqCostA_toGenProtocolBoolLast_le p (prodDist μ n) hTA hcost)
      _ = ((r + 1) / 2 : ℕ) * T_A :=
          Real.logb_rpow (by norm_num) (by norm_num)
  have hchB : Real.logb 2 (chiSqCostBView π.toView (prodDist μ n) Set.univ) ≤
      (r / 2 : ℕ) * T_B := by
    have heq : chiSqCostBView π.toView (prodDist μ n) Set.univ = chiSqCostB π (prodDist μ n) := by
      rw [chiSqCostBView_eq, chiSqCostB_eq, GenProtocol.toView_toGenProtocol, expectCond_univ]
      rfl
    calc
      Real.logb 2 (chiSqCostBView π.toView (prodDist μ n) Set.univ)
        ≤ Real.logb 2 ((2 : ℝ) ^ ((r / 2 : ℕ) * T_B)) :=
          Real.logb_le_logb_of_le (by norm_num) hchB_pos
            (heq ▸ chiSqCostB_toGenProtocolBoolLast_le p (prodDist μ n) hTB hcost)
      _ = (r / 2 : ℕ) * T_B := Real.logb_rpow (by norm_num) (by norm_num)
  have hadv_ge : σ ≤ expectedAdvOn π (fun q => xorFun f n q.1 q.2.1) (fun q => q.2.2) Set.univ := by
    have h1 := two_mul_sucProb_sub_one_le_expectedAdv p hr (prodDist μ n) (xorFun f n)
    linarith
  have hadv_le : phiAdv π.toView f Set.univ ≤ 32 * Real.logb 2 (1 / σ) := by
    unfold phiAdv
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hinv_pos : 0 < (expectedAdvOn π (fun q => xorFun f n q.1 q.2.1)
        (fun q => q.2.2) Set.univ)⁻¹ := inv_pos.mpr (lt_of_lt_of_le hσ hadv_ge)
    rw [one_div]
    exact Real.logb_le_logb_of_le (by norm_num) hinv_pos (inv_anti₀ hσ hadv_ge)
  unfold phi phiCost
  rw [hth, zero_add]
  have htermA : (Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) *
      Real.logb 2 (chiSqCostAView π.toView (prodDist μ n) Set.univ) ≤
      ((r + 1) / 2 : ℕ) * (T_A * Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) := by
    calc
      _ ≤ (Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) *
            (((r + 1) / 2 : ℕ) * T_A) :=
          mul_le_mul_of_nonneg_left hchA (div_nonneg hlogα hCA.le)
      _ = _ := by ring
  have htermB : (Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) *
      Real.logb 2 (chiSqCostBView π.toView (prodDist μ n) Set.univ) ≤
      (r / 2 : ℕ) * (T_B * Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) := by
    calc
      _ ≤ (Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) *
            ((r / 2 : ℕ) * T_B) :=
          mul_le_mul_of_nonneg_left hchB (div_nonneg hlogα hCB.le)
      _ = _ := by ring
  linarith

end PotentialStandard

end Papers.arxiv_2208_11152
