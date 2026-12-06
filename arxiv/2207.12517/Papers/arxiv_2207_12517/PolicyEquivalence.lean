module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Micheli and John Lygeros,
   "Scenario-based Stochastic MPC for systems with uncertain dynamics",
   arXiv:2207.12517 (v1), https://arxiv.org/abs/2207.12517. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12517.DynamicsPolicy

/-!
# Causal State-Feedback Equivalence and Trajectory Convexity

This module formalizes the Goulart--Kerrigan--Maciejowski state-feedback equivalence between
disturbance-affine policies $(\Gamma, \Lambda)$ and causal state-affine feedback policies
$(c, K)$, together with the affine trajectory map and convexity preservation for $\tilde{J}$ and
$\tilde{f}$ from Section II of Francesco Micheli and John Lygeros, *Scenario-based Stochastic
MPC for systems with uncertain dynamics* (`arXiv:2207.12517v1`).

## Main declarations

- `Papers.arxiv_2207_12517.CausalStateAffinePolicy`,
  `Papers.arxiv_2207_12517.CausalStateAffinePolicy.evalState`,
  `Papers.arxiv_2207_12517.CausalStateAffinePolicy.isCausalPolicy_evalState`,
  `Papers.arxiv_2207_12517.disturbanceAffineEquivCausalStateAffine`,
  `Papers.arxiv_2207_12517.closedLoop_iff_eq_disturbanceAffineRollout`.
- `Papers.arxiv_2207_12517.policyStateTraj`,
  `Papers.arxiv_2207_12517.policyStateTraj_eq_horizonRolloutState`,
  `Papers.arxiv_2207_12517.policyTrajAffineMap`,
  `Papers.arxiv_2207_12517.tildeJ`,
  `Papers.arxiv_2207_12517.tildef`,
  `Papers.arxiv_2207_12517.convexOn_tildeJ_of_convexOn`,
  `Papers.arxiv_2207_12517.convexOn_tildef_of_convexOn`.

## Source correspondence

In `arXiv:2207.12517v1`:
- Section II, `\label{eq:AffinePolicy}` (causal state-affine reformulation):
  `CausalStateAffinePolicy`, `disturbanceAffineEquivCausalStateAffine`,
  `closedLoop_iff_eq_disturbanceAffineRollout`.
- Section II, `\label{eq:MPC_problem_Matrix_form_short}` and `\label{Assumption:Convexity}`:
  `policyStateTraj`, `policyTrajAffineMap`, `tildeJ`, `tildef`,
  `convexOn_tildeJ_of_convexOn`, `convexOn_tildef_of_convexOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_12517

open Matrix
/-! ### Goulart–Kerrigan–Maciejowski causal state-affine policy equivalence -/

section StateFeedbackEquivalence

/-- Causal state-affine control policy $(c, K)$ over horizon $T$ with input dimension $m$ and
state dimension $n$. -/
@[ext]
structure CausalStateAffinePolicy (m n T : ℕ) where
  /-- Open-loop control offset sequence $c = (c_0, \dots, c_{T-1}) \in (\mathbb{R}^m)^T$. -/
  offset : Fin T → Fin m → ℝ
  /-- Strictly lower-triangular state-feedback gain blocks $K_{k, j}$ for $j < k$. -/
  gain : {p : Fin T × Fin T // p.2 < p.1} → Matrix (Fin m) (Fin n) ℝ

namespace CausalStateAffinePolicy
variable {m n T : ℕ}

/-- Full $(k, j)$-block $K_{k, j} \in M_{m \times n}(\mathbb{R})$ of $\kappa$ ($0$ for
$k \le j$). -/
def gainBlock (κ : CausalStateAffinePolicy m n T) (k j : Fin T) : Matrix (Fin m) (Fin n) ℝ :=
  if h : j < k then κ.gain ⟨(k, j), h⟩ else 0
@[simp, grind =] lemma gainBlock_of_lt (κ : CausalStateAffinePolicy m n T) {k j : Fin T}
    (h : j < k) : κ.gainBlock k j = κ.gain ⟨(k, j), h⟩ := by simp [gainBlock, h]
@[simp, grind =] lemma gainBlock_of_le (κ : CausalStateAffinePolicy m n T) {k j : Fin T}
    (h : k ≤ j) : κ.gainBlock k j = 0 := by simp [gainBlock, not_lt_of_ge h]

/-- Stacked linear state-feedback operator
$K : (\mathbb{R}^n)^T \toₗ[\mathbb{R}] (\mathbb{R}^m)^T$. -/
def evalGain (κ : CausalStateAffinePolicy m n T) :
    (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ) where
  toFun x k := ∑ j : Fin T, κ.gainBlock k j *ᵥ x j
  map_add' x₁ x₂ := by ext k r; simp [mulVec_add, Finset.sum_add_distrib]
  map_smul' c x := by ext k r; simp [mulVec_smul, Finset.sum_apply, Finset.mul_sum]

@[simp, grind =] lemma evalGain_apply (κ : CausalStateAffinePolicy m n T) (x : Fin T → Fin n → ℝ)
    (k : Fin T) : κ.evalGain x k = ∑ j : Fin T, κ.gainBlock k j *ᵥ x j := rfl

/-- Strictly causal sum expansion of `CausalStateAffinePolicy.evalGain` over $j < k$. -/
theorem evalGain_apply_eq_sum_lt (κ : CausalStateAffinePolicy m n T) (x : Fin T → Fin n → ℝ)
    (k : Fin T) :
    κ.evalGain x k = ∑ j ∈ Finset.univ.filter (· < k), κ.gainBlock k j *ᵥ x j := by
  rw [evalGain_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < k)]
  have hzero :
      ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ ¬j < k), κ.gainBlock k j *ᵥ x j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [κ.gainBlock_of_le (not_lt.mp (Finset.mem_filter.mp hj).2), zero_mulVec]
  rw [hzero, add_zero]

/-- `CausalStateAffinePolicy.evalGain` is strictly causal. -/
theorem isCausalPolicy_evalGain (κ : CausalStateAffinePolicy m n T) :
    IsCausalPolicy κ.evalGain := by
  intro x₁ x₂ k hx; rw [evalGain_apply_eq_sum_lt, evalGain_apply_eq_sum_lt]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hx j (Finset.mem_filter.mp hj).2]

/-- State-feedback evaluation map $\boldsymbol{x}_+ \mapsto c + K \boldsymbol{x}_+$. -/
def evalState (κ : CausalStateAffinePolicy m n T) (x : Fin T → Fin n → ℝ) :
    Fin T → Fin m → ℝ := κ.offset + κ.evalGain x

/-- Definitional identity for `CausalStateAffinePolicy.evalState`. -/
theorem evalState_def (κ : CausalStateAffinePolicy m n T) (x : Fin T → Fin n → ℝ) :
    κ.evalState x = κ.offset + κ.evalGain x := rfl
@[simp, grind =] lemma evalState_apply (κ : CausalStateAffinePolicy m n T) (x : Fin T → Fin n → ℝ)
    (k : Fin T) : κ.evalState x k = κ.offset k + κ.evalGain x k := rfl
/-- Every `CausalStateAffinePolicy` defines a causal state-feedback policy (`IsCausalPolicy`). -/
theorem isCausalPolicy_evalState (κ : CausalStateAffinePolicy m n T) :
    IsCausalPolicy κ.evalState := by
  intro x₁ x₂ k hx; rw [evalState_apply, evalState_apply, κ.isCausalPolicy_evalGain x₁ x₂ k hx]

end CausalStateAffinePolicy

/-! #### Causal operator algebra for the Goulart–Kerrigan–Maciejowski bijection -/

private def IsWeaklyCausal {α β : Type*} {T : ℕ} (f : (Fin T → α) → (Fin T → β)) : Prop :=
  ∀ x₁ x₂ : Fin T → α, ∀ k : Fin T, (∀ j : Fin T, j ≤ k → x₁ j = x₂ j) → f x₁ k = f x₂ k
private def IsStrictlyCausal {α β : Type*} {T : ℕ} (f : (Fin T → α) → (Fin T → β)) : Prop :=
  ∀ x₁ x₂ : Fin T → α, ∀ k : Fin T, (∀ j : Fin T, j < k → x₁ j = x₂ j) → f x₁ k = f x₂ k
private lemma isWeaklyCausal_of_isStrictlyCausal {α β : Type*} {T : ℕ}
    {f : (Fin T → α) → (Fin T → β)} (hf : IsStrictlyCausal f) : IsWeaklyCausal f :=
  fun x₁ x₂ k h ↦ hf x₁ x₂ k fun j hj ↦ h j hj.le
private lemma isWeaklyCausal_comp {E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G] {T : ℕ}
    {f : (Fin T → F) →ₗ[ℝ] (Fin T → G)} {g : (Fin T → E) →ₗ[ℝ] (Fin T → F)}
    (hf : IsWeaklyCausal f) (hg : IsWeaklyCausal g) : IsWeaklyCausal (f.comp g) :=
  fun x₁ x₂ k h ↦ hf (g x₁) (g x₂) k fun i hi ↦ hg x₁ x₂ i fun j hj ↦ h j (le_trans hj hi)
private lemma isStrictlyCausal_comp_weak {E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G] {T : ℕ}
    {f : (Fin T → F) →ₗ[ℝ] (Fin T → G)} {g : (Fin T → E) →ₗ[ℝ] (Fin T → F)}
    (hf : IsStrictlyCausal f) (hg : IsWeaklyCausal g) : IsStrictlyCausal (f.comp g) :=
  fun x₁ x₂ k h ↦ hf (g x₁) (g x₂) k fun i hi ↦ hg x₁ x₂ i fun j hj ↦ h j (lt_of_le_of_lt hj hi)
private lemma isStrictlyCausal_weak_comp {E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G] {T : ℕ}
    {f : (Fin T → F) →ₗ[ℝ] (Fin T → G)} {g : (Fin T → E) →ₗ[ℝ] (Fin T → F)}
    (hf : IsWeaklyCausal f) (hg : IsStrictlyCausal g) : IsStrictlyCausal (f.comp g) :=
  fun x₁ x₂ k h ↦ hf (g x₁) (g x₂) k fun i hi ↦ hg x₁ x₂ i fun j hj ↦ h j (lt_of_lt_of_le hj hi)

private lemma pow_apply_eq_zero_of_isStrictlyCausal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ℕ} {N : Module.End ℝ (Fin T → E)} (hN : IsStrictlyCausal N) :
    ∀ r : ℕ, ∀ x : Fin T → E, ∀ k : Fin T, (k : ℕ) < r → (N ^ r) x k = 0
  | 0, _, k, hk => (Nat.not_lt_zero k hk).elim
  | r + 1, x, k, hk => by
    rw [pow_succ']; change N ((N ^ r) x) k = 0
    have hprev : ∀ j : Fin T, j < k → (N ^ r) x j = (0 : Fin T → E) j := fun j hj ↦
      pow_apply_eq_zero_of_isStrictlyCausal hN r x j (by omega)
    rw [hN ((N ^ r) x) 0 k hprev, map_zero, Pi.zero_apply]
private lemma pow_eq_zero_of_isStrictlyCausal {E : Type*} [AddCommGroup E] [Module ℝ E] {T : ℕ}
    {N : Module.End ℝ (Fin T → E)} (hN : IsStrictlyCausal N) : N ^ T = 0 :=
  LinearMap.ext fun x ↦ funext fun k ↦ pow_apply_eq_zero_of_isStrictlyCausal hN T x k k.isLt

/-- Truncated Neumann series $\sum_{r=0}^{T-1} N^r$ inverting $I - N$ for strictly causal $N$. -/
def neumannSeries {E : Type*} [AddCommGroup E] [Module ℝ E] {T : ℕ}
    (N : Module.End ℝ (Fin T → E)) : Module.End ℝ (Fin T → E) := ∑ r ∈ Finset.range T, N ^ r
private lemma isWeaklyCausal_neumannSeries {E : Type*} [AddCommGroup E] [Module ℝ E] {T : ℕ}
    {N : Module.End ℝ (Fin T → E)} (hN : IsStrictlyCausal N) :
    IsWeaklyCausal (neumannSeries N) := by
  have hpow : ∀ r : ℕ, IsWeaklyCausal (N ^ r) := fun r ↦ by
    induction r with
    | zero => exact fun _ _ k h ↦ h k le_rfl
    | succ r ih =>
      rw [pow_succ']; exact isWeaklyCausal_comp (isWeaklyCausal_of_isStrictlyCausal hN) ih
  intro x₁ x₂ k h; simp only [neumannSeries, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ hpow r x₁ x₂ k h
private lemma sub_mul_neumannSeries {E : Type*} [AddCommGroup E] [Module ℝ E] {T : ℕ}
    {N : Module.End ℝ (Fin T → E)} (hN : IsStrictlyCausal N) :
    (LinearMap.id - N).comp (neumannSeries N) = LinearMap.id := by
  have h := mul_neg_geom_sum N T; rw [pow_eq_zero_of_isStrictlyCausal hN, sub_zero] at h; exact h
private lemma neumannSeries_mul_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {T : ℕ}
    {N : Module.End ℝ (Fin T → E)} (hN : IsStrictlyCausal N) :
    (neumannSeries N).comp (LinearMap.id - N) = LinearMap.id := by
  have h := geom_sum_mul_neg N T; rw [pow_eq_zero_of_isStrictlyCausal hN, sub_zero] at h; exact h

/-- Explicit two-banded inverse $(I - S_A)$ of `predH A T`. -/
def predHInv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin n → ℝ) where
  toFun x k := x k - if hk : 0 < (k : ℕ) then A *ᵥ x ⟨(k : ℕ) - 1, by omega⟩ else 0
  map_add' x y := by
    ext k i; dsimp only [Pi.add_apply, Pi.sub_apply]; split_ifs
    · simp only [mulVec_add, Pi.add_apply]; ring
    · simp only [Pi.zero_apply]; ring
  map_smul' c x := by
    ext k i; dsimp only [Pi.smul_apply, Pi.sub_apply, RingHom.id_apply]; split_ifs
    · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [Pi.zero_apply, smul_eq_mul]; ring
private lemma isWeaklyCausal_predG {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : IsWeaklyCausal (predG A B T) := by
  intro u₁ u₂ k hu; rw [predG_apply_eq_sum_le, predG_apply_eq_sum_le]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hu j (Finset.mem_filter.mp hj).2]
private lemma isWeaklyCausal_predH {n T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsWeaklyCausal (predH A T) := by
  intro η₁ η₂ k hη; rw [predH_apply_eq_sum_le, predH_apply_eq_sum_le]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hη j (Finset.mem_filter.mp hj).2]
private lemma isWeaklyCausal_predHInv {n T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsWeaklyCausal (predHInv A T) := by
  intro x₁ x₂ k hx; dsimp only [predHInv, LinearMap.coe_mk, AddHom.coe_mk]; rw [hx k le_rfl]
  split_ifs with hk
  · rw [hx ⟨(k : ℕ) - 1, by omega⟩ (Fin.mk_le_of_le_val (by omega))]
  · rfl

private lemma predHInv_comp_predH {n T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (predHInv A T).comp (predH A T) = LinearMap.id := by
  refine LinearMap.ext fun η ↦ funext fun k ↦ ?_
  have hroll : predH A T η = horizonRolloutState A (0 : Matrix (Fin n) (Fin 0) ℝ) 0 0 η := by
    rw [horizonRolloutState_eq_predF_add_predG_add_predH]
    ext j i; simp [predG_def, predGBlock_apply]
  change (predHInv A T (predH A T η)) k = η k
  rw [hroll]; dsimp only [predHInv, LinearMap.coe_mk, AddHom.coe_mk]
  rcases T with _ | T'
  · exact Fin.elim0 k
  · by_cases hk : (k : ℕ) = 0
    · have hk0 : k = 0 := Fin.ext hk; subst hk0; simp
    · have hkpos : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk
      let kp : Fin T' := ⟨(k : ℕ) - 1, by have := k.isLt; omega⟩
      have hks : k = kp.succ := Fin.ext (by simp [kp]; omega)
      have hkp : (⟨(k : ℕ) - 1, by omega⟩ : Fin (T' + 1)) = kp.castSucc := Fin.ext rfl
      simp only [hkpos, ↓reduceDIte, hkp]; rw [hks, horizonRolloutState_succ]; simp

private lemma predHInv_injective {n T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Function.Injective (predHInv A T) := by
  refine (LinearMap.ker_eq_bot).mp ((Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_)
  have hzero : ∀ r : ℕ, ∀ k : Fin T, (k : ℕ) = r → z k = 0 := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro k hkr
      have hzk : predHInv A T z k = 0 := congrFun hz k
      dsimp only [predHInv, LinearMap.coe_mk, AddHom.coe_mk] at hzk
      split_ifs at hzk with hk
      · have hprev : z ⟨(k : ℕ) - 1, by omega⟩ = 0 :=
          ih ((k : ℕ) - 1) (by omega) ⟨(k : ℕ) - 1, by omega⟩ rfl
        rw [hprev, mulVec_zero, sub_zero] at hzk; exact hzk
      · simpa using hzk
  exact funext fun k ↦ hzero k k rfl

private lemma predH_comp_predHInv {n T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (predH A T).comp (predHInv A T) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ predHInv_injective A ?_
  change ((predHInv A T).comp (predH A T)) (predHInv A T x) = predHInv A T x
  rw [predHInv_comp_predH, LinearMap.id_apply]

/-- Extract strictly lower-triangular matrix blocks from a strictly causal linear map. -/
def blocksOfStrictlyCausalLin {m n T : ℕ}
    (L : (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ))
    (p : {p : Fin T × Fin T // p.2 < p.1}) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r c ↦ L (Pi.single p.1.2 (Pi.single c 1)) p.1.1 r

private lemma evalGain_disturbance_of_blocks {m n T : ℕ}
    {L : (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ)} (hL : IsStrictlyCausal L)
    (γ : Fin T → Fin m → ℝ) :
    (⟨γ, blocksOfStrictlyCausalLin L⟩ : DisturbanceAffinePolicy m n T).evalGain = L := by
  refine LinearMap.ext fun x ↦ funext fun k ↦ funext fun r ↦ ?_
  rw [DisturbanceAffinePolicy.evalGain_apply_eq_sum_lt, Finset.sum_apply]
  let x_lt : Fin T → Fin n → ℝ := fun j ↦ if j < k then x j else 0
  have hx : L x k = L x_lt k := hL x x_lt k fun j hj ↦ by simp [x_lt, hj]
  have hx_sum : x_lt = ∑ j ∈ Finset.univ.filter (· < k),
      ∑ c : Fin n, x j c • Pi.single j (Pi.single c (1 : ℝ)) := by
    ext j c'
    simp only [x_lt, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hj : j < k
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]; rw [Finset.sum_eq_single c']
        · simp
        · intro c₂ _ hc₂; simp [Ne.symm hc₂]
        · exact fun h ↦ (h (Finset.mem_univ c')).elim
      · intro j' _ hj'; simp [Ne.symm hj']
      · exact fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)).elim
    · simp only [hj, ↓reduceIte]
      refine (Finset.sum_eq_zero fun j' hj' ↦ ?_).symm
      have hne : j' ≠ j := fun h ↦ hj (h ▸ (Finset.mem_filter.mp hj').2)
      simp [hne.symm]
  rw [hx, hx_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j < k := (Finset.mem_filter.mp hj).2
  rw [DisturbanceAffinePolicy.lambdaBlock_of_lt _ hjk, map_sum, Finset.sum_apply, Finset.sum_apply]
  simp [blocksOfStrictlyCausalLin, mulVec, dotProduct, mul_comm]

private lemma evalGain_state_eq_of_gain_eq {m n T : ℕ} {κ : CausalStateAffinePolicy m n T}
    {L : (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ)} (hL : IsStrictlyCausal L)
    (hgain : κ.gain = blocksOfStrictlyCausalLin L) : κ.evalGain = L := by
  refine LinearMap.ext fun x ↦ funext fun k ↦ funext fun r ↦ ?_
  have h := DFunLike.congr_fun (evalGain_disturbance_of_blocks hL κ.offset) x
  have hval := congrFun (congrFun h k) r
  simpa [CausalStateAffinePolicy.evalGain_apply, DisturbanceAffinePolicy.evalGain_apply,
    CausalStateAffinePolicy.gainBlock, DisturbanceAffinePolicy.lambdaBlock_def, hgain] using hval

private lemma blocks_of_evalGain_disturbance {m n T : ℕ} (π : DisturbanceAffinePolicy m n T) :
    blocksOfStrictlyCausalLin π.evalGain = π.lambda := by
  ext p r c; rcases p with ⟨⟨k, j⟩, hjk⟩
  simp only [blocksOfStrictlyCausalLin, of_apply, DisturbanceAffinePolicy.evalGain_apply]
  rw [Finset.sum_eq_single j]
  · simp [π.lambdaBlock_of_lt hjk, mulVec, dotProduct, Pi.single_apply]
  · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

private lemma blocks_of_evalGain_state {m n T : ℕ} (κ : CausalStateAffinePolicy m n T) :
    blocksOfStrictlyCausalLin κ.evalGain = κ.gain := by
  ext p r c; rcases p with ⟨⟨k, j⟩, hjk⟩
  simp only [blocksOfStrictlyCausalLin, of_apply, CausalStateAffinePolicy.evalGain_apply]
  rw [Finset.sum_eq_single j]
  · simp [κ.gainBlock_of_lt hjk, mulVec, dotProduct, Pi.single_apply]
  · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

/-- Linear state-feedback gain operator
$K(\Lambda) = \Lambda H^{-1} (I + G \Lambda H^{-1})^{-1}$. -/
def stateGainOfDisturbance {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Λ : (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ)) :
    (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ) :=
  Λ.comp ((predHInv A T).comp (neumannSeries (-((predG A B T).comp (Λ.comp (predHInv A T))))))

/-- Linear disturbance-feedback gain operator $\Lambda(K) = (I - K G)^{-1} K H$. -/
def disturbanceGainOfState {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (K : (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ)) :
    (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ) :=
  (neumannSeries (K.comp (predG A B T))).comp (K.comp (predH A T))

private lemma isStrictlyCausal_neg_predG_comp {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Λ : (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ)}
    (hΛ : IsStrictlyCausal Λ) :
    IsStrictlyCausal (-((predG A B T).comp (Λ.comp (predHInv A T)))) := by
  intro x₁ x₂ k hx; simp only [LinearMap.neg_apply, Pi.neg_apply, neg_inj]
  exact isStrictlyCausal_weak_comp (isWeaklyCausal_predG A B)
    (isStrictlyCausal_comp_weak hΛ (isWeaklyCausal_predHInv A)) x₁ x₂ k hx

private lemma isStrictlyCausal_stateGainOfDisturbance {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Λ : (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ)}
    (hΛ : IsStrictlyCausal Λ) : IsStrictlyCausal (stateGainOfDisturbance A B Λ) :=
  isStrictlyCausal_comp_weak hΛ (isWeaklyCausal_comp (isWeaklyCausal_predHInv A)
    (isWeaklyCausal_neumannSeries (isStrictlyCausal_neg_predG_comp A B hΛ)))

private lemma isStrictlyCausal_disturbanceGainOfState {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {K : (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ)}
    (hK : IsStrictlyCausal K) : IsStrictlyCausal (disturbanceGainOfState A B K) :=
  isStrictlyCausal_weak_comp
    (isWeaklyCausal_neumannSeries (isStrictlyCausal_comp_weak hK (isWeaklyCausal_predG A B)))
    (isStrictlyCausal_comp_weak hK (isWeaklyCausal_predH A))

private lemma stateGainOfDisturbance_comp_predH_add {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Λ : (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ)}
    (hΛ : IsStrictlyCausal Λ) :
    (stateGainOfDisturbance A B Λ).comp (predH A T + (predG A B T).comp Λ) = Λ := by
  let N_Λ := -((predG A B T).comp (Λ.comp (predHInv A T)))
  have hfactor : predH A T + (predG A B T).comp Λ = (LinearMap.id - N_Λ).comp (predH A T) := by
    refine LinearMap.ext fun η ↦ ?_
    have hH : predHInv A T (predH A T η) = η := DFunLike.congr_fun (predHInv_comp_predH A) η
    simp [N_Λ, hH]
  have hQ : (neumannSeries N_Λ).comp (LinearMap.id - N_Λ) = LinearMap.id :=
    neumannSeries_mul_sub (isStrictlyCausal_neg_predG_comp A B hΛ)
  calc (stateGainOfDisturbance A B Λ).comp (predH A T + (predG A B T).comp Λ)
    _ = Λ.comp ((predHInv A T).comp
          (((neumannSeries N_Λ).comp (LinearMap.id - N_Λ)).comp (predH A T))) := by
          rw [hfactor]; rfl
    _ = Λ.comp ((predHInv A T).comp (predH A T)) := by rw [hQ]; rfl
    _ = Λ := by rw [predHInv_comp_predH A]; rfl

private lemma disturbanceGainOfState_eq_comp_predH_add {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {K : (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ)}
    (hK : IsStrictlyCausal K) :
    disturbanceGainOfState A B K =
      K.comp (predH A T + (predG A B T).comp (disturbanceGainOfState A B K)) := by
  let N_K := K.comp (predG A B T)
  have hSub_Q : (LinearMap.id - N_K).comp (neumannSeries N_K) = LinearMap.id :=
    sub_mul_neumannSeries (isStrictlyCausal_comp_weak hK (isWeaklyCausal_predG A B))
  have hSub_Λ : (LinearMap.id - N_K).comp (disturbanceGainOfState A B K) = K.comp (predH A T) := by
    change ((LinearMap.id - N_K).comp (neumannSeries N_K)).comp (K.comp (predH A T)) = _
    rw [hSub_Q, LinearMap.id_comp]
  rw [LinearMap.sub_comp, LinearMap.id_comp, sub_eq_iff_eq_add] at hSub_Λ
  rw [LinearMap.comp_add, ← LinearMap.comp_assoc]; exact hSub_Λ

/-- **Closed-loop trajectory uniqueness** for any `CausalStateAffinePolicy` $\kappa$. -/
theorem CausalStateAffinePolicy.closedLoop_unique {n m T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (κ : CausalStateAffinePolicy m n T) (η : Fin T → Fin n → ℝ)
    {x₁ x₂ : Fin T → Fin n → ℝ} {u₁ u₂ : Fin T → Fin m → ℝ}
    (hx₁ : x₁ = horizonRolloutState A B x_τ u₁ η) (hu₁ : u₁ = κ.evalState x₁)
    (hx₂ : x₂ = horizonRolloutState A B x_τ u₂ η) (hu₂ : u₂ = κ.evalState x₂) :
    x₁ = x₂ ∧ u₁ = u₂ := by
  have hstep : ∀ r : ℕ, ∀ k : Fin T, (k : ℕ) = r → x₁ k = x₂ k ∧ u₁ k = u₂ k := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro k hkr
      have hlt_x : ∀ j : Fin T, j < k → x₁ j = x₂ j := fun j hj ↦ (ih j (hkr ▸ hj) j rfl).1
      have hlt_u : ∀ j : Fin T, j < k → u₁ j = u₂ j := fun j hj ↦ (ih j (hkr ▸ hj) j rfl).2
      have huk : u₁ k = u₂ k := by rw [hu₁, hu₂]; exact κ.isCausalPolicy_evalState x₁ x₂ k hlt_x
      have hle_u : ∀ j : Fin T, j ≤ k → u₁ j = u₂ j := fun j hj ↦ by
        rcases lt_or_eq_of_le hj with hlt | rfl; · exact hlt_u j hlt
        · exact huk
      exact ⟨by rw [hx₁, hx₂]; exact horizonRolloutState_congr hle_u fun _ _ ↦ rfl, huk⟩
  exact ⟨funext fun k ↦ (hstep k k rfl).1, funext fun k ↦ (hstep k k rfl).2⟩

/-- **Goulart–Kerrigan–Maciejowski state-feedback equivalence**: explicit bijection between
`DisturbanceAffinePolicy m n T` and `CausalStateAffinePolicy m n T`. -/
def disturbanceAffineEquivCausalStateAffine {n m T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) :
    DisturbanceAffinePolicy m n T ≃ CausalStateAffinePolicy m n T where
  toFun π :=
    let K_lin := stateGainOfDisturbance A B π.evalGain
    { offset := π.gamma - K_lin (predF A T x_τ + predG A B T π.gamma)
      gain := blocksOfStrictlyCausalLin K_lin }
  invFun κ :=
    let Q_κ := neumannSeries (κ.evalGain.comp (predG A B T))
    { gamma := Q_κ (κ.offset + κ.evalGain (predF A T x_τ))
      lambda := blocksOfStrictlyCausalLin (disturbanceGainOfState A B κ.evalGain) }
  left_inv π := by
    dsimp only
    let K_lin := stateGainOfDisturbance A B π.evalGain
    have hπ_strict : IsStrictlyCausal π.evalGain := π.isCausalPolicy_evalGain
    have hK_strict : IsStrictlyCausal K_lin := isStrictlyCausal_stateGainOfDisturbance A B hπ_strict
    let c₀ := π.gamma - K_lin (predF A T x_τ + predG A B T π.gamma)
    have hK_eval : (⟨c₀, blocksOfStrictlyCausalLin K_lin⟩ :
        CausalStateAffinePolicy m n T).evalGain = K_lin :=
      evalGain_state_eq_of_gain_eq hK_strict rfl
    have hKH := stateGainOfDisturbance_comp_predH_add A B hπ_strict
    rw [LinearMap.comp_add, ← LinearMap.comp_assoc] at hKH
    have hSub_Λ : (LinearMap.id - K_lin.comp (predG A B T)).comp π.evalGain =
        K_lin.comp (predH A T) := by
      rw [LinearMap.sub_comp, LinearMap.id_comp, sub_eq_iff_eq_add]; exact hKH.symm
    have hQ_κ : (neumannSeries (K_lin.comp (predG A B T))).comp
        (LinearMap.id - K_lin.comp (predG A B T)) = LinearMap.id :=
      neumannSeries_mul_sub (isStrictlyCausal_comp_weak hK_strict (isWeaklyCausal_predG A B))
    have hΛ_rec : disturbanceGainOfState A B K_lin = π.evalGain := by
      unfold disturbanceGainOfState; rw [← hSub_Λ, ← LinearMap.comp_assoc, hQ_κ, LinearMap.id_comp]
    have hγ_sub : c₀ + K_lin (predF A T x_τ) = π.gamma - K_lin (predG A B T π.gamma) := by
      simp only [c₀, map_add]; abel
    have hγ_rec : neumannSeries (K_lin.comp (predG A B T)) (c₀ + K_lin (predF A T x_τ)) =
        π.gamma := by
      rw [hγ_sub]
      exact DFunLike.congr_fun hQ_κ π.gamma
    ext
    · rw [hK_eval]; exact congrFun (congrFun hγ_rec _) _
    · rw [hK_eval, hΛ_rec, blocks_of_evalGain_disturbance]
  right_inv κ := by
    dsimp only
    have hκ_strict : IsStrictlyCausal κ.evalGain := κ.isCausalPolicy_evalGain
    let Λ_lin := disturbanceGainOfState A B κ.evalGain
    have hΛ_strict : IsStrictlyCausal Λ_lin := isStrictlyCausal_disturbanceGainOfState A B hκ_strict
    let N_κ := κ.evalGain.comp (predG A B T)
    let γ₀ := neumannSeries N_κ (κ.offset + κ.evalGain (predF A T x_τ))
    have hΛ_eval : (⟨γ₀, blocksOfStrictlyCausalLin Λ_lin⟩ :
        DisturbanceAffinePolicy m n T).evalGain = Λ_lin :=
      evalGain_disturbance_of_blocks hΛ_strict γ₀
    have hΛ_eq := disturbanceGainOfState_eq_comp_predH_add A B hκ_strict
    let N_π := -((predG A B T).comp (Λ_lin.comp (predHInv A T)))
    have hSub_π : (LinearMap.id - N_π).comp (neumannSeries N_π) = LinearMap.id :=
      sub_mul_neumannSeries (isStrictlyCausal_neg_predG_comp A B hΛ_strict)
    have hK_rec : stateGainOfDisturbance A B Λ_lin = κ.evalGain := by
      have hstep : Λ_lin.comp (predHInv A T) = κ.evalGain.comp (LinearMap.id - N_π) := by
        refine LinearMap.ext fun x ↦ ?_
        have h := DFunLike.congr_fun hΛ_eq (predHInv A T x)
        have hH : predH A T (predHInv A T x) = x := DFunLike.congr_fun (predH_comp_predHInv A) x
        simpa [N_π, hH, sub_neg_eq_add] using h
      calc stateGainOfDisturbance A B Λ_lin
        _ = (Λ_lin.comp (predHInv A T)).comp (neumannSeries N_π) := rfl
        _ = κ.evalGain.comp ((LinearMap.id - N_π).comp (neumannSeries N_π)) := by rw [hstep]; rfl
        _ = κ.evalGain := by rw [hSub_π]; rfl
    have hSub_Q : (LinearMap.id - N_κ).comp (neumannSeries N_κ) = LinearMap.id :=
      sub_mul_neumannSeries (isStrictlyCausal_comp_weak hκ_strict (isWeaklyCausal_predG A B))
    have hγ_eq : γ₀ - κ.evalGain (predG A B T γ₀) = κ.offset + κ.evalGain (predF A T x_τ) := by
      change ((LinearMap.id - N_κ).comp (neumannSeries N_κ))
        (κ.offset + κ.evalGain (predF A T x_τ)) = _
      rw [hSub_Q, LinearMap.id_apply]
    have hc_rec : γ₀ - κ.evalGain (predF A T x_τ + predG A B T γ₀) = κ.offset := by
      rw [map_add]; ext k r
      have hkr := congrFun (congrFun hγ_eq k) r
      simp only [Pi.sub_apply, Pi.add_apply] at hkr ⊢; linarith
    ext
    · rw [hΛ_eval, hK_rec]; exact congrFun (congrFun hc_rec _) _
    · rw [hΛ_eval, hK_rec, blocks_of_evalGain_state]

/-- Under `κ = disturbanceAffineEquivCausalStateAffine A B x_τ π`, evaluating `κ.evalState` along
the disturbance-affine state rollout recovers `π.evalControl η` for every `η`. -/
theorem evalState_disturbanceAffineEquivCausalStateAffine {n m T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) (η : Fin T → Fin n → ℝ) :
    (disturbanceAffineEquivCausalStateAffine A B x_τ π).evalState
        (horizonRolloutState A B x_τ (π.evalControl η) η) =
      π.evalControl η := by
  have hπ_strict : IsStrictlyCausal π.evalGain := π.isCausalPolicy_evalGain
  have hK_strict : IsStrictlyCausal (stateGainOfDisturbance A B π.evalGain) :=
    isStrictlyCausal_stateGainOfDisturbance A B hπ_strict
  have hK_eval : (disturbanceAffineEquivCausalStateAffine A B x_τ π).evalGain =
      stateGainOfDisturbance A B π.evalGain := evalGain_state_eq_of_gain_eq hK_strict rfl
  have hKH : stateGainOfDisturbance A B π.evalGain (predH A T η + predG A B T (π.evalGain η)) =
      π.evalGain η := DFunLike.congr_fun (stateGainOfDisturbance_comp_predH_add A B hπ_strict) η
  rw [CausalStateAffinePolicy.evalState_def, hK_eval,
    show (disturbanceAffineEquivCausalStateAffine A B x_τ π).offset =
      π.gamma - stateGainOfDisturbance A B π.evalGain (predF A T x_τ + predG A B T π.gamma)
      from rfl,
    horizonRolloutState_eq_predF_add_predG_add_predH, DisturbanceAffinePolicy.evalControl_def,
    map_add (predG A B T),
    show predF A T x_τ + (predG A B T π.gamma + predG A B T (π.evalGain η)) + predH A T η =
      (predF A T x_τ + predG A B T π.gamma) + (predH A T η + predG A B T (π.evalGain η)) by abel,
    LinearMap.map_add (stateGainOfDisturbance A B π.evalGain)
      (predF A T x_τ + predG A B T π.gamma) (predH A T η + predG A B T (π.evalGain η)), hKH]
  abel

/-- **Exact closed-loop equivalence theorem** (Goulart–Kerrigan–Maciejowski): under
$\kappa = \mathrm{disturbanceAffineEquivCausalStateAffine}\,A\,B\,x_\tau\,\pi$, for every
$\boldsymbol{\eta} \in (\mathbb{R}^n)^T$, a trajectory pair $(\boldsymbol{x}_+, \boldsymbol{u})$
satisfies $\boldsymbol{x}_+ = \mathrm{horizonRolloutState}\,A\,B\,x_\tau\,\boldsymbol{u}\,
\boldsymbol{\eta}$ and $\boldsymbol{u} = \kappa.\mathrm{evalState}\,\boldsymbol{x}_+$ if and only if
it equals $(\mathrm{horizonRolloutState}\,A\,B\,x_\tau\,(\pi.\mathrm{evalControl}\,
\boldsymbol{\eta})\,\boldsymbol{\eta},\, \pi.\mathrm{evalControl}\,\boldsymbol{\eta})$. -/
theorem closedLoop_iff_eq_disturbanceAffineRollout {n m T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) (η : Fin T → Fin n → ℝ)
    (xPlus : Fin T → Fin n → ℝ) (u : Fin T → Fin m → ℝ) :
    (xPlus = horizonRolloutState A B x_τ u η ∧
        u = (disturbanceAffineEquivCausalStateAffine A B x_τ π).evalState xPlus) ↔
      (xPlus = horizonRolloutState A B x_τ (π.evalControl η) η ∧ u = π.evalControl η) := by
  refine ⟨fun ⟨hx, hu⟩ ↦ ?_, fun ⟨hx, hu⟩ ↦ ?_⟩
  · exact CausalStateAffinePolicy.closedLoop_unique A B x_τ
      (disturbanceAffineEquivCausalStateAffine A B x_τ π) η hx hu rfl
      (evalState_disturbanceAffineEquivCausalStateAffine A B x_τ π η).symm
  · subst hx hu
    exact ⟨rfl, (evalState_disturbanceAffineEquivCausalStateAffine A B x_τ π η).symm⟩

/-- Existence and uniqueness of the closed-loop trajectory for any `CausalStateAffinePolicy`. -/
theorem existsUnique_closedLoop_causalStateAffinePolicy {n m T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (κ : CausalStateAffinePolicy m n T) (η : Fin T → Fin n → ℝ) :
    ∃! traj : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ),
      traj.1 = horizonRolloutState A B x_τ traj.2 η ∧ traj.2 = κ.evalState traj.1 := by
  let π := (disturbanceAffineEquivCausalStateAffine A B x_τ).symm κ
  have hπ : disturbanceAffineEquivCausalStateAffine A B x_τ π = κ :=
    (disturbanceAffineEquivCausalStateAffine A B x_τ).apply_symm_apply κ
  refine ⟨(horizonRolloutState A B x_τ (π.evalControl η) η, π.evalControl η), ?_, ?_⟩
  · rw [← hπ]; exact (closedLoop_iff_eq_disturbanceAffineRollout A B x_τ π η _ _).mpr ⟨rfl, rfl⟩
  · rintro ⟨x', u'⟩ ⟨hx', hu'⟩; rw [← hπ] at hu'
    obtain ⟨rfl, rfl⟩ :=
      (closedLoop_iff_eq_disturbanceAffineRollout A B x_τ π η x' u').mp ⟨hx', hu'⟩
    rfl

end StateFeedbackEquivalence

/-! ### 4. Parametrized trajectory map, $\tilde{J}$, $\tilde{f}$, and convexity preservation -/

section TrajectoryConvexity
variable {Θ : Type*} {n m T : ℕ}

/-- Stacked state trajectory
$\mathbf{F} x_\tau + \mathbf{G} \Gamma + (\mathbf{H} + \mathbf{G} \Lambda) \boldsymbol{\eta}$
induced by disturbance-affine policy $\pi = (\Gamma, \Lambda)$. -/
def policyStateTraj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (π : DisturbanceAffinePolicy m n T) (η : Fin T → Fin n → ℝ) :
    Fin T → Fin n → ℝ :=
  predF A T x_τ + predG A B T π.gamma + (predH A T η + predG A B T (π.evalGain η))

/-- Definitional formula for `Papers.arxiv_2207_12517.policyStateTraj`. -/
theorem policyStateTraj_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (π : DisturbanceAffinePolicy m n T) (η : Fin T → Fin n → ℝ) :
    policyStateTraj A B x_τ π η =
      predF A T x_τ + predG A B T π.gamma + (predH A T η + predG A B T (π.evalGain η)) := rfl

@[simp, grind =] lemma policyStateTraj_eq_horizonRolloutState
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (π : DisturbanceAffinePolicy m n T) (η : Fin T → Fin n → ℝ) :
    policyStateTraj A B x_τ π η = horizonRolloutState A B x_τ (π.evalControl η) η := by
  rw [policyStateTraj_def, horizonRolloutState_eq_predF_add_predG_add_predH,
    DisturbanceAffinePolicy.evalControl_def, map_add]; abel

/-- Bundled $\mathbb{R}$-affine map $\pi \mapsto (\mathrm{policyStateTraj}\,A\,B\,x_\tau\,\pi\,
\boldsymbol{\eta},\, \pi.\mathrm{evalControl}\,\boldsymbol{\eta})$. -/
def policyTrajAffineMap (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (η : Fin T → Fin n → ℝ) :
    DisturbanceAffinePolicy m n T →ᵃ[ℝ] ((Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ)) where
  toFun π := (policyStateTraj A B x_τ π η, π.evalControl η)
  linear :=
    ((predG A B T).comp (DisturbanceAffinePolicy.evalControlLinear m n T η)).prod
      (DisturbanceAffinePolicy.evalControlLinear m n T η)
  map_vadd' p v := by
    ext k i
    · change policyStateTraj A B x_τ (v + p) η k i =
        (predG A B T (v.evalControl η) + policyStateTraj A B x_τ p η) k i
      have h : policyStateTraj A B x_τ (v + p) η =
          predG A B T (v.evalControl η) + policyStateTraj A B x_τ p η := by
        simp only [policyStateTraj_def, DisturbanceAffinePolicy.add_gamma,
          DisturbanceAffinePolicy.add_evalGain, LinearMap.add_apply,
          DisturbanceAffinePolicy.evalControl_def, map_add]; abel
      rw [h]
    · change (DisturbanceAffinePolicy.evalControlLinear m n T η (v + p)) k i =
        (v.evalControl η + p.evalControl η) k i
      rw [map_add]; rfl

/-- Underlying function characterization of `Papers.arxiv_2207_12517.policyTrajAffineMap`. -/
theorem policyTrajAffineMap_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (η : Fin T → Fin n → ℝ) :
    (policyTrajAffineMap A B x_τ η : DisturbanceAffinePolicy m n T → _) =
      fun π ↦ (policyStateTraj A B x_τ π η, π.evalControl η) := rfl

@[simp, grind =] lemma policyTrajAffineMap_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) (η : Fin T → Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) :
    policyTrajAffineMap A B x_τ η π = (policyStateTraj A B x_τ π η, π.evalControl η) := rfl

/-- Continuity of `Papers.arxiv_2207_12517.policyTrajAffineMap` on the finite-dimensional normed
policy space. -/
theorem continuous_policyTrajAffineMap (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) (η : Fin T → Fin n → ℝ) :
    Continuous (policyTrajAffineMap A B x_τ η) :=
  (policyTrajAffineMap A B x_τ η).continuous_of_finiteDimensional

/-- Policy-space cost function $\tilde{J}(\Gamma, \Lambda, \vartheta, \boldsymbol{\eta}) =
J(\mathbf{F} x_\tau + \mathbf{G} \Gamma + (\mathbf{H} + \mathbf{G} \Lambda) \boldsymbol{\eta},\,
\Gamma + \Lambda \boldsymbol{\eta})$. -/
def tildeJ (J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) (θ : Θ) (η : Fin T → Fin n → ℝ) : ℝ :=
  J (policyStateTraj (A θ) (B θ) x_τ π η, π.evalControl η)
/-- Definitional formula for `Papers.arxiv_2207_12517.tildeJ`. -/
theorem tildeJ_def (J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) (θ : Θ) (η : Fin T → Fin n → ℝ) :
    tildeJ J A B x_τ π θ η = J (policyStateTraj (A θ) (B θ) x_τ π η, π.evalControl η) := rfl
@[simp, grind =] lemma tildeJ_apply (J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) (θ : Θ) (η : Fin T → Fin n → ℝ) :
    tildeJ J A B x_τ π θ η = J (policyStateTraj (A θ) (B θ) x_τ π η, π.evalControl η) := rfl
/-- Composition characterization `(fun π ↦ tildeJ J A B x_τ π θ η) =
J ∘ policyTrajAffineMap (A θ) (B θ) x_τ η`. -/
theorem tildeJ_eq_comp_policyTrajAffineMap (J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (θ : Θ) (η : Fin T → Fin n → ℝ) :
    (fun π ↦ tildeJ J A B x_τ π θ η) = J ∘ policyTrajAffineMap (A θ) (B θ) x_τ η := rfl

/-- Policy-space constraint function $\tilde{f}(\Gamma, \Lambda, \vartheta, \boldsymbol{\eta}) =
f(\mathbf{F} x_\tau + \mathbf{G} \Gamma + (\mathbf{H} + \mathbf{G} \Lambda) \boldsymbol{\eta},\,
\Gamma + \Lambda \boldsymbol{\eta})$. -/
def tildef (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) (θ : Θ) (η : Fin T → Fin n → ℝ) : ℝ :=
  f (policyStateTraj (A θ) (B θ) x_τ π η, π.evalControl η)
/-- Definitional formula for `Papers.arxiv_2207_12517.tildef`. -/
theorem tildef_def (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) (θ : Θ) (η : Fin T → Fin n → ℝ) :
    tildef f A B x_τ π θ η = f (policyStateTraj (A θ) (B θ) x_τ π η, π.evalControl η) := rfl
@[simp, grind =] lemma tildef_apply (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) (θ : Θ) (η : Fin T → Fin n → ℝ) :
    tildef f A B x_τ π θ η = f (policyStateTraj (A θ) (B θ) x_τ π η, π.evalControl η) := rfl
/-- Composition characterization `(fun π ↦ tildef f A B x_τ π θ η) =
f ∘ policyTrajAffineMap (A θ) (B θ) x_τ η`. -/
theorem tildef_eq_comp_policyTrajAffineMap (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (θ : Θ) (η : Fin T → Fin n → ℝ) :
    (fun π ↦ tildef f A B x_τ π θ η) = f ∘ policyTrajAffineMap (A θ) (B θ) x_τ η := rfl

/-- **Convexity preservation for $\tilde{J}$**: if $J(\boldsymbol{x}_+, \boldsymbol{u})$ is convex
on $(\mathbb{R}^n)^T \times (\mathbb{R}^m)^T$, then for every $\vartheta \in \Theta$ and
$\boldsymbol{\eta} \in (\mathbb{R}^n)^T$, $\pi \mapsto \tilde{J}(J, A, B, x_\tau, \pi, \vartheta,
\boldsymbol{\eta})$ is convex on `DisturbanceAffinePolicy m n T`. -/
theorem convexOn_tildeJ_of_convexOn {J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) (θ : Θ) (η : Fin T → Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun π ↦ tildeJ J A B x_τ π θ η) := by
  rw [tildeJ_eq_comp_policyTrajAffineMap]
  exact hJ.comp_affineMap (policyTrajAffineMap (A θ) (B θ) x_τ η)

/-- **Convexity preservation for $\tilde{f}$**: if $f(\boldsymbol{x}_+, \boldsymbol{u})$ is convex
on $(\mathbb{R}^n)^T \times (\mathbb{R}^m)^T$, then for every $\vartheta \in \Theta$ and
$\boldsymbol{\eta} \in (\mathbb{R}^n)^T$, $\pi \mapsto \tilde{f}(f, A, B, x_\tau, \pi, \vartheta,
\boldsymbol{\eta})$ is convex on `DisturbanceAffinePolicy m n T`. -/
theorem convexOn_tildef_of_convexOn {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) (θ : Θ) (η : Fin T → Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun π ↦ tildef f A B x_τ π θ η) := by
  rw [tildef_eq_comp_policyTrajAffineMap]
  exact hf.comp_affineMap (policyTrajAffineMap (A θ) (B θ) x_τ η)

end TrajectoryConvexity

end Papers.arxiv_2207_12517
