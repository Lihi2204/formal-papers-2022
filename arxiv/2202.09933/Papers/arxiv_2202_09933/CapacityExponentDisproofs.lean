module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Achilleas Anastasopoulos,
   S. Sandeep Pradhan, "Upper Bounds on the Feedback Error Exponent of Channels With States and
   Memory", arXiv:2202.09933 (v1), https://arxiv.org/abs/2202.09933. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09933.CounterexampleCodes

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Refutation of the Feedback Capacity and Error Exponent Upper Bounds (`arXiv:2202.09933v1`)

Formalizes the paper's conjectured single-letter capacity upper bound `vlcCapacityPaperBound`
(`thm:VLC Capacity`, `main_arxiv.tex:160-166`) and error exponent upper bound
`errorExponentPaperBound` (`thm:err exp`, `main_arxiv.tex:195-205`), verifies non-vacuity of
both optimization domains on the positive-everywhere 1-step input-delay channel `delayChannel`,
and proves standard-Lean-axiom refutations of both theorems:

- `disproof_thm_vlc_capacity`: refutes `feedbackCapacity Q stateKernel ≤ vlcCapacityPaperBound`.
- `disproof_thm_err_exp_pointwise`, `disproof_thm_err_exp`: refutes the error exponent upper
  bound both pointwise at `R₀ = (3 / 4) * Real.log 2` (`E₀ = (1 / 4) * Real.log (5 / 3)`) and
  as a universally quantified statement over positive-everywhere channels and exponent functions.

All results use only standard Lean axioms.

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for full mathematical explanations of the refutations.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### Refutation of `thm:VLC Capacity` (`main_arxiv.tex:160-166`) -/

section CapacityDisproof

/-- Paper's conjectured upper bound on variable-length feedback capacity (`thm:VLC Capacity`,
`main_arxiv.tex:160-166`):
$\sup_{N > 0} \sup_{P^N \in \mathcal{P}^N} \sup_{T : 1 \le T \le N}
\frac{1}{\mathbb{E}[T]} I(X^T \to Y^T)$. -/
def vlcCapacityPaperBound {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) : ℝ :=
  sSup {v : ℝ | ∃ (N : ℕ) (P : PMF (Fin N → X × S × Y)) (T : (Fin N → X × S × Y) → ℕ),
    0 < N ∧ IsFeasibleJointPMF Q stateKernel N P ∧ IsCausalStopTime N T ∧ (∀ z, 1 ≤ T z) ∧
    v = paperStoppedDirectedMI P T / ∑ z : Fin N → X × S × Y, (P z).toReal * (T z : ℝ)}

/-- Definitional unfolding of `vlcCapacityPaperBound`. -/
lemma vlcCapacityPaperBound_def {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) :
    vlcCapacityPaperBound Q stateKernel =
      sSup {v : ℝ | ∃ (N : ℕ) (P : PMF (Fin N → X × S × Y)) (T : (Fin N → X × S × Y) → ℕ),
        0 < N ∧ IsFeasibleJointPMF Q stateKernel N P ∧ IsCausalStopTime N T ∧ (∀ z, 1 ≤ T z) ∧
        v = paperStoppedDirectedMI P T /
          ∑ z : Fin N → X × S × Y, (P z).toReal * (T z : ℝ)} := by rfl

/-- Non-vacuity of the optimization set in `vlcCapacityPaperBound` on
`(delayChannel, delayStateKernel)` (witnessed by `N = 1`, uniform input, and `T ≡ 1`). -/
theorem delayChannel_vlcCapacityPaperBound_domain_nonempty :
    {v : ℝ | ∃ (N : ℕ) (P : PMF (Fin N → Bool × Bool × Bool))
      (T : (Fin N → Bool × Bool × Bool) → ℕ),
      0 < N ∧ IsFeasibleJointPMF delayChannel delayStateKernel N P ∧
      IsCausalStopTime N T ∧ (∀ z, 1 ≤ T z) ∧
      v = paperStoppedDirectedMI P T /
        ∑ z : Fin N → Bool × Bool × Bool, (P z).toReal * (T z : ℝ)}.Nonempty := by
  let input : InputStrategy Bool Bool := fun _ _ _ ↦ PMF.uniformFintype Bool
  let P := feasibleJointPMF delayChannel delayStateKernel input 1
  let T : (Fin 1 → Bool × Bool × Bool) → ℕ := fun _ ↦ 1
  refine ⟨paperStoppedDirectedMI P T /
      ∑ z : Fin 1 → Bool × Bool × Bool, (P z).toReal * (T z : ℝ),
    1, P, T, Nat.zero_lt_one, (isFeasibleJointPMF_iff _ _ _ _).mpr ⟨input, rfl⟩,
    (isCausalStopTime_iff 1 T).mpr ⟨fun _ ↦ le_rfl, fun _ _ _ _ _ ↦ Iff.rfl⟩,
    fun _ ↦ le_rfl, rfl⟩

/-- On `(delayChannel, delayStateKernel)`, the paper's conjectured bound is at most
`Real.log 2 / 2`. -/
theorem delayChannel_vlcCapacityPaperBound_le :
    vlcCapacityPaperBound delayChannel delayStateKernel ≤ Real.log 2 / 2 := by
  rw [vlcCapacityPaperBound_def]
  refine csSup_le delayChannel_vlcCapacityPaperBound_domain_nonempty ?_
  rintro v ⟨N, P, T, _, hP, hT, hTpos, rfl⟩
  obtain ⟨input, rfl⟩ := (isFeasibleJointPMF_iff _ _ _ _).mp hP
  have hET : 0 < ∑ z : Fin N → Bool × Bool × Bool,
      (feasibleJointPMF delayChannel delayStateKernel input N z).toReal * (T z : ℝ) := by
    have hle : (1 : ℝ) ≤ ∑ z : Fin N → Bool × Bool × Bool,
        (feasibleJointPMF delayChannel delayStateKernel input N z).toReal * (T z : ℝ) := by
      calc (1 : ℝ) = ∑ z : Fin N → Bool × Bool × Bool,
            (feasibleJointPMF delayChannel delayStateKernel input N z).toReal :=
            (feasibleJointPMF delayChannel delayStateKernel input N).sum_toReal_eq_one.symm
        _ ≤ ∑ z : Fin N → Bool × Bool × Bool,
            (feasibleJointPMF delayChannel delayStateKernel input N z).toReal * (T z : ℝ) :=
            Finset.sum_le_sum fun z _ ↦
              le_mul_of_one_le_right ENNReal.toReal_nonneg (Nat.one_le_cast.mpr (hTpos z))
    exact lt_of_lt_of_le zero_lt_one hle
  exact delayChannel_paperStoppedDirectedMI_div_le input hT hET

/-- On `(delayChannel, delayStateKernel)`, the paper's conjectured bound is strictly less than
the true variable-length feedback capacity. -/
theorem delayChannel_vlcCapacityPaperBound_lt_feedbackCapacity :
    vlcCapacityPaperBound delayChannel delayStateKernel <
      feedbackCapacity delayChannel delayStateKernel := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith [delayChannel_vlcCapacityPaperBound_le, delayChannel_le_feedbackCapacity]

/-- **Refutation of `thm:VLC Capacity`** (`main_arxiv.tex:160-166`): it is false that for every
positive-everywhere finite-alphabet channel with causal states `(Q, stateKernel)`, the feedback
capacity is bounded above by `vlcCapacityPaperBound Q stateKernel`. -/
theorem disproof_thm_vlc_capacity :
    ¬ (∀ (X Y S : Type) [Fintype X] [Fintype Y] [Fintype S]
      [Nonempty X] [Nonempty Y] [Nonempty S]
      (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S),
      (∀ s x y, 0 < Q s x y) →
      feedbackCapacity Q stateKernel ≤ vlcCapacityPaperBound Q stateKernel) := by
  intro h
  have hle := h Bool Bool Bool delayChannel delayStateKernel delayChannel_pos
  linarith [delayChannel_vlcCapacityPaperBound_lt_feedbackCapacity]

end CapacityDisproof

/-! ### Refutation of `thm:err exp` (`main_arxiv.tex:195-205`) -/

section ErrorExponentDisproof

/-- Paper's conjectured upper bound on the variable-length feedback error exponent at rate `R`
(`thm:err exp`, `main_arxiv.tex:195-205`), maximizing over all `N > 0`, feasible distributions
`P ∈ 𝒫^N`, causal stopping times `1 ≤ T₁ ≤ T ≤ N` with `0 < E[T₁]`, `0 < E[T - T₁]`,
`0 < I(P^N)`, and MAP symbol selections `xStarFn`. -/
def errorExponentPaperBound {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty Y] (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (R : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (N : ℕ) (P : PMF (Fin N → X × S × Y))
    (T T₁ : (Fin N → X × S × Y) → ℕ) (xStarFn : ∀ r : Fin N, (Fin r.1 → Y) → X),
    0 < N ∧ IsFeasibleJointPMF Q stateKernel N P ∧
    IsCausalStopTime N T ∧ IsCausalStopTime N T₁ ∧
    (∀ z, 1 ≤ T₁ z ∧ T₁ z ≤ T z ∧ T z ≤ N) ∧
    0 < (∑ z : Fin N → X × S × Y, (P z).toReal * (T₁ z : ℝ)) ∧
    0 < (∑ z : Fin N → X × S × Y, (P z).toReal * ((T z - T₁ z : ℕ) : ℝ)) ∧
    0 < paperStoppedDirectedMI P T₁ /
      (∑ z : Fin N → X × S × Y, (P z).toReal * (T₁ z : ℝ)) ∧
    (∀ r yPrev, IsMAPSymbol P r yPrev (xStarFn r yPrev)) ∧
    v = (paperDirectedKL P xStarFn T₁ T /
      (∑ z : Fin N → X × S × Y, (P z).toReal * ((T z - T₁ z : ℕ) : ℝ))) *
      (1 - R / (paperStoppedDirectedMI P T₁ /
        (∑ z : Fin N → X × S × Y, (P z).toReal * (T₁ z : ℝ))))}

/-- Definitional unfolding of `errorExponentPaperBound`. -/
lemma errorExponentPaperBound_def {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty Y] (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (R : ℝ) :
    errorExponentPaperBound Q stateKernel R =
      sSup {v : ℝ | ∃ (N : ℕ) (P : PMF (Fin N → X × S × Y))
        (T T₁ : (Fin N → X × S × Y) → ℕ) (xStarFn : ∀ r : Fin N, (Fin r.1 → Y) → X),
        0 < N ∧ IsFeasibleJointPMF Q stateKernel N P ∧
        IsCausalStopTime N T ∧ IsCausalStopTime N T₁ ∧
        (∀ z, 1 ≤ T₁ z ∧ T₁ z ≤ T z ∧ T z ≤ N) ∧
        0 < (∑ z : Fin N → X × S × Y, (P z).toReal * (T₁ z : ℝ)) ∧
        0 < (∑ z : Fin N → X × S × Y, (P z).toReal * ((T z - T₁ z : ℕ) : ℝ)) ∧
        0 < paperStoppedDirectedMI P T₁ /
          (∑ z : Fin N → X × S × Y, (P z).toReal * (T₁ z : ℝ)) ∧
        (∀ r yPrev, IsMAPSymbol P r yPrev (xStarFn r yPrev)) ∧
        v = (paperDirectedKL P xStarFn T₁ T /
          (∑ z : Fin N → X × S × Y, (P z).toReal * ((T z - T₁ z : ℕ) : ℝ))) *
          (1 - R / (paperStoppedDirectedMI P T₁ /
            (∑ z : Fin N → X × S × Y, (P z).toReal * (T₁ z : ℝ))))} := by rfl

/-- For any positive-everywhere channel `Q`, every averaged effective channel transition
probability `(avgEffChannel P r yPrev x y).toReal` under a feasible joint distribution `P` is
strictly positive. -/
theorem avgEffChannel_pos_of_pos {X Y S : Type*} [Fintype Y] [Nonempty Y]
    (Q : S → DiscreteChannel X Y) (hQ : ∀ s x y, 0 < Q s x y)
    (stateKernel : StateKernel X S) (input : InputStrategy X Y) {N : ℕ}
    (r : Fin N) (yPrev : Fin r.1 → Y) (x : X) (y : Y) :
    0 < (avgEffChannel (feasibleJointPMF Q stateKernel input N) r yPrev x y).toReal := by
  classical
  let P := feasibleJointPMF Q stateKernel input N
  let U : (Fin N → X × S × Y) → Y := fun z ↦ (z r).2.2
  let V : (Fin N → X × S × Y) → (Fin r.1 → Y) × X :=
    fun z ↦ (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2), (z r).1)
  change 0 < (avgEffChannel P r yPrev x y).toReal
  rw [avgEffChannel_def]
  by_cases hV : P.map V (yPrev, x) = 0
  · rw [condPMF_of_eq_zero P U V hV, PMF.uniformFintype_apply, ENNReal.toReal_inv]
    simp only [ENNReal.toReal_natCast, inv_pos, Nat.cast_pos]
    exact Fintype.card_pos
  · have hex₀ : ∃ z₀ : Fin N → X × S × Y, P z₀ ≠ 0 ∧ V z₀ = (yPrev, x) := by
      by_contra hnone
      push Not at hnone
      apply hV
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
      intro z₀
      split_ifs with hz
      · by_contra hP
        exact hnone z₀ hP hz.symm
      · rfl
    obtain ⟨z₀, hPz₀, hVz₀⟩ := hex₀
    let P_sub := feasibleJointPMF Q stateKernel input (r.1 + 1)
    have hmap_sub : P.map (takePrefix (r.1 + 1) r.2) = P_sub :=
      feasibleJointPMF_map_takePrefix Q stateKernel input r.2
    let w₀ : Fin (r.1 + 1) → X × S × Y := takePrefix (r.1 + 1) r.2 z₀
    have hw₀_ne : P_sub w₀ ≠ 0 := by
      rw [← hmap_sub]
      intro h0
      apply hPz₀
      have hle : P z₀ ≤ P.map (takePrefix (r.1 + 1) r.2) w₀ := by
        rw [PMF.map_apply]
        exact le_trans (by simp [w₀]) (le_tsum _ z₀)
      exact le_antisymm (hle.trans_eq h0) zero_le
    let z₀_pref : Fin r.1 → X × S × Y := Fin.init w₀
    let s₀ : S := (w₀ (Fin.last r.1)).2.1
    let y₀ : Y := (w₀ (Fin.last r.1)).2.2
    have hx₀ : (w₀ (Fin.last r.1)).1 = x := by
      have hV2 : (z₀ r).1 = x := congrArg Prod.snd hVz₀
      simpa [w₀, takePrefix_apply] using hV2
    have hw₀_snoc : w₀ = Fin.snoc z₀_pref (x, s₀, y₀) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]
        exact Prod.ext hx₀ rfl
      · intro j
        simp [Fin.snoc_castSucc, z₀_pref, Fin.init_def]
    rw [hw₀_snoc] at hw₀_ne
    dsimp only [P_sub] at hw₀_ne
    rw [feasibleJointPMF_snoc] at hw₀_ne
    have h123 : feasibleJointPMF Q stateKernel input r.1 z₀_pref *
        input r.1 (fun i ↦ (z₀_pref i).1) (fun i ↦ (z₀_pref i).2.2) x *
        stateKernel r.1 (fun i ↦ (z₀_pref i).2.1) (fun i ↦ (z₀_pref i).1) s₀ ≠ 0 :=
      (mul_ne_zero_iff.mp hw₀_ne).1
    let w₁ : Fin (r.1 + 1) → X × S × Y := Fin.snoc z₀_pref (x, s₀, y)
    have hw₁_ne : P_sub w₁ ≠ 0 := by
      dsimp only [P_sub, w₁]
      rw [feasibleJointPMF_snoc]
      exact mul_ne_zero h123 (hQ s₀ x y).ne'
    rw [← hmap_sub] at hw₁_ne
    have hex₁ : ∃ z₁ : Fin N → X × S × Y, P z₁ ≠ 0 ∧ takePrefix (r.1 + 1) r.2 z₁ = w₁ := by
      by_contra hnone
      push Not at hnone
      apply hw₁_ne
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
      intro z₁
      split_ifs with hz
      · by_contra hP
        exact hnone z₁ hP hz.symm
      · rfl
    obtain ⟨z₁, hPz₁, hw₁⟩ := hex₁
    have hz₁_last : z₁ r = (x, s₀, y) := by
      have h := congrFun hw₁ (Fin.last r.1)
      simpa [w₁, takePrefix_apply, Fin.snoc_last] using h
    have hUz₁ : U z₁ = y := by simp [U, hz₁_last]
    have hVz₁ : V z₁ = (yPrev, x) := by
      refine Prod.ext (funext fun i ↦ ?_) (by simp [V, hz₁_last])
      have h1 : (takePrefix (r.1 + 1) r.2 z₁ i.castSucc).2.2 = (w₁ i.castSucc).2.2 :=
        congrArg (fun p : X × S × Y ↦ p.2.2) (congrFun hw₁ i.castSucc)
      have hV1 : takePrefix r.1 r.2.le (fun j ↦ (z₀ j).2.2) i = yPrev i :=
        congrFun (congrArg Prod.fst hVz₀) i
      simp only [takePrefix_apply, w₁, Fin.snoc_castSucc, z₀_pref, Fin.init_def, w₀] at h1
      simp only [V, takePrefix_apply] at hV1 ⊢
      exact h1.trans hV1
    have hfib_pos : P.fiberCond V (yPrev, x) hV z₁ ≠ 0 := by
      rw [PMF.fiberCond_apply,
        Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hVz₁))]
      exact mul_ne_zero hPz₁ (ENNReal.inv_ne_zero.mpr ((P.map V).apply_ne_top _))
    have hcond_ne : condPMF P U V (yPrev, x) y ≠ 0 := by
      rw [condPMF_of_ne_zero P U V hV]
      intro h0
      apply hfib_pos
      have hle : P.fiberCond V (yPrev, x) hV z₁ ≤ (P.fiberCond V (yPrev, x) hV).map U y := by
        rw [PMF.map_apply]
        exact le_trans (by simp [hUz₁]) (le_tsum _ z₁)
      exact le_antisymm (hle.trans_eq h0) zero_le
    exact ENNReal.toReal_pos hcond_ne ((condPMF P U V (yPrev, x)).apply_ne_top y)

/-- For any positive-everywhere channel `Q`, `paperDirectedKL` is non-negative for every
feasible distribution `P` and every symbol selection `xStarFn`. -/
theorem paperDirectedKL_nonneg_of_pos {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty Y] (Q : S → DiscreteChannel X Y) (hQ : ∀ s x y, 0 < Q s x y)
    (stateKernel : StateKernel X S) {N : ℕ} (input : InputStrategy X Y)
    (xStarFn : ∀ r : Fin N, (Fin r.1 → Y) → X) (T₁ T : (Fin N → X × S × Y) → ℕ) :
    0 ≤ paperDirectedKL (feasibleJointPMF Q stateKernel input N) xStarFn T₁ T := by
  let P := feasibleJointPMF Q stateKernel input N
  let xSeq₀ : Fin N → X := fun _ ↦ Classical.arbitrary X
  have hle := Finset.le_sup'
    (fun xSeq : Fin N → X ↦
      ∑ z : Fin N → X × S × Y, (P z).toReal *
        ∑ r : Fin N, if T₁ z ≤ r.1 ∧ r.1 < T z then
          let yPrev := takePrefix r.1 r.2.le (fun i ↦ (z i).2.2)
          discreteKLDiv (fun y ↦ (avgEffChannel P r yPrev (xStarFn r yPrev) y).toReal)
            (fun y ↦ (avgEffChannel P r yPrev (xSeq r) y).toReal)
        else 0)
    (Finset.mem_univ xSeq₀)
  rw [← paperDirectedKL_def] at hle
  refine le_trans ?_ hle
  refine Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  refine Finset.sum_nonneg fun r _ ↦ ?_
  split_ifs
  · let yPrev := takePrefix r.1 r.2.le (fun i ↦ (z i).2.2)
    refine discreteKLDiv_nonneg
      (fun y ↦ ENNReal.toReal_nonneg)
      (fun y ↦ ENNReal.toReal_nonneg)
      (avgEffChannel P r yPrev (xStarFn r yPrev)).sum_toReal_eq_one
      (avgEffChannel P r yPrev (xSeq₀ r)).sum_toReal_eq_one
      fun y hy ↦ ?_
    exact absurd hy (avgEffChannel_pos_of_pos Q hQ stateKernel input r yPrev (xSeq₀ r) y).ne'
  · exact le_rfl

/-- On `(delayChannel, delayStateKernel)`, `paperDirectedKL` is non-negative for every feasible
distribution `P`, every `xStarFn`, and every pair `(T₁, T)`. -/
theorem delayChannel_paperDirectedKL_nonneg {N : ℕ} (input : InputStrategy Bool Bool)
    (xStarFn : ∀ r : Fin N, (Fin r.1 → Bool) → Bool)
    (T₁ T : (Fin N → Bool × Bool × Bool) → ℕ) :
    0 ≤ paperDirectedKL (feasibleJointPMF delayChannel delayStateKernel input N)
      xStarFn T₁ T :=
  paperDirectedKL_nonneg_of_pos delayChannel delayChannel_pos delayStateKernel input xStarFn T₁ T

/-- Non-vacuity of the optimization domain in `errorExponentPaperBound` on
`(delayChannel, delayStateKernel)` at any rate `R`. -/
theorem delayChannel_errorExponentPaperBound_domain_nonempty (R : ℝ) :
    {v : ℝ | ∃ (N : ℕ) (P : PMF (Fin N → Bool × Bool × Bool))
      (T T₁ : (Fin N → Bool × Bool × Bool) → ℕ)
      (xStarFn : ∀ r : Fin N, (Fin r.1 → Bool) → Bool),
      0 < N ∧ IsFeasibleJointPMF delayChannel delayStateKernel N P ∧
      IsCausalStopTime N T ∧ IsCausalStopTime N T₁ ∧
      (∀ z, 1 ≤ T₁ z ∧ T₁ z ≤ T z ∧ T z ≤ N) ∧
      0 < (∑ z : Fin N → Bool × Bool × Bool, (P z).toReal * (T₁ z : ℝ)) ∧
      0 < (∑ z : Fin N → Bool × Bool × Bool, (P z).toReal * ((T z - T₁ z : ℕ) : ℝ)) ∧
      0 < paperStoppedDirectedMI P T₁ /
        (∑ z : Fin N → Bool × Bool × Bool, (P z).toReal * (T₁ z : ℝ)) ∧
      (∀ r yPrev, IsMAPSymbol P r yPrev (xStarFn r yPrev)) ∧
      v = (paperDirectedKL P xStarFn T₁ T /
        (∑ z : Fin N → Bool × Bool × Bool, (P z).toReal * ((T z - T₁ z : ℕ) : ℝ))) *
        (1 - R / (paperStoppedDirectedMI P T₁ /
          (∑ z : Fin N → Bool × Bool × Bool, (P z).toReal * (T₁ z : ℝ))))}.Nonempty := by
  obtain ⟨N, P, T, T₁, hN, hP, hT, hT₁, hbounds, hET₁, hETdiff, hI⟩ :=
    delayChannel_valid_domain_nonempty
  refine ⟨_, N, P, T, T₁, chooseMAPSymbol P, hN, hP, hT, hT₁, hbounds, hET₁, hETdiff, hI,
    chooseMAPSymbol_isMAP P, rfl⟩

/-- At rate `R₀ = (3 / 4) * Real.log 2`, the paper's conjectured error exponent bound on
`delayChannel` is at most `0`. -/
theorem delayChannel_errorExponentPaperBound_le_zero :
    errorExponentPaperBound delayChannel delayStateKernel ((3 / 4 : ℝ) * Real.log 2) ≤ 0 := by
  rw [errorExponentPaperBound_def]
  refine csSup_le
    (delayChannel_errorExponentPaperBound_domain_nonempty ((3 / 4 : ℝ) * Real.log 2)) ?_
  rintro v ⟨N, P, T, T₁, xStarFn, _, hP, _, hT₁, _, hET₁, hETdiff, hI_pos, _, rfl⟩
  obtain ⟨input, rfl⟩ := (isFeasibleJointPMF_iff _ _ _ _).mp hP
  have hKL_nn : 0 ≤ paperDirectedKL (feasibleJointPMF delayChannel delayStateKernel input N)
      xStarFn T₁ T /
      (∑ z : Fin N → Bool × Bool × Bool,
        (feasibleJointPMF delayChannel delayStateKernel input N z).toReal *
          ((T z - T₁ z : ℕ) : ℝ)) :=
    div_nonneg (delayChannel_paperDirectedKL_nonneg input xStarFn T₁ T) hETdiff.le
  have hI_le :
      paperStoppedDirectedMI (feasibleJointPMF delayChannel delayStateKernel input N) T₁ /
        (∑ z : Fin N → Bool × Bool × Bool,
          (feasibleJointPMF delayChannel delayStateKernel input N z).toReal * (T₁ z : ℝ)) ≤
        Real.log 2 / 2 :=
    delayChannel_paperStoppedDirectedMI_div_le input hT₁ hET₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hI_lt_R :
      paperStoppedDirectedMI (feasibleJointPMF delayChannel delayStateKernel input N) T₁ /
        (∑ z : Fin N → Bool × Bool × Bool,
          (feasibleJointPMF delayChannel delayStateKernel input N z).toReal * (T₁ z : ℝ)) <
        (3 / 4 : ℝ) * Real.log 2 := by linarith
  have hfactor : 1 - ((3 / 4 : ℝ) * Real.log 2) /
      (paperStoppedDirectedMI (feasibleJointPMF delayChannel delayStateKernel input N) T₁ /
        (∑ z : Fin N → Bool × Bool × Bool,
          (feasibleJointPMF delayChannel delayStateKernel input N z).toReal * (T₁ z : ℝ))) ≤ 0 :=
    sub_nonpos.mpr ((one_le_div hI_pos).mpr hI_lt_R.le)
  exact mul_nonpos_of_nonneg_of_nonpos hKL_nn hfactor

/-- Pointwise refutation of `thm:err exp`: at rate `(3 / 4) * Real.log 2`, `delayChannel` achieves
error exponent `(1 / 4) * Real.log (5 / 3) > 0`, strictly exceeding
`errorExponentPaperBound ≤ 0`. -/
theorem disproof_thm_err_exp_pointwise :
    IsAchievableErrorExponent delayChannel delayStateKernel
      ((3 / 4 : ℝ) * Real.log 2) ((1 / 4 : ℝ) * Real.log (5 / 3)) ∧
    errorExponentPaperBound delayChannel delayStateKernel ((3 / 4 : ℝ) * Real.log 2) <
      (1 / 4 : ℝ) * Real.log (5 / 3) := by
  have hE₀ : 0 < (1 / 4 : ℝ) * Real.log (5 / 3) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact ⟨delayChannel_achievable_errorExponent_pointwise,
    lt_of_le_of_lt delayChannel_errorExponentPaperBound_le_zero hE₀⟩

/-- **Refutation of `thm:err exp`** (`main_arxiv.tex:195-205`): it is false that for every
positive-everywhere channel with causal states `(Q, stateKernel)` and every achievable error
exponent function `E : ℝ → ℝ`, `E R ≤ errorExponentPaperBound Q stateKernel R` holds for all
`R > 0`. -/
theorem disproof_thm_err_exp :
    ¬ (∀ (X Y S : Type) [Fintype X] [Fintype Y] [Fintype S]
      [Nonempty X] [Nonempty Y] [Nonempty S]
      (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (E : ℝ → ℝ),
      (∀ s x y, 0 < Q s x y) →
      (∀ R > 0, IsAchievableErrorExponent Q stateKernel R (E R)) →
      ∀ R > 0, E R ≤ errorExponentPaperBound Q stateKernel R) := by
  intro h
  obtain ⟨E, hE_ach, hE_val⟩ := delayChannel_achievable_errorExponent_fn
  have hR₀ : (0 : ℝ) < (3 / 4 : ℝ) * Real.log 2 :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hle := h Bool Bool Bool delayChannel delayStateKernel E delayChannel_pos hE_ach
    ((3 / 4 : ℝ) * Real.log 2) hR₀
  linarith [hE_val, disproof_thm_err_exp_pointwise.2]

end ErrorExponentDisproof

end Papers.arxiv_2202_09933

end
