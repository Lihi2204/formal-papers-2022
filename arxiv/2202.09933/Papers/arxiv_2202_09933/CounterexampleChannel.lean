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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2202_09933.MeasureDefs
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Positive-Everywhere 1-Step Input-Delay Counterexample Channel (`arXiv:2202.09933v1`)

Constructs the positive-everywhere binary 1-step input-delay channel (`delayChannel`,
`delayStateKernel`), proves prefix marginalization for `feasibleJointPMF`, and establishes the
uniform upper bound `paperStoppedDirectedMI ≤ (Real.log 2 / 2) * E[T]` for every causal stopping
time and input strategy.

All results use only standard Lean axioms.

## Main declarations

- `delayDelta`, `delayChannel`, `delayStateKernel`: 1-step input-delay `BSC(1/10001)` channel.
- `feasibleJointPMF_map_takePrefix`: prefix marginal consistency for `feasibleJointPMF`.
- `paperStoppedDirectedMI_delayChannel_le`, `delayChannel_paperStoppedDirectedMI_div_le`: upper
  bound `(Real.log 2) / 2` on the stopped directed mutual information per channel use.
- See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
  for the refuted claims of `arXiv:2202.09933v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### The positive-everywhere 1-step input-delay channel -/

section DelayChannel

/-- Crossover probability `1 / 10001` for the binary 1-step input-delay channel. -/
def delayDelta : ℝ := 1 / 10001

/-- Definitional unfolding of `delayDelta`. -/
lemma delayDelta_def : delayDelta = 1 / 10001 := by rfl

/-- `0 < delayDelta`. -/
lemma delayDelta_pos : 0 < delayDelta := by rw [delayDelta_def]; norm_num

/-- `0 ≤ delayDelta`. -/
lemma delayDelta_nonneg : 0 ≤ delayDelta := delayDelta_pos.le

/-- `delayDelta < 1 / 2`. -/
lemma delayDelta_lt_half : delayDelta < 1 / 2 := by rw [delayDelta_def]; norm_num

/-- `delayDelta ≤ 1`. -/
lemma delayDelta_le_one : delayDelta ≤ 1 := by rw [delayDelta_def]; norm_num

/-- Exact square identity `delayDelta * (1 - delayDelta) = (100 / 10001) ^ 2`. -/
lemma delayDelta_mul_one_sub : delayDelta * (1 - delayDelta) = (100 / 10001 : ℝ) ^ 2 := by
  rw [delayDelta_def]; norm_num

/-- Positive-everywhere 1-step input-delay channel collection indexed by state `s : Bool`:
at state `s`, output follows `BSC(delayDelta)` centered at `s` independently of current input. -/
def delayChannel : Bool → DiscreteChannel Bool Bool :=
  fun s _ ↦ binarySymmetricChannel delayDelta delayDelta_nonneg delayDelta_le_one s

/-- Definitional unfolding of `delayChannel`. -/
lemma delayChannel_def : delayChannel =
    fun s _ ↦ binarySymmetricChannel delayDelta delayDelta_nonneg delayDelta_le_one s := by rfl

/-- Pointwise evaluation of `delayChannel`. -/
@[simp]
lemma delayChannel_apply (s x y : Bool) :
    delayChannel s x y = ENNReal.ofReal (if y = s then 1 - delayDelta else delayDelta) := by
  rw [delayChannel_def]
  exact binarySymmetricChannel_apply delayDelta delayDelta_nonneg delayDelta_le_one s y

/-- Real-valued pointwise transition probability of `delayChannel`. -/
lemma toReal_delayChannel_apply (s x y : Bool) :
    (delayChannel s x y).toReal = if y = s then 1 - delayDelta else delayDelta := by
  rw [delayChannel_def]
  exact toReal_binarySymmetricChannel_apply delayDelta delayDelta_nonneg delayDelta_le_one s y

/-- Every transition probability of `delayChannel` is strictly positive. -/
lemma delayChannel_pos (s x y : Bool) : 0 < delayChannel s x y := by
  rw [delayChannel_apply, ENNReal.ofReal_pos]
  split_ifs <;> linarith [delayDelta_lt_half, delayDelta_pos]

/-- Real-valued transition probabilities of `delayChannel` are strictly positive. -/
lemma toReal_delayChannel_pos (s x y : Bool) : 0 < (delayChannel s x y).toReal := by
  rw [toReal_delayChannel_apply]; split_ifs <;> linarith [delayDelta_lt_half, delayDelta_pos]

/-- Causal state kernel storing the previous input (`S_0 = false`, `S_{t+1} = X_t`). -/
def delayStateKernel : StateKernel Bool Bool
  | 0, _, _ => PMF.pure false
  | t + 1, _, xPrev => PMF.pure (xPrev ⟨t, Nat.lt_succ_self t⟩)

/-- At `t = 0`, `delayStateKernel` emits `PMF.pure false`. -/
@[simp]
lemma delayStateKernel_zero (sPrev xPrev : Fin 0 → Bool) :
    delayStateKernel 0 sPrev xPrev = PMF.pure false := by rfl

/-- At `t + 1`, `delayStateKernel` emits `PMF.pure (xPrev ⟨t, Nat.lt_succ_self t⟩)`. -/
@[simp]
lemma delayStateKernel_succ (t : ℕ) (sPrev xPrev : Fin (t + 1) → Bool) :
    delayStateKernel (t + 1) sPrev xPrev = PMF.pure (xPrev ⟨t, Nat.lt_succ_self t⟩) := by rfl

end DelayChannel

/-! ### Prefix marginalization and finite-PMF expectation helpers -/

section PrefixMarginalization

/-- Mapping `feasibleJointPMF ... N` by `takePrefix k hk` recovers `feasibleJointPMF ... k`. -/
theorem feasibleJointPMF_map_takePrefix {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (input : InputStrategy X Y) :
    ∀ {N k : ℕ} (hk : k ≤ N),
      (feasibleJointPMF Q stateKernel input N).map (takePrefix k hk) =
        feasibleJointPMF Q stateKernel input k
  | 0, k, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [show (takePrefix 0 (le_refl 0) : (Fin 0 → X × S × Y) → Fin 0 → X × S × Y) = id from
      funext takePrefix_self, PMF.map_id]
  | N + 1, k, hk => by
    rcases Nat.lt_or_eq_of_le hk with hlt | heq
    · have hkN : k ≤ N := Nat.lt_succ_iff.mp hlt
      have hcomp : (takePrefix k hk : (Fin (N + 1) → X × S × Y) → Fin k → X × S × Y) =
          takePrefix k hkN ∘ Fin.init := funext fun z ↦ funext fun i ↦ by
        simp [takePrefix_apply, Fin.init_def]
      rw [hcomp, ← PMF.map_comp, feasibleJointPMF_map_init]
      exact feasibleJointPMF_map_takePrefix Q stateKernel input hkN
    · subst heq
      rw [show (takePrefix (N + 1) (le_refl (N + 1)) :
          (Fin (N + 1) → X × S × Y) → Fin (N + 1) → X × S × Y) = id from
        funext takePrefix_self, PMF.map_id]

private def finSnocEquiv (α : Type*) (n : ℕ) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := Prod.ext (by ext i; simp [Fin.init]) (by simp)
  right_inv f := Fin.snoc_init_self f

/-- Expresses `(p.map f b).toReal` on a finite space as a finite fiber sum. -/
lemma toReal_map_eq_sum_fiber {Ω β : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → β) (b : β) :
    (p.map f b).toReal = by classical exact ∑ ω : Ω, if f ω = b then (p ω).toReal else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun ω _ ↦ by split_ifs <;> simp [p.apply_ne_top]]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases h : f ω = b <;> simp [h, ne_comm.mp]

/-- Pushforward expectation formula on finite spaces for `PMF.map`. -/
lemma sum_mul_toReal_eq_sum_map {Ω β : Type*} [Fintype Ω] [Fintype β]
    (p : PMF Ω) (f : Ω → β) (g : β → ℝ) :
    ∑ ω : Ω, (p ω).toReal * g (f ω) = ∑ b : β, (p.map f b).toReal * g b := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ : Finset Ω) f (fun ω ↦ (p ω).toReal * g (f ω))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [toReal_map_eq_sum_fiber p f b, Finset.sum_mul, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs with h <;> simp [h]

/-- Tower rule for expectations under `PMF.bind` on finite spaces. -/
lemma sum_toReal_bind {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    ∑ b : β, (p.bind f b).toReal * g b =
      ∑ a : α, (p a).toReal * ∑ b : β, (f a b).toReal * g b := by
  simp_rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top _),
    ENNReal.toReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]

/-- Expectation under a Dirac mass `PMF.pure a₀`. -/
lemma sum_toReal_pure {α : Type*} [Fintype α] (a₀ : α) (g : α → ℝ) :
    ∑ a : α, (PMF.pure a₀ a).toReal * g a = g a₀ := by
  classical
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [PMF.pure_apply, ha]) (by simp),
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul]

end PrefixMarginalization

/-! ### Stopped directed mutual information upper bound (`≤ (Real.log 2 / 2) * E[T]`) -/

section StoppedDirectedMIBound

private def yPref {X Y S : Type*} {N : ℕ} (r : Fin N) (z : Fin N → X × S × Y) : Fin r.1 → Y :=
  takePrefix r.1 r.2.le (fun i ↦ (z i).2.2)

private lemma yPref_eq_takePrefix {X Y S : Type*} {N : ℕ} (r : Fin N) (z : Fin N → X × S × Y) :
    takePrefix r.1 r.2.le (fun i ↦ (z i).2.2) = yPref r z := rfl

private def activePref {N : ℕ} (T : (Fin N → Bool × Bool × Bool) → ℕ) (r : Fin N)
    (yPrev : Fin r.1 → Bool) : Prop := ∃ z, yPref r z = yPrev ∧ r.1 < T z

private lemma activePref_iff {N : ℕ} {T : (Fin N → Bool × Bool × Bool) → ℕ}
    (hT : IsCausalStopTime N T) (r : Fin N) (z : Fin N → Bool × Bool × Bool) :
    activePref T r (yPref r z) ↔ r.1 < T z := by
  refine ⟨fun ⟨z', hz', hlt⟩ ↦ ?_, fun hlt ↦ ⟨z, rfl, hlt⟩⟩
  exact (hT.lt_iff r.2.le fun i ↦ by simpa [yPref, takePrefix_apply] using congr_fun hz' i).mp hlt

private lemma activePref_init {N k : ℕ} {T : (Fin N → Bool × Bool × Bool) → ℕ}
    (hk : k < N) (hk1 : k + 1 < N) (yPrev1 : Fin (k + 1) → Bool)
    (hact : activePref T ⟨k + 1, hk1⟩ yPrev1) :
    activePref T ⟨k, hk⟩ (Fin.init yPrev1) := by
  rcases hact with ⟨z, hz, hlt⟩
  refine ⟨z, ?_, Nat.lt_of_succ_lt hlt⟩
  ext i; rw [← hz]; simp [yPref, takePrefix_apply, Fin.init_def]

private lemma condMutualInfoAtom_eq_of_ne_zero {N : ℕ}
    (P : PMF (Fin N → Bool × Bool × Bool)) (r : Fin N) (yPrev : Fin r.1 → Bool)
    (hy : P.map (yPref r) yPrev ≠ 0) :
    let _ : MeasurableSpace (Fin N → Bool × Bool × Bool) := ⊤
    condMutualInfoAtom P r yPrev =
      (mutualInfoRV (fun z ↦ (z r).1) (fun z ↦ (z r).2.2)
        (P.fiberCond (yPref r) yPrev hy).toMeasure).toReal := by
  rw [condMutualInfoAtom_def]; exact dite_eq_left hy

private def aTerm {N : ℕ} (P : PMF (Fin N → Bool × Bool × Bool))
    (T : (Fin N → Bool × Bool × Bool) → ℕ) (r : Fin N) : ℝ :=
  ∑ yPrev : Fin r.1 → Bool, @ite ℝ (activePref T r yPrev) (Classical.propDecidable _)
    ((P.map (yPref r) yPrev).toReal * condMutualInfoAtom P r yPrev) 0

private def bTerm {N : ℕ} (P : PMF (Fin N → Bool × Bool × Bool))
    (T : (Fin N → Bool × Bool × Bool) → ℕ) (r : Fin N) : ℝ :=
  let _ : MeasurableSpace (Fin N → Bool × Bool × Bool) := ⊤
  ∑ yPrev : Fin r.1 → Bool, @ite ℝ (activePref T r yPrev) (Classical.propDecidable _)
    (if h : P.map (yPref r) yPrev ≠ 0 then (P.map (yPref r) yPrev).toReal *
      condEntropyRVReal (fun z ↦ (z r).1) (fun z ↦ (z r).2.2)
        (P.fiberCond (yPref r) yPrev h).toMeasure else 0) 0

private def pTerm {N : ℕ} (P : PMF (Fin N → Bool × Bool × Bool))
    (T : (Fin N → Bool × Bool × Bool) → ℕ) (r : Fin N) : ℝ :=
  ∑ yPrev : Fin r.1 → Bool,
    @ite ℝ (activePref T r yPrev) (Classical.propDecidable _) (P.map (yPref r) yPrev).toReal 0

private lemma sum_activePref {N : ℕ} (P : PMF (Fin N → Bool × Bool × Bool))
    {T : (Fin N → Bool × Bool × Bool) → ℕ} (hT : IsCausalStopTime N T) (r : Fin N)
    (g : (Fin r.1 → Bool) → ℝ) :
    (∑ z : Fin N → Bool × Bool × Bool, (P z).toReal * if r.1 < T z then g (yPref r z) else 0) =
      ∑ yp : Fin r.1 → Bool, @ite ℝ (activePref T r yp) (Classical.propDecidable _)
        ((P.map (yPref r) yp).toReal * g yp) 0 := by
  classical
  have hrew : (∑ z : Fin N → Bool × Bool × Bool,
      (P z).toReal * if r.1 < T z then g (yPref r z) else 0) =
      ∑ z : Fin N → Bool × Bool × Bool, (P z).toReal *
        if activePref T r (yPref r z) then g (yPref r z) else 0 :=
    Finset.sum_congr rfl fun z _ ↦ by simp [activePref_iff hT r z]
  rw [hrew, sum_mul_toReal_eq_sum_map P (yPref r) (fun yp ↦ if activePref T r yp then g yp else 0)]
  exact Finset.sum_congr rfl fun yp _ ↦ by by_cases h : activePref T r yp <;> simp [h]

private lemma paperStoppedDirectedMI_eq_sum_aTerm {N : ℕ}
    (P : PMF (Fin N → Bool × Bool × Bool)) {T : (Fin N → Bool × Bool × Bool) → ℕ}
    (hT : IsCausalStopTime N T) :
    paperStoppedDirectedMI P T = ∑ r : Fin N, aTerm P T r := by
  rw [paperStoppedDirectedMI_def]
  simp_rw [yPref_eq_takePrefix, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ sum_activePref P hT r (condMutualInfoAtom P r)

private lemma expectedStopTime_eq_sum_pTerm {N : ℕ}
    (P : PMF (Fin N → Bool × Bool × Bool)) {T : (Fin N → Bool × Bool × Bool) → ℕ}
    (hT : IsCausalStopTime N T) :
    (∑ z : Fin N → Bool × Bool × Bool, (P z).toReal * (T z : ℝ)) = ∑ r : Fin N, pTerm P T r := by
  classical
  have hTle : ∀ z, T z ≤ N := (isCausalStopTime_iff N T |>.mp hT).1
  have hcast : ∀ z : Fin N → Bool × Bool × Bool,
      (T z : ℝ) = ∑ r : Fin N, if r.1 < T z then (1 : ℝ) else 0 := fun z ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have himg : (Finset.univ.filter fun r : Fin N ↦ r.1 < T z).map ⟨Fin.val, Fin.val_injective⟩ =
        Finset.range (T z) := by
      ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ hr, fun hk ↦ ⟨⟨k, hk.trans_le (hTle z)⟩, hk, rfl⟩⟩
    exact (congrArg Nat.cast
      (by rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, himg, Finset.card_range])).symm
  simp_rw [hcast, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by simpa [pTerm] using sum_activePref P hT r (fun _ ↦ 1)

private lemma bTerm_nonneg {N : ℕ} (P : PMF (Fin N → Bool × Bool × Bool))
    (T : (Fin N → Bool × Bool × Bool) → ℕ) (r : Fin N) : 0 ≤ bTerm P T r := by
  classical
  let _ : MeasurableSpace (Fin N → Bool × Bool × Bool) := ⊤
  rw [bTerm]; refine Finset.sum_nonneg fun yp _ ↦ ?_
  split_ifs
  · exact mul_nonneg ENNReal.toReal_nonneg (condEntropyRVReal_nonneg _ _ _)
  · exact le_rfl
  · exact le_rfl

private lemma aTerm_add_bTerm_le {N : ℕ} (P : PMF (Fin N → Bool × Bool × Bool))
    (T : (Fin N → Bool × Bool × Bool) → ℕ) (r : Fin N) :
    aTerm P T r + bTerm P T r ≤ pTerm P T r * Real.log 2 := by
  classical
  let _ : MeasurableSpace (Fin N → Bool × Bool × Bool) := ⊤
  let _ : MeasurableSingletonClass (Fin N → Bool × Bool × Bool) := ⟨fun _ ↦ trivial⟩
  rw [aTerm, bTerm, pTerm, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun yPrev _ ↦ ?_
  by_cases hact : activePref T r yPrev
  · simp only [hact, ↓reduceIte]
    by_cases hy : P.map (yPref r) yPrev = 0
    · simp [hy]
    · simp only [hy, ne_eq, not_false_eq_true, ↓reduceDIte]
      have hmU : Measurable (fun z : Fin N → Bool × Bool × Bool ↦ (z r).1) := fun _ _ ↦ trivial
      have hmV : Measurable (fun z : Fin N → Bool × Bool × Bool ↦ (z r).2.2) := fun _ _ ↦ trivial
      rw [condMutualInfoAtom_eq_of_ne_zero P r yPrev hy, ← mul_add,
        toReal_mutualInfoRV_eq_sub_condEntropyRVReal hmU.aemeasurable hmV.aemeasurable,
        sub_add_cancel, shannonEntropyRVReal_def]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      simpa [Fintype.card_bool] using shannonEntropyReal_le_log_card
        ((P.fiberCond (yPref r) yPrev hy).toMeasure.map (fun z ↦ (z r).1))
  · simp [hact]

private lemma aTerm_zero_eq_zero {n : ℕ} (input : InputStrategy Bool Bool)
    (T : (Fin (n + 1) → Bool × Bool × Bool) → ℕ) :
    aTerm (feasibleJointPMF delayChannel delayStateKernel input (n + 1)) T 0 = 0 := by
  classical
  let P := feasibleJointPMF delayChannel delayStateKernel input (n + 1)
  change aTerm P T 0 = 0; rw [aTerm]; refine Finset.sum_eq_zero fun yPrev _ ↦ ?_
  by_cases hact : activePref T 0 yPrev
  · simp only [hact, ↓reduceIte]
    by_cases hy : P.map (yPref 0) yPrev = 0
    · rw [hy, ENNReal.toReal_zero, zero_mul]
    · suffices h0 : condMutualInfoAtom P 0 yPrev = 0 by simp [h0]
      let _ : MeasurableSpace (Fin (n + 1) → Bool × Bool × Bool) := ⊤
      let _ : MeasurableSingletonClass (Fin (n + 1) → Bool × Bool × Bool) := ⟨fun _ ↦ trivial⟩
      rw [condMutualInfoAtom_eq_of_ne_zero P 0 yPrev hy]
      have hsub : Subsingleton (Fin (0 : Fin (n + 1)).1 → Bool) :=
        inferInstanceAs (Subsingleton (Fin 0 → Bool))
      have hmap1 : P.map (yPref (0 : Fin (n + 1))) yPrev = 1 := by
        rw [PMF.map_apply]; refine (tsum_congr fun z' ↦ ?_).trans P.tsum_coe
        split_ifs with h
        · rfl
        · exact absurd (hsub.elim yPrev (yPref 0 z')) h
      have hfiber : P.fiberCond (yPref (0 : Fin (n + 1))) yPrev hy = P := by
        ext z; rw [PMF.fiberCond_apply, hmap1, inv_one, mul_one,
          Set.indicator_of_mem (hsub.elim (yPref 0 z) yPrev)]
      rw [hfiber, mutualInfoRV_def]
      have h1 : P.map (takePrefix 1 (Nat.succ_pos n)) =
          feasibleJointPMF delayChannel delayStateKernel input 1 :=
        feasibleJointPMF_map_takePrefix delayChannel delayStateKernel input (Nat.succ_pos n)
      have hcomp : (fun z : Fin (n + 1) → Bool × Bool × Bool ↦ ((z 0).1, (z 0).2.2)) =
          (fun w : Fin 1 → Bool × Bool × Bool ↦ ((w 0).1, (w 0).2.2)) ∘
            takePrefix 1 (Nat.succ_pos n) := by ext z <;> simp [takePrefix_apply]
      have hpair : P.map (fun z ↦ ((z 0).1, (z 0).2.2)) =
          ((input 0 Fin.elim0 Fin.elim0).bind fun x ↦
            (binarySymmetricChannel delayDelta delayDelta_nonneg delayDelta_le_one false).map
              fun y ↦ (x, y)) := by
        rw [hcomp, ← PMF.map_comp, h1, feasibleJointPMF_succ, feasibleJointPMF_zero, PMF.pure_bind,
          PMF.map_bind, Subsingleton.elim (α := Fin 0 → Bool)
            (fun i : Fin 0 ↦ (Fin.elim0 i : Bool × Bool × Bool).1) Fin.elim0,
          Subsingleton.elim (α := Fin 0 → Bool)
            (fun i : Fin 0 ↦ (Fin.elim0 i : Bool × Bool × Bool).2.2) Fin.elim0]
        congr 1; funext x; rw [delayStateKernel_zero, PMF.pure_bind, PMF.map_comp]; rfl
      have hm0 : Measurable (fun z : Fin (n + 1) → Bool × Bool × Bool ↦ ((z 0).1, (z 0).2.2)) :=
        fun _ _ ↦ trivial
      have hmeas : P.toMeasure.map (fun z ↦ ((z 0).1, (z 0).2.2)) =
          (input 0 Fin.elim0 Fin.elim0).toMeasure.prod
            (binarySymmetricChannel delayDelta delayDelta_nonneg delayDelta_le_one
              false).toMeasure := by
        rw [PMF.toMeasure_map _ _ hm0, hpair]; refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          ← Set.singleton_prod_singleton, Measure.prod_prod,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bind_apply,
          tsum_fintype, Finset.sum_eq_single x _ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y] <;> simp +contextual
        · intro x' _ hx'; rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero, mul_zero]
          intro y' _; simp [show (x, y) ≠ (x', y') from fun h ↦ hx' (congrArg Prod.fst h).symm]
      rw [hmeas, mutualInfo_prod, ENNReal.toReal_zero]
  · simp [hact]

private lemma yPref_snoc_eq_iff {N k : ℕ} (hk1 : k + 1 < N) (yPrev0 : Fin k → Bool) (yk : Bool)
    (z : Fin N → Bool × Bool × Bool) :
    (Fin.snoc yPrev0 yk = yPref ⟨k + 1, hk1⟩ z) ↔
      (yPrev0 = yPref ⟨k, Nat.lt_of_succ_lt hk1⟩ z ∧
        yk = (z ⟨k, Nat.lt_of_succ_lt hk1⟩).2.2) :=
  ⟨fun h ↦ ⟨by ext i; simpa [Fin.snoc_castSucc, yPref, takePrefix_apply] using
      congr_fun h i.castSucc,
    by simpa [Fin.snoc_last, yPref, takePrefix_apply] using congr_fun h (Fin.last k)⟩,
   fun ⟨hpre, hlast⟩ ↦ by
    ext i; refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last, yPref, takePrefix_apply] using hlast
    · intro j; simpa [Fin.snoc_castSucc, yPref, takePrefix_apply] using congr_fun hpre j⟩

private lemma pmf_map_snoc_prob {N k : ℕ} (hk1 : k + 1 < N)
    (P : PMF (Fin N → Bool × Bool × Bool)) (yPrev0 : Fin k → Bool)
    (h0 : P.map (yPref ⟨k, Nat.lt_of_succ_lt hk1⟩) yPrev0 ≠ 0) (yk : Bool) :
    P.map (yPref ⟨k + 1, hk1⟩) (Fin.snoc yPrev0 yk) =
      P.map (yPref ⟨k, Nat.lt_of_succ_lt hk1⟩) yPrev0 *
        (P.fiberCond (yPref ⟨k, Nat.lt_of_succ_lt hk1⟩) yPrev0 h0).map
          (fun z ↦ (z ⟨k, Nat.lt_of_succ_lt hk1⟩).2.2) yk := by
  let r0 : Fin N := ⟨k, Nat.lt_of_succ_lt hk1⟩
  conv_lhs => rw [PMF.map_apply, tsum_fintype]
  conv_rhs => rhs; rw [PMF.map_apply, tsum_fintype]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [PMF.fiberCond_apply]
  by_cases hpre : yPrev0 = yPref r0 z
  · rw [Set.indicator_of_mem (hpre.symm : z ∈ yPref r0 ⁻¹' {yPrev0})]
    by_cases hl : yk = (z r0).2.2
    · have hs := (yPref_snoc_eq_iff hk1 yPrev0 yk z).2 ⟨hpre, hl⟩
      have hl' : yk = (z ⟨k, Nat.lt_of_succ_lt hk1⟩).2.2 := hl
      conv_lhs => simp only [hs, ↓reduceIte]
      conv_rhs => simp only [hl', ↓reduceIte]
      rw [mul_left_comm, ENNReal.mul_inv_cancel h0 ((P.map (yPref r0)).apply_ne_top yPrev0),
        mul_one]
    · have hns : Fin.snoc yPrev0 yk ≠ yPref ⟨k + 1, hk1⟩ z :=
        fun h ↦ hl ((yPref_snoc_eq_iff hk1 yPrev0 yk z).1 h).2
      have hl' : yk ≠ (z ⟨k, Nat.lt_of_succ_lt hk1⟩).2.2 := hl
      simp [hns, hl']
  · have hne : Fin.snoc yPrev0 yk ≠ yPref ⟨k + 1, hk1⟩ z :=
      fun h ↦ hpre ((yPref_snoc_eq_iff hk1 yPrev0 yk z).1 h).1
    have hn0 : z ∉ yPref r0 ⁻¹' {yPrev0} := fun hm ↦ hpre (Set.mem_singleton_iff.mp hm).symm
    rw [Set.indicator_of_notMem hn0]; simp [hne]

private lemma condEntropyRVReal_fiber_split {N k : ℕ} (hk1 : k + 1 < N)
    (P : PMF (Fin N → Bool × Bool × Bool)) (yPrev0 : Fin k → Bool)
    (h0 : P.map (yPref ⟨k, Nat.lt_of_succ_lt hk1⟩) yPrev0 ≠ 0) :
    let _ : MeasurableSpace (Fin N → Bool × Bool × Bool) := ⊤
    (P.map (yPref ⟨k, Nat.lt_of_succ_lt hk1⟩) yPrev0).toReal *
      condEntropyRVReal (fun z ↦ (z ⟨k, Nat.lt_of_succ_lt hk1⟩).1)
        (fun z ↦ (z ⟨k, Nat.lt_of_succ_lt hk1⟩).2.2)
        (P.fiberCond (yPref ⟨k, Nat.lt_of_succ_lt hk1⟩) yPrev0 h0).toMeasure =
      ∑ yk : Bool,
        if h1 : P.map (yPref ⟨k + 1, hk1⟩) (Fin.snoc yPrev0 yk) ≠ 0 then
          (P.map (yPref ⟨k + 1, hk1⟩) (Fin.snoc yPrev0 yk)).toReal *
            shannonEntropyRVReal (fun z ↦ (z ⟨k, Nat.lt_of_succ_lt hk1⟩).1)
              (P.fiberCond (yPref ⟨k + 1, hk1⟩) (Fin.snoc yPrev0 yk) h1).toMeasure
        else 0 := by
  classical
  intro _
  let _ : MeasurableSingletonClass (Fin N → Bool × Bool × Bool) := ⟨fun _ ↦ trivial⟩
  let r0 : Fin N := ⟨k, Nat.lt_of_succ_lt hk1⟩
  let r1 : Fin N := ⟨k + 1, hk1⟩
  let q0 := P.fiberCond (yPref r0) yPrev0 h0
  let Xk : (Fin N → Bool × Bool × Bool) → Bool := fun z ↦ (z r0).1
  let Yk : (Fin N → Bool × Bool × Bool) → Bool := fun z ↦ (z r0).2.2
  let pJoint : PMF (Bool × Bool) := q0.map fun z ↦ (Xk z, Yk z)
  have hm_X : Measurable Xk := fun _ _ ↦ trivial
  have hm_Y : Measurable Yk := fun _ _ ↦ trivial
  have hm_XY : Measurable (fun z ↦ (Xk z, Yk z)) := fun _ _ ↦ trivial
  have hgroup := pmfShannonEntropyReal_grouping pJoint Prod.snd
  have hp_snd : pJoint.map Prod.snd = q0.map Yk := by rw [PMF.map_comp]; rfl
  have hce : condEntropyRVReal Xk Yk q0.toMeasure =
      ∑ yk : Bool, if hyk : pJoint.map Prod.snd yk ≠ 0 then
        (pJoint.map Prod.snd yk).toReal * pmfShannonEntropyReal (pJoint.fiberCond Prod.snd yk hyk)
      else 0 := by
    have hprod := shannonEntropyRVReal_prod_eq_right hm_X.aemeasurable hm_Y.aemeasurable
      (P := q0.toMeasure)
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ hm_XY, shannonEntropyReal_toMeasure,
      shannonEntropyRVReal_def, PMF.toMeasure_map _ _ hm_Y, shannonEntropyReal_toMeasure,
      ← hp_snd] at hprod
    linarith [hgroup, hprod]
  dsimp only [Xk, Yk, q0, r0] at hce; rw [hce, Finset.mul_sum]
  refine Finset.sum_congr rfl fun yk _ ↦ ?_
  have hsnoc := pmf_map_snoc_prob hk1 P yPrev0 h0 yk
  by_cases h1 : P.map (yPref r1) (Fin.snoc yPrev0 yk) = 0
  · have hq0y : q0.map Yk yk = 0 := (mul_eq_zero.mp (hsnoc.symm.trans h1)).resolve_left h0
    have h1' : P.map (yPref ⟨k + 1, hk1⟩) (Fin.snoc yPrev0 yk) = 0 := h1
    simp only [hp_snd, hq0y, h1', ne_eq, not_true_eq_false, ↓reduceDIte, mul_zero]
  · have hq0y : q0.map Yk yk ≠ 0 := fun hbad ↦ h1 (by rw [hsnoc, hbad, mul_zero])
    have hp_ne : pJoint.map Prod.snd yk ≠ 0 := by rwa [hp_snd]
    rw [dite_eq_left hp_ne, dite_eq_left h1, hp_snd, ← mul_assoc, ← ENNReal.toReal_mul, ← hsnoc]
    congr 2
    let q1 := P.fiberCond (yPref r1) (Fin.snoc yPrev0 yk) h1
    have hfib_eq : (pJoint.fiberCond Prod.snd yk hp_ne).map Prod.fst = q1.map Xk := by
      ext xk
      rw [PMF.map_apply, tsum_eq_single (xk, yk) (fun ⟨a1, a2⟩ hne ↦ by
        by_cases ha1 : xk = a1
        · simp [PMF.fiberCond_apply, show (a1, a2) ∉ Prod.snd ⁻¹' {yk} from
            fun h ↦ hne (Prod.ext ha1.symm h)]
        · simp [ha1])]
      simp only [↓reduceIte]
      rw [PMF.fiberCond_apply, Set.indicator_of_mem (rfl : (xk, yk) ∈ Prod.snd ⁻¹' {yk}), hp_snd]
      have hnum : pJoint (xk, yk) * P.map (yPref r0) yPrev0 =
          q1.map Xk xk * P.map (yPref r1) (Fin.snoc yPrev0 yk) := by
        dsimp only [pJoint]
        conv_lhs => arg 1; rw [PMF.map_apply, tsum_fintype]
        conv_rhs => arg 1; rw [PMF.map_apply, tsum_fintype]
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        dsimp only [q0, q1]; rw [PMF.fiberCond_apply, PMF.fiberCond_apply]
        by_cases hz : xk = Xk z ∧ yk = Yk z ∧ yPrev0 = yPref r0 z
        · obtain ⟨hxk, hyk, hpre⟩ := hz
          have hmem1 : z ∈ yPref r1 ⁻¹' {Fin.snoc yPrev0 yk} :=
            ((yPref_snoc_eq_iff hk1 yPrev0 yk z).2 ⟨hpre, hyk⟩).symm
          have heq : (xk, yk) = (Xk z, Yk z) := by rw [hxk, hyk]
          rw [Set.indicator_of_mem (hpre.symm : z ∈ yPref r0 ⁻¹' {yPrev0}),
            Set.indicator_of_mem hmem1]
          conv_lhs => simp only [heq, ↓reduceIte]
          conv_rhs => simp only [hxk, ↓reduceIte]
          rw [mul_assoc, ENNReal.inv_mul_cancel h0 ((P.map (yPref r0)).apply_ne_top _), mul_one,
            mul_assoc, ENNReal.inv_mul_cancel h1 ((P.map (yPref r1)).apply_ne_top _), mul_one]
        · by_cases hxk : xk = Xk z
          · have hn1 : z ∉ yPref r1 ⁻¹' {Fin.snoc yPrev0 yk} := fun h ↦
              hz ⟨hxk, ((yPref_snoc_eq_iff hk1 yPrev0 yk z).1 h.symm).2,
                ((yPref_snoc_eq_iff hk1 yPrev0 yk z).1 h.symm).1⟩
            rw [Set.indicator_of_notMem hn1]
            by_cases hyk : yk = Yk z
            · have hn0 : z ∉ yPref r0 ⁻¹' {yPrev0} := fun h ↦
                hz ⟨hxk, hyk, (Set.mem_singleton_iff.mp h).symm⟩
              rw [Set.indicator_of_notMem hn0]; simp [hxk, hyk]
            · simp [hxk, hyk]
          · simp [hxk]
      have h0_top := (P.map (yPref r0)).apply_ne_top yPrev0
      have hlhs : (pJoint (xk, yk) * P.map (yPref r0) yPrev0) *
          ((P.map (yPref r0) yPrev0)⁻¹ * (q0.map Yk yk)⁻¹) =
          pJoint (xk, yk) * (q0.map Yk yk)⁻¹ := by
        rw [mul_assoc, ← mul_assoc (P.map (yPref r0) yPrev0),
          ENNReal.mul_inv_cancel h0 h0_top, one_mul]
      have hrhs : (q1.map Xk xk * P.map (yPref r1) (Fin.snoc yPrev0 yk)) *
          ((P.map (yPref r0) yPrev0)⁻¹ * (q0.map Yk yk)⁻¹) = q1.map Xk xk := by
        rw [hsnoc, mul_comm (P.map (yPref r0) yPrev0)⁻¹,
          mul_assoc _ (P.map (yPref r0) yPrev0 * _), mul_assoc (P.map (yPref r0) yPrev0),
          ← mul_assoc (q0.map Yk yk), ENNReal.mul_inv_cancel hq0y ((q0.map Yk).apply_ne_top yk),
          one_mul, ENNReal.mul_inv_cancel h0 h0_top, mul_one]
      exact hlhs.symm.trans ((congrArg (· * _) hnum).trans hrhs)
    have hinj : Set.InjOn Prod.fst (pJoint.fiberCond Prod.snd yk hp_ne).support := by
      intro a ha b hb hab; rw [PMF.support_fiberCond] at ha hb
      exact Prod.ext hab (ha.1.trans hb.1.symm)
    rw [← (pmfShannonEntropyReal_map_eq_iff _ _).2 hinj, hfib_eq,
      shannonEntropyRVReal_def, PMF.toMeasure_map _ _ hm_X, shannonEntropyReal_toMeasure]

private lemma condMutualInfoRVReal_delayChannel_eq_zero {N k : ℕ} (hk1 : k + 1 < N)
    (input : InputStrategy Bool Bool) (yPrev1 : Fin (k + 1) → Bool)
    (h1 : (feasibleJointPMF delayChannel delayStateKernel input N).map
      (yPref ⟨k + 1, hk1⟩) yPrev1 ≠ 0) :
    let _ : MeasurableSpace (Fin N → Bool × Bool × Bool) := ⊤
    condMutualInfoRVReal
      (fun z ↦ (z ⟨k + 1, hk1⟩).1) (fun z ↦ (z ⟨k + 1, hk1⟩).2.2)
      (fun z ↦ (z ⟨k, Nat.lt_of_succ_lt hk1⟩).1)
      ((feasibleJointPMF delayChannel delayStateKernel input N).fiberCond
        (yPref ⟨k + 1, hk1⟩) yPrev1 h1).toMeasure = 0 := by
  classical
  intro _
  let _ : MeasurableSingletonClass (Fin N → Bool × Bool × Bool) := ⟨fun _ ↦ trivial⟩
  let P := feasibleJointPMF delayChannel delayStateKernel input N
  let r0 : Fin N := ⟨k, Nat.lt_of_succ_lt hk1⟩
  let r1 : Fin N := ⟨k + 1, hk1⟩
  let ν := (P.fiberCond (yPref r1) yPrev1 h1).toMeasure
  let U : (Fin N → Bool × Bool × Bool) → Bool := fun z ↦ (z r1).1
  let V : (Fin N → Bool × Bool × Bool) → Bool := fun z ↦ (z r1).2.2
  let W : (Fin N → Bool × Bool × Bool) → Bool := fun z ↦ (z r0).1
  have hmU : Measurable U := fun _ _ ↦ trivial
  have hmV : Measurable V := fun _ _ ↦ trivial
  have hmW : Measurable W := fun _ _ ↦ trivial
  rw [condMutualInfoRVReal_eq_zero_iff hmU.aemeasurable hmV.aemeasurable hmW.aemeasurable]
  intro x1 y1 xk
  have hk2 : k + 2 ≤ N := hk1
  let P2 := feasibleJointPMF delayChannel delayStateKernel input (k + 2)
  have hP2 : P.map (takePrefix (k + 2) hk2) = P2 :=
    feasibleJointPMF_map_takePrefix delayChannel delayStateKernel input hk2
  let P1 := feasibleJointPMF delayChannel delayStateKernel input (k + 1)
  let r0' : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let yP1 : (Fin (k + 1) → Bool × Bool × Bool) → (Fin (k + 1) → Bool) := fun z1 i ↦ (z1 i).2.2
  let xP1 : (Fin (k + 1) → Bool × Bool × Bool) → (Fin (k + 1) → Bool) := fun z1 i ↦ (z1 i).1
  let A : Bool → Bool → ℝ := fun x1' xk' ↦ ∑ z1 : Fin (k + 1) → Bool × Bool × Bool,
    if yP1 z1 = yPrev1 ∧ (z1 r0').1 = xk' then
      (P1 z1).toReal * (input (k + 1) (xP1 z1) (yP1 z1) x1').toReal else 0
  let B : Bool → Bool → ℝ := fun y1' xk' ↦
    (binarySymmetricChannel delayDelta delayDelta_nonneg delayDelta_le_one xk' y1').toReal
  let C : Bool → ℝ := fun xk' ↦ ∑ z1 : Fin (k + 1) → Bool × Bool × Bool,
    if yP1 z1 = yPrev1 ∧ (z1 r0').1 = xk' then (P1 z1).toReal else 0
  let m : ℝ := (P.map (yPref r1) yPrev1).toReal
  have hB_sum : B true xk + B false xk = 1 := by
    dsimp only [B]; simpa only [Fintype.sum_bool] using PMF.sum_toReal_eq_one
      (binarySymmetricChannel delayDelta delayDelta_nonneg delayDelta_le_one xk)
  have hA_sum : A true xk + A false xk = C xk := by
    rw [← Fintype.sum_bool (fun x1' ↦ A x1' xk)]
    dsimp only [A, C]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z1 _ ↦ ?_
    split_ifs
    · rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    · simp
  have hν_real : ∀ (E : Set (Fin N → Bool × Bool × Bool)) (g : Bool → Bool → Bool → ℝ),
      (∀ z, (if z ∈ E then (1 : ℝ) else 0) = g (U z) (V z) (W z)) →
      ν.real E = (∑ xk' : Bool, ∑ x1' : Bool, ∑ y1' : Bool,
        A x1' xk' * B y1' xk' * g x1' y1' xk') / m := fun E g hg ↦ by
    rw [Measure.real, PMF.toMeasure_apply_fintype _ E]
    have hts : (∑ z : Fin N → Bool × Bool × Bool,
          E.indicator (P.fiberCond (yPref r1) yPrev1 h1) z) =
        (∑ z : Fin N → Bool × Bool × Bool,
          if z ∈ E ∧ yPref r1 z = yPrev1 then P z else 0) * (P.map (yPref r1) yPrev1)⁻¹ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [Set.indicator_apply]
      by_cases hE : z ∈ E <;> by_cases hy : yPref r1 z = yPrev1 <;>
        simp [hE, hy, PMF.fiberCond_apply]
    rw [hts, ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv]; congr 1
    rw [ENNReal.toReal_sum fun z _ ↦ by split_ifs <;> simp [P.apply_ne_top]]
    let φ : (Fin (k + 2) → Bool × Bool × Bool) → ℝ := fun w ↦
      if (fun i : Fin (k + 1) ↦ (w i.castSucc).2.2) = yPrev1 then
        g (w (Fin.last (k + 1))).1 (w (Fin.last (k + 1))).2.2 (w r0'.castSucc).1 else 0
    have hpush : (∑ z : Fin N → Bool × Bool × Bool,
        (if z ∈ E ∧ yPref r1 z = yPrev1 then P z else 0).toReal) =
        ∑ w : Fin (k + 2) → Bool × Bool × Bool, (P2 w).toReal * φ w := by
      rw [← hP2, ← sum_mul_toReal_eq_sum_map P (takePrefix (k + 2) hk2) φ]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hpr : (fun i : Fin (k + 1) ↦ (takePrefix (k + 2) hk2 z i.castSucc).2.2) = yPrev1 ↔
          yPref r1 z = yPrev1 := by simp [yPref, takePrefix_def, r1]
      have hg' : g (takePrefix (k + 2) hk2 z (Fin.last (k + 1))).1
          (takePrefix (k + 2) hk2 z (Fin.last (k + 1))).2.2
          (takePrefix (k + 2) hk2 z r0'.castSucc).1 = g (U z) (V z) (W z) := by
        simp [U, V, W, r0, r0', r1, takePrefix_apply]
      dsimp only [φ]; rw [hg', ← hg z]; simp only [hpr]
      by_cases hE : z ∈ E <;> by_cases hy : yPref r1 z = yPrev1 <;> simp [hE, hy]
    rw [hpush]; dsimp only [P2]; rw [feasibleJointPMF_succ, sum_toReal_bind]
    have hstep : ∀ z1 : Fin (k + 1) → Bool × Bool × Bool,
        (∑ w : Fin (k + 2) → Bool × Bool × Bool,
          (((input (k + 1) (fun i ↦ (z1 i).1) (fun i ↦ (z1 i).2.2)).bind fun x1' ↦
            (delayStateKernel (k + 1) (fun i ↦ (z1 i).2.1) (fun i ↦ (z1 i).1)).bind fun s1' ↦
              (delayChannel s1' x1').map fun y1' ↦ Fin.snoc z1 (x1', s1', y1')) w).toReal *
            φ w) =
        ∑ x1' : Bool, (input (k + 1) (xP1 z1) (yP1 z1) x1').toReal *
          ∑ y1' : Bool, B y1' (z1 r0').1 *
            (if yP1 z1 = yPrev1 then g x1' y1' (z1 r0').1 else 0) := fun z1 ↦ by
      rw [sum_toReal_bind]; refine Finset.sum_congr rfl fun x1' _ ↦ ?_
      rw [sum_toReal_bind, delayStateKernel_succ, sum_toReal_pure, ← sum_mul_toReal_eq_sum_map]
      congr 1; refine Finset.sum_congr rfl fun y1' _ ↦ ?_
      dsimp only [φ, B, xP1, yP1]; simp_rw [Fin.snoc_castSucc, Fin.snoc_last]; rw [delayChannel_def]
    simp_rw [hstep]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (k + 1) → Bool × Bool × Bool))
      (fun z1 ↦ (z1 r0').1)]
    refine Finset.sum_congr rfl fun xk' _ ↦ ?_; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x1' _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y1' _ ↦ ?_; rw [Finset.sum_filter]
    dsimp only [A]; simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z1 _ ↦ ?_
    by_cases hy : yP1 z1 = yPrev1 <;> by_cases hxk : (z1 r0').1 = xk' <;> simp [hy, hxk]; ring
  have h123 : ν.real (U ⁻¹' {x1} ∩ (V ⁻¹' {y1} ∩ W ⁻¹' {xk})) = A x1 xk * B y1 xk / m := by
    rw [hν_real _ (fun a b c ↦ (if a = x1 then 1 else 0) *
        (if b = y1 then 1 else 0) * (if c = xk then 1 else 0))
      (fun z ↦ by by_cases ha : U z = x1 <;> by_cases hb : V z = y1 <;>
        by_cases hc : W z = xk <;> simp [ha, hb, hc])]; simp
  have hW : ν.real (W ⁻¹' {xk}) = C xk / m := by
    rw [hν_real _ (fun _ _ c ↦ if c = xk then 1 else 0)
      (fun z ↦ by by_cases hc : W z = xk <;> simp [hc])]
    congr 1; rw [Finset.sum_eq_single xk (fun c _ hc ↦ by simp [hc]) (by simp)]
    simp only [↓reduceIte, mul_one, Fintype.sum_bool]
    linear_combination (B true xk + B false xk) * hA_sum + C xk * hB_sum
  have hUW : ν.real (U ⁻¹' {x1} ∩ W ⁻¹' {xk}) = A x1 xk / m := by
    rw [hν_real _ (fun a _ c ↦ (if a = x1 then 1 else 0) * (if c = xk then 1 else 0))
      (fun z ↦ by by_cases ha : U z = x1 <;> by_cases hc : W z = xk <;> simp [ha, hc])]
    congr 1; rw [Finset.sum_eq_single xk (fun c _ hc ↦ by simp [hc]) (by simp),
      Finset.sum_eq_single x1 (fun a _ ha ↦ by simp [ha]) (by simp)]
    simp only [↓reduceIte, mul_one, Fintype.sum_bool]; linear_combination A x1 xk * hB_sum
  have hVW : ν.real (V ⁻¹' {y1} ∩ W ⁻¹' {xk}) = C xk * B y1 xk / m := by
    rw [hν_real _ (fun _ b c ↦ (if b = y1 then 1 else 0) * (if c = xk then 1 else 0))
      (fun z ↦ by by_cases hb : V z = y1 <;> by_cases hc : W z = xk <;> simp [hb, hc])]
    congr 1; rw [Finset.sum_eq_single xk (fun c _ hc ↦ by simp [hc]) (by simp),
      Finset.sum_comm, Finset.sum_eq_single y1 (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp only [↓reduceIte, mul_one, Fintype.sum_bool]; linear_combination B y1 xk * hA_sum
  change ν.real (U ⁻¹' {x1} ∩ (V ⁻¹' {y1} ∩ W ⁻¹' {xk})) * ν.real (W ⁻¹' {xk}) =
    ν.real (U ⁻¹' {x1} ∩ W ⁻¹' {xk}) * ν.real (V ⁻¹' {y1} ∩ W ⁻¹' {xk})
  rw [h123, hW, hUW, hVW]; ring

private lemma condMutualInfoAtom_le_shannonEntropy_prev {N k : ℕ} (hk1 : k + 1 < N)
    (input : InputStrategy Bool Bool) (yPrev1 : Fin (k + 1) → Bool)
    (h1 : (feasibleJointPMF delayChannel delayStateKernel input N).map
      (yPref ⟨k + 1, hk1⟩) yPrev1 ≠ 0) :
    let _ : MeasurableSpace (Fin N → Bool × Bool × Bool) := ⊤
    condMutualInfoAtom (feasibleJointPMF delayChannel delayStateKernel input N)
        ⟨k + 1, hk1⟩ yPrev1 ≤
      shannonEntropyRVReal (fun z ↦ (z ⟨k, Nat.lt_of_succ_lt hk1⟩).1)
        ((feasibleJointPMF delayChannel delayStateKernel input N).fiberCond
          (yPref ⟨k + 1, hk1⟩) yPrev1 h1).toMeasure := by
  intro _
  let _ : MeasurableSingletonClass (Fin N → Bool × Bool × Bool) := ⟨fun _ ↦ trivial⟩
  let P := feasibleJointPMF delayChannel delayStateKernel input N
  let r0 : Fin N := ⟨k, Nat.lt_of_succ_lt hk1⟩
  let r1 : Fin N := ⟨k + 1, hk1⟩
  let ν := (P.fiberCond (yPref r1) yPrev1 h1).toMeasure
  let X1 : (Fin N → Bool × Bool × Bool) → Bool := fun z ↦ (z r1).1
  let Y1 : (Fin N → Bool × Bool × Bool) → Bool := fun z ↦ (z r1).2.2
  let X0 : (Fin N → Bool × Bool × Bool) → Bool := fun z ↦ (z r0).1
  have hm1 : Measurable X1 := fun _ _ ↦ trivial
  have hmY : Measurable Y1 := fun _ _ ↦ trivial
  have hm0 : Measurable X0 := fun _ _ ↦ trivial
  have hdp : (mutualInfoRV X1 Y1 ν).toReal ≤ (mutualInfoRV (fun z ↦ (X1 z, X0 z)) Y1 ν).toReal :=
    ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype _ _ _) (mutualInfoRV_comp_le
      (hm1.aemeasurable.prodMk hm0.aemeasurable) hmY.aemeasurable measurable_fst measurable_id)
  have hdrop : condEntropyRVReal Y1 (fun z ↦ (X1 z, X0 z)) ν = condEntropyRVReal Y1 X0 ν := by
    linarith [condMutualInfoRVReal_delayChannel_eq_zero hk1 input yPrev1 h1,
      condMutualInfoRVReal_comm (P := ν) hm1.aemeasurable hmY.aemeasurable hm0.aemeasurable,
      condMutualInfoRVReal_eq_cond_sub (P := ν) hmY.aemeasurable hm1.aemeasurable hm0.aemeasurable]
  have hchain : (mutualInfoRV (fun z ↦ (X1 z, X0 z)) Y1 ν).toReal =
      shannonEntropyRVReal X0 ν - condEntropyRVReal X0 Y1 ν := by
    rw [mutualInfoRV_comm (hm1.aemeasurable.prodMk hm0.aemeasurable) hmY.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hmY.aemeasurable
        (hm1.aemeasurable.prodMk hm0.aemeasurable), hdrop,
      ← toReal_mutualInfoRV_eq_sub_condEntropyRVReal hmY.aemeasurable hm0.aemeasurable,
      mutualInfoRV_comm hmY.aemeasurable hm0.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hm0.aemeasurable hmY.aemeasurable]
  rw [condMutualInfoAtom_eq_of_ne_zero P r1 yPrev1 h1]
  linarith [hdp, hchain, condEntropyRVReal_nonneg X0 Y1 ν]

private lemma aTerm_succ_le_bTerm {N k : ℕ} (hk1 : k + 1 < N)
    (input : InputStrategy Bool Bool) (T : (Fin N → Bool × Bool × Bool) → ℕ) :
    aTerm (feasibleJointPMF delayChannel delayStateKernel input N) T ⟨k + 1, hk1⟩ ≤
      bTerm (feasibleJointPMF delayChannel delayStateKernel input N) T
        ⟨k, Nat.lt_of_succ_lt hk1⟩ := by
  classical
  let _ : MeasurableSpace (Fin N → Bool × Bool × Bool) := ⊤
  let _ : MeasurableSingletonClass (Fin N → Bool × Bool × Bool) := ⟨fun _ ↦ trivial⟩
  let P := feasibleJointPMF delayChannel delayStateKernel input N
  let r0 : Fin N := ⟨k, Nat.lt_of_succ_lt hk1⟩
  let r1 : Fin N := ⟨k + 1, hk1⟩
  let g : (Fin (k + 1) → Bool) → ℝ := fun yp1 ↦ if activePref T r0 (Fin.init yp1) then
    if h1 : P.map (yPref r1) yp1 ≠ 0 then (P.map (yPref r1) yp1).toReal *
      shannonEntropyRVReal (fun z ↦ (z r0).1) (P.fiberCond (yPref r1) yp1 h1).toMeasure
    else 0 else 0
  have hb : bTerm P T r0 = ∑ yp1 : Fin (k + 1) → Bool, g yp1 := by
    rw [bTerm, ← Equiv.sum_comp (finSnocEquiv Bool k) g, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun yp0 _ ↦ ?_
    simp_rw [show ∀ yk : Bool, g (finSnocEquiv Bool k (yp0, yk)) =
        if activePref T r0 yp0 then if h1 : P.map (yPref r1) (Fin.snoc yp0 yk) ≠ 0 then
          (P.map (yPref r1) (Fin.snoc yp0 yk)).toReal * shannonEntropyRVReal (fun z ↦ (z r0).1)
            (P.fiberCond (yPref r1) (Fin.snoc yp0 yk) h1).toMeasure else 0
        else 0 from fun yk ↦ by simp [g, finSnocEquiv]]
    by_cases hact : activePref T r0 yp0
    · simp only [hact, ↓reduceIte]
      by_cases h0 : P.map (yPref r0) yp0 = 0
      · have hall0 : ∀ yk : Bool, P.map (yPref r1) (Fin.snoc yp0 yk) = 0 := fun yk ↦ by
          rw [PMF.map_apply, tsum_fintype]; refine Finset.sum_eq_zero fun z _ ↦ ?_
          split_ifs with hz
          · have hpre : yp0 = yPref r0 z := ((yPref_snoc_eq_iff hk1 yp0 yk z).1 hz).1
            have hzle : P z ≤ P.map (yPref r0) yp0 := by
              rw [PMF.map_apply, tsum_fintype]
              exact le_trans (by simp [hpre])
                (Finset.single_le_sum (fun z' _ ↦ by split_ifs <;> simp) (Finset.mem_univ z))
            exact le_zero_iff.mp (hzle.trans_eq h0)
          · rfl
        simp [h0, hall0]
      · simp only [h0, ne_eq, not_false_eq_true, ↓reduceDIte]
        exact condEntropyRVReal_fiber_split hk1 P yp0 h0
    · simp [hact]
  rw [aTerm, hb]; refine Finset.sum_le_sum fun yp1 _ ↦ ?_
  by_cases hact1 : activePref T ⟨k + 1, hk1⟩ yp1
  · have hact0 : activePref T r0 (Fin.init yp1) :=
      activePref_init (Nat.lt_of_succ_lt hk1) hk1 yp1 hact1
    dsimp only [g]; simp only [hact1, hact0, ↓reduceIte]
    by_cases h1 : P.map (yPref r1) yp1 = 0
    · simp [P, r1, h1]
    · simp only [P, r1, h1, ne_eq, not_false_eq_true, ↓reduceDIte]
      exact mul_le_mul_of_nonneg_left
        (condMutualInfoAtom_le_shannonEntropy_prev hk1 input yp1 h1) ENNReal.toReal_nonneg
  · dsimp only [g]; simp only [hact1, ↓reduceIte]
    split_ifs
    · exact mul_nonneg ENNReal.toReal_nonneg
        (by rw [shannonEntropyRVReal_def]; exact shannonEntropyReal_nonneg _)
    · exact le_rfl
    · exact le_rfl

/-- For every `N`, causal input strategy `input`, and causal stopping time `T` on
`delayChannel` and `delayStateKernel`, the paper's stopped directed mutual information satisfies
`paperStoppedDirectedMI P T ≤ (Real.log 2 / 2) * E[T]`. -/
theorem paperStoppedDirectedMI_delayChannel_le {N : ℕ}
    (input : InputStrategy Bool Bool) {T : (Fin N → Bool × Bool × Bool) → ℕ}
    (hT : IsCausalStopTime N T) :
    paperStoppedDirectedMI (feasibleJointPMF delayChannel delayStateKernel input N) T ≤
      (Real.log 2 / 2) *
        ∑ z : Fin N → Bool × Bool × Bool,
          (feasibleJointPMF delayChannel delayStateKernel input N z).toReal * (T z : ℝ) := by
  let P := feasibleJointPMF delayChannel delayStateKernel input N
  rw [paperStoppedDirectedMI_eq_sum_aTerm P hT, expectedStopTime_eq_sum_pTerm P hT]
  have hsum_ab : ∑ r : Fin N, aTerm P T r ≤ ∑ r : Fin N, bTerm P T r := by
    cases N with
    | zero => simp
    | succ n =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, aTerm_zero_eq_zero input T, zero_add]
      have hmid : (∑ k : Fin n, aTerm P T k.succ) ≤ ∑ k : Fin n, bTerm P T k.castSucc :=
        Finset.sum_le_sum fun k _ ↦ aTerm_succ_le_bTerm k.succ.2 input T
      linarith [bTerm_nonneg P T (Fin.last n)]
  have hsum_ap : ∑ r : Fin N, (aTerm P T r + bTerm P T r) ≤
      (∑ r : Fin N, pTerm P T r) * Real.log 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun r _ ↦ aTerm_add_bTerm_le P T r
  rw [Finset.sum_add_distrib] at hsum_ap; linarith

/-- Normalized version of `paperStoppedDirectedMI_delayChannel_le`: whenever `0 < E[T]`,
`paperStoppedDirectedMI P T / E[T] ≤ Real.log 2 / 2`. -/
theorem delayChannel_paperStoppedDirectedMI_div_le {N : ℕ}
    (input : InputStrategy Bool Bool) {T : (Fin N → Bool × Bool × Bool) → ℕ}
    (hT : IsCausalStopTime N T)
    (hET : 0 < ∑ z : Fin N → Bool × Bool × Bool,
      (feasibleJointPMF delayChannel delayStateKernel input N z).toReal * (T z : ℝ)) :
    paperStoppedDirectedMI (feasibleJointPMF delayChannel delayStateKernel input N) T /
        (∑ z : Fin N → Bool × Bool × Bool,
          (feasibleJointPMF delayChannel delayStateKernel input N z).toReal * (T z : ℝ)) ≤
      Real.log 2 / 2 :=
  (div_le_iff₀ hET).mpr (paperStoppedDirectedMI_delayChannel_le input hT)

end StoppedDirectedMIBound

end Papers.arxiv_2202_09933

end
