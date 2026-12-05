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

public import Papers.arxiv_2202_09933.SoundLemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bounded Log-Entropy Steps (`arXiv:2202.09933v1`, Remark 1)

Formalization of Remark 1 (`rem: H_t+1 - H_tis bounded`, `main_arxiv.tex:306-311`):
for a channel with everywhere-positive transition probabilities, the step change
`|\log H_r - \log H_{r-1}|` along any positive-probability path is uniformly bounded by the
maximum channel log-likelihood ratio `channelLogRatioMax Q`.

## Main declarations

- `channelLogRatioMax`, `channelLogRatioMax_def`, `channelLogRatioMax_nonneg`: maximum channel
  log-likelihood ratio $\eta$.
- `abs_log_condMsgEntropy_sub_le`: uniform step bound
  $|\log H_r - \log H_{r-1}| \le \eta$ along positive-probability trajectories.

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the refuted claims of `arXiv:2202.09933v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### Bounded log-entropy steps (`rem: H_t+1 - H_tis bounded`, `main_arxiv.tex:306-311`) -/

section BoundedLogStep

private lemma condPMF_comp_equiv_step {Ω α β γ : Type*} [Fintype α] [Nonempty α]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) (e : β ≃ γ) (b : β) :
    condPMF P U (e ∘ V) (e b) = condPMF P U V b := by
  classical
  have hmap : P.map (e ∘ V) (e b) = P.map V b := by
    rw [PMF.map_apply, PMF.map_apply]
    exact tsum_congr fun ω ↦ by simp [e.apply_eq_iff_eq]
  by_cases h0 : P.map V b = 0
  · have h0' : P.map (e ∘ V) (e b) = 0 := hmap.trans h0
    rw [condPMF_of_eq_zero P U (e ∘ V) h0', condPMF_of_eq_zero P U V h0]
  · have h0' : P.map (e ∘ V) (e b) ≠ 0 := fun h ↦ h0 (hmap.symm.trans h)
    ext a
    rw [condPMF_apply_of_ne_zero P U (e ∘ V) h0' a,
      condPMF_apply_of_ne_zero P U V h0 a, hmap]
    congr 1
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hU : a = U ω <;> by_cases hV : b = V ω
    · simp [hU, hV]
    · have hV' : e b ≠ e (V ω) := fun he ↦ hV (e.injective he)
      simp [hU, hV, hV']
    · simp [hU]
    · simp [hU]

/-- Maximum channel log-likelihood ratio
$\eta \deq \max \log \frac{Q(y \mid x_1, s_1)}{Q(y \mid x_2, s_2)}$
(`rem: H_t+1 - H_tis bounded`, `main_arxiv.tex:309`). -/
def channelLogRatioMax {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty Y] [Nonempty S] (Q : S → DiscreteChannel X Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : (S × X) × (S × X) × Y ↦
    Real.log ((Q p.1.1 p.1.2 p.2.2).toReal / (Q p.2.1.1 p.2.1.2 p.2.2).toReal)

/-- Definitional unfolding of `channelLogRatioMax`. -/
lemma channelLogRatioMax_def {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty Y] [Nonempty S] (Q : S → DiscreteChannel X Y) :
    channelLogRatioMax Q =
      Finset.univ.sup' Finset.univ_nonempty fun p : (S × X) × (S × X) × Y ↦
        Real.log ((Q p.1.1 p.1.2 p.2.2).toReal / (Q p.2.1.1 p.2.1.2 p.2.2).toReal) := by rfl

/-- `0 ≤ channelLogRatioMax Q`. -/
lemma channelLogRatioMax_nonneg {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty Y] [Nonempty S] (Q : S → DiscreteChannel X Y) :
    0 ≤ channelLogRatioMax Q := by
  let s₀ := Classical.arbitrary S
  let x₀ := Classical.arbitrary X
  let y₀ := Classical.arbitrary Y
  have hle := Finset.le_sup'
    (fun p : (S × X) × (S × X) × Y ↦
      Real.log ((Q p.1.1 p.1.2 p.2.2).toReal / (Q p.2.1.1 p.2.1.2 p.2.2).toReal))
    (Finset.mem_univ ((s₀, x₀), (s₀, x₀), y₀))
  have h0 : Real.log ((Q s₀ x₀ y₀).toReal / (Q s₀ x₀ y₀).toReal) = 0 := by
    by_cases h : (Q s₀ x₀ y₀).toReal = 0 <;> simp [h]
  exact h0 ▸ hle

private lemma le_channelLogRatioMax {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty Y] [Nonempty S] (Q : S → DiscreteChannel X Y)
    (s₁ s₂ : S) (x₁ x₂ : X) (y : Y) :
    Real.log ((Q s₁ x₁ y).toReal / (Q s₂ x₂ y).toReal) ≤ channelLogRatioMax Q :=
  Finset.le_sup'
    (fun p : (S × X) × (S × X) × Y ↦
      Real.log ((Q p.1.1 p.1.2 p.2.2).toReal / (Q p.2.1.1 p.2.1.2 p.2.2).toReal))
    (Finset.mem_univ ((s₁, x₁), (s₂, x₂), y))

private lemma abs_log_shannonEntropy_expFamily_le {ι : Type*} (s₀ : Finset ι)
    {μ a : ι → ℝ} {η : ℝ} (hμ_pos : ∀ w ∈ s₀, 0 < μ w) (hμ_lt : ∀ w ∈ s₀, μ w < 1)
    (hμ_sum : ∑ w ∈ s₀, μ w = 1) (ha : ∀ u ∈ s₀, ∀ v ∈ s₀, |a u - a v| ≤ η) :
    |Real.log (∑ w ∈ s₀, Real.negMulLog (μ w * Real.exp (a w) /
        ∑ v ∈ s₀, μ v * Real.exp (a v))) -
      Real.log (∑ w ∈ s₀, Real.negMulLog (μ w))| ≤ η := by
  classical
  let u : ι → ℝ → ℝ := fun w t ↦ μ w * Real.exp (t * a w)
  let Z : ℝ → ℝ := fun t ↦ ∑ w ∈ s₀, u w t
  let p : ι → ℝ → ℝ := fun w t ↦ u w t / Z t
  let H : ℝ → ℝ := fun t ↦ ∑ w ∈ s₀, Real.negMulLog (p w t)
  have hu_pos : ∀ w ∈ s₀, ∀ t : ℝ, 0 < u w t := fun w hw t ↦
    mul_pos (hμ_pos w hw) (Real.exp_pos _)
  have hs₀_ne : s₀.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hμ_sum
    exact zero_ne_one hμ_sum
  have hs₀_two : ∀ w ∈ s₀, ∃ v ∈ s₀, v ≠ w := fun w hw ↦ by
    by_contra hnone
    push Not at hnone
    have hsub : s₀ = {w} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hw, hnone⟩
    rw [hsub, Finset.sum_singleton] at hμ_sum
    exact (hμ_lt w hw).ne hμ_sum
  have hZ_pos : ∀ t : ℝ, 0 < Z t := fun t ↦ by
    obtain ⟨w₀, hw₀⟩ := hs₀_ne
    exact Finset.sum_pos' (fun w hw ↦ (hu_pos w hw t).le) ⟨w₀, hw₀, hu_pos w₀ hw₀ t⟩
  have hp_pos : ∀ w ∈ s₀, ∀ t : ℝ, 0 < p w t := fun w hw t ↦
    div_pos (hu_pos w hw t) (hZ_pos t)
  have hp_lt_one : ∀ w ∈ s₀, ∀ t : ℝ, p w t < 1 := fun w hw t ↦ by
    obtain ⟨v, hv, hvw⟩ := hs₀_two w hw
    have hlt : u w t < Z t := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := {w, v}) (t := s₀)
        (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hw
          · rw [Finset.mem_singleton.mp hx']; exact hv)
        (fun x hx _ ↦ (hu_pos x hx t).le)
      rw [Finset.sum_pair hvw.symm] at hsub
      linarith [hu_pos v hv t]
    exact (div_lt_one (hZ_pos t)).mpr hlt
  have hp_sum : ∀ t : ℝ, ∑ w ∈ s₀, p w t = 1 := fun t ↦ by
    dsimp [p, Z]; rw [← Finset.sum_div, div_self (hZ_pos t).ne']
  have hH_pos : ∀ t : ℝ, 0 < H t := fun t ↦ by
    obtain ⟨w₀, hw₀⟩ := hs₀_ne
    have hterm_nn : ∀ w ∈ s₀, 0 ≤ Real.negMulLog (p w t) := fun w hw ↦
      Real.negMulLog_nonneg (hp_pos w hw t).le (hp_lt_one w hw t).le
    have hterm_pos : 0 < Real.negMulLog (p w₀ t) := by
      rw [Real.negMulLog_def]
      dsimp only
      rw [neg_mul, ← mul_neg]
      exact mul_pos (hp_pos w₀ hw₀ t)
        (neg_pos.mpr (Real.log_neg (hp_pos w₀ hw₀ t) (hp_lt_one w₀ hw₀ t)))
    exact Finset.sum_pos' hterm_nn ⟨w₀, hw₀, hterm_pos⟩
  let Z' : ℝ → ℝ := fun t ↦ ∑ w ∈ s₀, a w * u w t
  let E : ℝ → ℝ := fun t ↦ ∑ w ∈ s₀, p w t * a w
  let p' : ι → ℝ → ℝ := fun w t ↦ p w t * (a w - E t)
  let H' : ℝ → ℝ := fun t ↦ ∑ w ∈ s₀, (-Real.log (p w t)) * p' w t
  have hu_deriv : ∀ w ∈ s₀, ∀ t : ℝ, HasDerivAt (u w) (a w * u w t) t := fun w _ t ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * a w) (a w) t := by
      simpa using (hasDerivAt_id t).mul_const (a w)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x * a w)) (Real.exp (t * a w) * a w) t :=
      hlin.exp
    simpa [u, mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul (μ w)
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (Z' t) t := fun t ↦
    HasDerivAt.fun_sum fun w hw ↦ hu_deriv w hw t
  have hp_deriv : ∀ w ∈ s₀, ∀ t : ℝ, HasDerivAt (p w) (p' w t) t := fun w hw t ↦ by
    have hdiv := (hu_deriv w hw t).div (hZ_deriv t) (hZ_pos t).ne'
    have heq : (a w * u w t * Z t - u w t * Z' t) / Z t ^ 2 = p' w t := by
      have hZE : Z' t / Z t = E t := by
        dsimp [Z', E, p]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        ring
      have hZne := (hZ_pos t).ne'
      dsimp [p']
      rw [← hZE]
      dsimp [p]
      field_simp
    exact heq ▸ hdiv
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (H' t) t := fun t ↦ by
    have hterm : ∀ w ∈ s₀,
        HasDerivAt (fun x ↦ Real.negMulLog (p w x)) ((-Real.log (p w t) - 1) * p' w t) t := by
      intro w hw
      have hlog := (Real.hasDerivAt_log (hp_pos w hw t).ne').comp t (hp_deriv w hw t)
      have hmul := (hp_deriv w hw t).mul hlog
      have hneg := hmul.neg
      have heq : -(p' w t * Real.log (p w t) + p w t * ((p w t)⁻¹ * p' w t)) =
          (-Real.log (p w t) - 1) * p' w t := by
        have hpne := (hp_pos w hw t).ne'
        field_simp
        ring
      have hfn : (fun x ↦ Real.negMulLog (p w x)) = fun x ↦ -(p w x * Real.log (p w x)) := by
        funext x; rw [Real.negMulLog_def]; ring
      rw [hfn]
      exact heq ▸ hneg
    have hsum := HasDerivAt.fun_sum hterm
    have hsum_p' : ∑ w ∈ s₀, p' w t = 0 := by
      dsimp [p']
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum t, one_mul]
      change E t - E t = 0
      ring
    have hH'_eq : (∑ w ∈ s₀, (-Real.log (p w t) - 1) * p' w t) = H' t := by
      calc
        ∑ w ∈ s₀, (-Real.log (p w t) - 1) * p' w t
            = ∑ w ∈ s₀, ((-Real.log (p w t)) * p' w t - p' w t) := by
          refine Finset.sum_congr rfl fun w _ ↦ by ring
        _ = H' t - ∑ w ∈ s₀, p' w t :=
          Finset.sum_sub_distrib (f := fun w ↦ (-Real.log (p w t)) * p' w t) (g := fun w ↦ p' w t)
        _ = H' t := by rw [hsum_p', sub_zero]
    exact hH'_eq ▸ hsum
  let L : ℝ → ℝ := fun t ↦ Real.log (H t)
  let L' : ℝ → ℝ := fun t ↦ H' t / H t
  have hL_deriv : ∀ t : ℝ, HasDerivAt L (L' t) t := fun t ↦ by
    have hlog := (hH_deriv t).log (hH_pos t).ne'
    simpa [L, L'] using hlog
  have hL'_bound : ∀ t : ℝ, |L' t| ≤ η := fun t ↦ by
    have hdiff : ∀ w ∈ s₀, |a w - E t| ≤ η := fun w hw ↦ by
      have hid : a w - E t = ∑ v ∈ s₀, p v t * (a w - a v) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum t, one_mul]
        rfl
      rw [hid]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ v ∈ s₀, |p v t * (a w - a v)|
            = ∑ v ∈ s₀, p v t * |a w - a v| := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [abs_mul, abs_of_pos (hp_pos v hv t)]
        _ ≤ ∑ v ∈ s₀, p v t * η :=
          Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (ha w hw v hv) (hp_pos v hv t).le
        _ = η := by rw [← Finset.sum_mul, hp_sum t, one_mul]
    have hH'_bound : |H' t| ≤ η * H t := by
      dsimp [H', p']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ w ∈ s₀, |(-Real.log (p w t)) * (p w t * (a w - E t))|
            = ∑ w ∈ s₀, Real.negMulLog (p w t) * |a w - E t| := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hneg : 0 ≤ -Real.log (p w t) :=
            neg_nonneg.mpr (Real.log_nonpos (hp_pos w hw t).le (hp_lt_one w hw t).le)
          rw [abs_mul, abs_mul, abs_of_nonneg hneg, abs_of_pos (hp_pos w hw t), Real.negMulLog_def]
          ring
        _ ≤ ∑ w ∈ s₀, Real.negMulLog (p w t) * η :=
          Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left (hdiff w hw)
            (Real.negMulLog_nonneg (hp_pos w hw t).le (hp_lt_one w hw t).le)
        _ = η * H t := by rw [← Finset.sum_mul]; ring
    dsimp [L']
    rw [abs_div, abs_of_pos (hH_pos t)]
    exact (div_le_iff₀ (hH_pos t)).mpr hH'_bound
  obtain ⟨c, _, hc_slope⟩ := exists_hasDerivAt_eq_slope L L' zero_lt_one
    (fun x _ ↦ (hL_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hL_deriv x)
  have hL10 : |L 1 - L 0| ≤ η := by
    have heq : L' c = L 1 - L 0 := by simpa using hc_slope
    rw [← heq]
    exact hL'_bound c
  have hL0 : L 0 = Real.log (∑ w ∈ s₀, Real.negMulLog (μ w)) := by
    have hZ0 : Z 0 = 1 := by simp [Z, u, hμ_sum]
    simp [L, H, p, u, hZ0]
  have hL1 : L 1 = Real.log (∑ w ∈ s₀,
      Real.negMulLog (μ w * Real.exp (a w) / ∑ v ∈ s₀, μ v * Real.exp (a v))) := by
    simp [L, H, p, Z, u]
  rwa [← hL0, ← hL1]

/-- **Remark 1** (`rem: H_t+1 - H_tis bounded`, `main_arxiv.tex:306-311`): if all channel
transition probabilities are strictly positive, then along any positive-probability path `ω`,
`|Real.log (H_r ω) - Real.log (H_{r-1} ω)| ≤ channelLogRatioMax Q`. -/
theorem abs_log_condMsgEntropy_sub_le {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty Y] [Nonempty S] {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (hQ_pos : ∀ s x y, 0 < Q s x y)
    (stateKernel : StateKernel X S) (vlc : VLC X Y M N)
    {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    {ω : Fin M × (Fin N → X × S × Y)} (hω : vlcJointPMF Q stateKernel vlc ω ≠ 0) :
    |Real.log (condMsgEntropy Q stateKernel vlc r ω) -
      Real.log (condMsgEntropy Q stateKernel vlc (r - 1) ω)| ≤ channelLogRatioMax Q := by
  classical
  let k := r - 1
  have hkN : k < N := by omega
  have hr_eq : k + 1 = r := Nat.sub_add_cancel hr1
  let P := vlcJointPMF Q stateKernel vlc
  let yPrev : Fin k → Y := takePrefix k hkN.le (fun i ↦ (ω.2 i).2.2)
  let y_r : Y := (ω.2 ⟨k, hkN⟩).2.2
  let yPref_k : Fin M × (Fin N → X × S × Y) → Fin k → Y :=
    fun ω' ↦ takePrefix k hkN.le (fun i ↦ (ω'.2 i).2.2)
  let yPref_r : Fin M × (Fin N → X × S × Y) → Fin (min r N) → Y :=
    fun ω' ↦ takePrefix (min r N) (min_le_right r N) (fun i ↦ (ω'.2 i).2.2)
  let yPref_k_min : Fin M × (Fin N → X × S × Y) → Fin (min k N) → Y :=
    fun ω' ↦ takePrefix (min k N) (min_le_right k N) (fun i ↦ (ω'.2 i).2.2)
  let yObs_r : Fin M × (Fin N → X × S × Y) → Y × (Fin k → Y) :=
    fun ω' ↦ ((ω'.2 ⟨k, hkN⟩).2.2, yPref_k ω')
  let μ : PMF (Fin M) := condPMF P Prod.fst yPref_k yPrev
  let μ' : PMF (Fin M) := condPMF P Prod.fst yObs_r (y_r, yPrev)
  have hH_prev : condMsgEntropy Q stateKernel vlc (r - 1) ω = pmfShannonEntropyReal μ := by
    rw [condMsgEntropy_def]; dsimp only; congr 1
    have hk_min : min (r - 1) N = k := min_eq_left hkN.le
    let e_prev : (Fin (min (r - 1) N) → Y) ≃ (Fin k → Y) :=
      { toFun := fun f i ↦ f ⟨i.1, i.2.trans_eq hk_min.symm⟩
        invFun := fun f i ↦ f ⟨i.1, i.2.trans_eq hk_min⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have he_prev : e_prev ∘ yPref_k_min = yPref_k := by
      funext ω' i
      simp [e_prev, yPref_k, yPref_k_min, takePrefix_apply]
    have hcond := condPMF_comp_equiv_step P Prod.fst yPref_k_min e_prev (yPref_k_min ω)
    rw [he_prev, show e_prev (yPref_k_min ω) = yPref_k ω from congrFun he_prev ω] at hcond
    exact hcond.symm
  have hH_curr : condMsgEntropy Q stateKernel vlc r ω = pmfShannonEntropyReal μ' := by
    rw [condMsgEntropy_def]; dsimp only; congr 1
    have hr_min : min r N = k + 1 := (min_eq_left hrN).trans hr_eq.symm
    let e_curr : (Fin (min r N) → Y) ≃ Y × (Fin k → Y) :=
      { toFun := fun f ↦
          (f ⟨k, (Nat.lt_succ_self k).trans_eq hr_min.symm⟩,
            fun i ↦ f ⟨i.1, (Nat.lt_succ_of_lt i.2).trans_eq hr_min.symm⟩)
        invFun := fun p i ↦ if hi : i.1 < k then p.2 ⟨i.1, hi⟩ else p.1
        left_inv := fun f ↦ funext fun i ↦ by
          have hi_lt : i.1 < k + 1 := i.2.trans_eq hr_min
          by_cases hi : i.1 < k
          · simp [hi]
          · have h_eq : i = ⟨k, (Nat.lt_succ_self k).trans_eq hr_min.symm⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hi_lt) (not_lt.mp hi))
            rw [h_eq]
            simp
        right_inv := fun ⟨y, f⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by simp [i.2]) }
    have he_curr : e_curr ∘ yPref_r = yObs_r := by
      funext ω'; ext1
      · simp [e_curr, yPref_r, yObs_r, takePrefix_apply]
      · funext i
        simp [e_curr, yPref_r, yObs_r, yPref_k, takePrefix_apply]
    have hcond := condPMF_comp_equiv_step P Prod.fst yPref_r e_curr (yPref_r ω)
    rw [he_curr, show e_curr (yPref_r ω) = yObs_r ω from congrFun he_curr ω] at hcond
    exact hcond.symm
  rw [hH_prev, hH_curr]
  let A : Fin M → ℝ≥0∞ := fun w ↦ ∑ sPrev : Fin k → S,
    channelPathWeight Q stateKernel k
      (fun i ↦ (Fin.init (vlcPrefixEnc vlc w k hkN yPrev) i, sPrev i, yPrev i))
  let B : Fin M → ℝ≥0∞ := fun w ↦ effChannelAtom Q stateKernel k
    (Fin.init (vlcPrefixEnc vlc w k hkN yPrev)) yPrev
    (vlcPrefixEnc vlc w k hkN yPrev (Fin.last k)) y_r
  have hA_top : ∀ w, A w ≠ ⊤ := fun w ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
    ((channelPathWeight_le_one Q stateKernel k _).trans_lt ENNReal.one_lt_top).ne
  have hB_le_A : ∀ w, B w ≤ A w := fun w ↦ by
    dsimp [B, A]; rw [← sum_effChannelAtom]
    exact Finset.single_le_sum (f := fun y ↦ effChannelAtom Q stateKernel k
      (Fin.init (vlcPrefixEnc vlc w k hkN yPrev)) yPrev
      (vlcPrefixEnc vlc w k hkN yPrev (Fin.last k)) y) (fun _ _ ↦ zero_le) (Finset.mem_univ y_r)
  have hB_top : ∀ w, B w ≠ ⊤ := fun w ↦
    (lt_of_le_of_lt (hB_le_A w) (lt_top_iff_ne_top.mpr (hA_top w))).ne
  have hjoint_next : ∀ w : Fin M,
      P.map (fun ω' ↦ (ω'.1, yObs_r ω')) (w, (y_r, yPrev)) = (M : ℝ≥0∞)⁻¹ * B w := fun w ↦ by
    have hcomp : P.map (fun ω' ↦ (ω'.1, yObs_r ω')) (w, (y_r, yPrev)) =
        P.map (fun ω' ↦ ((ω'.2 ⟨k, hkN⟩).2.2, (ω'.1, yPref_k ω'))) (y_r, (w, yPrev)) := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω' ↦ ?_
      by_cases h : (w, (y_r, yPrev)) = (ω'.1, yObs_r ω')
      · rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
        simp [yObs_r, h1, h2a, h2b]
      · have h' : (y_r, (w, yPrev)) ≠ ((ω'.2 ⟨k, hkN⟩).2.2, (ω'.1, yPref_k ω')) := fun heq ↦
          h (Prod.ext (Prod.mk.inj (Prod.mk.inj heq).2).1
            (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).2))
        simp [h, h']
    rw [hcomp]
    exact vlcJointPMF_map_Y_W_YPrev_apply Q stateKernel vlc hkN w yPrev y_r
  have hjoint_prev : ∀ w : Fin M, P.map (fun ω' ↦ (ω'.1, yPref_k ω')) (w, yPrev) =
      (M : ℝ≥0∞)⁻¹ * A w := fun w ↦ by
    have hm := pmf_map_snd_eq_sum P (fun ω' ↦ (ω'.2 ⟨k, hkN⟩).2.2)
      (fun ω' ↦ (ω'.1, yPref_k ω')) (w, yPrev)
    have hswap : P.map (fun ω' ↦ (ω'.1, yPref_k ω')) (w, yPrev) =
        ∑ y : Y, P.map (fun ω' ↦ ((ω'.2 ⟨k, hkN⟩).2.2, (ω'.1, yPref_k ω'))) (y, (w, yPrev)) := hm
    have hsum_y : (∑ y : Y,
        P.map (fun ω' ↦ ((ω'.2 ⟨k, hkN⟩).2.2, (ω'.1, yPref_k ω'))) (y, (w, yPrev))) =
        ∑ y : Y, (M : ℝ≥0∞)⁻¹ * effChannelAtom Q stateKernel k
          (Fin.init (vlcPrefixEnc vlc w k hkN yPrev)) yPrev
          (vlcPrefixEnc vlc w k hkN yPrev (Fin.last k)) y :=
      Finset.sum_congr rfl fun y _ ↦
        vlcJointPMF_map_Y_W_YPrev_apply Q stateKernel vlc hkN w yPrev y
    rw [hswap, hsum_y, ← Finset.mul_sum, sum_effChannelAtom]
  have hVk := map_apply_ne_zero_of_ne_zero P yPref_k hω
  have hVr := map_apply_ne_zero_of_ne_zero P yObs_r hω
  have hμ_apply : ∀ w : Fin M, (μ w).toReal =
      ((M : ℝ≥0∞)⁻¹ * A w).toReal / (P.map yPref_k yPrev).toReal := fun w ↦ by
    rw [condPMF_apply_of_ne_zero P Prod.fst yPref_k hVk w, hjoint_prev w, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_mul_inv]
  have hμ'_apply : ∀ w : Fin M, (μ' w).toReal =
      ((M : ℝ≥0∞)⁻¹ * B w).toReal / (P.map yObs_r (y_r, yPrev)).toReal := fun w ↦ by
    rw [condPMF_apply_of_ne_zero P Prod.fst _ hVr w, hjoint_next w, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_mul_inv]
  let qMin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun sx : S × X ↦ (Q sx.1 sx.2 y_r).toReal
  let qMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun sx : S × X ↦ (Q sx.1 sx.2 y_r).toReal
  have hQ_toReal_pos : ∀ s x, 0 < (Q s x y_r).toReal := fun s x ↦
    ENNReal.toReal_pos (hQ_pos s x y_r).ne' ((Q s x).apply_ne_top y_r)
  have hqMin_pos : 0 < qMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun sx _ ↦
    hQ_toReal_pos sx.1 sx.2
  have hq_bounds : ∀ w : Fin M,
      qMin * (A w).toReal ≤ (B w).toReal ∧ (B w).toReal ≤ qMax * (A w).toReal := fun w ↦ by
    let xPrev := Fin.init (vlcPrefixEnc vlc w k hkN yPrev)
    let x_k := vlcPrefixEnc vlc w k hkN yPrev (Fin.last k)
    have hB_real : (B w).toReal = ∑ sPrev : Fin k → S,
        (channelPathWeight Q stateKernel k (fun i ↦ (xPrev i, sPrev i, yPrev i))).toReal *
          ∑ s : S, (stateKernel k sPrev xPrev s).toReal * (Q s x_k y_r).toReal := by
      dsimp [B, xPrev, x_k]; rw [effChannelAtom_def]
      rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.mul_ne_top (ENNReal.mul_ne_top
          ((channelPathWeight_le_one Q stateKernel k _).trans_lt ENNReal.one_lt_top).ne
          ((stateKernel k _ _).apply_ne_top _)) ((Q _ _).apply_ne_top _)]
      refine Finset.sum_congr rfl fun sPrev _ ↦ ?_
      rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.mul_ne_top
          ((channelPathWeight_le_one Q stateKernel k _).trans_lt ENNReal.one_lt_top).ne
          ((stateKernel k _ _).apply_ne_top _)) ((Q _ _).apply_ne_top _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, mul_assoc]
    have hA_real : (A w).toReal = ∑ sPrev : Fin k → S,
        (channelPathWeight Q stateKernel k (fun i ↦ (xPrev i, sPrev i, yPrev i))).toReal := by
      dsimp [A, xPrev]
      exact ENNReal.toReal_sum fun _ _ ↦
        ((channelPathWeight_le_one Q stateKernel k _).trans_lt ENNReal.one_lt_top).ne
    have hinner : ∀ sPrev : Fin k → S,
        qMin ≤ ∑ s : S, (stateKernel k sPrev xPrev s).toReal * (Q s x_k y_r).toReal ∧
          ∑ s : S, (stateKernel k sPrev xPrev s).toReal * (Q s x_k y_r).toReal ≤ qMax := by
      intro sPrev
      have hsum1 : ∑ s : S, (stateKernel k sPrev xPrev s).toReal = 1 :=
        (stateKernel k sPrev xPrev).sum_toReal_eq_one
      constructor
      · calc
          qMin = ∑ s : S, (stateKernel k sPrev xPrev s).toReal * qMin := by
            rw [← Finset.sum_mul, hsum1, one_mul]
          _ ≤ ∑ s : S, (stateKernel k sPrev xPrev s).toReal * (Q s x_k y_r).toReal :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
              (Finset.inf'_le (fun sx : S × X ↦ (Q sx.1 sx.2 y_r).toReal)
                (Finset.mem_univ (s, x_k)))
              ENNReal.toReal_nonneg
      · calc
          ∑ s : S, (stateKernel k sPrev xPrev s).toReal * (Q s x_k y_r).toReal
              ≤ ∑ s : S, (stateKernel k sPrev xPrev s).toReal * qMax :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun sx : S × X ↦ (Q sx.1 sx.2 y_r).toReal)
                (Finset.mem_univ (s, x_k)))
              ENNReal.toReal_nonneg
          _ = qMax := by rw [← Finset.sum_mul, hsum1, one_mul]
    rw [hB_real, hA_real, Finset.mul_sum, Finset.mul_sum]
    constructor
    · exact Finset.sum_le_sum fun sPrev _ ↦ by
        rw [mul_comm qMin]
        exact mul_le_mul_of_nonneg_left (hinner sPrev).1 ENNReal.toReal_nonneg
    · exact Finset.sum_le_sum fun sPrev _ ↦ by
        rw [mul_comm qMax]
        exact mul_le_mul_of_nonneg_left (hinner sPrev).2 ENNReal.toReal_nonneg
  have hsupp_eq : ∀ w : Fin M, (μ w).toReal = 0 ↔ (μ' w).toReal = 0 := fun w ↦ by
    have hMk : ((M : ℝ≥0∞)⁻¹).toReal ≠ 0 := by simp [NeZero.ne M]
    have hVk_pos : 0 < (P.map yPref_k yPrev).toReal :=
      ENNReal.toReal_pos hVk ((P.map yPref_k).apply_ne_top yPrev)
    have hVr_pos : 0 < (P.map yObs_r (y_r, yPrev)).toReal :=
      ENNReal.toReal_pos hVr ((P.map _).apply_ne_top _)
    rw [hμ_apply w, hμ'_apply w, div_eq_zero_iff, div_eq_zero_iff,
      or_iff_left hVk_pos.ne', or_iff_left hVr_pos.ne', ENNReal.toReal_mul, ENNReal.toReal_mul,
      mul_eq_zero, mul_eq_zero, or_iff_right hMk, or_iff_right hMk]
    constructor <;> intro h
    · have hle := (hq_bounds w).2
      rw [h, mul_zero] at hle
      exact le_antisymm hle ENNReal.toReal_nonneg
    · have hle := (hq_bounds w).1
      rw [h] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hqMin_pos) ENNReal.toReal_nonneg
  have pmf_eq_pure_of_toReal_eq_one : ∀ (p : PMF (Fin M)) (w : Fin M),
      (p w).toReal = 1 → p = PMF.pure w := fun p w hp ↦ by
    have h1 : p w = 1 := (ENNReal.toReal_eq_one_iff (p w)).mp hp
    have hsupp : p.support = {w} := (PMF.apply_eq_one_iff p w).mp h1
    ext v
    by_cases hv : v = w
    · subst hv; simp [h1]
    · have hnot : v ∉ p.support := by rw [hsupp]; exact hv
      have hp0 : p v = 0 := by_contra fun hne ↦ hnot ((PMF.mem_support_iff p v).mpr hne)
      simp [hp0, hv]
  by_cases hex_one : ∃ w₀ : Fin M, (μ w₀).toReal = 1
  · obtain ⟨w₀, hw₀⟩ := hex_one
    have hμ_pure : μ = PMF.pure w₀ := pmf_eq_pure_of_toReal_eq_one μ w₀ hw₀
    have hμ'_pure : μ' = PMF.pure w₀ := by
      have h0 : ∀ w ≠ w₀, (μ' w).toReal = 0 := fun w hw ↦
        (hsupp_eq w).mp (by simp [hμ_pure, hw])
      have hsum := μ'.sum_toReal_eq_one
      rw [Finset.sum_eq_single w₀ (fun w _ hw ↦ h0 w hw) (fun h ↦ absurd (Finset.mem_univ w₀) h)]
        at hsum
      exact pmf_eq_pure_of_toReal_eq_one μ' w₀ hsum
    rw [hμ_pure, hμ'_pure, pmfShannonEntropyReal_pure, Real.log_zero, sub_self, abs_zero]
    exact channelLogRatioMax_nonneg Q
  · push Not at hex_one
    let s₀ : Finset (Fin M) := Finset.univ.filter fun w ↦ 0 < (μ w).toReal
    have hμ_pos : ∀ w ∈ s₀, 0 < (μ w).toReal := fun w hw ↦ (Finset.mem_filter.mp hw).2
    have hμ_lt : ∀ w ∈ s₀, (μ w).toReal < 1 := fun w _ ↦ lt_of_le_of_ne
      ((ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one w)).trans_eq ENNReal.toReal_one)
      (hex_one w)
    have hμ_sum : ∑ w ∈ s₀, (μ w).toReal = 1 := by
      rw [← μ.sum_toReal_eq_one]
      refine Finset.sum_subset (Finset.subset_univ s₀) fun w _ hws ↦ ?_
      have hnot : ¬ 0 < (μ w).toReal := fun hpos ↦
        hws (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpos⟩)
      exact le_antisymm (not_lt.mp hnot) ENNReal.toReal_nonneg
    let q : Fin M → ℝ := fun w ↦ (B w).toReal / (A w).toReal
    let a : Fin M → ℝ := fun w ↦ Real.log (q w)
    have hA_pos : ∀ w ∈ s₀, 0 < (A w).toReal := fun w hw ↦ by
      have hne : (μ w).toReal ≠ 0 := (hμ_pos w hw).ne'
      rw [hμ_apply w] at hne
      have hA0 : (A w).toReal ≠ 0 := fun h0 ↦ hne (by simp [h0])
      exact lt_of_le_of_ne ENNReal.toReal_nonneg hA0.symm
    have hq_pos : ∀ w ∈ s₀, 0 < q w := fun w hw ↦ by
      have hB0 : (B w).toReal ≠ 0 := fun h0 ↦ by
        have hμ'0 : (μ' w).toReal = 0 := by simp [hμ'_apply w, h0]
        exact (hμ_pos w hw).ne' ((hsupp_eq w).mpr hμ'0)
      exact div_pos (lt_of_le_of_ne ENNReal.toReal_nonneg hB0.symm) (hA_pos w hw)
    have hq_range : ∀ w ∈ s₀, qMin ≤ q w ∧ q w ≤ qMax := fun w hw ↦
      ⟨(le_div_iff₀ (hA_pos w hw)).mpr (hq_bounds w).1,
        (div_le_iff₀ (hA_pos w hw)).mpr (hq_bounds w).2⟩
    have ha_diff : ∀ u ∈ s₀, ∀ v ∈ s₀, |a u - a v| ≤ channelLogRatioMax Q := by
      intro u hu v hv
      obtain ⟨sx₁, hsx₁_mem, hsx₁_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun sx : S × X ↦ (Q sx.1 sx.2 y_r).toReal)
      obtain ⟨sx₂, hsx₂_mem, hsx₂_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun sx : S × X ↦ (Q sx.1 sx.2 y_r).toReal)
      have hqMax_eq : qMax = (Q sx₁.1 sx₁.2 y_r).toReal := hsx₁_eq
      have hqMin_eq : qMin = (Q sx₂.1 sx₂.2 y_r).toReal := hsx₂_eq
      have hratio : ∀ x₁ ∈ s₀, ∀ x₂ ∈ s₀, a x₁ - a x₂ ≤ channelLogRatioMax Q :=
          fun x₁ hx₁ x₂ hx₂ ↦ by
        dsimp [a]
        rw [← Real.log_div (hq_pos x₁ hx₁).ne' (hq_pos x₂ hx₂).ne']
        have hqMax_nn : 0 ≤ qMax :=
          hqMin_pos.le.trans ((hq_range x₁ hx₁).1.trans (hq_range x₁ hx₁).2)
        have hle : q x₁ / q x₂ ≤ qMax / qMin :=
          div_le_div₀ hqMax_nn (hq_range x₁ hx₁).2 hqMin_pos (hq_range x₂ hx₂).1
        refine (Real.log_le_log (div_pos (hq_pos x₁ hx₁) (hq_pos x₂ hx₂)) hle).trans ?_
        rw [hqMax_eq, hqMin_eq]
        exact le_channelLogRatioMax Q sx₁.1 sx₂.1 sx₁.2 sx₂.2 y_r
      exact abs_sub_le_iff.mpr ⟨hratio u hu v hv, hratio v hv u hu⟩
    have hEnt_prev : pmfShannonEntropyReal μ = ∑ w ∈ s₀, Real.negMulLog ((μ w).toReal) := by
      rw [pmfShannonEntropyReal_def]
      refine (Finset.sum_subset (Finset.subset_univ s₀) fun w _ hws ↦ ?_).symm
      have h0 : (μ w).toReal = 0 := le_antisymm
        (not_lt.mp fun hp ↦ hws (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hp⟩))
        ENNReal.toReal_nonneg
      simp [h0]
    have hμ'_eq : ∀ w ∈ s₀, (μ' w).toReal =
        (μ w).toReal * Real.exp (a w) / ∑ v ∈ s₀, (μ v).toReal * Real.exp (a v) := by
      intro w hw
      have h_exp : ∀ v ∈ s₀, (μ v).toReal * Real.exp (a v) =
          (((M : ℝ≥0∞)⁻¹ * B v).toReal) / (P.map yPref_k yPrev).toReal := fun v hv ↦ by
        rw [Real.exp_log (hq_pos v hv), hμ_apply v]
        dsimp [q]
        have hM_real : ((M : ℝ≥0∞)⁻¹).toReal = (M : ℝ)⁻¹ := by simp
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, hM_real]
        have hA_ne := (hA_pos v hv).ne'
        field_simp
      have hB0_out : ∀ v, v ∉ s₀ → (B v).toReal = 0 := fun v hv ↦ by
        have hμ0 : (μ v).toReal = 0 := le_antisymm
          (not_lt.mp fun hp ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩))
          ENNReal.toReal_nonneg
        have hμ'0 := (hsupp_eq v).mp hμ0
        have hVr_pos : 0 < (P.map yObs_r (y_r, yPrev)).toReal :=
          ENNReal.toReal_pos hVr ((P.map _).apply_ne_top _)
        have hMk : ((M : ℝ≥0∞)⁻¹).toReal ≠ 0 := by simp [NeZero.ne M]
        rw [hμ'_apply v, div_eq_zero_iff, or_iff_left hVr_pos.ne', ENNReal.toReal_mul, mul_eq_zero,
          or_iff_right hMk] at hμ'0
        exact hμ'0
      have hsum_B : (∑ v ∈ s₀, (μ v).toReal * Real.exp (a v)) =
          (P.map yObs_r (y_r, yPrev)).toReal / (P.map yPref_k yPrev).toReal := by
        have hs1 : ∑ v ∈ s₀, (((M : ℝ≥0∞)⁻¹ * B v).toReal) / (P.map yPref_k yPrev).toReal =
            ∑ v : Fin M, (((M : ℝ≥0∞)⁻¹ * B v).toReal) / (P.map yPref_k yPrev).toReal := by
          refine Finset.sum_subset (Finset.subset_univ s₀) fun v _ hv ↦ ?_
          simp [hB0_out v hv]
        rw [Finset.sum_congr rfl h_exp, hs1, ← Finset.sum_div]
        congr 1
        have hmarg : P.map yObs_r (y_r, yPrev) = ∑ v : Fin M, (M : ℝ≥0∞)⁻¹ * B v := by
          rw [pmf_map_snd_eq_sum P Prod.fst yObs_r (y_r, yPrev)]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← hjoint_next v]
        rw [hmarg, ENNReal.toReal_sum fun v _ ↦
          ENNReal.mul_ne_top (by simp [NeZero.ne M]) (hB_top v)]
      rw [h_exp w hw, hsum_B, hμ'_apply w]
      have hVk_pos : 0 < (P.map yPref_k yPrev).toReal :=
        ENNReal.toReal_pos hVk ((P.map yPref_k).apply_ne_top yPrev)
      field_simp [hVk_pos.ne']
    have hEnt_curr : pmfShannonEntropyReal μ' =
        ∑ w ∈ s₀, Real.negMulLog
          ((μ w).toReal * Real.exp (a w) / ∑ v ∈ s₀, (μ v).toReal * Real.exp (a v)) := by
      rw [pmfShannonEntropyReal_def]
      calc
        ∑ w : Fin M, Real.negMulLog (μ' w).toReal
            = ∑ w ∈ s₀, Real.negMulLog (μ' w).toReal := by
          refine (Finset.sum_subset (Finset.subset_univ s₀) fun w _ hws ↦ ?_).symm
          have hμ0 : (μ w).toReal = 0 := le_antisymm
            (not_lt.mp fun hp ↦ hws (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hp⟩))
            ENNReal.toReal_nonneg
          simp [(hsupp_eq w).mp hμ0]
        _ = _ := Finset.sum_congr rfl fun w hw ↦ by rw [hμ'_eq w hw]
    rw [hEnt_prev, hEnt_curr]
    exact abs_log_shannonEntropy_expFamily_le s₀ hμ_pos hμ_lt hμ_sum ha_diff

end BoundedLogStep

end Papers.arxiv_2202_09933

end
