module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Khmelnitsky, Serge Haddad, Lina Ye,
   Benoît Barbot, Benedikt Bollig, Martin Leucker, Daniel Neider, Rajarshi Roy, "Analyzing
   Robustness of Angluin's L* Algorithm in Presence of Noise", arXiv:2209.10315,
   https://arxiv.org/abs/2209.10315, DOI: https://doi.org/10.4204/EPTCS.370.6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.RE
public import Mathlib.Probability.Kernel.Irreducible
public import Papers.arxiv_2209_10315.Defs
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Papers.arxiv_2209_10315.NonRE
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.ClosedClass.Basic
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.Equilibrium
import TauCeti.Probability.MarkovChain.Invariant

/-!
# Noisy-Input Markov Chain Reduction, Theorem 2, and Product-Graph BSCC Characterization

Formalization of Theorem 2 (`theorem:deux`, `main.tex:916–953`) and the quadratic-time
product-graph BSCC characterization (`main.tex:957–960`) of Khmelnitsky et al.
(`arXiv:2209.10315`, Section 5):

- `noisyStepKernel`: the Markov transition kernel on states `Q` induced by perturbing a fixed
  letter `a ∈ α` under the noisy-input channel (`1 - p` on `a`, `p / (|α| - 1)` on `b ≠ a`).
- `noisyStepKernel_pow_apply_singleton`: exact identity equating `(κ ^ k) q {q'}` to the noisy-word
  probability of transitioning from `q` to `q'` when perturbing `a^k`.
- `exists_pos_tendsto_pow_period_mul_apply_singleton`: periodic finite irreducible Markov chain
  convergence `(κ ^ (m * n)) x {x} → α > 0`, proved via `TauCeti.Probability.MarkovChain` by
  restricting `κ ^ m` to the closed communicating class of `x` (where it is finite, irreducible,
  and aperiodic).
- `theorem_deux_countable` and `theorem_deux` (Theorem 2): if `|α| > 1`, `0 < p < 1`, and a finite
  DFA `A` is equal-length-distinguishing, then almost surely `L(A^{← p})` is not recursively
  enumerable.
- `prodDFA` and `equalLengthDistinguishing_iff_prodBSCC`: exact equivalence between
  `EqualLengthDistinguishing A` and reachability of a vertex `(q₁, q₂) ∈ F × Fᶜ` in a BSCC of the
  product graph `Q × Q` from `(q₀, q₀)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2209_10315

section NoisyMarkovKernel

variable {α Q : Type*}

/-- One-step transition `PMF Q` of the Markov chain `M` induced by DFA `A` when reading a noisy
copy of letter `a ∈ α` with error probability `p` (Section 5, proof of Theorem 2). -/
noncomputable def noisyStepPMF [Fintype α] (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : α) (q : Q) : PMF Q :=
  (noisyLetterPMF hα hp0 hp1 a).map (A.step q)

/-- Markov kernel `κ : Kernel Q Q` of the noisy-input DFA Markov chain (Section 5, proof of
Theorem 2). -/
noncomputable def noisyStepKernel [Fintype α] [Countable Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : α) : Kernel Q Q :=
  Kernel.ofPMF (noisyStepPMF hα A hp0 hp1 a)

/-- `noisyStepKernel` is a Markov kernel. -/
instance isMarkovKernel_noisyStepKernel [Fintype α] [Countable Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : α) :
    IsMarkovKernel (noisyStepKernel hα A hp0 hp1 a) := by
  unfold noisyStepKernel
  infer_instance

/-- One-step singleton transition probability of `noisyStepKernel`. -/
theorem noisyStepKernel_apply_singleton [Fintype α] [Countable Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : α) (q q' : Q) :
    noisyStepKernel hα A hp0 hp1 a q {q'} =
      ∑ b : α,
        let _ := Classical.decEq Q
        if q' = A.step q b then ENNReal.ofReal (noisyLetterProb p a b) else 0 := by
  classical
  unfold noisyStepKernel noisyStepPMF
  rw [Kernel.ofPMF_apply_singleton, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp

/-- Exact `k`-step transition probability of `noisyStepKernel` expressed as the sum of
`noisyWordProb` over length-`k` words taking `q` to `q'`. -/
theorem noisyStepKernel_pow_apply_singleton [Fintype α] [Finite Q]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : α) (k : ℕ) (q q' : Q) :
    (noisyStepKernel hα A hp0 hp1 a ^ k) q {q'} =
      ∑ f : Fin k → α,
        let _ := Classical.decEq Q
        if A.evalFrom q (List.ofFn f) = q' then
          ENNReal.ofReal (noisyWordProb p (List.replicate k a) (List.ofFn f))
        else 0 := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  induction k generalizing q with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' q (measurableSet_singleton q')]
    have huniq : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i
      exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    have hnil : List.ofFn (Fin.elim0 : Fin 0 → α) = [] := rfl
    have hrep : List.replicate 0 a = [] := rfl
    simp only [hnil, hrep, DFA.evalFrom_nil, noisyWordProb_nil, ENNReal.ofReal_one]
    by_cases hqq' : q = q'
    · subst hqq'; simp
    · simp [hqq']
  | succ k ih =>
    have hpow : (noisyStepKernel hα A hp0 hp1 a ^ (k + 1)) q {q'} =
        ∑' r : Q, (noisyStepKernel hα A hp0 hp1 a ^ 1) q {r} *
          (noisyStepKernel hα A hp0 hp1 a ^ k) r {q'} := by
      rw [add_comm k 1]
      exact Kernel.pow_add_apply_singleton _ 1 k q q'
    rw [hpow, tsum_fintype]
    simp_rw [pow_one, noisyStepKernel_apply_singleton, ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcollapse : ∀ b : α,
        (∑ r : Q,
          (if r = A.step q b then ENNReal.ofReal (noisyLetterProb p a b) else 0) *
            ∑ f : Fin k → α,
              if A.evalFrom r (List.ofFn f) = q' then
                ENNReal.ofReal (noisyWordProb p (List.replicate k a) (List.ofFn f))
              else 0) =
        ∑ f : Fin k → α,
          if A.evalFrom (A.step q b) (List.ofFn f) = q' then
            ENNReal.ofReal (noisyLetterProb p a b) *
              ENNReal.ofReal (noisyWordProb p (List.replicate k a) (List.ofFn f))
          else 0 := by
      intro b
      rw [Finset.sum_eq_single (A.step q b)]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        split_ifs <;> simp
      · intro r _ hr
        simp [hr]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    simp_rw [hcollapse]
    rw [← Fintype.sum_prod_type']
    let e : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) :=
      { toFun := fun x ↦ Fin.cons x.1 x.2
        invFun := fun g ↦ (g 0, fun i ↦ g i.succ)
        left_inv := fun ⟨b, f⟩ ↦ by
          ext
          · simp
          · simp
        right_inv := fun g ↦ by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp }
    refine Fintype.sum_equiv e _ _ fun ⟨b, f⟩ ↦ ?_
    have hofFn : List.ofFn (e (b, f)) = b :: List.ofFn f := by
      simp [e, List.ofFn_succ]
    have hrep : List.replicate (k + 1) a = [a] ++ List.replicate k a := by
      simp [List.replicate_succ]
    have hcons : b :: List.ofFn f = [b] ++ List.ofFn f := rfl
    have hprob : noisyWordProb p (List.replicate (k + 1) a) (b :: List.ofFn f) =
        noisyLetterProb p a b * noisyWordProb p (List.replicate k a) (List.ofFn f) := by
      rw [hrep, hcons, noisyWordProb_append p (by simp) (by simp), noisyWordProb_singleton]
    rw [hofFn, DFA.evalFrom_cons, hprob,
      ENNReal.ofReal_mul (noisyLetterProb_nonneg hα hp0 hp1 a b)]

/-- Acceptance-probability lower bound on `w ++ a^k` via prefix perturbation `w ↦ w'` and
Markov return probability `(κ ^ k) (A.eval w') {A.eval w'}` (Section 5, proof of Theorem 2). -/
theorem noisyWordProb_mul_pow_le_noisyInputProb [Fintype α] [Finite Q]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : α) {w w' : List α}
    (hwlen : w.length = w'.length) (hacc : A.eval w' ∈ A.accept) (k : ℕ) :
    noisyWordProb p w w' *
        ((noisyStepKernel hα A hp0 hp1 a ^ k) (A.eval w') {A.eval w'}).toReal ≤
      noisyInputProb A.accepts p (w ++ List.replicate k a) := by
  classical
  rw [noisyStepKernel_pow_apply_singleton, ENNReal.toReal_sum (fun _ _ ↦ by
    split_ifs <;> simp)]
  have hterm : ∀ f : Fin k → α,
      (if A.evalFrom (A.eval w') (List.ofFn f) = A.eval w' then
        ENNReal.ofReal (noisyWordProb p (List.replicate k a) (List.ofFn f))
      else 0).toReal =
      if A.evalFrom (A.eval w') (List.ofFn f) = A.eval w' then
        noisyWordProb p (List.replicate k a) (List.ofFn f)
      else 0 := by
    intro f
    split_ifs
    · exact ENNReal.toReal_ofReal (noisyWordProb_nonneg hα hp0 hp1 _ _)
    · simp
  simp_rw [hterm, Finset.mul_sum]
  let embed : (Fin k → α) → (Fin (w ++ List.replicate k a).length → α) :=
    fun f i ↦
      if hi : i.1 < w.length then
        w'[i.1]'(hwlen ▸ hi)
      else
        f ⟨i.1 - w.length, by
          have hi2 : i.1 < w.length + k := by simpa using i.2
          omega⟩
  have hembed_ofFn : ∀ f : Fin k → α, List.ofFn (embed f) = w' ++ List.ofFn f := by
    intro f
    apply List.ext_getElem (by simp [hwlen])
    intro i hi1 hi2
    rw [List.getElem_ofFn]
    dsimp only [embed]
    split_ifs with hlt
    · rw [List.getElem_append_left (hwlen ▸ hlt)]
    · rw [List.getElem_append_right (by omega), List.getElem_ofFn]
      exact congrArg f (Fin.ext (by dsimp only; omega))
  have hembed_inj : Function.Injective embed := by
    intro f₁ f₂ h
    have hof := congrArg List.ofFn h
    rw [hembed_ofFn, hembed_ofFn] at hof
    have hlist : List.ofFn f₁ = List.ofFn f₂ := List.append_cancel_left hof
    ext i
    have hget := congrArg (fun l ↦ l[i.1]?) hlist
    rw [List.getElem?_ofFn, List.getElem?_ofFn] at hget
    simp only [i.2, ↓reduceDIte] at hget
    exact Option.some.inj hget
  rw [noisyInputProb_eq_sum]
  calc
    ∑ f : Fin k → α,
        noisyWordProb p w w' *
          (if A.evalFrom (A.eval w') (List.ofFn f) = A.eval w' then
            noisyWordProb p (List.replicate k a) (List.ofFn f)
          else 0)
      ≤ ∑ f : Fin k → α,
          if List.ofFn (embed f) ∈ A.accepts then
            noisyWordProb p (w ++ List.replicate k a) (List.ofFn (embed f))
          else 0 := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        rw [hembed_ofFn, noisyWordProb_append p hwlen (by simp)]
        by_cases hret : A.evalFrom (A.eval w') (List.ofFn f) = A.eval w'
        · have hmem : w' ++ List.ofFn f ∈ A.accepts := by
            rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, ← DFA.eval, hret]
            exact hacc
          simp [hret, hmem]
        · simp only [hret, ↓reduceIte, mul_zero]
          split_ifs
          · exact mul_nonneg (noisyWordProb_nonneg hα hp0 hp1 _ _)
              (noisyWordProb_nonneg hα hp0 hp1 _ _)
          · exact le_rfl
    _ = ∑ g ∈ Finset.univ.image embed,
          if List.ofFn g ∈ A.accepts then
            noisyWordProb p (w ++ List.replicate k a) (List.ofFn g)
          else 0 := by
        rw [Finset.sum_image (fun x _ y _ h ↦ hembed_inj h)]
    _ ≤ ∑ g : Fin (w ++ List.replicate k a).length → α,
          if List.ofFn g ∈ A.accepts then
            noisyWordProb p (w ++ List.replicate k a) (List.ofFn g)
          else 0 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun g ↦ ?_
        split_ifs
        · exact noisyWordProb_nonneg hα hp0 hp1 _ _
        · exact le_rfl

/-- Rejection-probability lower bound on `w ++ a^k` via prefix perturbation `w ↦ w'` into a
rejecting state `A.eval w' ∉ A.accept` (Section 5, proof of Theorem 2). -/
theorem noisyWordProb_mul_pow_le_one_sub_noisyInputProb [Fintype α] [Finite Q]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : α) {w w' : List α}
    (hwlen : w.length = w'.length) (hrej : A.eval w' ∉ A.accept) (k : ℕ) :
    noisyWordProb p w w' *
        ((noisyStepKernel hα A hp0 hp1 a ^ k) (A.eval w') {A.eval w'}).toReal ≤
      1 - noisyInputProb A.accepts p (w ++ List.replicate k a) := by
  rw [one_sub_noisyInputProb hα A.accepts p, ← DFA.accepts_compl]
  have hker : noisyStepKernel hα Aᶜ hp0 hp1 a = noisyStepKernel hα A hp0 hp1 a := rfl
  rw [← hker]
  exact noisyWordProb_mul_pow_le_noisyInputProb hα Aᶜ hp0 hp1 a hwlen hrej k

end NoisyMarkovKernel

section PeriodicConvergence

variable {α Q : Type*}

/-- Positive one-step transition in `noisyStepKernel` iff there is a DFA transition edge. -/
theorem noisyStepKernel_pos_iff [Fintype α] [Countable Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : α) (q q' : Q) :
    0 < noisyStepKernel hα A hp0.le hp1.le a q {q'} ↔ ∃ b : α, A.step q b = q' := by
  classical
  rw [noisyStepKernel_apply_singleton, pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨b, _, hb⟩
    by_cases h : q' = A.step q b
    · exact ⟨b, h.symm⟩
    · simp [h] at hb
  · rintro ⟨b, rfl⟩
    refine ⟨b, Finset.mem_univ b, ?_⟩
    simp only [↓reduceIte, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact noisyLetterProb_pos hα hp0 hp1 a b

/-- Positive `k`-step transition in `noisyStepKernel` iff there is a length-`k` DFA path. -/
theorem noisyStepKernel_pow_pos_iff [Fintype α] [Finite Q]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : α) (k : ℕ) (q q' : Q) :
    0 < (noisyStepKernel hα A hp0.le hp1.le a ^ k) q {q'} ↔
      ∃ u : List α, u.length = k ∧ A.evalFrom q u = q' := by
  classical
  rw [noisyStepKernel_pow_apply_singleton, pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨f, _, hf⟩
    by_cases heval : A.evalFrom q (List.ofFn f) = q'
    · exact ⟨List.ofFn f, List.length_ofFn, heval⟩
    · simp [heval] at hf
  · rintro ⟨u, rfl, hu⟩
    refine ⟨fun i ↦ u[i], Finset.mem_univ _, ?_⟩
    have hof : List.ofFn (fun i : Fin u.length ↦ u[i]) = u := List.ofFn_getElem
    rw [hof]
    simp only [hu, ↓reduceIte, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact noisyWordProb_pos hα hp0 hp1 (List.length_replicate)

/-- Kernel reachability of `noisyStepKernel` agrees with DFA graph reachability. -/
theorem noisyStepKernel_reaches_iff [Fintype α] [Finite Q]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : α) (q q' : Q) :
    (noisyStepKernel hα A hp0.le hp1.le a).Reaches q q' ↔ DFAReaches A q q' := by
  rw [Kernel.reaches_def, dfaReaches_iff]
  simp_rw [noisyStepKernel_pow_pos_iff hα A hp0 hp1 a]
  constructor
  · rintro ⟨k, u, _, hu⟩; exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩; exact ⟨u.length, u, rfl, hu⟩

/-- **Periodic return-probability convergence for a finite irreducible Markov kernel** (used in
Section 5, proof of Theorem 2): for any finite irreducible Markov kernel `κ` on a nonempty state
space and any state `x`, letting `m = κ.period x`, we have `0 < m` and there exists `α > 0` such
that `((κ ^ (m * n)) x {x}).toReal → α` as `n → ∞`. -/
theorem exists_pos_tendsto_pow_period_mul_apply_singleton {S : Type*}
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ] (x : S) :
    0 < κ.period x ∧
      ∃ α : ℝ, 0 < α ∧
        Tendsto (fun n : ℕ ↦ ((κ ^ (κ.period x * n)) x {x}).toReal) atTop (𝓝 α) := by
  have : Nonempty S := ⟨x⟩
  have hperiod_pos : 0 < κ.period x := by
    rw [Nat.pos_iff_ne_zero, Ne, Kernel.period_eq_zero_iff]
    have hmass : κ x Set.univ = 1 := measure_univ
    have hex : ∃ y : S, 0 < κ x {y} := by
      by_contra h
      push Not at h
      have hzero : κ x Set.univ = 0 := by
        rw [← Set.biUnion_of_singleton Set.univ,
          (measure_biUnion_null_iff (Set.to_countable Set.univ)).mpr]
        intro y _
        exact le_antisymm (h y) zero_le
      rw [hzero] at hmass
      exact zero_ne_one hmass
    obtain ⟨y, hy⟩ := hex
    obtain ⟨k, hk⟩ := Kernel.exists_pos_pow_apply_singleton (κ := κ) y x
    have hret : 1 + k ∈ κ.returnLengths x := by
      rw [Kernel.mem_returnLengths]
      refine ⟨by omega, ?_⟩
      have hy' : 0 < (κ ^ 1) x {y} := by simpa using hy
      exact Kernel.pow_add_apply_pos hy' hk
    exact Set.Nonempty.ne_empty ⟨1 + k, hret⟩
  refine ⟨hperiod_pos, ?_⟩
  let m : ℕ := κ.period x
  let η : Kernel S S := κ ^ m
  have : IsMarkovKernel η := inferInstance
  let C : Set S := η.communicatingClass x
  have hC_meas : MeasurableSet C := MeasurableSet.of_discrete
  have hC_closed : η.IsClosedSet C := by
    rw [Kernel.isClosedSet_communicatingClass_iff]
    intro y hxy
    rw [Kernel.reaches_def] at hxy ⊢
    obtain ⟨k, hk⟩ := hxy
    have hk' : 0 < (κ ^ (m * k)) x {y} := by
      simpa only [η, ← pow_mul] using hk
    obtain ⟨r, hr⟩ := Kernel.exists_pos_pow_apply_singleton (κ := κ) y x
    have hsum : 0 < (κ ^ (m * k + r)) x {x} := Kernel.pow_add_apply_pos hk' hr
    have hdvd : m ∣ r := by
      by_cases hkr : m * k + r = 0
      · have hr0 : r = 0 := by omega
        simp [hr0]
      · have hmem : m * k + r ∈ κ.returnLengths x :=
          (Kernel.mem_returnLengths).mpr ⟨Nat.pos_of_ne_zero hkr, hsum⟩
        have htot : m ∣ m * k + r := κ.period_dvd_of_mem_returnLengths hmem
        exact (Nat.dvd_add_right (dvd_mul_right m k)).mp htot
    obtain ⟨j, rfl⟩ := hdvd
    refine ⟨j, ?_⟩
    simpa only [η, ← pow_mul] using hr
  let ηC : Kernel C C := η.subtype hC_meas
  have : IsMarkovKernel ηC := (Kernel.isMarkovKernel_subtype_iff_isClosedSet hC_meas).mpr hC_closed
  have : Kernel.IsIrreducible Measure.count ηC :=
    (Kernel.isIrreducible_subtype_iff hC_meas hC_closed).mpr fun y hy z hz ↦
      ((Kernel.mem_communicatingClass_iff x y).mp hy).symm.trans
        ((Kernel.mem_communicatingClass_iff x z).mp hz)
  let x₀ : C := ⟨x, (Kernel.mem_communicatingClass_iff x x).mpr (Kernel.Communicates.refl x)⟩
  have : Nonempty C := ⟨x₀⟩
  have hηC_aper : ηC.IsAperiodic := by
    rw [Kernel.isAperiodic_iff_period_eq_one (κ := ηC) x₀]
    have hev := Kernel.eventually_pos_pow_period_mul_apply_singleton κ x
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    let k : ℕ := max K 1
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1)
    have hret_k : k ∈ ηC.returnLengths x₀ := by
      rw [Kernel.mem_returnLengths]
      refine ⟨hk_pos, ?_⟩
      rw [Kernel.subtype_pow_apply η hC_meas hC_closed, Set.image_singleton]
      simpa only [η, ← pow_mul, m, x₀] using hK k (le_max_left K 1)
    have hret_k1 : k + 1 ∈ ηC.returnLengths x₀ := by
      rw [Kernel.mem_returnLengths]
      refine ⟨Nat.succ_pos k, ?_⟩
      rw [Kernel.subtype_pow_apply η hC_meas hC_closed, Set.image_singleton]
      simpa only [η, ← pow_mul, m, x₀] using hK (k + 1) (le_trans (le_max_left K 1) (Nat.le_succ k))
    have hd1 : ηC.period x₀ ∣ k := ηC.period_dvd_of_mem_returnLengths hret_k
    have hd2 : ηC.period x₀ ∣ k + 1 := ηC.period_dvd_of_mem_returnLengths hret_k1
    have hd : ηC.period x₀ ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
    exact Nat.eq_one_of_dvd_one hd
  obtain ⟨π, ⟨hπprob, hπinv⟩, _⟩ := Kernel.existsUnique_invariant_probability ηC
  have hπpos_enn : 0 < π {x₀} := Kernel.Invariant.apply_singleton_pos hπinv x₀
  have hπne_top : π {x₀} ≠ ∞ := measure_ne_top π {x₀}
  refine ⟨π.real {x₀}, ENNReal.toReal_pos hπpos_enn.ne' hπne_top, ?_⟩
  have htv : Tendsto (fun n : ℕ ↦ tvDist ((ηC ^ n : Kernel C C) ∘ₘ Measure.dirac x₀) π)
      atTop (𝓝 0) :=
    Kernel.Invariant.tendsto_tvDist_pow_comp hπinv hηC_aper (Measure.dirac x₀)
  have hcomp_dirac : ∀ n : ℕ, (ηC ^ n : Kernel C C) ∘ₘ Measure.dirac x₀ = (ηC ^ n) x₀ := by
    intro n
    rw [Measure.comp_eq_sum_of_countable]
    ext s hs
    rw [Measure.sum_apply _ hs, tsum_eq_single x₀]
    · simp
    · intro y hy
      simp [hy.symm]
  have heq : ∀ n : ℕ, ((κ ^ (m * n)) x {x}).toReal =
      (((ηC ^ n : Kernel C C) ∘ₘ Measure.dirac x₀)).real {x₀} := by
    intro n
    rw [hcomp_dirac n, Measure.real, Kernel.subtype_pow_apply η hC_meas hC_closed,
      Set.image_singleton]
    change ((κ ^ (m * n)) x {x}).toReal = (((κ ^ m) ^ n) x {x}).toReal
    rw [← pow_mul]
  change Tendsto (fun n : ℕ ↦ ((κ ^ (m * n)) x {x}).toReal) atTop (𝓝 (π.real {x₀}))
  simp_rw [heq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htv' := (Metric.tendsto_nhds.mp htv) ε hε
  filter_upwards [htv'] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_measureReal_sub_le_tvDist (measurableSet_singleton x₀)) hn

/-- Periodic return-probability convergence specialized to a BSCC `C` of a finite DFA `A` under
`noisyStepKernel`. -/
theorem exists_period_pos_tendsto_bscc [Fintype α] [Finite Q]
    [MeasurableSpace Q] [DiscreteMeasurableSpace Q]
    (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : α)
    {C : Set Q} (hC : IsBSCC A C) {q : Q} (hq : q ∈ C) :
    ∃ (m : ℕ) (α₀ : ℝ), 0 < m ∧ 0 < α₀ ∧
      Tendsto (fun n : ℕ ↦ ((noisyStepKernel hα A hp0.le hp1.le a ^ (m * n)) q {q}).toReal)
        atTop (𝓝 α₀) := by
  let κ := noisyStepKernel hα A hp0.le hp1.le a
  have hC_meas : MeasurableSet C := MeasurableSet.of_discrete
  have hC_closed : κ.IsClosedSet C := by
    rw [Kernel.isClosedSet_iff_forall_reaches_mem]
    intro x hx y hxy
    exact hC.mem_of_reaches hx ((noisyStepKernel_reaches_iff hα A hp0 hp1 a x y).mp hxy)
  let κC : Kernel C C := κ.subtype hC_meas
  have : IsMarkovKernel κC :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hC_meas).mpr hC_closed
  have : Kernel.IsIrreducible Measure.count κC :=
    (Kernel.isIrreducible_subtype_iff hC_meas hC_closed).mpr fun x hx y hy ↦ by
      rw [Kernel.communicates_def, noisyStepKernel_reaches_iff hα A hp0 hp1 a,
        noisyStepKernel_reaches_iff hα A hp0 hp1 a]
      exact ⟨hC.reaches hx hy, hC.reaches hy hx⟩
  obtain ⟨hm, α₀, hα₀, hlim⟩ :=
    exists_pos_tendsto_pow_period_mul_apply_singleton κC ⟨q, hq⟩
  refine ⟨κC.period ⟨q, hq⟩, α₀, hm, hα₀, ?_⟩
  have hsub : ∀ n : ℕ,
      ((κC ^ (κC.period ⟨q, hq⟩ * n)) ⟨q, hq⟩ {⟨q, hq⟩}).toReal =
        ((κ ^ (κC.period ⟨q, hq⟩ * n)) q {q}).toReal := by
    intro n
    rw [Kernel.subtype_pow_apply κ hC_meas hC_closed, Set.image_singleton]
  simpa only [hsub] using hlim

end PeriodicConvergence

section TheoremTwo

variable {α Q : Type*}

/-- **Theorem 2, countable-family form** (`theorem:deux`, `main.tex:916–953`):
let `α` be a finite alphabet with `|α| > 1`, `A` a finite DFA over `α`, and `0 < p < 1`.
If `A` is equal-length-distinguishing, then for every countable family of languages `F`, almost
surely `L(A^{← p}) ∉ F`. -/
theorem theorem_deux_countable [Fintype α] [Finite Q]
    (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hA : EqualLengthDistinguishing A)
    (F : Set (Language α)) (hF : F.Countable) :
    ∀ᵐ ω ∂(noisyInputDFA hα A hp0.le hp1.le).measure, toLanguage ω ∉ F := by
  let _ : MeasurableSpace Q := ⊤
  have : DiscreteMeasurableSpace Q := ⟨fun _ ↦ trivial⟩
  obtain ⟨C, C', q₁, q₁', w, w', hC, hC', ⟨hq₁C, hq₁F⟩, ⟨hq₁'C', hq₁'F⟩,
    hw, hw', hlen⟩ := (equalLengthDistinguishing_iff A).mp hA
  have hα_nonempty : Nonempty α := Fintype.card_pos_iff.mp (lt_trans Nat.zero_lt_one hα)
  obtain ⟨a⟩ := hα_nonempty
  let κ := noisyStepKernel hα A hp0.le hp1.le a
  obtain ⟨m, α₀, hm, hα₀, hlim⟩ :=
    exists_period_pos_tendsto_bscc hα A hp0 hp1 a hC hq₁C
  obtain ⟨m', α₀', hm', hα₀', hlim'⟩ :=
    exists_period_pos_tendsto_bscc hα A hp0 hp1 a hC' hq₁'C'
  have hev : ∀ᶠ n in atTop, α₀ / 2 ≤ ((κ ^ (m * n)) q₁ {q₁}).toReal := by
    have hlt := (Metric.tendsto_nhds.mp hlim) (α₀ / 2) (half_pos hα₀)
    filter_upwards [hlt] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    linarith
  have hev' : ∀ᶠ n in atTop, α₀' / 2 ≤ ((κ ^ (m' * n)) q₁' {q₁'}).toReal := by
    have hlt := (Metric.tendsto_nhds.mp hlim') (α₀' / 2) (half_pos hα₀')
    filter_upwards [hlt] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev.and hev')
  let seq : ℕ → List α := fun n ↦ w ++ List.replicate (m * m' * (n + N₀)) a
  have hseq_inj : Function.Injective seq := by
    intro n₁ n₂ hseq
    have hlen_eq := congrArg List.length hseq
    simp only [seq, List.length_append, List.length_replicate] at hlen_eq
    have hmm' : 0 < m * m' := Nat.mul_pos hm hm'
    have : m * m' * (n₁ + N₀) = m * m' * (n₂ + N₀) := by omega
    have : n₁ + N₀ = n₂ + N₀ := Nat.eq_of_mul_eq_mul_left hmm' this
    omega
  let δ : ℝ := min (p / ((Fintype.card α : ℝ) - 1)) (1 - p)
  have hδ_pos : 0 < δ := by
    refine lt_min ?_ (sub_pos.mpr hp1)
    have hden : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
      have : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
      linarith
    exact div_pos hp0 hden
  let γ : ℝ := δ ^ w.length * (min α₀ α₀' / 2)
  have hγ_pos : 0 < γ := mul_pos (pow_pos hδ_pos w.length) (half_pos (lt_min hα₀ hα₀'))
  have hacc_lb : ∀ n : ℕ, γ ≤ noisyInputProb A.accepts p (seq n) := by
    intro n
    have hidx : N₀ ≤ m' * (n + N₀) := by
      calc
        N₀ ≤ n + N₀ := Nat.le_add_left N₀ n
        _ = 1 * (n + N₀) := (Nat.one_mul _).symm
        _ ≤ m' * (n + N₀) := Nat.mul_le_mul_right _ hm'
    have hret : α₀ / 2 ≤ ((κ ^ (m * m' * (n + N₀))) q₁ {q₁}).toReal := by
      rw [mul_assoc]
      exact (hN₀ (m' * (n + N₀)) hidx).1
    have hlb := noisyWordProb_mul_pow_le_noisyInputProb hα A hp0.le hp1.le a (w := w) (w' := w)
      rfl (hw.symm ▸ hq₁F) (m * m' * (n + N₀))
    rw [hw] at hlb
    have hwp : δ ^ w.length ≤ noisyWordProb p w w :=
      min_pow_le_noisyWordProb hα hp0.le hp1.le rfl
    calc
      γ = δ ^ w.length * (min α₀ α₀' / 2) := rfl
      _ ≤ noisyWordProb p w w * ((κ ^ (m * m' * (n + N₀))) q₁ {q₁}).toReal := by
        refine mul_le_mul hwp ?_ (half_pos (lt_min hα₀ hα₀')).le
          (noisyWordProb_nonneg hα hp0.le hp1.le w w)
        exact le_trans (by gcongr; exact min_le_left _ _) hret
      _ ≤ noisyInputProb A.accepts p (seq n) := hlb
  have hrej_lb : ∀ n : ℕ, γ ≤ 1 - noisyInputProb A.accepts p (seq n) := by
    intro n
    have hidx : N₀ ≤ m * (n + N₀) := by
      calc
        N₀ ≤ n + N₀ := Nat.le_add_left N₀ n
        _ = 1 * (n + N₀) := (Nat.one_mul _).symm
        _ ≤ m * (n + N₀) := Nat.mul_le_mul_right _ hm
    have hret : α₀' / 2 ≤ ((κ ^ (m * m' * (n + N₀))) q₁' {q₁'}).toReal := by
      have hcomm : m * m' * (n + N₀) = m' * (m * (n + N₀)) := by ring
      rw [hcomm]
      exact (hN₀ (m * (n + N₀)) hidx).2
    have hlb := noisyWordProb_mul_pow_le_one_sub_noisyInputProb hα A hp0.le hp1.le a
      (w := w) (w' := w') hlen (hw'.symm ▸ hq₁'F) (m * m' * (n + N₀))
    rw [hw'] at hlb
    have hwp : δ ^ w.length ≤ noisyWordProb p w w' :=
      min_pow_le_noisyWordProb hα hp0.le hp1.le hlen
    calc
      γ = δ ^ w.length * (min α₀ α₀' / 2) := rfl
      _ ≤ noisyWordProb p w w' * ((κ ^ (m * m' * (n + N₀))) q₁' {q₁'}).toReal := by
        refine mul_le_mul hwp ?_ (half_pos (lt_min hα₀ hα₀')).le
          (noisyWordProb_nonneg hα hp0.le hp1.le w w')
        exact le_trans (by gcongr; exact min_le_right _ _) hret
      _ ≤ 1 - noisyInputProb A.accepts p (seq n) := hlb
  have hγ_le_one : γ ≤ 1 :=
    le_trans (hacc_lb 0) (noisyInputProb_le_one hα A.accepts hp0.le hp1.le (seq 0))
  have hc0 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ_le_one
  have hc1 : 1 - γ < 1 := by linarith
  have hbound : ∀ n : ℕ,
      maxWindowProb (noisyInputDFA hα A hp0.le hp1.le) seq n ≤ (1 - γ) ^ n := by
    intro n
    have hle := maxWindowProb_le_pow (noisyInputDFA hα A hp0.le hp1.le) seq n (c := 1 - γ) (by
      intro u hu
      obtain ⟨i, _, rfl⟩ := mem_wordWindow.mp hu
      have h1 := hacc_lb i
      have h2 := hrej_lb i
      exact ⟨by simp only [noisyInputDFA_prob]; linarith,
        by simp only [noisyInputDFA_prob]; linarith⟩)
    rwa [card_wordWindow_of_injective hseq_inj n] at hle
  have hlim_rho : Tendsto (maxWindowProb (noisyInputDFA hα A hp0.le hp1.le) seq) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1)
      (maxWindowProb_nonneg (noisyInputDFA hα A hp0.le hp1.le) seq) hbound
  exact lemma_nonre_countable (noisyInputDFA hα A hp0.le hp1.le) seq hlim_rho F hF

/-- **Theorem 2** (`theorem:deux`, `main.tex:916–953`):
let `α` be a finite alphabet with `|α| > 1`, `A` a finite DFA over `α`, and `0 < p < 1`.
If `A` is equal-length-distinguishing, then almost surely `L(A^{← p})` is not a recursively
enumerable language. -/
theorem theorem_deux [Fintype α] [Primcodable α] [Finite Q]
    (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hA : EqualLengthDistinguishing A) :
    ∀ᵐ ω ∂(noisyInputDFA hα A hp0.le hp1.le).measure, ¬ REPred (· ∈ toLanguage ω) :=
  theorem_deux_countable hα A hp0 hp1 hA {L : Language α | REPred (· ∈ L)}
    countable_rePred_languages

end TheoremTwo

section ProductGraphCharacterization

variable {α Q : Type*}

/-- The direct product DFA on `Q × Q` over alphabet `α × α` whose transitions are pairs of
transitions `(q₁, q₂) → (σ(q₁, a₁), σ(q₂, a₂))` (Section 5, `main.tex:957–960`). -/
def prodDFA (A : DFA α Q) : DFA (α × α) (Q × Q) where
  step q a := (A.step q.1 a.1, A.step q.2 a.2)
  start := (A.start, A.start)
  accept := A.accept ×ˢ A.acceptᶜ

/-- Evaluation of `prodDFA` on a list of letter pairs splits coordinatewise. -/
theorem prodDFA_evalFrom (A : DFA α Q) (q : Q × Q) (uv : List (α × α)) :
    (prodDFA A).evalFrom q uv =
      (A.evalFrom q.1 (uv.map Prod.fst), A.evalFrom q.2 (uv.map Prod.snd)) := by
  induction uv generalizing q with
  | nil => rfl
  | cons ab uv ih =>
    rw [DFA.evalFrom_cons, ih]
    rfl

/-- Reachability in `prodDFA A` is equivalent to simultaneous equal-length reachability in `A`. -/
theorem prodDFA_reaches_iff (A : DFA α Q) (q r : Q × Q) :
    DFAReaches (prodDFA A) q r ↔
      ∃ u v : List α, u.length = v.length ∧ A.evalFrom q.1 u = r.1 ∧ A.evalFrom q.2 v = r.2 := by
  rw [dfaReaches_iff]
  constructor
  · rintro ⟨uv, huv⟩
    rw [prodDFA_evalFrom] at huv
    exact ⟨uv.map Prod.fst, uv.map Prod.snd, by simp, congrArg Prod.fst huv, congrArg Prod.snd huv⟩
  · rintro ⟨u, v, hlen, hu, hv⟩
    refine ⟨u.zip v, ?_⟩
    rw [prodDFA_evalFrom, List.map_fst_zip (le_of_eq hlen), List.map_snd_zip (le_of_eq hlen.symm)]
    exact Prod.ext hu hv

private lemma uniform_eventually_return_length [Finite α] [Nonempty α] [Finite Q]
    (A : DFA α Q) {C : Set Q} (hC : IsBSCC A C) {q : Q} (hq : q ∈ C) :
    ∃ m : ℕ, 0 < m ∧
      (∀ k : ℕ, 0 < k → (∃ u : List α, u.length = k ∧ A.evalFrom q u = q) → m ∣ k) ∧
      ∀ᶠ t : ℕ in atTop, ∃ u : List α, u.length = m * t ∧ A.evalFrom q u = q := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : MeasurableSpace Q := ⊤
  have : DiscreteMeasurableSpace Q := ⟨fun _ ↦ trivial⟩
  let unif : PMF α :=
    PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])
  let κ : Kernel Q Q := Kernel.ofPMF (fun s ↦ unif.map (A.step s))
  have hstep_pos : ∀ s s' : Q, 0 < κ s {s'} ↔ ∃ b : α, A.step s b = s' := by
    intro s s'
    rw [Kernel.ofPMF_apply_singleton, PMF.map_apply, tsum_fintype, pos_iff_ne_zero, Ne,
      Finset.sum_eq_zero_iff]
    push Not
    constructor
    · rintro ⟨b, _, hb⟩
      by_cases h : s' = A.step s b
      · exact ⟨b, h.symm⟩
      · simp [h] at hb
    · rintro ⟨b, rfl⟩
      refine ⟨b, Finset.mem_univ b, ?_⟩
      simp [unif, PMF.ofFintype_apply, ENNReal.natCast_ne_top]
  have hpow_pos : ∀ (k : ℕ) (s s' : Q),
      0 < (κ ^ k) s {s'} ↔ ∃ u : List α, u.length = k ∧ A.evalFrom s u = s' := by
    intro k
    induction k with
    | zero =>
      intro s s'
      rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply' s (measurableSet_singleton s')]
      constructor
      · intro h
        by_cases hs : s = s'
        · exact ⟨[], rfl, hs⟩
        · simp [hs] at h
      · rintro ⟨u, hu, heval⟩
        have hnil : u = [] := List.eq_nil_of_length_eq_zero hu
        subst hnil
        simp only [DFA.evalFrom_nil] at heval
        subst heval
        simp
    | succ k ih =>
      intro s s'
      have hsucc : k + 1 = 1 + k := add_comm k 1
      rw [hsucc, Kernel.pow_add_apply_singleton κ 1 k s s', pow_one,
        tsum_fintype, pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
      push Not
      constructor
      · rintro ⟨r, _, hr⟩
        have h1 : 0 < κ s {r} := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hr)
        have h2 : 0 < (κ ^ k) r {s'} := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hr)
        obtain ⟨b, rfl⟩ := (hstep_pos s r).mp h1
        obtain ⟨u, hulen, hu⟩ := (ih (A.step s b) s').mp h2
        exact ⟨b :: u, by simp [hulen]; omega, by simpa [DFA.evalFrom_cons] using hu⟩
      · rintro ⟨u, hlen, hu⟩
        cases u with
        | nil =>
          simp only [List.length_nil] at hlen
          omega
        | cons b u =>
          refine ⟨A.step s b, Finset.mem_univ _, ?_⟩
          have h1 : κ s {A.step s b} ≠ 0 :=
            ((hstep_pos s (A.step s b)).mpr ⟨b, rfl⟩).ne'
          have hulen : u.length = k := by
            simp only [List.length_cons] at hlen
            omega
          have h2 : (κ ^ k) (A.step s b) {s'} ≠ 0 :=
            ((ih (A.step s b) s').mpr ⟨u, hulen, by simpa using hu⟩).ne'
          exact mul_ne_zero h1 h2
  have hreaches : ∀ s s' : Q, κ.Reaches s s' ↔ DFAReaches A s s' := by
    intro s s'
    rw [Kernel.reaches_def, dfaReaches_iff]
    simp_rw [hpow_pos]
    exact ⟨fun ⟨_, u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u.length, u, rfl, hu⟩⟩
  have hC_meas : MeasurableSet C := MeasurableSet.of_discrete
  have hC_closed : κ.IsClosedSet C := by
    rw [Kernel.isClosedSet_iff_forall_reaches_mem]
    intro x hx y hxy
    exact hC.mem_of_reaches hx ((hreaches x y).mp hxy)
  let κC : Kernel C C := κ.subtype hC_meas
  have : IsMarkovKernel κC :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hC_meas).mpr hC_closed
  have : Kernel.IsIrreducible Measure.count κC :=
    (Kernel.isIrreducible_subtype_iff hC_meas hC_closed).mpr fun x hx y hy ↦ by
      rw [Kernel.communicates_def, hreaches, hreaches]
      exact ⟨hC.reaches hx hy, hC.reaches hy hx⟩
  obtain ⟨hm, _⟩ := exists_pos_tendsto_pow_period_mul_apply_singleton κC ⟨q, hq⟩
  refine ⟨κC.period ⟨q, hq⟩, hm, ?_, ?_⟩
  · intro k hk hpath
    have hmem : k ∈ κC.returnLengths ⟨q, hq⟩ := by
      rw [Kernel.mem_returnLengths]
      refine ⟨hk, ?_⟩
      rw [Kernel.subtype_pow_apply κ hC_meas hC_closed, Set.image_singleton]
      exact (hpow_pos k q q).mpr hpath
    exact κC.period_dvd_of_mem_returnLengths hmem
  · have hev := Kernel.eventually_pos_pow_period_mul_apply_singleton κC ⟨q, hq⟩
    filter_upwards [hev] with t ht
    rw [Kernel.subtype_pow_apply κ hC_meas hC_closed, Set.image_singleton] at ht
    exact (hpow_pos _ q q).mp ht

/-- A pair `(q₁, q₂)` belongs to a BSCC of the product DFA `prodDFA A` iff `q₁` and `q₂` each
belong to a BSCC of `A` (Section 5, `main.tex:957–960`). -/
theorem exists_isBSCC_prodDFA_iff [Finite α] [Nonempty α] [Finite Q]
    (A : DFA α Q) (q₁ q₂ : Q) :
    (∃ D : Set (Q × Q), IsBSCC (prodDFA A) D ∧ (q₁, q₂) ∈ D) ↔
      (∃ C : Set Q, IsBSCC A C ∧ q₁ ∈ C) ∧ (∃ C' : Set Q, IsBSCC A C' ∧ q₂ ∈ C') := by
  rw [exists_isBSCC_mem_iff, exists_isBSCC_mem_iff, exists_isBSCC_mem_iff]
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty α›
    refine ⟨?_, ?_⟩
    · intro r₁ hr₁
      obtain ⟨u, hu⟩ := (dfaReaches_iff A q₁ r₁).mp hr₁
      have hreach :
          DFAReaches (prodDFA A) (q₁, q₂) (r₁, A.evalFrom q₂ (List.replicate u.length a)) :=
        (prodDFA_reaches_iff A _ _).mpr ⟨u, List.replicate u.length a, by simp, hu, rfl⟩
      obtain ⟨v₁, _, _, hv₁, _⟩ := (prodDFA_reaches_iff A _ _).mp (h _ hreach)
      exact (dfaReaches_iff A r₁ q₁).mpr ⟨v₁, hv₁⟩
    · intro r₂ hr₂
      obtain ⟨v, hv⟩ := (dfaReaches_iff A q₂ r₂).mp hr₂
      have hreach :
          DFAReaches (prodDFA A) (q₁, q₂) (A.evalFrom q₁ (List.replicate v.length a), r₂) :=
        (prodDFA_reaches_iff A _ _).mpr ⟨List.replicate v.length a, v, by simp, rfl, hv⟩
      obtain ⟨_, v₂, _, _, hv₂⟩ := (prodDFA_reaches_iff A _ _).mp (h _ hreach)
      exact (dfaReaches_iff A r₂ q₂).mpr ⟨v₂, hv₂⟩
  · rintro ⟨h₁, h₂⟩ ⟨r₁, r₂⟩ hreach
    obtain ⟨C, hC, hq₁C⟩ := (exists_isBSCC_mem_iff A q₁).mpr h₁
    obtain ⟨C', hC', hq₂C'⟩ := (exists_isBSCC_mem_iff A q₂).mpr h₂
    obtain ⟨u₁, u₂, hulen, hu₁, hu₂⟩ := (prodDFA_reaches_iff A (q₁, q₂) (r₁, r₂)).mp hreach
    obtain ⟨v₁, hv₁⟩ := (dfaReaches_iff A r₁ q₁).mp (h₁ r₁ ((dfaReaches_iff A q₁ r₁).mpr ⟨u₁, hu₁⟩))
    obtain ⟨v₂, hv₂⟩ := (dfaReaches_iff A r₂ q₂).mp (h₂ r₂ ((dfaReaches_iff A q₂ r₂).mpr ⟨u₂, hu₂⟩))
    obtain ⟨m₁, hm₁, hdvd₁, hev₁⟩ := uniform_eventually_return_length A hC hq₁C
    obtain ⟨m₂, hm₂, hdvd₂, hev₂⟩ := uniform_eventually_return_length A hC' hq₂C'
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hev₁
    obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp hev₂
    have hd₁ : m₁ ∣ u₁.length + v₁.length := by
      by_cases h0 : u₁.length + v₁.length = 0
      · simp [h0]
      · refine hdvd₁ _ (Nat.pos_of_ne_zero h0) ⟨u₁ ++ v₁, List.length_append, ?_⟩
        rw [DFA.evalFrom_of_append, hu₁, hv₁]
    have hd₂ : m₂ ∣ u₂.length + v₂.length := by
      by_cases h0 : u₂.length + v₂.length = 0
      · simp [h0]
      · refine hdvd₂ _ (Nat.pos_of_ne_zero h0) ⟨u₂ ++ v₂, List.length_append, ?_⟩
        rw [DFA.evalFrom_of_append, hu₂, hv₂]
    obtain ⟨k₁, hk₁⟩ := hd₁
    obtain ⟨k₂, hk₂⟩ := hd₂
    let M : ℕ := max (T₁ + k₁) (T₂ + k₂) + 1
    have ht₁_ge : T₁ ≤ M * m₂ - k₁ := by
      have : T₁ + k₁ ≤ M * m₂ := by
        calc
          T₁ + k₁ ≤ M := Nat.le_trans (le_max_left _ _) (Nat.le_succ _)
          _ = M * 1 := (Nat.mul_one M).symm
          _ ≤ M * m₂ := Nat.mul_le_mul_left M hm₂
      omega
    have ht₂_ge : T₂ ≤ M * m₁ - k₂ := by
      have : T₂ + k₂ ≤ M * m₁ := by
        calc
          T₂ + k₂ ≤ M := Nat.le_trans (le_max_right _ _) (Nat.le_succ _)
          _ = M * 1 := (Nat.mul_one M).symm
          _ ≤ M * m₁ := Nat.mul_le_mul_left M hm₁
      omega
    obtain ⟨w₁, hw₁len, hw₁⟩ := hT₁ (M * m₂ - k₁) ht₁_ge
    obtain ⟨w₂, hw₂len, hw₂⟩ := hT₂ (M * m₁ - k₂) ht₂_ge
    rw [prodDFA_reaches_iff]
    refine ⟨v₁ ++ w₁, v₂ ++ w₂, ?_, ?_, ?_⟩
    · have hkm₁ : k₁ ≤ M * m₂ := by
        have : k₁ ≤ T₁ + k₁ := Nat.le_add_left k₁ T₁
        calc
          k₁ ≤ M := Nat.le_trans this (Nat.le_trans (le_max_left _ _) (Nat.le_succ _))
          _ = M * 1 := (Nat.mul_one M).symm
          _ ≤ M * m₂ := Nat.mul_le_mul_left M hm₂
      have hkm₂ : k₂ ≤ M * m₁ := by
        have : k₂ ≤ T₂ + k₂ := Nat.le_add_left k₂ T₂
        calc
          k₂ ≤ M := Nat.le_trans this (Nat.le_trans (le_max_right _ _) (Nat.le_succ _))
          _ = M * 1 := (Nat.mul_one M).symm
          _ ≤ M * m₁ := Nat.mul_le_mul_left M hm₁
      have heq1 : u₁.length + (v₁ ++ w₁).length = M * m₁ * m₂ := by
        rw [List.length_append, hw₁len, ← Nat.add_assoc, hk₁, ← Nat.mul_add,
          Nat.add_sub_of_le hkm₁]
        ring
      have heq2 : u₂.length + (v₂ ++ w₂).length = M * m₁ * m₂ := by
        rw [List.length_append, hw₂len, ← Nat.add_assoc, hk₂, ← Nat.mul_add,
          Nat.add_sub_of_le hkm₂]
        ring
      omega
    · rw [DFA.evalFrom_of_append, hv₁, hw₁]
    · rw [DFA.evalFrom_of_append, hv₂, hw₂]

/-- **Product-graph characterization of equal-length-distinguishing DFAs** (`main.tex:957–960`):
a finite DFA `A` over a nonempty finite alphabet is equal-length-distinguishing iff there exists a
vertex `(q₁, q₂)` belonging to some BSCC of the product graph `Q × Q`, reachable from `(q₀, q₀)`,
with `q₁ ∈ F` and `q₂ ∉ F`. -/
theorem equalLengthDistinguishing_iff_prodBSCC [Finite α] [Nonempty α] [Finite Q]
    (A : DFA α Q) :
    EqualLengthDistinguishing A ↔
      ∃ (D : Set (Q × Q)) (p : Q × Q),
        IsBSCC (prodDFA A) D ∧ p ∈ D ∧
          DFAReaches (prodDFA A) (A.start, A.start) p ∧
          p.1 ∈ A.accept ∧ p.2 ∉ A.accept := by
  rw [equalLengthDistinguishing_iff]
  constructor
  · rintro ⟨C, C', q₁, q₁', w, w', hC, hC', ⟨hq₁C, hq₁F⟩, ⟨hq₁'C', hq₁'F⟩, hw, hw', hlen⟩
    obtain ⟨D, hD, hpD⟩ :=
      (exists_isBSCC_prodDFA_iff A q₁ q₁').mpr ⟨⟨C, hC, hq₁C⟩, ⟨C', hC', hq₁'C'⟩⟩
    refine ⟨D, (q₁, q₁'), hD, hpD, ?_, hq₁F, hq₁'F⟩
    exact (prodDFA_reaches_iff A _ _).mpr ⟨w, w', hlen, hw, hw'⟩
  · rintro ⟨D, ⟨q₁, q₁'⟩, hD, hpD, hreach, hq₁F, hq₁'F⟩
    obtain ⟨⟨C, hC, hq₁C⟩, ⟨C', hC', hq₁'C'⟩⟩ :=
      (exists_isBSCC_prodDFA_iff A q₁ q₁').mp ⟨D, hD, hpD⟩
    obtain ⟨w, w', hlen, hw, hw'⟩ := (prodDFA_reaches_iff A _ _).mp hreach
    exact ⟨C, C', q₁, q₁', w, w', hC, hC', ⟨hq₁C, hq₁F⟩, ⟨hq₁'C', hq₁'F⟩, hw, hw', hlen⟩

end ProductGraphCharacterization

end Papers.arxiv_2209_10315
