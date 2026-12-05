module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghuvansh R. Saxena, Noah Singer, Madhu
   Sudan, Santhoshini Velusamy, "Streaming complexity of CSPs with randomly ordered
   constraints", arXiv:2207.07158, https://arxiv.org/abs/2207.07158, DOI:
   https://doi.org/10.1137/1.9781611977554.ch156. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Analysis.Fourier.QaryHypercontractivity
public import PaperLib.Probability.Independence.BinaryGaloisHash
public import PaperLib.Probability.ProbabilityMassFunction.ReservoirSampling
public import Papers.arxiv_2207_07158.Models

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# One-Way Protocols, Adaptive Concentration, `q`-ary Fourier Tools, and Hypergraphs

This module formalizes Sections 1.3–1.6 (`files/01-prelims.tex:120–227`) of Saxena, Singer, Sudan,
and Velusamy, *"Streaming complexity of CSPs with randomly ordered constraints"*
(`arXiv:2207.07158`), under standard Lean axioms:

- **One-way communication protocols**: deterministic and randomized
  Alice-to-Bob protocols, distributional advantage, Yao averaging, and total variation upper bounds.
- **Total variation and adaptive concentration** (`files/01-prelims.tex:149–175`): Lemma 1.4,
  Lemma 1.5, and full
  moment-generating-function proofs of the Kapralov–Krachun adaptive Bernoulli tail bounds Lemma
  1.6 and Lemma 1.7.
- **Fourier analysis over `ℤ_q`** (`files/01-prelims.tex:178–199`): Proposition 1.8, Lemma 1.9
  (`\label{lemma:low-fourier-bound}`, both the counterexample
  to a `q`-uniform constant and the sharp `q`-dependent constant `4 * q ^ 2`), and Lemma 1.10.
- **Random `k`-hypergraphs, reservoir sampling, and `k`-wise independent hashing**
  (`\label{sec:model:hypergraphs}`, including `exists_power_of_two_kwise_hash`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07158

open scoped Cslib.Probability.PMF

open PaperLib
open scoped BigOperators Cslib.Probability.PMF ENNReal NNReal

/-! ### Section 1.3: One-Way Communication Protocols -/

section OneWayProtocols

/-- Deterministic one-way communication protocol `proto = (L, msg, out)` in which Alice sends a
  single
`L`-bit message `msg xA : Fin L → Bool` to Bob, who outputs `out xB (msg xA) : Bool`
(`files/01-prelims.tex:123–140`). -/
structure DetOneWayProto (XA XB : Type*) where
  /-- Communication length `L = ‖proto‖` in bits. -/
  len : ℕ
  /-- Alice's message function `msg : XA → {0, 1}^L`. -/
  msg : XA → (Fin len → Bool)
  /-- Bob's output function `out : XB → {0, 1}^L → {0, 1}`. -/
  out : XB → (Fin len → Bool) → Bool

/-- Output `proto(xA, xB) = out(xB, msg(xA))` of a deterministic one-way protocol
(`files/01-prelims.tex:138`). -/
def DetOneWayProto.eval {XA XB : Type*} (P : DetOneWayProto XA XB) (x : XA × XB) : Bool :=
  P.out x.2 (P.msg x.1)

@[simp]
lemma DetOneWayProto.eval_apply {XA XB : Type*} (P : DetOneWayProto XA XB) (x : XA × XB) :
    P.eval x = P.out x.2 (P.msg x.1) := by rfl

/-- Randomized one-way communication protocol modeled as a distribution over deterministic one-way
protocols of communication length at most `len = ‖proto‖` (`files/01-prelims.tex:134`). -/
structure RandOneWayProto (XA XB : Type*) where
  /-- Maximum message length `‖proto‖` in bits across all protocols in `dist.support`. -/
  len : ℕ
  /-- Distribution over deterministic one-way protocols. -/
  dist : PMF (DetOneWayProto XA XB)
  /-- Support length bound. -/
  len_le : ∀ P ∈ dist.support, P.len ≤ len

/-- Acceptance probability of a deterministic one-way protocol `P` under input distribution `D`. -/
@[expose] def DetOneWayProto.acceptProb {XA XB : Type*} (P : DetOneWayProto XA XB)
    (D : PMF (XA × XB)) : ℝ :=
  ((D.map P.eval) true).toReal

/-- Distinguishing advantage of a deterministic one-way protocol on `(Y, N)`. -/
def DetOneWayProto.advantage {XA XB : Type*} (P : DetOneWayProto XA XB)
    (Y N : PMF (XA × XB)) : ℝ :=
  |P.acceptProb Y - P.acceptProb N|

lemma DetOneWayProto.advantage_eq_abs {XA XB : Type*} (P : DetOneWayProto XA XB)
    (Y N : PMF (XA × XB)) :
    P.advantage Y N = |P.acceptProb Y - P.acceptProb N| := by rfl

/-- Acceptance probability of a randomized one-way protocol `proto` under input distribution `D`. -/
def RandOneWayProto.acceptProb {XA XB : Type*} (proto : RandOneWayProto XA XB)
    (D : PMF (XA × XB)) : ℝ :=
  (((D.bind fun x ↦ proto.dist.map fun P ↦ P.eval x)) true).toReal

lemma RandOneWayProto.acceptProb_eq_toReal {XA XB : Type*} (proto : RandOneWayProto XA XB)
    (D : PMF (XA × XB)) :
    proto.acceptProb D = (((D.bind fun x ↦ proto.dist.map fun P ↦ P.eval x)) true).toReal := by rfl

/-- A randomized one-way protocol `proto` solves `(Y, N)` with advantage `δ` if its acceptance
probabilities under `Y` and `N` differ by at least `δ` (`files/01-prelims.tex:142–145`). -/
def RandOneWayProto.Solves {XA XB : Type*} (proto : RandOneWayProto XA XB)
    (Y N : PMF (XA × XB)) (δ : ℝ) : Prop :=
  δ ≤ |proto.acceptProb Y - proto.acceptProb N|

lemma RandOneWayProto.solves_iff {XA XB : Type*} (proto : RandOneWayProto XA XB)
    (Y N : PMF (XA × XB)) (δ : ℝ) :
    proto.Solves Y N δ ↔ δ ≤ |proto.acceptProb Y - proto.acceptProb N| := by rfl

/-- **Yao's minimax averaging for one-way protocols** (`files/04-lb-proof.tex:61`): if a randomized
one-way protocol `proto` solves `(Y, N)` with strictly positive advantage `δ > 0` (or `≥ δ`), then
  some
deterministic protocol `P` in its support uses at most `proto.len` bits and achieves advantage at
  least
`δ`. -/
theorem RandOneWayProto.exists_det_of_solves {XA XB : Type*} {proto : RandOneWayProto XA XB}
    {Y N : PMF (XA × XB)} {δ : ℝ} (hsol : proto.Solves Y N δ) :
    ∃ P ∈ proto.dist.support, P.len ≤ proto.len ∧ δ ≤ P.advantage Y N := by
  have hswap : ∀ D : PMF (XA × XB),
      proto.acceptProb D = ∑' P : DetOneWayProto XA XB, (proto.dist P).toReal * P.acceptProb D :=
        fun D ↦ by
    have henn : ((D.bind fun x ↦ proto.dist.map fun P ↦ P.eval x) true) =
        ∑' P : DetOneWayProto XA XB, proto.dist P * ((D.map P.eval) true) := by
      simp_rw [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun P ↦ tsum_congr fun x ↦ ?_
      split_ifs <;> simp [mul_comm]
    rw [RandOneWayProto.acceptProb, henn, ENNReal.tsum_toReal_eq
      (fun P ↦ ENNReal.mul_ne_top (proto.dist.apply_ne_top P) (PMF.apply_ne_top _ _))]
    exact tsum_congr fun P ↦
      ENNReal.toReal_mul
  have hsumm_dist : Summable fun P ↦ (proto.dist P).toReal :=
    ENNReal.summable_toReal (by rw [proto.dist.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumm : ∀ D : PMF (XA × XB),
      Summable fun P : DetOneWayProto XA XB ↦ (proto.dist P).toReal * P.acceptProb D := fun D ↦
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun P ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by
          simpa using PMF.coe_le_one (D.map P.eval) true)))
      hsumm_dist
  have hsumm_adv : Summable fun P : DetOneWayProto XA XB ↦
      (proto.dist P).toReal * P.advantage Y N :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      (fun P ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by
        have hY0 : 0 ≤ P.acceptProb Y := ENNReal.toReal_nonneg
        have hY1 : P.acceptProb Y ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by
            simpa using PMF.coe_le_one (Y.map P.eval) true)
        have hN0 : 0 ≤ P.acceptProb N := ENNReal.toReal_nonneg
        have hN1 : P.acceptProb N ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by
            simpa using PMF.coe_le_one (N.map P.eval) true)
        exact abs_le.mpr ⟨by linarith, by linarith⟩))
      hsumm_dist
  have hav : δ ≤ ∑' P, (proto.dist P).toReal * P.advantage Y N := by
    refine hsol.trans ?_
    rw [hswap Y, hswap N, ← (hsumm Y).tsum_sub (hsumm N)]
    have hnorm : Summable fun P ↦ ‖(proto.dist P).toReal * (P.acceptProb Y - P.acceptProb N)‖ := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        DetOneWayProto.advantage] using hsumm_adv
    calc |∑' P, ((proto.dist P).toReal * P.acceptProb Y - (proto.dist P).toReal * P.acceptProb N)|
        = ‖∑' P, (proto.dist P).toReal * (P.acceptProb Y - P.acceptProb N)‖ := by
          simp_rw [← mul_sub, Real.norm_eq_abs]
      _ ≤ ∑' P, ‖(proto.dist P).toReal * (P.acceptProb Y - P.acceptProb N)‖ :=
          norm_tsum_le_tsum_norm hnorm
      _ = ∑' P, (proto.dist P).toReal * P.advantage Y N :=
          tsum_congr fun P ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]; rfl
  by_contra! hno
  obtain ⟨P₀, hP₀⟩ := proto.dist.support_nonempty
  have hP₀_pos : 0 < (proto.dist P₀).toReal :=
    ENNReal.toReal_pos hP₀ (proto.dist.apply_ne_top P₀)
  have hsum_one : ∑' P, (proto.dist P).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun P ↦ proto.dist.apply_ne_top P), proto.dist.tsum_coe,
      ENNReal.toReal_one]
  have hlt : (∑' P, (proto.dist P).toReal * P.advantage Y N) <
      ∑' P, (proto.dist P).toReal * δ := by
    refine hsumm_adv.tsum_lt_tsum (i := P₀) (fun P ↦ ?_)
      (mul_lt_mul_of_pos_left (hno P₀ hP₀ (proto.len_le P₀ hP₀)) hP₀_pos) (hsumm_dist.mul_right δ)
    by_cases hP : P ∈ proto.dist.support
    · exact mul_le_mul_of_nonneg_left (hno P hP (proto.len_le P hP)).le ENNReal.toReal_nonneg
    · rw [PMF.mem_support_iff, not_not] at hP; simp [hP]
  rw [tsum_mul_right, hsum_one, one_mul] at hlt
  linarith

/-- Deterministic acceptance-probability gap is bounded by total variation `dist Y N`. -/
lemma DetOneWayProto.advantage_le_dist {XA XB : Type*} [Fintype XA] [Fintype XB]
    (P : DetOneWayProto XA XB) (Y N : PMF (XA × XB)) :
    P.advantage Y N ≤ dist Y N := by
  have heq : ∀ D : PMF (XA × XB),
      P.acceptProb D = ∑ x : XA × XB, (D x).toReal * (if P.eval x then 1 else 0) := fun D ↦ by
    rw [DetOneWayProto.acceptProb, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> simp [D.apply_ne_top]]
    refine Finset.sum_congr rfl fun x _ ↦ by cases P.eval x <;> simp
  rw [DetOneWayProto.advantage, heq Y, heq N]
  exact expect_sub_le_dist Y N (fun x ↦ if P.eval x then 1 else 0)
    fun x ↦ by split_ifs <;> norm_num

end OneWayProtocols

/-! ### Section 1.4: Analytical and Combinatorial Tools (`files/01-prelims.tex:147–227`) -/

section AnalyticalTools

/-- **Lemma 1.4 (Triangle inequality)** (`\label{lemma:rv-triangle}`,
`files/01-prelims.tex:151–153`):
for any finite distributions `Y, N, Z ∈ Δ(Ω)`, `‖Y - N‖_tv ≥ ‖Y - Z‖_tv - ‖Z - N‖_tv`. -/
theorem tv_reverse_triangle {Ω : Type*} [Fintype Ω] (Y N Z : PMF Ω) :
    dist Y Z - dist Z N ≤ dist Y N := by
  linarith [dist_triangle Y N Z, dist_comm Z N]

/-- **Lemma 1.5 (Data processing inequality)** (`\label{lemma:data-processing}`,
`files/01-prelims.tex:155–157`): for finite distributions `Y, N ∈ Δ(Ω)`, an independent random
variable `Z ∈ Δ(Ω')`, and any function `g : Ω → Ω' → Ω''`,
`‖g(Y, Z) - g(N, Z)‖_tv ≤ ‖Y - N‖_tv`. -/
theorem tv_data_processing {Ω Ω' Ω'' : Type*} [Fintype Ω] [Fintype Ω'']
    (Y N : PMF Ω) (Z : PMF Ω') (g : Ω → Ω' → Ω'') :
    dist (Y.bind fun y ↦ Z.map (g y)) (N.bind fun n ↦ Z.map (g n)) ≤ dist Y N :=
  Cslib.Probability.PMF.dist_bind_le Y N fun x ↦ Z.map (g x)

/-- Elementary logarithmic Chernoff exponent bound
`δ - (1 + δ) * log (1 + δ) ≤ -δ ^ 2 / (2 * (1 + δ))` for all `δ ≥ 0`. -/
private lemma chernoff_kl_upper {δ : ℝ} (hδ : 0 ≤ δ) :
    δ - (1 + δ) * Real.log (1 + δ) ≤ -(δ ^ 2 / (2 * (1 + δ))) := by
  let g : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - x - x ^ 2 / (2 * (1 + x))
  let g' : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x * (2 + x)) / (2 * (1 + x) ^ 2)
  have hderiv_g : ∀ x ≥ (0 : ℝ), HasDerivAt g (g' x) x := fun x hx ↦ by
    have h1 : 0 < 1 + x := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have hdlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + x)⁻¹ x := by
      simpa using hd1.log h1.ne'
    have hdmul : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t)) (Real.log (1 + x) + 1) x := by
      convert hd1.mul hdlog using 1
      rw [one_mul, mul_inv_cancel₀ h1.ne']
    have hdfrac : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * (1 + t)))
        ((x * (2 + x)) / (2 * (1 + x) ^ 2)) x := by
      have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t)) 2 x := by
        simpa using hd1.const_mul 2
      convert hnum.div hden (by positivity) using 1
      field_simp [h1.ne']; ring
    convert (hdmul.sub (hasDerivAt_id' x)).sub hdfrac using 1
    simp only [g']; ring
  have hderiv_g' : ∀ x ≥ (0 : ℝ),
      HasDerivAt g' ((x * (2 + x)) / (1 + x) ^ 3) x := fun x hx ↦ by
    have h1 : 0 < 1 + x := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have hdlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + x)⁻¹ x := by
      simpa using hd1.log h1.ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ t * (2 + t)) (2 + 2 * x) x := by
      have hm := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_add 2)
      rw [show 1 * (2 + x) + x * 1 = 2 + 2 * x by ring] at hm
      exact hm
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t) ^ 2) (4 * (1 + x)) x := by
      convert ((hd1.pow 2).const_mul 2) using 1; ring
    convert hdlog.sub (hnum.div hden (by positivity)) using 1
    field_simp [h1.ne']; ring
  have hg'_nn : ∀ x ≥ (0 : ℝ), 0 ≤ g' x := fun x hx ↦ by
    have hmono : MonotoneOn g' (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun t ht ↦ (hderiv_g' t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv_g' t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht ↦ by have ht0 : 0 ≤ t := interior_subset ht; positivity)
    have h0 : g' 0 = 0 := by simp [g']
    exact h0 ▸ hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  have hmono_g : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv_g t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv_g t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hg'_nn t (interior_subset ht))
  have hg0 : g 0 = 0 := by simp [g]
  have hge := hg0 ▸ hmono_g (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hδ hδ
  dsimp [g] at hge
  linarith

/-- Conditional upper-envelope condition `𝔼[X_k | X_0, ..., X_{k-1}] ≤ p` for a tuple of Bernoulli
random variables `X : Fin n → Ω → Bool` under a finite distribution `D : PMF Ω`, written in the
multiplication-cleared form `Pr[prefix = a ∧ X_k = true] ≤ p * Pr[prefix = a]` so zero-probability
prefixes require no division (`files/01-prelims.tex:161–162`). -/
@[expose]
def HasCondBernoulliUpper {Ω : Type*} [Fintype Ω] (D : PMF Ω) {n : ℕ}
    (X : Fin n → Ω → Bool) (p : ℝ) : Prop :=
  ∀ (k : Fin n) (pref : {i : Fin n // i < k} → Bool),
    (∑ ω ∈ Finset.univ.filter (fun ω ↦ (∀ i : {i : Fin n // i < k}, X i.1 ω = pref i) ∧
        X k ω = true), (D ω).toReal) ≤
      p * ∑ ω ∈ Finset.univ.filter (fun ω ↦ ∀ i : {i : Fin n // i < k}, X i.1 ω = pref i),
        (D ω).toReal

/-- Conditional lower-envelope condition `𝔼[X_k | X_0, ..., X_{k-1}] ≥ p` for Bernoulli random
variables `X : Fin n → Ω → Bool` under `D : PMF Ω` (`files/01-prelims.tex:167–168`). -/
@[expose]
def HasCondBernoulliLower {Ω : Type*} [Fintype Ω] (D : PMF Ω) {n : ℕ}
    (X : Fin n → Ω → Bool) (p : ℝ) : Prop :=
  ∀ (k : Fin n) (pref : {i : Fin n // i < k} → Bool),
    p * (∑ ω ∈ Finset.univ.filter (fun ω ↦ ∀ i : {i : Fin n // i < k}, X i.1 ω = pref i),
        (D ω).toReal) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ (∀ i : {i : Fin n // i < k}, X i.1 ω = pref i) ∧
        X k ω = true), (D ω).toReal

/-- Sum `∑_{i=0}^{n-1} X_i(ω)` of `n` Bernoulli `{0, 1}`-valued random variables. -/
@[expose]
def bernoulliSum {Ω : Type*} {n : ℕ} (X : Fin n → Ω → Bool) (ω : Ω) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ X i ω = true).card

lemma bernoulliSum_eq_card {Ω : Type*} {n : ℕ} (X : Fin n → Ω → Bool) (ω : Ω) :
    bernoulliSum X ω = (Finset.univ.filter fun i : Fin n ↦ X i ω = true).card := by rfl

private lemma mgf_cond_bernoulli_le {Ω : Type*} [Fintype Ω] (D : PMF Ω) {n : ℕ}
    {X : Fin n → Ω → Bool} {p : ℝ} (hcond : HasCondBernoulliUpper D X p)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ (m : ℕ) (hmn : m ≤ n),
      (∑ ω : Ω, (D ω).toReal *
        Real.exp (t * ((Finset.univ.filter fun i : Fin m ↦
          X (Fin.castLE hmn i) ω = true).card : ℝ))) ≤
      Real.exp ((m : ℝ) * p * (Real.exp t - 1)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have hsum : ∑ ω : Ω, (D ω).toReal = 1 := by
      have h := congrArg ENNReal.toReal D.tsum_coe
      rwa [tsum_fintype, ENNReal.toReal_sum fun i _ ↦ D.apply_ne_top i, ENNReal.toReal_one] at h
    simp [hsum]
  | succ m ih =>
    intro hmn
    have hmn' : m ≤ n := Nat.le_of_succ_le hmn
    let k : Fin n := ⟨m, hmn⟩
    let prevCount (ω : Ω) : ℕ :=
      (Finset.univ.filter fun i : Fin m ↦ X (Fin.castLE hmn' i) ω = true).card
    have hstep_card : ∀ ω : Ω,
        ((Finset.univ.filter fun i : Fin (m + 1) ↦ X (Fin.castLE hmn i) ω = true).card : ℝ) =
          (prevCount ω : ℝ) + if X k ω = true then 1 else 0 := fun ω ↦ by
      have hsum1 : (Finset.univ.filter fun i : Fin (m + 1) ↦
          X (Fin.castLE hmn i) ω = true).card =
          ∑ i : Fin (m + 1), if X (Fin.castLE hmn i) ω = true then 1 else 0 := by
        simp [Finset.sum_boole]
      have hsum2 : prevCount ω =
          ∑ i : Fin m, if X (Fin.castLE hmn' i) ω = true then 1 else 0 := by
        simp [prevCount, Finset.sum_boole]
      have hcs : ∀ i : Fin m, Fin.castLE hmn i.castSucc = Fin.castLE hmn' i := fun _ ↦ rfl
      rw [hsum1, Fin.sum_univ_castSucc]; simp_rw [hcs]; rw [← hsum2]
      push_cast; rfl
    let prefOf (ω : Ω) : {i : Fin n // i < k} → Bool := fun i ↦ X i.1 ω
    have hprev_eq : ∀ pref : {i : Fin n // i < k} → Bool, ∀ ω : Ω, prefOf ω = pref →
        prevCount ω = (Finset.univ.filter fun i : {i : Fin n // i < k} ↦ pref i = true).card :=
      fun pref ω hω ↦ by
        rw [← hω]
        let e : Fin m ≃ {i : Fin n // i < k} :=
          { toFun := fun j ↦ ⟨Fin.castLE hmn' j, j.isLt⟩
            invFun := fun i ↦ ⟨i.1.val, i.2⟩
            left_inv := fun _ ↦ Fin.ext rfl
            right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
        dsimp only [prevCount]; rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr
          { toFun := fun j ↦ ⟨e j.1, j.2⟩
            invFun := fun i ↦ ⟨e.symm i.1, by
              exact i.2⟩
            left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
            right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) }
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset Ω)) (t := Finset.univ) (g := prefOf)
      (f := fun ω ↦ (D ω).toReal *
        Real.exp (t * ((Finset.univ.filter fun i : Fin (m + 1) ↦
          X (Fin.castLE hmn i) ω = true).card : ℝ)))
      (fun _ _ ↦ Finset.mem_univ _)
    have hper_pref : ∀ pref : {i : Fin n // i < k} → Bool,
        (∑ ω ∈ Finset.univ.filter (fun ω ↦ prefOf ω = pref),
          (D ω).toReal * Real.exp (t * ((Finset.univ.filter fun i : Fin (m + 1) ↦
            X (Fin.castLE hmn i) ω = true).card : ℝ))) ≤
        Real.exp (p * (Real.exp t - 1)) *
          ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefOf ω = pref),
            (D ω).toReal * Real.exp (t * (prevCount ω : ℝ)) := fun pref ↦ by
      let c : ℝ := ((Finset.univ.filter fun i : {i : Fin n // i < k} ↦ pref i = true).card : ℝ)
      let S := Finset.univ.filter fun ω : Ω ↦ ∀ i : {i : Fin n // i < k}, X i.1 ω = pref i
      let S₁ := Finset.univ.filter fun ω : Ω ↦
        (∀ i : {i : Fin n // i < k}, X i.1 ω = pref i) ∧ X k ω = true
      have hS_eq : Finset.univ.filter (fun ω ↦ prefOf ω = pref) = S := by
        ext ω; simp [S, prefOf, funext_iff]
      rw [hS_eq]
      have hlhs : (∑ ω ∈ S, (D ω).toReal * Real.exp (t * ((Finset.univ.filter fun i : Fin (m + 1) ↦
            X (Fin.castLE hmn i) ω = true).card : ℝ))) =
          Real.exp (t * c) * ((∑ ω ∈ S, (D ω).toReal) +
            (Real.exp t - 1) * ∑ ω ∈ S₁, (D ω).toReal) := by
        have hterm : ∀ ω ∈ S,
            (D ω).toReal * Real.exp (t * ((Finset.univ.filter fun i : Fin (m + 1) ↦
              X (Fin.castLE hmn i) ω = true).card : ℝ)) =
            Real.exp (t * c) * ((D ω).toReal +
              (Real.exp t - 1) * if X k ω = true then (D ω).toReal else 0) := fun ω hω ↦ by
          have hpc : (prevCount ω : ℝ) = c :=
            congrArg Nat.cast (hprev_eq pref ω (funext (Finset.mem_filter.mp hω).2))
          rw [hstep_card ω, hpc, mul_add, Real.exp_add]
          cases X k ω <;> simp <;> ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_filter]
        have hS₁ : S.filter (fun ω ↦ X k ω = true) = S₁ := by
          ext ω; simp [S, S₁]
        rw [hS₁]
      have hrhs : ∑ ω ∈ S, (D ω).toReal * Real.exp (t * (prevCount ω : ℝ)) =
          Real.exp (t * c) * ∑ ω ∈ S, (D ω).toReal := by
        have hterm : ∀ ω ∈ S, (D ω).toReal * Real.exp (t * (prevCount ω : ℝ)) =
            Real.exp (t * c) * (D ω).toReal := fun ω hω ↦ by
          rw [congrArg Nat.cast (hprev_eq pref ω (funext (Finset.mem_filter.mp hω).2)), mul_comm]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      rw [hlhs, hrhs, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have het : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
      have hc_le := mul_le_mul_of_nonneg_left (hcond k pref) het
      calc (∑ ω ∈ S, (D ω).toReal) + (Real.exp t - 1) * ∑ ω ∈ S₁, (D ω).toReal
          ≤ (1 + p * (Real.exp t - 1)) * ∑ ω ∈ S, (D ω).toReal := by linarith
        _ ≤ Real.exp (p * (Real.exp t - 1)) * ∑ ω ∈ S, (D ω).toReal :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (p * (Real.exp t - 1))])
              (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    have hfib_prev := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset Ω)) (t := Finset.univ) (g := prefOf)
      (f := fun ω ↦ (D ω).toReal * Real.exp (t * (prevCount ω : ℝ)))
      (fun _ _ ↦ Finset.mem_univ _)
    calc ∑ ω : Ω, (D ω).toReal * Real.exp (t * ((Finset.univ.filter fun i : Fin (m + 1) ↦
            X (Fin.castLE hmn i) ω = true).card : ℝ))
        ≤ ∑ pref, Real.exp (p * (Real.exp t - 1)) *
            ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefOf ω = pref),
              (D ω).toReal * Real.exp (t * (prevCount ω : ℝ)) := by
          rw [← hfib]; exact Finset.sum_le_sum fun pref _ ↦ hper_pref pref
      _ = Real.exp (p * (Real.exp t - 1)) *
            ∑ ω : Ω, (D ω).toReal * Real.exp (t * (prevCount ω : ℝ)) := by
          rw [← Finset.mul_sum, hfib_prev]
      _ ≤ Real.exp (p * (Real.exp t - 1)) * Real.exp ((m : ℝ) * p * (Real.exp t - 1)) :=
          mul_le_mul_of_nonneg_left (ih hmn') (Real.exp_pos _).le
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * p * (Real.exp t - 1)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Lemma 1.6** (`\label{lem:conc-ub}`, `files/01-prelims.tex:161–163`; Kapralov and Krachun,
STOC 2019, Lemma 2.5): if `X_1, ..., X_n` are `{0, 1}`-valued random variables satisfying
`𝔼[X_k | X_1, ..., X_{k-1}] ≤ p` for `p ∈ (0, 1)`, `μ = n * p`, and `Δ > 0`, then
`Pr[∑ X_i ≥ μ + Δ] ≤ exp(-Δ ^ 2 / (2 * (μ + Δ)))`. -/
theorem adaptive_bernoulli_upper_tail {Ω : Type*} [Fintype Ω] (D : PMF Ω) {n : ℕ}
    {X : Fin n → Ω → Bool} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hcond : HasCondBernoulliUpper D X p) {Δ : ℝ} (hΔ : 0 < Δ) :
    let μ : ℝ := (n : ℝ) * p
    (∑ ω ∈ Finset.univ.filter (fun ω ↦ μ + Δ ≤ (bernoulliSum X ω : ℝ)), (D ω).toReal) ≤
      Real.exp (-(Δ ^ 2 / (2 * (μ + Δ)))) := by
  intro μ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hμ0 : μ = 0 := by simp [μ]
    have hempty : Finset.univ.filter (fun ω : Ω ↦ μ + Δ ≤ (bernoulliSum X ω : ℝ)) = ∅ := by
      ext ω; simp [bernoulliSum, hμ0, not_le_of_gt hΔ]
    rw [hempty, Finset.sum_empty]; exact (Real.exp_pos _).le
  have hμ_pos : 0 < μ := mul_pos (Nat.cast_pos.mpr hn) hp.1
  let δ : ℝ := Δ / μ
  have hδ_pos : 0 < δ := div_pos hΔ hμ_pos
  let t : ℝ := Real.log (1 + δ)
  have ht_nn : 0 ≤ t := Real.log_nonneg (by linarith)
  have hmgf := mgf_cond_bernoulli_le D hcond ht_nn n le_rfl
  have hcast_eq : ∀ ω : Ω,
      (Finset.univ.filter fun i : Fin n ↦ X (Fin.castLE le_rfl i) ω = true).card =
        bernoulliSum X ω := fun _ ↦ rfl
  simp_rw [hcast_eq] at hmgf
  let E := Finset.univ.filter (fun ω : Ω ↦ μ + Δ ≤ (bernoulliSum X ω : ℝ))
  have hmarkov : Real.exp (t * (μ + Δ)) * (∑ ω ∈ E, (D ω).toReal) ≤
      ∑ ω : Ω, (D ω).toReal * Real.exp (t * (bernoulliSum X ω : ℝ)) := by
    rw [Finset.mul_sum]
    calc ∑ ω ∈ E, Real.exp (t * (μ + Δ)) * (D ω).toReal
        ≤ ∑ ω ∈ E, (D ω).toReal * Real.exp (t * (bernoulliSum X ω : ℝ)) :=
          Finset.sum_le_sum fun ω hω ↦ by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 ht_nn))
              ENNReal.toReal_nonneg
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  have hexp_t : Real.exp t - 1 = δ := by
    rw [Real.exp_log (by linarith)]; ring
  have hprob : (∑ ω ∈ E, (D ω).toReal) ≤ Real.exp (μ * (δ - (1 + δ) * Real.log (1 + δ))) := by
    rw [← le_div_iff₀' (Real.exp_pos _)] at hmarkov
    refine hmarkov.trans ?_
    have hdiv := div_le_div_of_nonneg_right hmgf (Real.exp_pos (t * (μ + Δ))).le
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub, hexp_t]
    congr 1
    have hμΔ : μ + Δ = μ * (1 + δ) := by dsimp [δ]; field_simp [hμ_pos.ne']
    rw [hμΔ]; change μ * δ - t * (μ * (1 + δ)) = μ * (δ - (1 + δ) * t); ring
  refine hprob.trans (Real.exp_le_exp.mpr ?_)
  have hkl := mul_le_mul_of_nonneg_left (chernoff_kl_upper hδ_pos.le) hμ_pos.le
  refine hkl.trans_eq ?_
  have h1δ : 0 < 1 + δ := by linarith
  dsimp [δ]
  field_simp [hμ_pos.ne', h1δ.ne', (add_pos hμ_pos hΔ).ne']

/-- **Lemma 1.7** (`\label{lem:conc-lb}`, `files/01-prelims.tex:167–174`): if `X_1, ..., X_n` are
`{0, 1}`-valued random variables satisfying `𝔼[X_k | X_1, ..., X_{k-1}] ≥ p` for `p ∈ (0, 1)`,
`μ = n * p`, and `Δ > 0`, then `Pr[∑ X_i ≤ μ - Δ] ≤ exp(-Δ ^ 2 / (2 * (n - (μ - Δ))))`. -/
theorem adaptive_bernoulli_lower_tail {Ω : Type*} [Fintype Ω] (D : PMF Ω) {n : ℕ}
    {X : Fin n → Ω → Bool} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hcond : HasCondBernoulliLower D X p) {Δ : ℝ} (hΔ : 0 < Δ) :
    let μ : ℝ := (n : ℝ) * p
    (∑ ω ∈ Finset.univ.filter (fun ω ↦ (bernoulliSum X ω : ℝ) ≤ μ - Δ), (D ω).toReal) ≤
      Real.exp (-(Δ ^ 2 / (2 * ((n : ℝ) - (μ - Δ))))) := by
  intro μ
  let Y : Fin n → Ω → Bool := fun i ω ↦ !(X i ω)
  have hq : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hcondY : HasCondBernoulliUpper D Y (1 - p) := fun k pref ↦ by
    let pref' : {i : Fin n // i < k} → Bool := fun i ↦ !(pref i)
    have hS : (Finset.univ.filter fun ω ↦ ∀ i : {i : Fin n // i < k}, Y i.1 ω = pref i) =
        Finset.univ.filter (fun ω ↦ ∀ i : {i : Fin n // i < k}, X i.1 ω = pref' i) := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y, pref']
      exact ⟨fun h i ↦ by simpa using congrArg Bool.not (h i),
        fun h i ↦ by simp [h i]⟩
    have hadd :
        (∑ ω ∈ Finset.univ.filter (fun ω ↦
            (∀ i : {i : Fin n // i < k}, X i.1 ω = pref' i) ∧ X k ω = true), (D ω).toReal) +
        (∑ ω ∈ Finset.univ.filter (fun ω ↦
            (∀ i : {i : Fin n // i < k}, Y i.1 ω = pref i) ∧ Y k ω = true), (D ω).toReal) =
        ∑ ω ∈ Finset.univ.filter (fun ω ↦ ∀ i : {i : Fin n // i < k}, X i.1 ω = pref' i),
          (D ω).toReal := by
      have hY_false : (Finset.univ.filter fun ω ↦
          (∀ i : {i : Fin n // i < k}, Y i.1 ω = pref i) ∧ Y k ω = true) =
          (Finset.univ.filter fun ω ↦
            ∀ i : {i : Fin n // i < k}, X i.1 ω = pref' i).filter (fun ω ↦ ¬ (X k ω = true)) := by
        ext ω
        have hmem := congrArg (ω ∈ ·) hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        rw [hmem]; simp [Y]
      have hX_true : (Finset.univ.filter fun ω ↦
          (∀ i : {i : Fin n // i < k}, X i.1 ω = pref' i) ∧ X k ω = true) =
          (Finset.univ.filter fun ω ↦
            ∀ i : {i : Fin n // i < k}, X i.1 ω = pref' i).filter (fun ω ↦ X k ω = true) := by
        ext ω; simp
      rw [hX_true, hY_false]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    rw [hS]
    linarith [hcond k pref']
  have hsum_compl : ∀ ω : Ω, (bernoulliSum Y ω : ℝ) = (n : ℝ) - (bernoulliSum X ω : ℝ) := fun ω ↦ by
    have hnat : bernoulliSum X ω + bernoulliSum Y ω = n := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ X i ω = true)
      simpa [bernoulliSum, Y] using h
    have hreal : (bernoulliSum X ω : ℝ) + (bernoulliSum Y ω : ℝ) = n := by exact_mod_cast hnat
    linarith
  have hfilt : (Finset.univ.filter fun ω ↦ (bernoulliSum X ω : ℝ) ≤ μ - Δ) =
      Finset.univ.filter (fun ω ↦ (n : ℝ) * (1 - p) + Δ ≤ (bernoulliSum Y ω : ℝ)) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsum_compl]
    constructor <;> intro h <;> linarith [show μ = (n : ℝ) * p from rfl]
  rw [hfilt]
  exact (adaptive_bernoulli_upper_tail D hq hcondY hΔ).trans_eq
    (by congr 3; dsimp [μ]; ring)

/-- **Proposition 1.8 (Parseval's identity)** (`\label{lemma:parseval}`,
`files/01-prelims.tex:182–184`): `‖f‖₂² = q^n ∑_{ℓ=0}^n W^ℓ[f]` for every `f : ℤ_q^n → ℂ`. -/
theorem parseval_identity {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) :
    QaryFourier.l2NormSq f =
      (q : ℝ) ^ n * ∑ ℓ ∈ Finset.range (n + 1), QaryFourier.fourierWeight f ℓ :=
  QaryFourier.parseval f

/-- **Lemma 1.9 — Counterexample to uniform constant** (`\label{lemma:low-fourier-bound}`,
`files/01-prelims.tex:188–190`; see `README.md` `## Formalization Notes`): no single constant
`ζ > 0` independent of `q` satisfies `(q^(2n) / ‖f‖₀²) * W^ℓ[f] ≤ (ζ c / ℓ)^ℓ` across all
`q ≥ 2`, refuted by the Dirac indicator `f = 1_{0}` on `ℤ_q^1` with `n = c = ℓ = 1`. -/
theorem not_exists_uniform_low_fourier_bound :
    ¬ ∃ ζ : ℝ, 0 < ζ ∧ ∀ (q : ℕ) (hq_nz : NeZero q), 2 ≤ q →
      ∀ (n c ℓ : ℕ) (f : (Fin n → ZMod q) → ℂ),
        1 ≤ c → c ≤ n → 1 ≤ ℓ → ℓ ≤ 4 * c → (∀ x, ‖f x‖ ≤ 1) →
          (q : ℝ) ^ (n - c) ≤ (@QaryFourier.supportCard q n hq_nz f : ℝ) →
          ((q : ℝ) ^ (2 * n) / (@QaryFourier.supportCard q n hq_nz f : ℝ) ^ 2) *
              @QaryFourier.fourierWeight q n hq_nz f ℓ ≤
            ((ζ * (c : ℝ)) / (ℓ : ℝ)) ^ ℓ := by
  rintro ⟨ζ, _, hζ⟩
  obtain ⟨q, hq_nz, hq2, n, c, ℓ, f, hc, hcn, hℓ, hℓc, hfn, hfs, hlt⟩ :=
    QaryFourier.not_exists_uniform_low_level_fourierWeight_const ζ
  exact (not_le_of_gt hlt) (hζ q hq_nz hq2 n c ℓ f hc hcn hℓ hℓc hfn hfs)

/-- **Lemma 1.9 (Low-level Fourier weight bound, `q`-dependent constant)**
(`\label{lemma:low-fourier-bound}`, `files/01-prelims.tex:188–190`, Chou et al., STOC 2022,
Lemma 2.11): for every `q ≥ 2`, there exists `ζ > 0` (explicitly `ζ = 4 * q ^ 2`) such that every
`f : ℤ_q^n → 𝔻` with `q^n ≤ q^c ‖f‖₀`, `c ≥ 1`, and `1 ≤ ℓ ≤ 4 c` satisfies
`(q^(2n) / ‖f‖₀²) * W^ℓ[f] ≤ (ζ c / ℓ)^ℓ`. -/
theorem exists_low_fourier_bound (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ ζ : ℝ, 0 < ζ ∧
      ∀ (n c ℓ : ℕ) (f : (Fin n → ZMod q) → ℂ),
        1 ≤ c → 1 ≤ ℓ → ℓ ≤ 4 * c → (∀ x, ‖f x‖ ≤ 1) →
          (q : ℝ) ^ n ≤ (q : ℝ) ^ c * (QaryFourier.supportCard f : ℝ) →
          ((q : ℝ) ^ (2 * n) / (QaryFourier.supportCard f : ℝ) ^ 2) *
              QaryFourier.fourierWeight f ℓ ≤
            ((ζ * (c : ℝ)) / (ℓ : ℝ)) ^ ℓ :=
  ⟨4 * (q : ℝ) ^ 2, by positivity, fun _ _ _ _ hc hℓ hℓc hfn hfs ↦
    QaryFourier.low_level_fourierWeight_le hq hc hℓ hℓc hfn hfs⟩

/-- **Lemma 1.10 (Total variation to Fourier weights)** (`\label{lemma:tv-to-fourier}`,
`files/01-prelims.tex:192–198`): for any distribution `Z ∈ Δ(ℤ_q^m)`,
`‖Z - Unif(ℤ_q^m)‖_tv ^ 2 ≤ q^(2m) * ∑_{ℓ=1}^m W^ℓ[Z]`. -/
theorem tv_sq_le_fourier_weights {q m : ℕ} [NeZero q] (Z : PMF (Fin m → ZMod q)) :
    dist Z (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod q)) ^ 2 ≤
      (q : ℝ) ^ (2 * m) *
        ∑ ℓ ∈ Finset.Icc 1 m, QaryFourier.fourierWeight (fun x ↦ ((Z x).toReal : ℂ)) ℓ := by
  have hsum : ∑ x : Fin m → ZMod q, (Z x).toReal = 1 := by
    have h := congrArg ENNReal.toReal Z.tsum_coe
    rwa [tsum_fintype, ENNReal.toReal_sum fun i _ ↦ Z.apply_ne_top i, ENNReal.toReal_one] at h
  have hdist : dist Z (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod q)) =
      (1 / 2 : ℝ) * ∑ x : Fin m → ZMod q, |(Z x).toReal - ((q : ℝ) ^ m)⁻¹| := by
    rw [Cslib.Probability.PMF.dist_eq, div_eq_inv_mul, one_div]
    congr 2; ext x
    simp [Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card]
  rw [hdist]
  exact QaryFourier.tv_sq_le_sum_fourierWeight (fun x ↦ (Z x).toReal) hsum

/-- A `k`-uniform hypergraph on `[n]` with `m` ordered hyperedges
(`\label{sec:model:hypergraphs}`, `files/01-prelims.tex:202`). -/
abbrev KHypergraph (k n m : ℕ) : Type := Fin m → KHyperedge k n

/-- Uniform random `k`-uniform hypergraph distribution `𝒢_{k, m}(n)` with `m` independent random
`k`-hyperedges on `[n]` (`m = ⌊α n⌋` for `𝒢_{k, α}(n)`, `files/01-prelims.tex:202`). -/
def randomHypergraphPMF (k n m : ℕ) (hkn : k ≤ n) : PMF (KHypergraph k n m) :=
  let _ : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  Cslib.Probability.PMF.uniformOfFintype (KHypergraph k n m)

@[simp]
lemma randomHypergraphPMF_apply_toReal {k n m : ℕ} (hkn : k ≤ n) (G : KHypergraph k n m) :
    ((randomHypergraphPMF k n m hkn) G).toReal = (Fintype.card (KHypergraph k n m) : ℝ)⁻¹ := by
  simp [randomHypergraphPMF, Cslib.Probability.PMF.uniformOfFintype_apply]

lemma randomHypergraphPMF_apply {k n m : ℕ} (hkn : k ≤ n) (G : KHypergraph k n m) :
    (randomHypergraphPMF k n m hkn) G = (Fintype.card (KHyperedge k n) : ℝ≥0∞)⁻¹ ^ m := by
  simp [randomHypergraphPMF, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.inv_pow]

/-- Vertex-hyperedge bipartite incidence graph `B_G` of a `k`-hypergraph `G` on left vertices
`Fin n` and right vertices `Fin m`, with `u ∈ Fin n` adjacent to `j ∈ Fin m` iff `u` occurs in
`G j` (`files/01-prelims.tex:206`). -/
def incidenceGraph {k n m : ℕ} (G : KHypergraph k n m) : SimpleGraph (Fin n ⊕ Fin m) where
  Adj a b :=
    match a, b with
    | Sum.inl u, Sum.inr j => ∃ r : Fin k, G j r = u
    | Sum.inr j, Sum.inl u => ∃ r : Fin k, G j r = u
    | _, _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h ↦ by cases a <;> exact h⟩

/-- Adjacency in `incidenceGraph G` between left vertex `u` and right vertex `j`. -/
@[simp]
lemma incidenceGraph_adj_inl_inr {k n m : ℕ} (G : KHypergraph k n m) (u : Fin n) (j : Fin m) :
    (incidenceGraph G).Adj (Sum.inl u) (Sum.inr j) ↔ ∃ r : Fin k, G j r = u := by rfl

/-- Adjacency in `incidenceGraph G` between right vertex `j` and left vertex `u`. -/
@[simp]
lemma incidenceGraph_adj_inr_inl {k n m : ℕ} (G : KHypergraph k n m) (j : Fin m) (u : Fin n) :
    (incidenceGraph G).Adj (Sum.inr j) (Sum.inl u) ↔ ∃ r : Fin k, G j r = u := by rfl

/-- Left vertices are pairwise non-adjacent in `incidenceGraph G`. -/
@[simp]
lemma incidenceGraph_not_adj_inl {k n m : ℕ} (G : KHypergraph k n m) (u v : Fin n) :
    ¬ (incidenceGraph G).Adj (Sum.inl u) (Sum.inl v) := id

/-- Right vertices are pairwise non-adjacent in `incidenceGraph G`. -/
@[simp]
lemma incidenceGraph_not_adj_inr {k n m : ℕ} (G : KHypergraph k n m) (i j : Fin m) :
    ¬ (incidenceGraph G).Adj (Sum.inr i) (Sum.inr j) := id

/-- **Section 1.5 (Waterman's Algorithm R reservoir sampling)** (`\label{sec:reservoir_sampling}`,
`files/01-prelims.tex:208–212`): every element enters the `k`-element reservoir with exact
probability `k / m`, and the sampled subset law matches the `k`-prefix of a uniform random
permutation. -/
theorem reservoir_sampling_summary {k m : ℕ} (hkm : k ≤ m) :
    (∀ i : Fin m,
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) ↦ i ∈ T),
        (ProbabilityTheory.reservoirSetPMF k m hkm T).toReal = (k : ℝ) / (m : ℝ)) ∧
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
        (fun π : Equiv.Perm (Fin m) ↦
          Finset.univ.image (fun j : Fin k ↦ π (Fin.castLE hkm j))) =
      ProbabilityTheory.reservoirSetPMF k m hkm :=
  ⟨ProbabilityTheory.reservoir_mem_prob hkm, ProbabilityTheory.reservoir_eq_uniform_perm_prefix hkm⟩

/-- **Section 1.6 (`GF(2^r)` `k`-wise independent hash family)**
(`\label{prelim:k-wise independence}`, `files/01-prelims.tex:214–227`): explicit power-of-two
polynomial-plus-projection `k`-wise independent hash family `Fin n → Fin (2 ^ ℓ)` of seed size
`2 ^ (k * max ℓ ⌈log₂ n⌉)`. -/
theorem exists_power_of_two_kwise_hash (k n ℓ : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (H : ι → Fin n → Fin (2 ^ ℓ)),
      Cslib.Probability.IsKWiseIndependentHash k H ∧
        Fintype.card ι = 2 ^ (k * max ℓ (Nat.clog 2 n)) :=
  BinaryGaloisHash.exists_kWiseIndependentHash_fin_two_pow k n ℓ

end AnalyticalTools

end Papers.arxiv_2207_07158
