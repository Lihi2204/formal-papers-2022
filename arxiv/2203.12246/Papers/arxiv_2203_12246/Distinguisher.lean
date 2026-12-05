module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihuai Chen, Siyao Guo, Qian Li, Chengyu
   Lin, Xiaoming Sun, "New Distinguishers for Negation-Limited Weak Pseudorandom Functions",
   arXiv:2203.12246, https://arxiv.org/abs/2203.12246. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2203_12246.AlternatingNegation
public import Papers.arxiv_2203_12246.BasicInequalities
public import Papers.arxiv_2203_12246.CircuitArith
public import Papers.arxiv_2203_12246.SliceBasis
public import Papers.arxiv_2203_12246.SliceEstimator
public import Papers.arxiv_2203_12246.SliceFourier

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.BitVec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinguishers for Negation-Limited Weak Pseudorandom Functions

Formalization of Definition 1.1, Theorem 1.3 (`thm:distinguisher`), Proposition 4.1, and
Algorithm 1 (`alg:distinguisher`) of Chen, Guo, Li, Lin, and Sun, *New Distinguishers for
Negation-Limited Weak Pseudorandom Functions* (`arXiv:2203.12246`, `paper.tex:147-153, 167-172,
407-478`).

## Main definitions

* `Papers.arxiv_2203_12246.acceptProb`, `familyAcceptProb`, `randomAcceptProb`: acceptance
  probabilities of a De Morgan distinguisher circuit given random samples from an oracle, a keyed
  function family, or a uniformly random Boolean function.
* `Papers.arxiv_2203_12246.IsWeakPRF`: Definition 1.1 (`def:wprfs`, `paper.tex:147-153`),
  `(c, ε)`-security of a weak pseudorandom function family against non-uniform De Morgan circuits.
* `Papers.arxiv_2203_12246.sliceDistinguisherFn`: explicit fixed-point integer-arithmetic
  realization of Algorithm 1 (`alg:distinguisher`, `paper.tex:430-452`).

## Main results

* `Papers.arxiv_2203_12246.distinguisher_concentrated`: Proposition 4.1 (`paper.tex:415-418`),
  explicit De Morgan distinguisher circuit for `(t, d, 1/2)`-concentrated families.
* `Papers.arxiv_2203_12246.not_weakPRF_kMonotone`: Theorem 1.3 (`thm:distinguisher`,
  `paper.tex:167-172`), any family of `k`-monotone functions in the sub-linear regime
  `k log₂ n ≤ n / 2048` is not `(exp(O(n^{1/3} (k log₂ n)^{2/3})), 1/3)`-secure.
* `Papers.arxiv_2203_12246.uniformRandom_kMonotone_succ_secure`: boundary witness showing that
  when `k ≥ n + 1`, the uniform random function family is `k`-monotone and `(c, 0)`-secure for
  every `c`.
-/

public section

namespace Papers.arxiv_2203_12246

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Finset Real
open scoped BigOperators

/-! ### Definition 1.1: Weak Pseudorandom Functions (`def:wprfs`) -/

/-- Acceptance probability `Pr_{x ~ U^q}[D(x_1, h(x_1), …, x_q, h(x_q)) = true]` of a De Morgan
distinguisher circuit `D` given `q` i.i.d. uniform samples from `h : {0, 1}ⁿ → {0, 1}`. -/
noncomputable def acceptProb {n q : ℕ}
    (D : Circuit Boolean.signature (q * (n + 1)) 1) (h : BooleanFunction n) : ℝ :=
  ((PMF.uniformOfFintype (Fin q → BitString n)).toOuterMeasure
    {x | D.eval interpretation (packSamples fun j => (x j, h (x j))) 0 = true}).toReal

/-- Acceptance probability `Pr_{s ~ S, x ~ U^q}[D^{F_s} accepts]` of `D` against a keyed family
`(S, F)`. -/
noncomputable def familyAcceptProb {n q : ℕ} {ι : Type*} [Fintype ι]
    (S : PMF ι) (F : ι → BooleanFunction n)
    (D : Circuit Boolean.signature (q * (n + 1)) 1) : ℝ :=
  ∑ s : ι, (S s).toReal * acceptProb D (F s)

/-- Acceptance probability `Pr_{R ~ Unif, x ~ U^q}[D^R accepts]` of `D` against a uniformly random
Boolean function `R : {0, 1}ⁿ → {0, 1}`. -/
noncomputable def randomAcceptProb {n q : ℕ}
    (D : Circuit Boolean.signature (q * (n + 1)) 1) : ℝ :=
  familyAcceptProb (PMF.uniformOfFintype (BooleanFunction n)) id D

/-- **Definition 1.1** (`def:wprfs`, `paper.tex:147-153`): a keyed family `(S, F)` is a
`(c, ε)`-secure weak pseudorandom function (wPRF) if every non-uniform De Morgan distinguisher
circuit `D` reading `q ≤ c` uniform random examples with circuit size `≤ c` achieves advantage
`|Pr_s[D^{F_s} accepts] - Pr_R[D^R accepts]| ≤ ε`. -/
def IsWeakPRF {n : ℕ} {ι : Type*} [Fintype ι]
    (S : PMF ι) (F : ι → BooleanFunction n) (c : ℕ) (ε : ℝ) : Prop :=
  ∀ (q : ℕ) (D : Circuit Boolean.signature (q * (n + 1)) 1),
    q ≤ c → D.size ≤ c →
    |familyAcceptProb S F D - randomAcceptProb D| ≤ ε

/-- **Boundary witness for Theorem 1.3**: for every `n` and `k ≥ n + 1`, the uniformly random
Boolean function family is `k`-monotone and `(c, 0)`-secure against every circuit size `c`. -/
theorem uniformRandom_kMonotone_succ_secure (n k c : ℕ) (hk : n + 1 ≤ k) :
    (∀ f : BooleanFunction n, IsKMonotone k f) ∧
      IsWeakPRF (PMF.uniformOfFintype (BooleanFunction n)) id c 0 := by
  refine ⟨fun f => (all_boolean_isKMonotone_succ f).mono hk, fun q D _ _ => ?_⟩
  rw [randomAcceptProb, sub_self, abs_zero]

/-! ### Helper lemmas for overflow and gate-budget verification -/

/-- No-overflow verification for `sliceScoreWord` given an explicit ceiling `S_max < 2^w`. -/
private theorem distinguisher_no_overflow {n d L U m M_scale P_inv S_max w : ℕ} {p_min : ℝ}
    (hn1 : 1 ≤ n) (h4L : n ≤ 4 * L) (h4U : 4 * U ≤ 3 * n) (h8d : 8 * d ≤ n)
    (hm_pos : 0 < m) (hM_pos : 1 ≤ M_scale) (hP_pos : 1 ≤ P_inv) (hw_pos : 0 < w)
    (hp_pos : 0 < p_min)
    (hp_le : ∀ r ∈ Finset.Icc L U, p_min ≤ (n.choose r : ℝ) / (2 : ℝ) ^ n)
    (hP_inv_ge : 1 / p_min ≤ (P_inv : ℝ))
    (hS_eq : S_max = (n + 1) ^ d * M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d + n + 2)
    (hS_lt_2w : S_max < 2 ^ w) :
    ∀ r ∈ Finset.Icc L U, ∀ z : BitString (m * (n + 1)),
      (((topSetPairs n d).map fun p =>
        ((estAbsWord w m r p.2 z * estAbsWord w m r p.2 z) *
          BitVec.ofNat w (scaledWeight M_scale m n r p.1.1 p.2)).toNat).sum) < 2 ^ w ∧
      ∀ p ∈ topSetPairs n d,
        m * n ^ p.1.1 < 2 ^ w ∧
        (estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat < 2 ^ w ∧
        ((estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat) *
          scaledWeight M_scale m n r p.1.1 p.2 < 2 ^ w ∧
        scaledWeight M_scale m n r p.1.1 p.2 < 2 ^ w := by
  intro r hrIcc z
  have hr1 : n ≤ 4 * r := h4L.trans (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hrIcc).1)
  have hr2 : 4 * r ≤ 3 * n := (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hrIcc).2).trans h4U
  have hpr_ge : p_min ≤ (n.choose r : ℝ) / (2 : ℝ) ^ n := hp_le r hrIcc
  have hpos_P2 : 1 ≤ P_inv ^ 2 := Nat.one_le_pow _ _ hP_pos
  have hpos_32 : 1 ≤ 32 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hpos_m2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm_pos
  have hpos_n2 : 1 ≤ n ^ (2 * d) := Nat.one_le_pow _ _ hn1
  have hpos_n1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have hprod_le_S : ∀ a, a ≤ M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d → a < 2 ^ w := by
    intro a ha
    have hle : M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d ≤ S_max := by
      have hmul := Nat.mul_le_mul_right (M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d) hpos_n1
      rw [hS_eq]
      nlinarith
    exact lt_of_le_of_lt (ha.trans hle) hS_lt_2w
  have hper_term : ∀ p ∈ topSetPairs n d,
      m * n ^ p.1.1 ≤ m * n ^ d ∧
      (estAbsWord w m r p.2 z).toNat ≤ m * n ^ d ∧
      scaledWeight M_scale m n r p.1.1 p.2 ≤ M_scale * P_inv ^ 2 * 32 ^ d := by
    intro p _
    have hd'_le : p.1.1 ≤ d := Nat.lt_succ_iff.mp p.1.2
    have h1 : m * n ^ p.1.1 ≤ m * n ^ d := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hn1 hd'_le)
    have h1_lt : m * n ^ p.1.1 < 2 ^ w := by
      refine hprod_le_S _ ?_
      have hle_sq : m * n ^ d ≤ m ^ 2 * n ^ (2 * d) := by
        have hpos_mnd : 1 ≤ m * n ^ d := Nat.mul_pos hm_pos (Nat.pow_pos hn1)
        have hmul := Nat.mul_le_mul_left (m * n ^ d) hpos_mnd
        rw [mul_one] at hmul
        calc m * n ^ d ≤ m * n ^ d * (m * n ^ d) := hmul
          _ = m ^ 2 * n ^ (2 * d) := by rw [show 2 * d = d + d by omega, pow_add]; ring
      have hpos_rest : 1 ≤ M_scale * P_inv ^ 2 * 32 ^ d :=
        Nat.mul_pos (Nat.mul_pos hM_pos hpos_P2) hpos_32
      calc m * n ^ p.1.1 = (m * n ^ p.1.1) * 1 := (mul_one _).symm
        _ ≤ (m ^ 2 * n ^ (2 * d)) * (M_scale * P_inv ^ 2 * 32 ^ d) :=
            Nat.mul_le_mul (h1.trans hle_sq) hpos_rest
        _ = M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d := by ring
    have h2 : (estAbsWord w m r p.2 z).toNat ≤ m * n ^ d := by
      have hreal := toNat_estAbsWord_real r p.2 hw_pos h1_lt z
      have hle_r : ((estAbsWord w m r p.2 z).toNat : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ d := by
        rw [hreal]
        calc |∑ j : Fin m, (if weight (unpackSampleX z j) = r then (1 : ℝ) else 0) *
                signVal (unpackSampleY z j) * chiBasis p.2 (unpackSampleX z j)|
            ≤ ∑ j : Fin m, |(if weight (unpackSampleX z j) = r then (1 : ℝ) else 0) *
                signVal (unpackSampleY z j) * chiBasis p.2 (unpackSampleX z j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin m, (n : ℝ) ^ d := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul, abs_signVal, mul_one]
              have hind : |(if weight (unpackSampleX z j) = r then (1 : ℝ) else 0)| ≤ 1 := by
                split_ifs <;> norm_num
              have hchi := (abs_chiBasis_le_pow p.2 (unpackSampleX z j)).trans
                (pow_le_pow_right₀ (by exact_mod_cast hn1) hd'_le)
              calc _ ≤ 1 * (n : ℝ) ^ d := mul_le_mul hind hchi (abs_nonneg _) (by norm_num)
                _ = (n : ℝ) ^ d := one_mul _
          _ = (m : ℝ) * (n : ℝ) ^ d := by simp
      exact_mod_cast hle_r
    have h3 : scaledWeight M_scale m n r p.1.1 p.2 ≤ M_scale * P_inv ^ 2 * 32 ^ d := by
      rw [scaledWeight_eq_floor]
      refine Nat.floor_le_of_le ?_
      have hnorm_ge : ((1 : ℝ) / 32) ^ d ≤
          sliceNormSq (fun x : Slice n r => chiBasis p.2 x.1) :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd'_le).trans
          (filmus_normSq_ge hn1 hr1 hr2 (by omega) p.2)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        nlinarith
      have hden_ge : p_min ^ 2 * ((1 : ℝ) / 32) ^ d ≤
          (m : ℝ) ^ 2 * ((n.choose r : ℝ) / (2 : ℝ) ^ n) ^ 2 *
            sliceNormSq (fun x : Slice n r => chiBasis p.2 x.1) := by
        calc p_min ^ 2 * ((1 : ℝ) / 32) ^ d
            = 1 * p_min ^ 2 * ((1 : ℝ) / 32) ^ d := by ring
          _ ≤ (m : ℝ) ^ 2 * ((n.choose r : ℝ) / (2 : ℝ) ^ n) ^ 2 *
                sliceNormSq (fun x : Slice n r => chiBasis p.2 x.1) := by gcongr
      have hdiv : (M_scale : ℝ) /
          ((m : ℝ) ^ 2 * ((n.choose r : ℝ) / (2 : ℝ) ^ n) ^ 2 *
            sliceNormSq (fun x : Slice n r => chiBasis p.2 x.1)) ≤
          (M_scale : ℝ) * (1 / p_min) ^ 2 * (32 : ℝ) ^ d := by
        refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden_ge).trans_eq ?_
        rw [one_div_pow, one_div_pow]
        field_simp [ne_of_gt hp_pos]
      calc _ ≤ (M_scale : ℝ) * (1 / p_min) ^ 2 * (32 : ℝ) ^ d := hdiv
        _ ≤ (M_scale : ℝ) * (P_inv : ℝ) ^ 2 * (32 : ℝ) ^ d := by gcongr
        _ = ((M_scale * P_inv ^ 2 * 32 ^ d : ℕ) : ℝ) := by push_cast; rfl
    exact ⟨h1, h2, h3⟩
  have h2nd : ∀ p ∈ topSetPairs n d,
      m * n ^ p.1.1 < 2 ^ w ∧
      (estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat < 2 ^ w ∧
      ((estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat) *
        scaledWeight M_scale m n r p.1.1 p.2 < 2 ^ w ∧
      scaledWeight M_scale m n r p.1.1 p.2 < 2 ^ w := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hper_term p hp
    have hsq_le : (estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat ≤
        m ^ 2 * n ^ (2 * d) := by
      calc _ ≤ (m * n ^ d) * (m * n ^ d) := Nat.mul_le_mul h2 h2
        _ = m ^ 2 * n ^ (2 * d) := by rw [show 2 * d = d + d by omega, pow_add]; ring
    have hpos_rest : 1 ≤ M_scale * P_inv ^ 2 * 32 ^ d :=
      Nat.mul_pos (Nat.mul_pos hM_pos hpos_P2) hpos_32
    have hpos_mn : 1 ≤ m ^ 2 * n ^ (2 * d) := Nat.mul_pos hpos_m2 hpos_n2
    refine ⟨hprod_le_S _ (by
      have hle_sq : m * n ^ d ≤ m ^ 2 * n ^ (2 * d) := by
        have hpos_mnd : 1 ≤ m * n ^ d := Nat.mul_pos hm_pos (Nat.pow_pos hn1)
        have hmul := Nat.mul_le_mul_left (m * n ^ d) hpos_mnd
        rw [mul_one] at hmul
        calc m * n ^ d ≤ m * n ^ d * (m * n ^ d) := hmul
          _ = m ^ 2 * n ^ (2 * d) := by rw [show 2 * d = d + d by omega, pow_add]; ring
      calc m * n ^ p.1.1 = (m * n ^ p.1.1) * 1 := (mul_one _).symm
        _ ≤ (m ^ 2 * n ^ (2 * d)) * (M_scale * P_inv ^ 2 * 32 ^ d) :=
            Nat.mul_le_mul (h1.trans hle_sq) hpos_rest
        _ = M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d := by ring),
      hprod_le_S _ (by
        calc (estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat
            = ((estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat) * 1 :=
              (mul_one _).symm
          _ ≤ (m ^ 2 * n ^ (2 * d)) * (M_scale * P_inv ^ 2 * 32 ^ d) :=
              Nat.mul_le_mul hsq_le hpos_rest
          _ = M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d := by ring),
      hprod_le_S _ (by
        calc ((estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat) *
              scaledWeight M_scale m n r p.1.1 p.2
            ≤ (m ^ 2 * n ^ (2 * d)) * (M_scale * P_inv ^ 2 * 32 ^ d) :=
              Nat.mul_le_mul hsq_le h3
          _ = M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d := by ring),
      hprod_le_S _ (by
        calc scaledWeight M_scale m n r p.1.1 p.2
            = 1 * scaledWeight M_scale m n r p.1.1 p.2 := (one_mul _).symm
          _ ≤ (m ^ 2 * n ^ (2 * d)) * (M_scale * P_inv ^ 2 * 32 ^ d) :=
              Nat.mul_le_mul hpos_mn h3
          _ = M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d := by ring)⟩
  refine ⟨?_, h2nd⟩
  have hsum_le : (((topSetPairs n d).map fun p =>
      ((estAbsWord w m r p.2 z * estAbsWord w m r p.2 z) *
        BitVec.ofNat w (scaledWeight M_scale m n r p.1.1 p.2)).toNat).sum) ≤
      (topSetPairs n d).length * (M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d) := by
    refine list_sum_map_le_mul (topSetPairs n d) _ _ fun p hp => ?_
    obtain ⟨_, h2, h3⟩ := hper_term p hp
    have hovp := h2nd p hp
    rw [BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hovp.2.1, Nat.mod_eq_of_lt hovp.2.2.2, Nat.mod_eq_of_lt hovp.2.2.1]
    have hsq_le : (estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat ≤
        m ^ 2 * n ^ (2 * d) := by
      calc _ ≤ (m * n ^ d) * (m * n ^ d) := Nat.mul_le_mul h2 h2
        _ = m ^ 2 * n ^ (2 * d) := by rw [show 2 * d = d + d by omega, pow_add]; ring
    calc ((estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat) *
          scaledWeight M_scale m n r p.1.1 p.2
        ≤ (m ^ 2 * n ^ (2 * d)) * (M_scale * P_inv ^ 2 * 32 ^ d) := Nat.mul_le_mul hsq_le h3
      _ = M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d := by ring
  have htot : (topSetPairs n d).length * (M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d) <
      S_max := by
    have hlen := length_topSetPairs_le n d
    have hmul := Nat.mul_le_mul_right (M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d) hlen
    rw [hS_eq]
    have hassoc : (n + 1) ^ d * (M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d) =
        (n + 1) ^ d * M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d := by ring
    omega
  exact lt_of_le_of_lt hsum_le (lt_trans htot hS_lt_2w)

/-- Gate-count upper bound for Algorithm 1 in terms of the exponent `E`. -/
private theorem distinguisher_gate_bound {n d m w : ℕ} {E : ℝ}
    (hn : 1024 ≤ n) (hdn : d ≤ n) (hw1 : 1 ≤ w) (hE : 10 ≤ E)
    (hn_le : (n : ℝ) ≤ Real.exp E) (hnd_le : (n : ℝ) ^ d ≤ Real.exp E)
    (hn1d_le : (n + 1 : ℝ) ^ d ≤ Real.exp (2 * E))
    (hm_le : (m : ℝ) ≤ Real.exp (22 * E)) (hw_le : (w : ℝ) ≤ Real.exp (2 * E)) :
    (((n + 1) * (w + (n + 1) ^ d *
      (2 * (w + m * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17)) +
        26 * w ^ 2 + 52 * w + 7) + 6 * w + 4) + 1 : ℕ) : ℝ) ≤ Real.exp (40 * E) := by
  have hn_r : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hw1_r : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  push_cast
  have hinner1 : (n : ℝ) * (12 * (w : ℝ) + 2) + 15 * (w : ℝ) + 11 * (d : ℝ) + 17 ≤
      50 * (n : ℝ) * (w : ℝ) := by nlinarith
  have h50 : (50 : ℝ) ≤ Real.exp E := (by linarith : (50 : ℝ) ≤ (n : ℝ)).trans hn_le
  have hinner2 : (n : ℝ) * (12 * (w : ℝ) + 2) + 15 * (w : ℝ) + 11 * (d : ℝ) + 17 ≤
      Real.exp (4 * E) := by
    calc _ ≤ 50 * (n : ℝ) * (w : ℝ) := hinner1
      _ ≤ Real.exp E * Real.exp E * Real.exp (2 * E) := by gcongr
      _ = Real.exp (4 * E) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hinner3 : (m : ℝ) * (n : ℝ) ^ d *
      ((n : ℝ) * (12 * (w : ℝ) + 2) + 15 * (w : ℝ) + 11 * (d : ℝ) + 17) ≤ Real.exp (27 * E) := by
    calc _ ≤ Real.exp (22 * E) * Real.exp E * Real.exp (4 * E) := by gcongr
      _ = Real.exp (27 * E) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hw2 : (w : ℝ) ^ 2 ≤ Real.exp (4 * E) := by
    calc (w : ℝ) ^ 2 ≤ (Real.exp (2 * E)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg w) hw_le 2
      _ = Real.exp (4 * E) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hmid_le : 2 * ((w : ℝ) + (m : ℝ) * (n : ℝ) ^ d *
        ((n : ℝ) * (12 * (w : ℝ) + 2) + 15 * (w : ℝ) + 11 * (d : ℝ) + 17)) +
        26 * (w : ℝ) ^ 2 + 52 * (w : ℝ) + 7 ≤ Real.exp (29 * E) := by
    have h27 : Real.exp (2 * E) ≤ Real.exp (27 * E) := Real.exp_le_exp.mpr (by linarith)
    have h4_27 : Real.exp (4 * E) ≤ Real.exp (27 * E) := Real.exp_le_exp.mpr (by linarith)
    have h1_27 : (1 : ℝ) ≤ Real.exp (27 * E) := by linarith [Real.add_one_le_exp (27 * E)]
    have h90 : (90 : ℝ) ≤ Real.exp (2 * E) := by
      have hsq := Real.pow_div_factorial_le_exp (2 * E) (by linarith) 2
      have hfact : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [hfact] at hsq
      nlinarith
    have hsum : 2 * ((w : ℝ) + (m : ℝ) * (n : ℝ) ^ d *
        ((n : ℝ) * (12 * (w : ℝ) + 2) + 15 * (w : ℝ) + 11 * (d : ℝ) + 17)) +
        26 * (w : ℝ) ^ 2 + 52 * (w : ℝ) + 7 ≤ 90 * Real.exp (27 * E) := by nlinarith
    calc _ ≤ 90 * Real.exp (27 * E) := hsum
      _ ≤ Real.exp (2 * E) * Real.exp (27 * E) :=
          mul_le_mul_of_nonneg_right h90 (by positivity)
      _ = Real.exp (29 * E) := by rw [← Real.exp_add]; congr 1; ring
  have hslice_le : (w : ℝ) + (n + 1 : ℝ) ^ d *
        (2 * ((w : ℝ) + (m : ℝ) * (n : ℝ) ^ d *
          ((n : ℝ) * (12 * (w : ℝ) + 2) + 15 * (w : ℝ) + 11 * (d : ℝ) + 17)) +
          26 * (w : ℝ) ^ 2 + 52 * (w : ℝ) + 7) + 6 * (w : ℝ) + 4 ≤ Real.exp (33 * E) := by
    have hprod : (n + 1 : ℝ) ^ d *
        (2 * ((w : ℝ) + (m : ℝ) * (n : ℝ) ^ d *
          ((n : ℝ) * (12 * (w : ℝ) + 2) + 15 * (w : ℝ) + 11 * (d : ℝ) + 17)) +
          26 * (w : ℝ) ^ 2 + 52 * (w : ℝ) + 7) ≤ Real.exp (31 * E) := by
      calc _ ≤ Real.exp (2 * E) * Real.exp (29 * E) :=
            mul_le_mul hn1d_le hmid_le (by positivity) (by positivity)
        _ = Real.exp (31 * E) := by rw [← Real.exp_add]; congr 1; ring
    have h2_31 : Real.exp (2 * E) ≤ Real.exp (31 * E) := Real.exp_le_exp.mpr (by linarith)
    have h1_31 : (1 : ℝ) ≤ Real.exp (31 * E) := by linarith [Real.add_one_le_exp (31 * E)]
    have h12 : (12 : ℝ) ≤ Real.exp (2 * E) := by linarith [Real.add_one_le_exp (2 * E)]
    calc _ ≤ 12 * Real.exp (31 * E) := by nlinarith
      _ ≤ Real.exp (2 * E) * Real.exp (31 * E) :=
          mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = Real.exp (33 * E) := by rw [← Real.exp_add]; congr 1; ring
  have hn1_le : (n + 1 : ℝ) ≤ Real.exp (2 * E) := by
    have h1' : (n + 1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc (n + 1 : ℝ) ≤ (n : ℝ) ^ 2 := h1'
      _ ≤ Real.exp E ^ 2 := pow_le_pow_left₀ (by positivity) hn_le 2
      _ = Real.exp (2 * E) := by rw [← Real.exp_nat_mul]; norm_cast
  have h35 : (n + 1 : ℝ) * Real.exp (33 * E) + 1 ≤ Real.exp (40 * E) := by
    have h1' : (n + 1 : ℝ) * Real.exp (33 * E) ≤ Real.exp (35 * E) := by
      calc _ ≤ Real.exp (2 * E) * Real.exp (33 * E) :=
            mul_le_mul_of_nonneg_right hn1_le (by positivity)
        _ = Real.exp (35 * E) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : (1 : ℝ) ≤ Real.exp (35 * E) := by linarith [Real.add_one_le_exp (35 * E)]
    have h3 : (2 : ℝ) ≤ Real.exp (5 * E) := by linarith [Real.add_one_le_exp (5 * E)]
    have h4 : 2 * Real.exp (35 * E) ≤ Real.exp (40 * E) := by
      calc 2 * Real.exp (35 * E) ≤ Real.exp (5 * E) * Real.exp (35 * E) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = Real.exp (40 * E) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hslice_le (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))
  linarith

/-- Parameter bounds for Algorithm 1: given `E ≥ 10` and `p_min > 0` with `1 / p_min ≤ exp(3 E)`,
constructs sample count `m`, scale `M_scale`, inverse-probability bound `P_inv`, overflow ceiling
`S_max`, and bitwidth `w` satisfying all overflow, accuracy, and `exp(O(E))` bounds. -/
private theorem distinguisher_param_bounds {n d : ℕ} {E p_min : ℝ}
    (hn : 1024 ≤ n) (hE_ge : (10 : ℝ) ≤ E) (hp_pos : 0 < p_min)
    (hn_le_expE : (n : ℝ) ≤ Real.exp E) (hnd_le_expE : (n : ℝ) ^ d ≤ Real.exp E)
    (hn1d_le_exp2E : (n + 1 : ℝ) ^ d ≤ Real.exp (2 * E))
    (h32d_le_expE : (32 : ℝ) ^ d ≤ Real.exp E)
    (hpinv_le : 1 / p_min ≤ Real.exp (3 * E)) :
    ∃ (m M_scale P_inv S_max w : ℕ),
      0 < m ∧ 1 ≤ M_scale ∧ 1 ≤ P_inv ∧ 1 ≤ w ∧ 65 ≤ M_scale ∧
      S_max = (n + 1) ^ d * M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d + n + 2 ∧
      S_max < 2 ^ w ∧
      64 * (n + 1) ^ d * m ^ 2 * n ^ (2 * d) + 1 ≤ M_scale ∧
      1 / p_min ≤ (P_inv : ℝ) ∧
      (let γ := p_min * ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1));
        (2 * (n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2) ≤ (m : ℝ)) ∧
      (m : ℝ) ≤ Real.exp (22 * E) ∧ (w : ℝ) ≤ Real.exp (2 * E) := by
  have hn1 : 1 ≤ n := by omega
  have hn_r : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let γ : ℝ := p_min * ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1))
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = ⌈(2 * (n : ℝ) ^ d) ^ 2 *
      Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2)⌉₊ + 1 := ⟨_, rfl⟩
  have hm_pos : 0 < m := by rw [hm_def]; exact Nat.succ_pos _
  have hm_ge : (2 * (n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) /
      (2 * γ ^ 2) ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil
      ((2 * (n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2))
    rw [hm_def]; push_cast; linarith
  have hγinv_le : 1 / γ ≤ Real.exp (9 * E) := by
    dsimp only [γ]
    have hrew : 1 / (p_min * ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1))) =
        128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1) * (32 : ℝ) ^ d * (1 / p_min) := by
      rw [one_div_pow]; field_simp [ne_of_gt hp_pos]
    rw [hrew]
    have h128 : (128 : ℝ) ≤ Real.exp E := (by linarith : (128 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
    have hnd1 : (n : ℝ) ^ d + 1 ≤ Real.exp (2 * E) := by
      have h1 : (n : ℝ) ^ d + 1 ≤ 2 * (n : ℝ) ^ d := by
        have : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ (by linarith)
        linarith
      have h2 : (2 : ℝ) ≤ Real.exp E := (by linarith : (2 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
      calc (n : ℝ) ^ d + 1 ≤ 2 * (n : ℝ) ^ d := h1
        _ ≤ Real.exp E * Real.exp E := mul_le_mul h2 hnd_le_expE (by positivity) (by positivity)
        _ = Real.exp (2 * E) := by rw [← Real.exp_add]; ring_nf
    calc 128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1) * (32 : ℝ) ^ d * (1 / p_min)
        ≤ Real.exp E * Real.exp (2 * E) * Real.exp (2 * E) * Real.exp E * Real.exp (3 * E) := by
          gcongr
      _ = Real.exp (9 * E) := by simp only [← Real.exp_add]; ring_nf
  have hm_le : (m : ℝ) ≤ Real.exp (22 * E) := by
    have hceil := Nat.ceil_lt_add_one (a := (2 * (n : ℝ) ^ d) ^ 2 *
      Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2)) (by
        refine div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_nonneg ?_)) (by positivity)
        have : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (d + 1) := one_le_pow₀ (by linarith)
        linarith)
    have hlog_le : Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) ≤ Real.exp E := by
      have harg : 200 * ((n + 1 : ℝ) ^ (d + 1)) ≤ Real.exp (5 * E) := by
        have h200 : (200 : ℝ) ≤ Real.exp E := (by linarith : (200 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
        have hn1' : (n + 1 : ℝ) ≤ Real.exp (2 * E) := by
          have : (n + 1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          calc (n + 1 : ℝ) ≤ (n : ℝ) ^ 2 := this
            _ ≤ Real.exp E ^ 2 := pow_le_pow_left₀ (by positivity) hn_le_expE 2
            _ = Real.exp (2 * E) := by rw [← Real.exp_nat_mul]; norm_cast
        rw [pow_succ']
        calc 200 * ((n + 1 : ℝ) * (n + 1 : ℝ) ^ d)
            ≤ Real.exp E * (Real.exp (2 * E) * Real.exp (2 * E)) := by gcongr
          _ = Real.exp (5 * E) := by simp only [← Real.exp_add]; ring_nf
      have h5E : Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) ≤ 5 * E :=
        (Real.log_le_iff_le_exp (by positivity)).mpr harg
      have h5E_exp : 5 * E ≤ Real.exp E := by
        have hsq := Real.pow_div_factorial_le_exp E (by linarith) 2
        have hfact : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [hfact] at hsq
        nlinarith
      exact h5E.trans h5E_exp
    have hterm : (2 * (n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2) ≤
        Real.exp (22 * E) / 2 := by
      have hrew : (2 * (n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2) =
          2 * ((n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) * (1 / γ) ^ 2 := by
        field_simp [ne_of_gt hγ_pos]
      rw [hrew]
      have h4le : (4 : ℝ) ≤ Real.exp E := (by linarith : (4 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
      have h2le : (2 : ℝ) ≤ Real.exp E / 2 := by linarith
      calc 2 * ((n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) * (1 / γ) ^ 2
          ≤ (Real.exp E / 2) * (Real.exp E) ^ 2 * Real.exp E * (Real.exp (9 * E)) ^ 2 := by
            have hlog_nn : 0 ≤ Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) :=
              Real.log_nonneg (by
                have : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (d + 1) := one_le_pow₀ (by linarith)
                linarith)
            gcongr
        _ = Real.exp (22 * E) / 2 := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
              ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
              ← Real.exp_add]
            congr 2; ring
    have hexp_ge4 : (4 : ℝ) ≤ Real.exp (22 * E) := by
      have := Real.add_one_le_exp (22 * E)
      linarith
    have hm_cast : (m : ℝ) = (⌈(2 * (n : ℝ) ^ d) ^ 2 *
        Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2)⌉₊ : ℝ) + 1 := by
      rw [hm_def]; push_cast; rfl
    linarith
  obtain ⟨M_scale, hM_def⟩ : ∃ M_scale : ℕ,
      M_scale = 64 * (n + 1) ^ d * m ^ 2 * n ^ (2 * d) + 1 := ⟨_, rfl⟩
  obtain ⟨P_inv, hP_def⟩ : ∃ P_inv : ℕ, P_inv = ⌈1 / p_min⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨S_max, hS_def⟩ : ∃ S_max : ℕ,
      S_max = (n + 1) ^ d * M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d + n + 2 :=
    ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ℕ, w = Nat.clog 2 S_max + 1 := ⟨_, rfl⟩
  have hS_lt_2w : S_max < 2 ^ w := by
    have h1 : S_max ≤ 2 ^ Nat.clog 2 S_max := Nat.le_pow_clog (by norm_num) S_max
    have h2 : 2 ^ Nat.clog 2 S_max < 2 ^ w := by
      rw [hw_def]
      exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    exact lt_of_le_of_lt h1 h2
  have hP_inv_ge : 1 / p_min ≤ (P_inv : ℝ) := by
    have h1 := Nat.le_ceil (1 / p_min)
    have hP_cast : (P_inv : ℝ) = (⌈1 / p_min⌉₊ : ℝ) + 1 := by rw [hP_def]; push_cast; rfl
    linarith
  have hP_inv_le : (P_inv : ℝ) ≤ Real.exp (4 * E) := by
    have h1 := Nat.ceil_lt_add_one (a := 1 / p_min) (by positivity)
    have h2 : (2 : ℝ) ≤ Real.exp E := (by linarith : (2 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
    have hmul : Real.exp (3 * E) * 2 ≤ Real.exp (4 * E) := by
      calc Real.exp (3 * E) * 2 ≤ Real.exp (3 * E) * Real.exp E :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (4 * E) := by rw [← Real.exp_add]; congr 1; ring
    have hge2 : (2 : ℝ) ≤ Real.exp (3 * E) := by linarith [Real.add_one_le_exp (3 * E)]
    have hP_cast : (P_inv : ℝ) = (⌈1 / p_min⌉₊ : ℝ) + 1 := by rw [hP_def]; push_cast; rfl
    linarith
  have hn2d : (n : ℝ) ^ (2 * d) ≤ Real.exp (2 * E) := by
    rw [mul_comm, pow_mul]
    calc ((n : ℝ) ^ d) ^ 2 ≤ (Real.exp E) ^ 2 := pow_le_pow_left₀ (by positivity) hnd_le_expE 2
      _ = Real.exp (2 * E) := by rw [← Real.exp_nat_mul]; norm_cast
  have hM_le : (M_scale : ℝ) ≤ Real.exp (50 * E) := by
    have h64 : (64 : ℝ) ≤ Real.exp E := (by linarith : (64 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
    have hprod : (64 : ℝ) * (n + 1 : ℝ) ^ d * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * d) ≤
        Real.exp (49 * E) := by
      calc (64 : ℝ) * (n + 1 : ℝ) ^ d * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * d)
          ≤ Real.exp E * Real.exp (2 * E) * (Real.exp (22 * E)) ^ 2 * Real.exp (2 * E) := by gcongr
        _ = Real.exp (49 * E) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
    have h2e : (2 : ℝ) ≤ Real.exp E := (by linarith : (2 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
    have h49_ge : (1 : ℝ) ≤ Real.exp (49 * E) := by linarith [Real.add_one_le_exp (49 * E)]
    have hstep : Real.exp (49 * E) * 2 ≤ Real.exp (50 * E) := by
      calc Real.exp (49 * E) * 2 ≤ Real.exp (49 * E) * Real.exp E :=
            mul_le_mul_of_nonneg_left h2e (le_of_lt (Real.exp_pos _))
        _ = Real.exp (50 * E) := by rw [← Real.exp_add]; congr 1; ring
    have hM_cast : (M_scale : ℝ) =
        (64 : ℝ) * (n + 1 : ℝ) ^ d * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * d) + 1 := by
      rw [hM_def]; push_cast; rfl
    linarith
  have hS_max_le : (S_max : ℝ) ≤ Real.exp (110 * E) := by
    have hprod : (n + 1 : ℝ) ^ d * (M_scale : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * d) *
        (P_inv : ℝ) ^ 2 * (32 : ℝ) ^ d ≤ Real.exp (107 * E) := by
      calc _ ≤ Real.exp (2 * E) * Real.exp (50 * E) * (Real.exp (22 * E)) ^ 2 *
            Real.exp (2 * E) * (Real.exp (4 * E)) ^ 2 * Real.exp E := by gcongr
        _ = Real.exp (107 * E) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul,
              ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
    have h1 : (n : ℝ) + 2 ≤ Real.exp (107 * E) := by
      have h2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by linarith
      have h3 : (2 : ℝ) ≤ Real.exp E := (by linarith : (2 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
      calc (n : ℝ) + 2 ≤ 2 * (n : ℝ) := h2
        _ ≤ Real.exp E * Real.exp E := mul_le_mul h3 hn_le_expE (by positivity) (by positivity)
        _ = Real.exp (2 * E) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (107 * E) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp (3 * E) := by linarith [Real.add_one_le_exp (3 * E)]
    have hmul : Real.exp (107 * E) * 2 ≤ Real.exp (110 * E) := by
      calc Real.exp (107 * E) * 2 ≤ Real.exp (107 * E) * Real.exp (3 * E) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (110 * E) := by rw [← Real.exp_add]; congr 1; ring
    have hS_cast : (S_max : ℝ) =
        (n + 1 : ℝ) ^ d * (M_scale : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * d) *
          (P_inv : ℝ) ^ 2 * (32 : ℝ) ^ d + (n : ℝ) + 2 := by
      rw [hS_def]; push_cast; rfl
    linarith
  have hw_le : (w : ℝ) ≤ Real.exp (2 * E) := by
    have hclog_pos : 1 ≤ Nat.clog 2 S_max := Nat.clog_pos (by norm_num) (by omega)
    have hpow_lt : 2 ^ (Nat.clog 2 S_max - 1) < S_max := by
      by_contra hle
      push Not at hle
      have hclog_le := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
      omega
    have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hclog_le : ((Nat.clog 2 S_max - 1 : ℕ) : ℝ) ≤ 220 * E := by
      have hlt_r : ((2 : ℝ) ^ (Nat.clog 2 S_max - 1)) < Real.exp (110 * E) :=
        lt_of_lt_of_le (by exact_mod_cast hpow_lt) hS_max_le
      have hlog_lt := Real.log_lt_log (by positivity) hlt_r
      rw [Real.log_pow, Real.log_exp] at hlog_lt
      nlinarith
    have hw_lin : (w : ℝ) ≤ 225 * E := by
      have hw_eq : (w : ℝ) = ((Nat.clog 2 S_max - 1 : ℕ) : ℝ) + 2 := by
        have : w = (Nat.clog 2 S_max - 1) + 2 := by omega
        exact_mod_cast this
      linarith
    have hexp_2E : 225 * E ≤ Real.exp (2 * E) := by
      have h4 := Real.pow_div_factorial_le_exp (2 * E) (by linarith) 4
      have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hfact] at h4
      have hE3 : (1000 : ℝ) ≤ E ^ 3 := by
        calc (1000 : ℝ) = 10 ^ 3 := by norm_num
          _ ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) hE_ge 3
      have hnum : (2 * E) ^ 4 / 24 = (2 / 3 : ℝ) * E ^ 3 * E := by ring
      have hstep1 : 225 * E ≤ (2 / 3 : ℝ) * 1000 * E := by linarith
      have hstep2 : (2 / 3 : ℝ) * 1000 * E ≤ (2 / 3 : ℝ) * E ^ 3 * E :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hE3 (by norm_num)) (by linarith)
      linarith
    exact hw_lin.trans hexp_2E
  have hM_ge65 : 65 ≤ M_scale := by
    have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm_pos
    have h3 : 1 ≤ n ^ (2 * d) := Nat.one_le_pow _ _ hn1
    have hpos : 1 ≤ (n + 1) ^ d * m ^ 2 * n ^ (2 * d) := Nat.mul_pos (Nat.mul_pos h1 h2) h3
    have h64 : 64 ≤ 64 * ((n + 1) ^ d * m ^ 2 * n ^ (2 * d)) := by
      simpa using Nat.mul_le_mul_left 64 hpos
    have hrew : 64 * ((n + 1) ^ d * m ^ 2 * n ^ (2 * d)) =
        64 * (n + 1) ^ d * m ^ 2 * n ^ (2 * d) := by ring
    omega
  exact ⟨m, M_scale, P_inv, S_max, w, hm_pos, by omega, by omega, by omega, hM_ge65,
    hS_def, hS_lt_2w, le_of_eq hM_def.symm, hP_inv_ge, hm_ge, hm_le, hw_le⟩

/-! ### Proposition 4.1 (`paper.tex:415-418`) and Theorem 1.3 (`thm:distinguisher`) -/

/-- **Proposition 4.1** (`paper.tex:415-418`): for `n ≥ 1024`, `1 < t ≤ n / 4`, and
`d log₂ n ≤ n / 32`, any family of `(t, d, 1/2)`-concentrated functions is distinguished from
uniformly random functions with advantage `> 1 / 3` by an explicit De Morgan circuit of sample and
gate complexity at most `exp(40 * ((d + 1) * log₂ n + t² / n))`. -/
theorem distinguisher_concentrated {n d : ℕ} {t : ℝ} {ι : Type*} [Fintype ι]
    (hn : 1024 ≤ n) (ht1 : 1 < t) (ht4 : t ≤ (n : ℝ) / 4)
    (hd : (d : ℝ) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 32)
    (S : PMF ι) (F : ι → BooleanFunction n)
    (hF : ∀ s : ι, IsConcentrated t d (1 / 2) (fun x => signVal (F s x))) :
    let B : ℕ := ⌊Real.exp (40 * (((d : ℝ) + 1) * Real.logb 2 (n : ℝ) + t ^ 2 / (n : ℝ)))⌋₊
    ∃ (q : ℕ) (D : Circuit Boolean.signature (q * (n + 1)) 1),
      q ≤ B ∧ D.size ≤ B ∧ 1 / 3 < |familyAcceptProb S F D - randomAcceptProb D| := by
  intro B
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_r : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge : (10 : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_two_ge_ten hn
  have hlogn_le : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := log_le_logb_two (by linarith)
  have h8d : 8 * d ≤ n := by
    have : (d : ℝ) * 10 ≤ (n : ℝ) / 32 :=
      (mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg d)).trans hd
    have : (8 * d : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  -- Exponent scale `E = (d + 1) log₂ n + t² / n ≥ 10`.
  let E : ℝ := ((d : ℝ) + 1) * Real.logb 2 (n : ℝ) + t ^ 2 / (n : ℝ)
  have hE_ge : (10 : ℝ) ≤ E := by
    have h1 : (10 : ℝ) ≤ ((d : ℝ) + 1) * Real.logb 2 (n : ℝ) := by nlinarith
    have h2 : 0 ≤ t ^ 2 / (n : ℝ) := by positivity
    linarith
  have ht2n_le : t ^ 2 / (n : ℝ) ≤ E := by
    have : 0 ≤ ((d : ℝ) + 1) * Real.logb 2 (n : ℝ) := by positivity
    linarith
  have hdlog_le : (d : ℝ) * Real.logb 2 (n : ℝ) ≤ E := by
    have : 0 ≤ Real.logb 2 (n : ℝ) + t ^ 2 / (n : ℝ) := by positivity
    nlinarith
  have hlog_le_E : Real.logb 2 (n : ℝ) ≤ E := by
    have : 0 ≤ (d : ℝ) * Real.logb 2 (n : ℝ) + t ^ 2 / (n : ℝ) := by positivity
    nlinarith
  have hn_le_expE : (n : ℝ) ≤ Real.exp E := by
    calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp E := Real.exp_le_exp.mpr (hlogn_le.trans hlog_le_E)
  have hnd_le_expE : (n : ℝ) ^ d ≤ Real.exp E := by
    calc (n : ℝ) ^ d = Real.exp ((d : ℕ) * Real.log (n : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      _ ≤ Real.exp E := Real.exp_le_exp.mpr (by
          exact (mul_le_mul_of_nonneg_left hlogn_le (Nat.cast_nonneg d)).trans hdlog_le)
  have hn1d_le_exp2E : (n + 1 : ℝ) ^ d ≤ Real.exp (2 * E) := by
    calc (n + 1 : ℝ) ^ d ≤ ((n : ℝ) ^ 2) ^ d :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) d
      _ = ((n : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (Real.exp E) ^ 2 := pow_le_pow_left₀ (by positivity) hnd_le_expE 2
      _ = Real.exp (2 * E) := by rw [← Real.exp_nat_mul]; ring_nf
  have h32d_le_expE : (32 : ℝ) ^ d ≤ Real.exp E :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (32 : ℝ) ≤ (n : ℝ)) d).trans hnd_le_expE
  -- Slice window `[L, U]` matching `n/2 - t/2 ≤ r ≤ n/2 + t/2`.
  let L : ℕ := ⌈(n : ℝ) / 2 - t / 2⌉₊
  let U : ℕ := ⌊(n : ℝ) / 2 + t / 2⌋₊
  have hL_ge : (n : ℝ) / 2 - t / 2 ≤ (L : ℝ) := Nat.le_ceil _
  have hU_le : (U : ℝ) ≤ (n : ℝ) / 2 + t / 2 := Nat.floor_le (by linarith)
  have h4L : n ≤ 4 * L := by
    have : (n : ℝ) ≤ 4 * (L : ℝ) := by linarith
    exact_mod_cast this
  have h4U : 4 * U ≤ 3 * n := by
    have : (4 * U : ℝ) ≤ 3 * (n : ℝ) := by linarith
    exact_mod_cast this
  have hUn : U ≤ n := by omega
  have hmid : ∀ r ∈ Finset.Icc L U, |(r : ℝ) - (n : ℝ) / 2| ≤ t / 2 := by
    intro r hr
    have h1 : (L : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    have h2 : (r : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
    rw [abs_le]
    constructor <;> linarith
  have hmid_n8 : ∀ r ∈ Finset.Icc L U, |(r : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) / 8 := fun r hr =>
    (hmid r hr).trans (by linarith)
  -- Minimum slice probability `p_min` across `[L, U]`.
  let p_min : ℝ := (1 / (2 * Real.sqrt (n : ℝ))) * Real.exp (-2 * t ^ 2 / (n : ℝ))
  have hp_pos : 0 < p_min := by positivity
  have hp_le : ∀ r ∈ Finset.Icc L U, p_min ≤ (n.choose r : ℝ) / (2 : ℝ) ^ n := by
    intro r hr
    have hr1 : n ≤ 4 * r := h4L.trans (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hr).1)
    have hr2 : 4 * r ≤ 3 * n := (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hr).2).trans h4U
    exact binomial_middle_slice_lower hn1 hr1 hr2 (hmid r hr)
  have hpinv_le : 1 / p_min ≤ Real.exp (3 * E) := by
    dsimp only [p_min]
    have hrew : 1 / ((1 / (2 * Real.sqrt (n : ℝ))) * Real.exp (-2 * t ^ 2 / (n : ℝ))) =
        2 * Real.sqrt (n : ℝ) * Real.exp (2 * (t ^ 2 / (n : ℝ))) := by
      rw [show -2 * t ^ 2 / (n : ℝ) = -(2 * (t ^ 2 / (n : ℝ))) by ring, Real.exp_neg]
      field_simp [ne_of_gt (Real.exp_pos _),
        ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < (n : ℝ) by linarith))]
    rw [hrew]
    have h2s : 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by linarith, by nlinarith⟩
      linarith
    calc 2 * Real.sqrt (n : ℝ) * Real.exp (2 * (t ^ 2 / (n : ℝ)))
        ≤ Real.exp E * Real.exp (2 * E) :=
          mul_le_mul (h2s.trans hn_le_expE) (Real.exp_le_exp.mpr (by linarith))
            (by positivity) (by positivity)
      _ = Real.exp (3 * E) := by rw [← Real.exp_add]; ring_nf
  -- Sample count `m`, scale `M_scale`, overflow ceiling `S_max`, and bitwidth `w`.
  obtain ⟨m, M_scale, P_inv, S_max, w, hm_pos, hM_pos1, hP_pos1, hw_pos1, hM_ge65,
      hS_def, hS_lt_2w, hM_ge, hP_inv_ge, hm_ge, hm_le, hw_le⟩ :=
    distinguisher_param_bounds hn hE_ge hp_pos hn_le_expE hnd_le_expE hn1d_le_exp2E
      h32d_le_expE hpinv_le
  have hnw : n < 2 ^ w := lt_of_le_of_lt (by omega) hS_lt_2w
  -- Obtain the De Morgan circuit `D` for Algorithm 1.
  obtain ⟨D, hD_comp, hD_size⟩ := exists_circuit_sliceDistinguisher (w := w) (M_scale := M_scale)
    (m := m) (d := d) (L := L) (U := U) hn1 hnw hUn
  -- Bound `m ≤ B` and `D.size ≤ B`.
  have hm_le_B : m ≤ B := by
    refine Nat.le_floor ?_
    exact hm_le.trans (Real.exp_le_exp.mpr (by linarith))
  have hD_le_B : D.size ≤ B := by
    refine Nat.le_floor ?_
    have hgate := distinguisher_gate_bound hn (by omega : d ≤ n) hw_pos1 hE_ge
      hn_le_expE hnd_le_expE hn1d_le_exp2E hm_le hw_le
    exact (Nat.cast_le.mpr hD_size).trans hgate
  -- Verify no-overflow for every `r ∈ [L, U]`.
  have hno_ovf := distinguisher_no_overflow hn1 h4L h4U h8d hm_pos
    hM_pos1 hP_pos1 hw_pos1 hp_pos hp_le hP_inv_ge hS_def hS_lt_2w
  -- Helper: `D.eval` matches `sliceDistinguisherFn`.
  have hD_eval : ∀ z, D.eval interpretation z 0 = sliceDistinguisherFn w M_scale m n d L U z :=
    fun z => congrFun (hD_comp z) 0
  have hM_lt_2w : 3 * M_scale / 8 < 2 ^ w := by
    have hle : 3 * M_scale / 8 ≤ M_scale := Nat.div_le_of_le_mul (by omega)
    have hM_le_S : M_scale ≤ S_max := by
      have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm_pos
      have h3 : 1 ≤ n ^ (2 * d) := Nat.one_le_pow _ _ hn1
      have h4 : 1 ≤ P_inv ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h5 : 1 ≤ 32 ^ d := Nat.one_le_pow _ _ (by norm_num)
      have hpos : 1 ≤ (n + 1) ^ d * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4) h5
      have hmul : M_scale ≤ M_scale * ((n + 1) ^ d * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d) := by
        simpa using Nat.mul_le_mul_left M_scale hpos
      have hrew : M_scale * ((n + 1) ^ d * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d) =
          (n + 1) ^ d * M_scale * m ^ 2 * n ^ (2 * d) * P_inv ^ 2 * 32 ^ d := by ring
      omega
    exact lt_of_le_of_lt (hle.trans hM_le_S) hS_lt_2w
  -- Completeness: for every `s : ι`, `acceptProb D (F s) ≥ 99 / 100`.
  have hcomp_s : ∀ s : ι, 99 / 100 ≤ acceptProb D (F s) := by
    intro s
    obtain ⟨r₀, hr₀_le, hr₀_lo, hr₀_hi, hwt_gt⟩ := (isConcentrated_iff ..).mp (hF s)
    have hr₀_Icc : r₀ ∈ Finset.Icc L U := by
      rw [Finset.mem_Icc]
      exact ⟨Nat.ceil_le.mpr hr₀_lo, Nat.le_floor hr₀_hi⟩
    have hr₀_1 : n ≤ 4 * r₀ := h4L.trans (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hr₀_Icc).1)
    have hr₀_2 : 4 * r₀ ≤ 3 * n := (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hr₀_Icc).2).trans h4U
    have hwt_le_gt : 1 / 2 < sliceWeightLe (sliceRestrict (fun u => signVal (F s u)) r₀) d := by
      have hsum := sliceWeightLe_add_sliceWeightGt_eq_one (d := d) hr₀_le
        (sliceRestrict (fun u => signVal (F s u)) r₀) (fun u => by
          rw [sliceRestrict_apply]
          cases F s u.1 <;> simp)
      linarith
    let μx := (PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
    let BadX := {x : Fin m → BitString n |
      ∃ r ∈ Finset.Icc L U, ∃ p : Σ d' : Fin (d + 1), TopSet n d'.1,
        ((n.choose r : ℝ) / (2 : ℝ) ^ n) * ((1 : ℝ) / 32) ^ d /
          (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1)) <
        |(∑ j : Fin m, (if weight (x j) = r then (1 : ℝ) else 0) *
            signVal (F s (x j)) * chiBasis p.2 (x j)) / (m : ℝ) -
          ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
            sliceInner (sliceRestrict (fun u => signVal (F s u)) r)
              (fun u : Slice n r => chiBasis p.2 u.1)|}
    have hbad_prob : (μx BadX).toReal ≤ 1 / 100 :=
      sample_good_event_prob hn1 hUn hm_pos hp_pos hp_le hm_ge (F s)
    let Acc := {x : Fin m → BitString n |
      D.eval interpretation (packSamples fun j => (x j, F s (x j))) 0 = true}
    have hcompl_sub : Accᶜ ⊆ BadX := by
      intro x hx
      by_contra hgood
      simp only [BadX, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hgood
      have happrox := sliceScoreWord_approx hn1 hr₀_1 hr₀_2 h8d hm_pos hM_ge (hno_ovf r₀ hr₀_Icc)
        (F s) x (fun d' B => hgood r₀ hr₀_Icc ⟨d', B⟩)
      have hM_pos : (0 : ℝ) < (M_scale : ℝ) := by
        have : 0 < M_scale := by omega
        exact Nat.cast_pos.mpr this
      have hsc_gt : (3 : ℝ) / 8 <
          ((sliceScoreWord w M_scale m n d r₀
            (packSamples fun j => (x j, F s (x j)))).toNat : ℝ) / (M_scale : ℝ) := by
        have := (abs_le.mp happrox).1
        linarith
      have hsc_nat : 3 * M_scale / 8 ≤
          (sliceScoreWord w M_scale m n d r₀ (packSamples fun j => (x j, F s (x j)))).toNat := by
        have h1 : (3 : ℝ) * (M_scale : ℝ) <
            8 * ((sliceScoreWord w M_scale m n d r₀
              (packSamples fun j => (x j, F s (x j)))).toNat : ℝ) := by
          have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 8) hM_pos).mp hsc_gt
          linarith
        have h2 : 3 * M_scale <
            8 * (sliceScoreWord w M_scale m n d r₀
              (packSamples fun j => (x j, F s (x j)))).toNat := by
          exact_mod_cast h1
        omega
      have hacc : x ∈ Acc := by
        simp only [Acc, Set.mem_ofPred_eq, hD_eval, sliceDistinguisherFn_eq_decide,
          decide_eq_true_eq]
        refine ⟨r₀, hr₀_Icc, ?_⟩
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM_lt_2w]
        exact hsc_nat
      exact hx hacc
    -- `acceptProb D (F s) = 1 - Pr[Accᶜ] ≥ 1 - 1 / 100`.
    have hsum1 : (μx Acc).toReal + (μx Accᶜ).toReal = 1 :=
      PMF.toOuterMeasure_toReal_add_compl (PMF.uniformOfFintype (Fin m → BitString n)) Acc
    have hc_le : (μx Accᶜ).toReal ≤ (μx BadX).toReal :=
      ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (μx.mono hcompl_sub)
    change 99 / 100 ≤ (μx Acc).toReal
    linarith
  have hfam_ge : 99 / 100 ≤ familyAcceptProb S F D := by
    unfold familyAcceptProb
    have hS1 : ∑ s : ι, (S s).toReal = 1 := by
      simpa [← ENNReal.toReal_sum (fun s _ => PMF.apply_ne_top S s)] using
        congrArg ENNReal.toReal ((tsum_fintype (fun s => S s)).symm.trans (PMF.tsum_coe S))
    calc (99 / 100 : ℝ) = ∑ s : ι, (S s).toReal * (99 / 100) := by
          rw [← Finset.sum_mul, hS1, one_mul]
      _ ≤ ∑ s : ι, (S s).toReal * acceptProb D (F s) :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hcomp_s s) ENNReal.toReal_nonneg
  -- Soundness: `randomAcceptProb D ≤ 2 / 100`.
  have hrand_le : randomAcceptProb D ≤ 2 / 100 := by
    let BadR : Set (BooleanFunction n) :=
      {R | ∃ r ∈ Finset.Icc L U,
        1 / 8 < sliceWeightLe (sliceRestrict (fun x => signVal (R x)) r) d}
    have hbadR_prob : ((PMF.uniformOfFintype (BooleanFunction n)).toOuterMeasure BadR).toReal ≤
        1 / 100 := random_low_weight_all_slices hn h4L h4U hmid_n8 hd
    have hgoodR_acc : ∀ R : BooleanFunction n, R ∉ BadR → acceptProb D R ≤ 1 / 100 := by
      intro R hR
      simp only [BadR, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hR
      let μx := (PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
      let BadX := {x : Fin m → BitString n |
        ∃ r ∈ Finset.Icc L U, ∃ p : Σ d' : Fin (d + 1), TopSet n d'.1,
          ((n.choose r : ℝ) / (2 : ℝ) ^ n) * ((1 : ℝ) / 32) ^ d /
            (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1)) <
          |(∑ j : Fin m, (if weight (x j) = r then (1 : ℝ) else 0) *
              signVal (R (x j)) * chiBasis p.2 (x j)) / (m : ℝ) -
            ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
              sliceInner (sliceRestrict (fun u => signVal (R u)) r)
                (fun u : Slice n r => chiBasis p.2 u.1)|}
      have hbad_prob : (μx BadX).toReal ≤ 1 / 100 :=
        sample_good_event_prob hn1 hUn hm_pos hp_pos hp_le hm_ge R
      have hsub : {x : Fin m → BitString n |
          D.eval interpretation (packSamples fun j => (x j, R (x j))) 0 = true} ⊆ BadX := by
        intro x hx
        by_contra hgood
        simp only [BadX, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hgood
        simp only [Set.mem_ofPred_eq, hD_eval, sliceDistinguisherFn_eq_decide,
          decide_eq_true_eq] at hx
        obtain ⟨r, hrIcc, hle_bv⟩ := hx
        have hr1 : n ≤ 4 * r := h4L.trans (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hrIcc).1)
        have hr2 : 4 * r ≤ 3 * n := (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hrIcc).2).trans h4U
        have happrox := sliceScoreWord_approx hn1 hr1 hr2 h8d hm_pos hM_ge (hno_ovf r hrIcc)
          R x (fun d' B => hgood r hrIcc ⟨d', B⟩)
        have hM_pos : (0 : ℝ) < (M_scale : ℝ) := by exact_mod_cast (by omega : 0 < M_scale)
        have hsc_le : ((sliceScoreWord w M_scale m n d r
            (packSamples fun j => (x j, R (x j)))).toNat : ℝ) / (M_scale : ℝ) ≤ 5 / 32 := by
          have h1 := (abs_le.mp happrox).2
          have h2 := hR r hrIcc
          linarith
        have hsc_lt : (sliceScoreWord w M_scale m n d r
            (packSamples fun j => (x j, R (x j)))).toNat < 3 * M_scale / 8 := by
          have h1 : 32 * ((sliceScoreWord w M_scale m n d r
              (packSamples fun j => (x j, R (x j)))).toNat : ℝ) ≤ 5 * (M_scale : ℝ) := by
            have := (div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 32)).mp hsc_le
            linarith
          have h2 : 32 * (sliceScoreWord w M_scale m n d r
              (packSamples fun j => (x j, R (x j)))).toNat ≤ 5 * M_scale := by
            exact_mod_cast h1
          omega
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM_lt_2w] at hle_bv
        omega
      exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (μx.mono hsub)).trans hbad_prob
    have hacc_le1 : ∀ R : BooleanFunction n, acceptProb D R ≤ 1 := fun R => by
      unfold acceptProb
      exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)).trans_eq
        (by simp)
    unfold randomAcceptProb familyAcceptProb
    let Uf := PMF.uniformOfFintype (BooleanFunction n)
    have hsplit : ∑ R : BooleanFunction n, (Uf R).toReal * acceptProb D R ≤
        (∑ R ∈ Finset.univ.filter (fun R => R ∈ BadR), (Uf R).toReal) +
        (∑ R ∈ Finset.univ.filter (fun R => R ∉ BadR), (Uf R).toReal * (1 / 100)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun R : BooleanFunction n => R ∈ BadR)]
      refine add_le_add ?_ ?_
      · refine Finset.sum_le_sum fun R _ => ?_
        simpa using mul_le_mul_of_nonneg_left (hacc_le1 R) ENNReal.toReal_nonneg
      · refine Finset.sum_le_sum fun R hR => ?_
        exact mul_le_mul_of_nonneg_left (hgoodR_acc R (Finset.mem_filter.mp hR).2)
          ENNReal.toReal_nonneg
    have hbad_sum : ∑ R ∈ Finset.univ.filter (fun R => R ∈ BadR), (Uf R).toReal =
        (Uf.toOuterMeasure BadR).toReal := by
      have hcard := PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
        (α := BooleanFunction n) (fun R => R ∈ BadR)
      have hUval : ∀ R : BooleanFunction n,
          (Uf R).toReal = (Fintype.card (BooleanFunction n) : ℝ)⁻¹ := fun R => by
        simp [Uf, PMF.uniformOfFintype_apply]
      simp_rw [hUval, Finset.sum_const, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (Fintype.card (BooleanFunction n) : ℝ) := by positivity
      have hcard' : ((Finset.univ.filter fun R : BooleanFunction n => R ∈ BadR).card : ℝ) =
          (Fintype.card (BooleanFunction n) : ℝ) * (Uf.toOuterMeasure BadR).toReal := by
        simpa [Uf] using hcard
      rw [hcard', mul_comm, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
    have hgood_sum : ∑ R ∈ Finset.univ.filter (fun R => R ∉ BadR), (Uf R).toReal * (1 / 100) ≤
        1 / 100 := by
      rw [← Finset.sum_mul]
      have hle1 : ∑ R ∈ Finset.univ.filter (fun R => R ∉ BadR), (Uf R).toReal ≤ 1 := by
        have htot : ∑ R : BooleanFunction n, (Uf R).toReal = 1 := by
          simpa [← ENNReal.toReal_sum (fun R _ => PMF.apply_ne_top Uf R)] using
            congrArg ENNReal.toReal ((tsum_fintype (fun R => Uf R)).symm.trans (PMF.tsum_coe Uf))
        calc _ ≤ ∑ R : BooleanFunction n, (Uf R).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => ENNReal.toReal_nonneg)
          _ = 1 := htot
      linarith
    change ∑ R : BooleanFunction n, (Uf R).toReal * acceptProb D R ≤ 2 / 100
    linarith
  refine ⟨m, D, hm_le_B, hD_le_B, ?_⟩
  have hdiff : 1 / 3 < familyAcceptProb S F D - randomAcceptProb D := by linarith
  exact lt_of_lt_of_le hdiff (le_abs_self _)

/-- **Theorem 1.3** (`thm:distinguisher`, `paper.tex:167-172`): for `n ≥ 1024` and `k ≥ 1` in the
sub-linear regime `k log₂ n ≤ n / 2048` (matching `d = o(n / log n)` in Proposition 4.1), any
family of `k`-monotone Boolean functions is **not** an
`(exp(240 n^{1/3} (k log₂ n)^{2/3}), 1/3)`-secure weak pseudorandom function family. -/
theorem not_weakPRF_kMonotone {n k : ℕ} {ι : Type*} [Fintype ι]
    (hn : 1024 ≤ n) (hk : 1 ≤ k)
    (hregime : (k : ℝ) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 2048)
    (S : PMF ι) (F : ι → BooleanFunction n)
    (hF : ∀ s : ι, IsKMonotone k (F s)) :
    ¬ IsWeakPRF S F
        ⌊Real.exp (240 * (n : ℝ) ^ ((1 : ℝ) / 3) *
          ((k : ℝ) * Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3))⌋₊
        (1 / 3) := by
  have hn_r : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_ge : (10 : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_two_ge_ten hn
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  let L : ℝ := Real.logb 2 (n : ℝ)
  let t : ℝ := ((k : ℝ) * (n : ℝ) ^ 2 * L) ^ ((1 : ℝ) / 3)
  let d_real : ℝ := 4 * ((k : ℝ) ^ 2 * (n : ℝ) / L) ^ ((1 : ℝ) / 3)
  let d : ℕ := ⌊d_real⌋₊
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht_cube : t ^ 3 = (k : ℝ) * (n : ℝ) ^ 2 * L := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have ht1 : 1 < t := by
    by_contra hle
    push Not at hle
    have hcube : t ^ 3 ≤ 1 := by
      calc t ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (le_of_lt ht_pos) hle 3
        _ = 1 := by norm_num
    rw [ht_cube] at hcube
    have hkn2 : (1024 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ 2 := by
      have : (1024 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have ht4 : t ≤ (n : ℝ) / 4 := by
    by_contra hgt
    push Not at hgt
    have hcube : ((n : ℝ) / 4) ^ 3 < t ^ 3 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    rw [ht_cube] at hcube
    have h1 : (k : ℝ) * (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 / 2048 := by
      have := mul_le_mul_of_nonneg_right hregime (sq_nonneg (n : ℝ))
      linarith
    have h2 : ((n : ℝ) / 4) ^ 3 = (n : ℝ) ^ 3 / 64 := by ring
    nlinarith [pow_pos hn_pos 3]
  have hd_nn : 0 ≤ d_real := by positivity
  have hd_cube : (d_real / 4) ^ 3 = (k : ℝ) ^ 2 * (n : ℝ) / L := by
    dsimp only [d_real]
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hL_pos : 0 < L := hlog_pos
  have hde : 2 * (k : ℝ) * (n : ℝ) / t ≤ d_real * (1 / 2) := by
    have hprod : (d_real / 4 * t) ^ 3 = ((k : ℝ) * (n : ℝ)) ^ 3 := by
      rw [mul_pow, hd_cube, ht_cube]
      field_simp [ne_of_gt hL_pos]
    have heq : d_real / 4 * t = (k : ℝ) * (n : ℝ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
        linarith
      · have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
        linarith
    rw [div_le_iff₀ ht_pos]
    linarith
  -- Show `d * L ≤ n / 32`.
  let X : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3) * ((k : ℝ) * L) ^ ((2 : ℝ) / 3)
  have hX_pos : 0 < X := by positivity
  have hX_cube : X ^ 3 = (n : ℝ) * ((k : ℝ) * L) ^ 2 := by
    dsimp only [X]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  have hd_real_L : d_real * L = 4 * X := by
    have hcube : (d_real * L) ^ 3 = (4 * X) ^ 3 := by
      rw [mul_pow d_real L, mul_pow (4 : ℝ) X, hX_cube]
      have h1 : d_real ^ 3 = 64 * ((k : ℝ) ^ 2 * (n : ℝ) / L) := by
        have := hd_cube
        have hrew : (d_real / 4) ^ 3 = d_real ^ 3 / 64 := by ring
        linarith
      rw [h1]
      field_simp [ne_of_gt hL_pos]
      ring
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
      linarith
    · have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
      linarith
  have hd_L_le : (d : ℝ) * L ≤ (n : ℝ) / 32 := by
    have h1 : (d : ℝ) * L ≤ d_real * L :=
      mul_le_mul_of_nonneg_right (Nat.floor_le hd_nn) (le_of_lt hlog_pos)
    rw [hd_real_L] at h1
    have h4X : 4 * X ≤ (n : ℝ) / 32 := by
      by_contra hgt
      push Not at hgt
      have hcube := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
      rw [mul_pow, hX_cube] at hcube
      have hsq : ((k : ℝ) * L) ^ 2 ≤ ((n : ℝ) / 2048) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hregime 2
      have hbound : 4 ^ 3 * ((n : ℝ) * ((k : ℝ) * L) ^ 2) ≤
        64 * ((n : ℝ) * ((n : ℝ) / 2048) ^ 2) := by
        nlinarith
      have hnum : 64 * ((n : ℝ) * ((n : ℝ) / 2048) ^ 2) ≤ ((n : ℝ) / 32) ^ 3 := by
        have hpos3 : 0 < (n : ℝ) ^ 3 := pow_pos hn_pos 3
        have hrew1 : 64 * ((n : ℝ) * ((n : ℝ) / 2048) ^ 2) = (n : ℝ) ^ 3 / 65536 := by ring
        have hrew2 : ((n : ℝ) / 32) ^ 3 = (n : ℝ) ^ 3 / 32768 := by ring
        linarith
      linarith
    exact h1.trans h4X
  -- Relate `t² / n` and `L` to `X`.
  have ht2n_eq : t ^ 2 / (n : ℝ) = X := by
    have hcube : (t ^ 2 / (n : ℝ)) ^ 3 = X ^ 3 := by
      rw [div_pow, ← pow_mul, mul_comm 2 3, pow_mul, ht_cube, hX_cube]
      field_simp [ne_of_gt hn_pos]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
      linarith
    · have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
      linarith
  have hL_le_X : L ≤ X := by
    have hL_le_n : L ≤ (n : ℝ) := by
      have hlog2_ge : (1 : ℝ) / 2 < Real.log 2 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 2 by linarith)
        have h2 : Real.log (n : ℝ) = Real.log ((n : ℝ) / 2) + Real.log 2 := by
          rw [← Real.log_mul (by linarith) (by norm_num)]
          congr 1; ring
        have h3 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith
      dsimp only [L]
      rw [Real.logb, div_le_iff₀ (by linarith)]
      nlinarith
    by_contra hgt
    push Not at hgt
    have hcube := pow_lt_pow_left₀ hgt (le_of_lt hX_pos) (by norm_num : 3 ≠ 0)
    rw [hX_cube] at hcube
    have h1 : L ^ 3 ≤ (n : ℝ) * L ^ 2 := by nlinarith [sq_nonneg L]
    have h2 : (n : ℝ) * L ^ 2 ≤ (n : ℝ) * ((k : ℝ) * L) ^ 2 := by
      have : L ^ 2 ≤ ((k : ℝ) * L) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hlog_pos) (by nlinarith) 2
      exact mul_le_mul_of_nonneg_left this (le_of_lt hn_pos)
    linarith
  -- Apply Lemma 3.2 (`kMonotone_isConcentrated`) to every member of the family.
  have hconc : ∀ s : ι, IsConcentrated t d (1 / 2) (fun x => signVal (F s x)) := fun s =>
    kMonotone_isConcentrated (hF s).toSign ht1 (ht4.trans (by linarith)) hd_nn
      (by norm_num) hde
  -- Apply Proposition 4.1 (`distinguisher_concentrated`).
  obtain ⟨q, D, hq_le, hD_le, hadv⟩ := distinguisher_concentrated hn ht1 ht4 hd_L_le S F hconc
  have hB_le : ⌊Real.exp (40 * (((d : ℝ) + 1) * L + t ^ 2 / (n : ℝ)))⌋₊ ≤
      ⌊Real.exp (240 * (n : ℝ) ^ ((1 : ℝ) / 3) *
        ((k : ℝ) * Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3))⌋₊ := by
    refine Nat.floor_mono (Real.exp_le_exp.mpr ?_)
    have h1 : (d : ℝ) * L ≤ 4 * X :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le hd_nn)
        (le_of_lt hlog_pos)).trans (le_of_eq hd_real_L)
    have hX_eq : 240 * (n : ℝ) ^ ((1 : ℝ) / 3) *
        ((k : ℝ) * Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) = 240 * X := by
      dsimp only [X, L]; ring
    rw [hX_eq]
    linarith [ht2n_eq, hL_le_X]
  intro hwprf
  have hsec := hwprf q D (hq_le.trans hB_le) (hD_le.trans hB_le)
  linarith

/-! ### Non-degenerate joint non-vacuity witness for Theorem 1.3 -/

/-- Concrete non-degenerate `2`-monotone function family on `n = 65536` bits (`k = 2`,
`k log₂ n = 32 = n / 2048`), demonstrating joint satisfiability of all hypotheses of
`not_weakPRF_kMonotone` and `distinguisher_concentrated`. -/
theorem witness_not_weakPRF_twoMonotone :
    let n := 65536
    let F : Fin 2 → BooleanFunction n := fun s x =>
      if s.1 = 0 then x ⟨0, by omega⟩ else xor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
    (∀ s, IsKMonotone 2 (F s)) ∧
    ¬ IsWeakPRF (PMF.uniformOfFintype (Fin 2)) F
        ⌊Real.exp (240 * (n : ℝ) ^ ((1 : ℝ) / 3) *
          ((2 : ℝ) * Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3))⌋₊
        (1 / 3) := by
  intro n F
  have hsign_inj : ∀ a b : Bool, (signVal a : ℝ) = (signVal b : ℝ) → a = b := by
    intro a b h
    cases a <;> cases b
    · rfl
    · norm_num [signVal_false, signVal_true] at h
    · norm_num [signVal_false, signVal_true] at h
    · rfl
  have h2m : ∀ s : Fin 2, IsKMonotone 2 (F s) := by
    intro s
    rw [isKMonotone_iff]
    fin_cases s
    · refine ⟨fun i x => if i.1 = 0 then x ⟨0, by omega⟩ else false, fun i => ?_, fun x => ?_⟩
      · fin_cases i
        · exact fun a b hab => hab ⟨0, by omega⟩
        · exact monotone_const
      · apply hsign_inj
        rw [signVal_boolParity, Fin.prod_univ_two]
        simp only [F, Fin.zero_eta, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
        cases x ⟨0, by omega⟩ <;> simp
    · refine ⟨fun i x => if i.1 = 0 then x ⟨0, by omega⟩ else x ⟨1, by omega⟩,
        fun i => ?_, fun x => ?_⟩
      · fin_cases i
        · exact fun a b hab => hab ⟨0, by omega⟩
        · exact fun a b hab => hab ⟨1, by omega⟩
      · apply hsign_inj
        rw [signVal_boolParity, Fin.prod_univ_two]
        simp only [F, Fin.zero_eta, Fin.val_zero, ↓reduceIte, Fin.mk_one, Fin.val_one, one_ne_zero]
        cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> simp
  have hlog : Real.logb 2 (n : ℝ) = 16 := by
    have hpow : (n : ℝ) = (2 : ℝ) ^ (16 : ℕ) := by norm_num [n]
    rw [hpow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  refine ⟨h2m, not_weakPRF_kMonotone (n := n) (k := 2) (by omega) (by omega) ?_
    (PMF.uniformOfFintype (Fin 2)) F h2m⟩
  rw [hlog]
  norm_num [n]

end Papers.arxiv_2203_12246
