module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii, Nikolay V. Proskurin,
   "Polynomial Threshold Functions for Decision Lists", arXiv:2207.09371,
   https://arxiv.org/abs/2207.09371, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2022.52. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Basic
public import Papers.arxiv_2207_09371.HammingBall
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2207_09371.OptimalPTF
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Learning of PTFs and Decision Lists via Expanded-Winnow

This module formalizes the online mistake-bound learning results of Podolskii and Proskurin,
*Polynomial Threshold Functions for Decision Lists* (`arXiv:2207.09371`):

* Generic **Balanced Winnow** (`balancedWinnow`) on any finite bounded feature map
  $\varphi \colon \alpha \to (\iota \to [-1, 1])$ using the canonical
  `Cslib.MachineLearning.OnlineLearning.MistakeBound` framework, proved via an elementary relative
  potential argument with mistake bound $8 \ln|\iota| / \gamma^2$.
* **Expanded-Winnow** (`expandedWinnow`, Theorem , Section 2, lines 136–138):
  running Balanced Winnow on the $2 \sum_{j \le d} \binom{n}{j} \le 2(n+1)^d$ signed multilinear
  monomial features of degree at most $d$ learns any class of Boolean functions over
  $S \subseteq \{0, 1\}^n$ representable by integer PTFs of degree $\le d$ and weight $\le W$ with
  Klivans–Servedio mistake bound $O(W^2 \cdot d \cdot \log n)$.
* **Corollary (Section 3, lines 227–229)**: online learning of length-$n$ decision lists on
  $\{0, 1\}^n$ with feature dimension $n^{O(n^{1/3})}$ and mistake bound $2^{O(n^{1/3} \log n)}$.
* **Corollary (Section 4.1, lines 262–264)**: online learning of decision lists on Hamming balls
  $\{0, 1\}^n_{\le k}$ with feature dimension $n^{O(\sqrt{k})}$ and mistake bound $n^{O(\sqrt{k})}$.

## Main definitions

* `Papers.arxiv_2207_09371.balancedWinnow`
* `Papers.arxiv_2207_09371.MonomialFeature`
* `Papers.arxiv_2207_09371.expandedWinnow`

## Main results

* `Papers.arxiv_2207_09371.mistakes_balancedWinnow_le`
* `Papers.arxiv_2207_09371.card_monomialFeature_le`
* `Papers.arxiv_2207_09371.expandedWinnow_mistakeBound`
* `Papers.arxiv_2207_09371.learn_decisionLists_booleanCube`
* `Papers.arxiv_2207_09371.learn_decisionLists_hammingBall`
-/

public section

namespace Papers.arxiv_2207_09371

open Cslib Cslib.BitString Cslib.MachineLearning.OnlineLearning.MistakeBound
open Cslib.MachineLearning.PACLearning (ConceptClass)
open Finset

/-! ### Generic Balanced Winnow in the Realizable Mistake-Bound Model -/

section BalancedWinnow

variable {α ι : Type*} [Fintype ι]

/-- Linear score `∑ i, w i * φ x i` of Balanced Winnow. -/
noncomputable def bwScore (φ : α → ι → ℝ) (w : ι → ℝ) (x : α) : ℝ :=
  ∑ i : ι, w i * φ x i

/-- Balanced Winnow prediction: predicts `false` (sign `+1`) iff score `> 0`, and `true`
(sign `-1`) iff score `≤ 0`. -/
noncomputable def bwPredict (φ : α → ι → ℝ) (w : ι → ℝ) (x : α) : Bool :=
  decide (bwScore φ w x ≤ 0)

/-- Multiplicative linear update step of Balanced Winnow: keeps `w` if the prediction is correct,
and otherwise updates `w i ↦ w i * (1 + η * signVal y * φ x i)`. -/
noncomputable def bwStep (φ : α → ι → ℝ) (η : ℝ) (w : ι → ℝ) (p : α × Bool) : ι → ℝ :=
  if bwPredict φ w p.1 = p.2 then w
  else fun i => w i * (1 + η * signVal p.2 * φ p.1 i)

/-- Balanced Winnow weights after history `h`, starting from all ones. -/
noncomputable def bwWeight (φ : α → ι → ℝ) (η : ℝ) (h : List (α × Bool)) : ι → ℝ :=
  h.foldl (bwStep φ η) fun _ => 1

/-- Balanced Winnow as a deterministic `OnlineLearner α Bool`. -/
noncomputable def balancedWinnow (φ : α → ι → ℝ) (η : ℝ) : OnlineLearner α Bool :=
  fun h x => bwPredict φ (bwWeight φ η h) x

private theorem bwWeight_append_singleton (φ : α → ι → ℝ) (η : ℝ) (h : List (α × Bool))
    (p : α × Bool) :
    bwWeight φ η (h ++ [p]) = bwStep φ η (bwWeight φ η h) p := by
  simp [bwWeight, List.foldl_append]

private theorem log_one_add_ge_sub_two_sq {t : ℝ} (ht : -(1 / 2 : ℝ) ≤ t) :
    t - 2 * t ^ 2 ≤ Real.log (1 + t) := by
  have h1t : (1 / 2 : ℝ) ≤ 1 + t := by linarith
  have hpos : 0 < 1 + t := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have hge : 1 - (1 + t)⁻¹ ≤ Real.log (1 + t) := by linarith
  have hdiff : t - 2 * t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
    have heq : 1 - (1 + t)⁻¹ = t / (1 + t) := by
      field_simp [hpos.ne']
      ring
    rw [heq, le_div_iff₀ hpos]
    nlinarith
  exact hdiff.trans hge

private theorem bwStep_pos {φ : α → ι → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hφ : ∀ x i, |φ x i| ≤ 1) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (p : α × Bool) (i : ι) :
    0 < bwStep φ η w p i := by
  unfold bwStep
  split_ifs
  · exact hw i
  · have hmul : |η * signVal p.2 * φ p.1 i| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hη0, abs_signVal, mul_one]
      exact (mul_le_of_le_one_right hη0 (hφ p.1 i)).trans hη
    have hfac : 0 < 1 + η * signVal p.2 * φ p.1 i := by linarith [(abs_le.mp hmul).1]
    exact mul_pos (hw i) hfac

private theorem bwWeight_pos {φ : α → ι → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hφ : ∀ x i, |φ x i| ≤ 1) (h : List (α × Bool)) (i : ι) :
    0 < bwWeight φ η h i := by
  induction h using List.reverseRecOn generalizing i with
  | nil => simp [bwWeight]
  | append_singleton h p ih =>
    rw [bwWeight_append_singleton]
    exact bwStep_pos hη0 hη hφ ih p i

private theorem signVal_mul_bwScore_nonpos_of_mistake {φ : α → ι → ℝ} {w : ι → ℝ} {x : α}
    {y : Bool} (hmis : bwPredict φ w x ≠ y) :
    signVal y * bwScore φ w x ≤ 0 := by
  unfold bwPredict at hmis
  cases y with
  | false =>
    simp only [signVal_false, one_mul]
    by_contra hgt
    push Not at hgt
    have : decide (bwScore φ w x ≤ 0) = false := decide_eq_false (not_le.mpr hgt)
    exact hmis this
  | true =>
    simp only [signVal_true, neg_one_mul]
    by_contra hgt
    push Not at hgt
    have : decide (bwScore φ w x ≤ 0) = true := decide_eq_true (by linarith)
    exact hmis this

private theorem bw_invariant [Nonempty ι] {φ : α → ι → ℝ} {η γ : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2) (hφ : ∀ x i, |φ x i| ≤ 1)
    {u : ι → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i : ι, u i = 1)
    (h S : List (α × Bool)) (hmargin : ∀ p ∈ S, γ ≤ signVal p.2 * ∑ i : ι, u i * φ p.1 i) :
    Real.log (∑ i : ι, bwWeight φ η (h ++ S) i) -
      ∑ i : ι, u i * Real.log (bwWeight φ η (h ++ S) i) ≤
    (Real.log (∑ i : ι, bwWeight φ η h i) - ∑ i : ι, u i * Real.log (bwWeight φ η h i)) -
      (mistakesFrom (balancedWinnow φ η) h S : ℝ) * (η * γ - 2 * η ^ 2) := by
  induction S generalizing h with
  | nil => simp
  | cons p S ih =>
    obtain ⟨x, y⟩ := p
    have ih' := ih (h ++ [(x, y)]) (fun q hq => hmargin q (List.mem_cons_of_mem _ hq))
    have hm := hmargin (x, y) List.mem_cons_self
    rw [show h ++ (x, y) :: S = (h ++ [(x, y)]) ++ S by simp]
    rw [mistakesFrom_cons]
    rw [bwWeight_append_singleton] at ih'
    set w := bwWeight φ η h
    have hw : ∀ i, 0 < w i := bwWeight_pos hη0 hη hφ h
    have hsum_pos : 0 < ∑ i : ι, w i :=
      Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    by_cases hc : bwPredict φ w x = y
    · have hstep : bwStep φ η w (x, y) = w := by simp [bwStep, hc]
      rw [hstep] at ih'
      have hpred : balancedWinnow φ η h x = y := hc
      simpa [hpred] using ih'
    · have hpred : balancedWinnow φ η h x ≠ y := hc
      have hstep : bwStep φ η w (x, y) = fun i => w i * (1 + η * signVal y * φ x i) := by
        simp [bwStep, hc]
      rw [hstep] at ih'
      have hsum_le : ∑ i : ι, w i * (1 + η * signVal y * φ x i) ≤ ∑ i : ι, w i := by
        have hrew : ∑ i : ι, w i * (1 + η * signVal y * φ x i) =
            (∑ i : ι, w i) + η * (signVal y * bwScore φ w x) := by
          unfold bwScore
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hrew]
        have hmis := signVal_mul_bwScore_nonpos_of_mistake hc
        nlinarith
      have hsum'_pos : 0 < ∑ i : ι, w i * (1 + η * signVal y * φ x i) :=
        Finset.sum_pos (fun i _ => by
          have := bwStep_pos hη0 hη hφ hw (x, y) i
          simpa [hstep] using this) Finset.univ_nonempty
      have hlog_sum : Real.log (∑ i : ι, w i * (1 + η * signVal y * φ x i)) ≤
          Real.log (∑ i : ι, w i) := Real.log_le_log hsum'_pos hsum_le
      have hlog_u : ∑ i : ι, u i * Real.log (w i) + (η * γ - 2 * η ^ 2) ≤
          ∑ i : ι, u i * Real.log (w i * (1 + η * signVal y * φ x i)) := by
        have hsplit : ∑ i : ι, u i * Real.log (w i * (1 + η * signVal y * φ x i)) =
            (∑ i : ι, u i * Real.log (w i)) +
              ∑ i : ι, u i * Real.log (1 + η * signVal y * φ x i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hfac : 0 < 1 + η * signVal y * φ x i := by
            have hmul : |η * signVal y * φ x i| ≤ 1 / 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg hη0, abs_signVal, mul_one]
              exact (mul_le_of_le_one_right hη0 (hφ x i)).trans hη
            linarith [(abs_le.mp hmul).1]
          rw [Real.log_mul (hw i).ne' hfac.ne', mul_add]
        rw [hsplit]
        have hterm : ∑ i : ι, u i * (η * signVal y * φ x i - 2 * η ^ 2) ≤
            ∑ i : ι, u i * Real.log (1 + η * signVal y * φ x i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hu0 i)
          set t := η * signVal y * φ x i
          have ht_abs : |t| ≤ 1 / 2 := by
            simp only [t, abs_mul, abs_of_nonneg hη0, abs_signVal, mul_one]
            exact (mul_le_of_le_one_right hη0 (hφ x i)).trans hη
          have hlog := log_one_add_ge_sub_two_sq (abs_le.mp ht_abs).1
          have ht_sq : t ^ 2 ≤ η ^ 2 := by
            have habs_t : |t| ≤ η := by
              simp only [t, abs_mul, abs_of_nonneg hη0, abs_signVal, mul_one]
              exact mul_le_of_le_one_right hη0 (hφ x i)
            rw [← sq_abs t]
            exact pow_le_pow_left₀ (abs_nonneg t) habs_t 2
          linarith
        have hlin : ∑ i : ι, u i * (η * signVal y * φ x i - 2 * η ^ 2) =
            η * (signVal y * ∑ i : ι, u i * φ x i) - 2 * η ^ 2 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu1, one_mul]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hmarg : η * γ ≤ η * (signVal y * ∑ i : ι, u i * φ x i) :=
          mul_le_mul_of_nonneg_left hm hη0
        linarith
      simp only [hpred, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      linarith

/-- **Balanced Winnow Mistake Bound**: if a probability vector `u` over `ι` separates every example
`(x, y) ∈ S` with margin `γ ∈ (0, 1]` under bounded features `|φ x i| ≤ 1`, then Balanced Winnow
with learning rate `η = γ / 4` makes at most `8 * log |ι| / γ^2` mistakes on `S`. -/
theorem mistakes_balancedWinnow_le [Nonempty ι] {φ : α → ι → ℝ} {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hφ : ∀ x i, |φ x i| ≤ 1)
    {u : ι → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i : ι, u i = 1)
    (S : List (α × Bool)) (hmargin : ∀ p ∈ S, γ ≤ signVal p.2 * ∑ i : ι, u i * φ p.1 i) :
    (mistakes (balancedWinnow φ (γ / 4)) S : ℝ) ≤ 8 * Real.log (Fintype.card ι) / γ ^ 2 := by
  have hη0 : 0 ≤ γ / 4 := by linarith
  have hη : γ / 4 ≤ 1 / 2 := by linarith
  have hinv := bw_invariant hη0 hη hφ hu0 hu1 [] S hmargin
  simp only [List.nil_append] at hinv
  have hinit : Real.log (∑ i : ι, bwWeight φ (γ / 4) [] i) -
      ∑ i : ι, u i * Real.log (bwWeight φ (γ / 4) [] i) = Real.log (Fintype.card ι) := by
    simp [bwWeight]
  rw [hinit] at hinv
  -- Potential is always nonnegative because `bwWeight i ≤ ∑ j, bwWeight j`.
  have hpot_nn : 0 ≤ Real.log (∑ i : ι, bwWeight φ (γ / 4) S i) -
      ∑ i : ι, u i * Real.log (bwWeight φ (γ / 4) S i) := by
    have hw : ∀ i, 0 < bwWeight φ (γ / 4) S i := bwWeight_pos hη0 hη hφ S
    have hsum_le : ∑ i : ι, u i * Real.log (bwWeight φ (γ / 4) S i) ≤
        Real.log (∑ j : ι, bwWeight φ (γ / 4) S j) := by
      calc ∑ i : ι, u i * Real.log (bwWeight φ (γ / 4) S i)
          ≤ ∑ i : ι, u i * Real.log (∑ j : ι, bwWeight φ (γ / 4) S j) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hu0 i)
            refine Real.log_le_log (hw i) ?_
            exact Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)
        _ = (∑ i : ι, u i) * Real.log (∑ j : ι, bwWeight φ (γ / 4) S j) := (Finset.sum_mul ..).symm
        _ = Real.log (∑ j : ι, bwWeight φ (γ / 4) S j) := by rw [hu1, one_mul]
    linarith
  have hrate : (γ / 4) * γ - 2 * (γ / 4) ^ 2 = γ ^ 2 / 8 := by ring
  rw [hrate] at hinv
  change (mistakes (balancedWinnow φ (γ / 4)) S : ℝ) ≤ _
  rw [le_div_iff₀ (by positivity)]
  have h1 : (mistakes (balancedWinnow φ (γ / 4)) S : ℝ) * (γ ^ 2 / 8) ≤
      Real.log (Fintype.card ι) := by
    change (mistakesFrom (balancedWinnow φ (γ / 4)) [] S : ℝ) * (γ ^ 2 / 8) ≤ _
    linarith
  linarith

end BalancedWinnow

/-! ### Expanded-Winnow on Degree-`d` Monomials (Theorem , lines 136–138) -/

/-- The signed multilinear monomial feature index type of degree at most `d` on `n` variables:
positive (`inl A`) and negative (`inr A`) copies of each coordinate subset `A ⊆ Fin n` of size
at most `d`. -/
abbrev MonomialFeature (n d : ℕ) :=
  {A : Finset (Fin n) // A.card ≤ d} ⊕ {A : Finset (Fin n) // A.card ≤ d}

/-- `MonomialFeature n d` is always nonempty (the empty monomial has size `0 ≤ d`). -/
instance instNonemptyMonomialFeature (n d : ℕ) : Nonempty (MonomialFeature n d) :=
  ⟨Sum.inl ⟨∅, by simp⟩⟩

/-- There are at most `2 * (n + 1)^d` signed multilinear monomial features of degree at most `d`.
-/
theorem card_monomialFeature_le (n d : ℕ) :
    Fintype.card (MonomialFeature n d) ≤ 2 * (n + 1) ^ d := by
  classical
  rw [Fintype.card_sum, ← two_mul]
  refine Nat.mul_le_mul_left 2 ?_
  have hcard : Fintype.card {A : Finset (Fin n) // A.card ≤ d} =
      #{A : Finset (Fin n) | #A ≤ d} := by
    rw [Fintype.card_subtype]
  rw [hcard]
  simpa using Cslib.BitString.card_filter_card_le_le_pow (ι := Fin n) d

/-- The signed monomial feature map
$\varphi_{n, d}(x) \in \{-1, 0, 1\}^{\mathrm{MonomialFeature}(n, d)}$. -/
noncomputable def monomialFeatureMap (n d : ℕ) (x : BitString n) :
    MonomialFeature n d → ℝ
  | Sum.inl A => Cslib.BitString.monomial ℝ A.1 x
  | Sum.inr A => -Cslib.BitString.monomial ℝ A.1 x

theorem abs_monomialFeatureMap_le_one (n d : ℕ) (x : BitString n) (j : MonomialFeature n d) :
    |monomialFeatureMap n d x j| ≤ 1 := by
  cases j with
  | inl A =>
    simp only [monomialFeatureMap, Cslib.BitString.monomial_apply]
    split_ifs <;> norm_num
  | inr A =>
    simp only [monomialFeatureMap, abs_neg, Cslib.BitString.monomial_apply]
    split_ifs <;> norm_num

/-- Expanded-Winnow on an arbitrary subset `S ⊆ {0, 1}^n` for degree-`d`, weight-`W` PTFs:
runs Balanced Winnow on `MonomialFeature n d` with learning rate `1 / (4 W)`. -/
noncomputable def expandedWinnow (n d : ℕ) (W : ℝ) (S : Set (BitString n)) :
    OnlineLearner {x : BitString n // x ∈ S} Bool :=
  balancedWinnow (fun x : {x : BitString n // x ∈ S} => monomialFeatureMap n d x.1) (1 / (4 * W))

/-- Reduce an integer polynomial `p` of total degree `≤ d` on `{0, 1}^n` to a signed probability
distribution `u` over `MonomialFeature n d` whose feature inner product equals `p(x) / W_0` with
`0 < W_0 ≤ mvPolyWeight p`. -/
private theorem exists_monomialFeature_separator {n d : ℕ} {p : MvPolynomial (Fin n) ℤ}
    (hdeg : p.totalDegree ≤ d) {S : Set (BitString n)} {f : BooleanFunction n}
    (hcomp : ComputesOn S p f) {W : ℝ} (hW : ((mvPolyWeight p : ℤ) : ℝ) ≤ W)
    (hSne : S.Nonempty) :
    ∃ u : MonomialFeature n d → ℝ,
      (∀ j, 0 ≤ u j) ∧
      (∑ j : MonomialFeature n d, u j = 1) ∧
      ∀ x ∈ S,
        1 / W ≤ signVal (f x) * ∑ j : MonomialFeature n d, u j * monomialFeatureMap n d x j := by
  classical
  -- Group monomials of `p` by their variable support `m.support` (which has card `≤ d`).
  let coeffOn (A : {A : Finset (Fin n) // A.card ≤ d}) : ℤ :=
    ∑ m ∈ p.support.filter (fun m => m.support = A.1), p.coeff m
  have heval_eq (x : BitString n) :
      ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) =
        ∑ A : {A : Finset (Fin n) // A.card ≤ d},
          (coeffOn A : ℝ) * Cslib.BitString.monomial ℝ A.1 x := by
    rw [MvPolynomial.eval_eq, Int.cast_sum]
    have hfib : ∑ m ∈ p.support,
          ((p.coeff m * ∏ i ∈ m.support, bitPoint (R := ℤ) x i ^ m i : ℤ) : ℝ) =
        ∑ A : {A : Finset (Fin n) // A.card ≤ d},
          ∑ m ∈ p.support.filter (fun m => m.support = A.1),
            ((p.coeff m * ∏ i ∈ m.support, bitPoint (R := ℤ) x i ^ m i : ℤ) : ℝ) := by
      have hmap : ∀ m ∈ p.support, m.support.card ≤ d := by
        intro m hm
        have hle : m.sum (fun _ e => e) ≤ d := (MvPolynomial.le_totalDegree hm).trans hdeg
        have hcard : m.support.card ≤ m.sum (fun _ e => e) := by
          rw [Finsupp.sum, Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun i hi =>
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
        exact hcard.trans hle
      symm
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext m
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨_, hm, _⟩; exact hm
        · intro hm; exact ⟨⟨m.support, hmap m hm⟩, hm, rfl⟩
      · intro A _ B _ hAB
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro m hmA hmB
        exact hAB (Subtype.ext
          ((Finset.mem_filter.mp hmA).2.symm.trans (Finset.mem_filter.mp hmB).2))
    rw [hfib]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [coeffOn, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hsupp : m.support = A.1 := (Finset.mem_filter.mp hm).2
    rw [Int.cast_mul]
    congr 1
    rw [hsupp, Int.cast_prod, Cslib.BitString.monomial]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp (hsupp ▸ hi)
    rw [Int.cast_pow]
    simp only [bitPoint]
    cases x i <;> simp [bitVal, hmi]
  set W0 : ℤ := ∑ A : {A : Finset (Fin n) // A.card ≤ d}, |coeffOn A|
  have hW0_le : W0 ≤ mvPolyWeight p := by
    have hmap : ∀ m ∈ p.support, m.support.card ≤ d := by
      intro m hm
      have hle : m.sum (fun _ e => e) ≤ d := (MvPolynomial.le_totalDegree hm).trans hdeg
      have hcard : m.support.card ≤ m.sum (fun _ e => e) := by
        rw [Finsupp.sum, Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun i hi =>
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      exact hcard.trans hle
    calc W0
        ≤ ∑ A : {A : Finset (Fin n) // A.card ≤ d},
            ∑ m ∈ p.support.filter (fun m => m.support = A.1), |p.coeff m| :=
          Finset.sum_le_sum fun A _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ p.support, |p.coeff m| := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext m
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun ⟨_, hm, _⟩ => hm, fun hm => ⟨⟨m.support, hmap m hm⟩, hm, rfl⟩⟩
          · intro A _ B _ hAB
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro m hmA hmB
            exact hAB (Subtype.ext
              ((Finset.mem_filter.mp hmA).2.symm.trans (Finset.mem_filter.mp hmB).2))
      _ = mvPolyWeight p := (mvPolyWeight_eq_sum_of_support_subset p Finset.Subset.rfl).symm
  have hW0_pos : (0 : ℝ) < (W0 : ℝ) := by
    obtain ⟨x₀, hx₀⟩ := hSne
    have hc0 := (computesOn_iff.mp hcomp) x₀ hx₀
    have hne : ((MvPolynomial.eval (bitPoint x₀) p : ℤ) : ℝ) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hc0; exact lt_irrefl 0 hc0
    have hle_abs : |((MvPolynomial.eval (bitPoint x₀) p : ℤ) : ℝ)| ≤ (W0 : ℝ) := by
      rw [heval_eq x₀, show (W0 : ℝ) =
          ∑ A : {A : Finset (Fin n) // A.card ≤ d}, |(coeffOn A : ℝ)| by simp [W0]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
      rw [abs_mul]
      have hm1 : |Cslib.BitString.monomial ℝ A.1 x₀| ≤ 1 := by
        simp only [Cslib.BitString.monomial_apply]; split_ifs <;> norm_num
      exact mul_le_of_le_one_right (abs_nonneg _) hm1
    exact lt_of_lt_of_le (abs_pos.mpr hne) hle_abs
  have hW0_le_W : (W0 : ℝ) ≤ W :=
    (by exact_mod_cast hW0_le : (W0 : ℝ) ≤ ((mvPolyWeight p : ℤ) : ℝ)).trans hW
  let u : MonomialFeature n d → ℝ
    | Sum.inl A => max (coeffOn A : ℝ) 0 / (W0 : ℝ)
    | Sum.inr A => max (-(coeffOn A : ℝ)) 0 / (W0 : ℝ)
  refine ⟨u, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | inl A => exact div_nonneg (le_max_right _ _) hW0_pos.le
    | inr A => exact div_nonneg (le_max_right _ _) hW0_pos.le
  · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hsum : ∑ A : {A : Finset (Fin n) // A.card ≤ d},
        (max (coeffOn A : ℝ) 0 / (W0 : ℝ) + max (-(coeffOn A : ℝ)) 0 / (W0 : ℝ)) =
        (∑ A : {A : Finset (Fin n) // A.card ≤ d}, |(coeffOn A : ℝ)|) / (W0 : ℝ) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← add_div, div_eq_mul_inv]
      congr 1
      rcases le_or_gt (coeffOn A : ℝ) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
      · rw [max_eq_left h.le, max_eq_right (by linarith), add_zero, abs_of_pos h]
    rw [hsum, show (∑ A : {A : Finset (Fin n) // A.card ≤ d}, |(coeffOn A : ℝ)|) = (W0 : ℝ) by
      simp [W0]]
    exact div_self hW0_pos.ne'
  · intro x hx
    have hdot : ∑ j : MonomialFeature n d, u j * monomialFeatureMap n d x j =
        ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) / (W0 : ℝ) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, heval_eq x, div_eq_mul_inv,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp only [u, monomialFeatureMap, mul_neg]
      have hdiff : max (coeffOn A : ℝ) 0 - max (-(coeffOn A : ℝ)) 0 = (coeffOn A : ℝ) := by
        rcases le_or_gt (coeffOn A : ℝ) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h.le, max_eq_right (by linarith)]; ring
      calc max (coeffOn A : ℝ) 0 / (W0 : ℝ) * Cslib.BitString.monomial ℝ A.1 x +
            -(max (-(coeffOn A : ℝ)) 0 / (W0 : ℝ) * Cslib.BitString.monomial ℝ A.1 x)
          = (max (coeffOn A : ℝ) 0 - max (-(coeffOn A : ℝ)) 0) *
              Cslib.BitString.monomial ℝ A.1 x * (W0 : ℝ)⁻¹ := by ring
        _ = (coeffOn A : ℝ) * Cslib.BitString.monomial ℝ A.1 x * (W0 : ℝ)⁻¹ := by rw [hdiff]
    rw [hdot]
    have hcomp_x := (computesOn_iff.mp hcomp) x hx
    have hge1 : (1 : ℝ) ≤ signVal (f x) * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) := by
      have hint_pos : (0 : ℤ) < signInt (f x) * MvPolynomial.eval (bitPoint x) p := by
        have : (0 : ℝ) < ((signInt (f x) * MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) := by
          simpa [Int.cast_mul, signInt_cast] using hcomp_x
        exact_mod_cast this
      have hint1 : (1 : ℤ) ≤ signInt (f x) * MvPolynomial.eval (bitPoint x) p := by omega
      have hr1 : ((1 : ℤ) : ℝ) ≤
          ((signInt (f x) * MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) := by
        exact_mod_cast hint1
      simpa [Int.cast_mul, signInt_cast] using hr1
    calc 1 / W ≤ 1 / (W0 : ℝ) := one_div_le_one_div_of_le hW0_pos hW0_le_W
      _ ≤ (signVal (f x) * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ)) / (W0 : ℝ) := by
          gcongr
      _ = signVal (f x) * (((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) / (W0 : ℝ)) := by ring

/-- **Theorem  (Expanded-Winnow; Klivans–Servedio Theorem 2, Section 2,
lines 136–138)**:
Let $C$ be a concept class of Boolean functions on a subset $S \subseteq \{0, 1\}^n$ such that
every $f \in C$ extends to a function with an integer PTF on $S$ of degree at most $d$ and weight
at most $W \ge 1$. Then `expandedWinnow n d W S` (maintaining at most $2(n + 1)^d$ signed monomial
weights) learns $C$ with mistake bound at most
$\lfloor 8 W^2 (d \ln(n + 1) + \ln 2) \rfloor = O(W^2 \cdot d \cdot \log n)$. -/
theorem expandedWinnow_mistakeBound {n d : ℕ} {W : ℝ} (hW : 1 ≤ W)
    {S : Set (BitString n)} (C : ConceptClass {x : BitString n // x ∈ S} Bool)
    (hC : ∀ c ∈ C, ∃ f : BooleanFunction n, (∀ x : {x : BitString n // x ∈ S}, c x = f x.1) ∧
      IsIntPTFOn S d W f) :
    mistakeBound (expandedWinnow n d W S) C ≤
      (Nat.floor (8 * W ^ 2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2)) : ℕ) := by
  refine mistakeBound_le_iff.mpr fun L hL => ?_
  obtain ⟨c, hcC, hcL⟩ := realizable_iff.mp hL
  obtain ⟨f, hcf, hptf⟩ := hC c hcC
  obtain ⟨p, hdeg, hwt, hcomp⟩ := isIntPTFOn_iff.mp hptf
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · -- Empty domain: `L` must be empty, so 0 mistakes.
    cases L with
    | nil => simp
    | cons a _ => exact a.1.2.elim
  · obtain ⟨u, hu0, hu1, hsep⟩ := exists_monomialFeature_separator hdeg hcomp hwt hSne
    have hγ0 : 0 < 1 / W := by positivity
    have hγ1 : 1 / W ≤ 1 := div_le_one_of_le₀ hW (by positivity)
    have h14 : (1 / W) / 4 = 1 / (4 * W) := by ring
    have hmis := mistakes_balancedWinnow_le (φ := fun x : {x : BitString n // x ∈ S} =>
      monomialFeatureMap n d x.1) hγ0 hγ1 (fun x j => abs_monomialFeatureMap_le_one n d x.1 j)
      hu0 hu1 L (fun q hq => by
        have hq' := hcL q hq
        rw [← hq', hcf q.1]
        exact hsep q.1.1 q.1.2)
    rw [h14] at hmis
    have hcard_pos : (0 : ℝ) < Fintype.card (MonomialFeature n d) := by
      exact_mod_cast Fintype.card_pos (α := MonomialFeature n d)
    have hlog_le : Real.log (Fintype.card (MonomialFeature n d)) ≤
        (d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2 := by
      have hcard : (Fintype.card (MonomialFeature n d) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ d := by
        exact_mod_cast card_monomialFeature_le n d
      calc Real.log (Fintype.card (MonomialFeature n d))
          ≤ Real.log (2 * ((n : ℝ) + 1) ^ d) := Real.log_le_log hcard_pos hcard
        _ = Real.log 2 + Real.log (((n : ℝ) + 1) ^ d) :=
            Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 2 + (d : ℝ) * Real.log ((n : ℝ) + 1) := by rw [Real.log_pow]
        _ = (d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2 := by ring
    have hbd : (mistakes (expandedWinnow n d W S) L : ℝ) ≤
        8 * W ^ 2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) := by
      have hdiv : 8 * Real.log (Fintype.card (MonomialFeature n d)) / (1 / W) ^ 2 =
          8 * W ^ 2 * Real.log (Fintype.card (MonomialFeature n d)) := by
        field_simp [show W ≠ 0 by linarith]
      calc (mistakes (expandedWinnow n d W S) L : ℝ)
          ≤ 8 * Real.log (Fintype.card (MonomialFeature n d)) / (1 / W) ^ 2 := hmis
        _ = 8 * W ^ 2 * Real.log (Fintype.card (MonomialFeature n d)) := hdiv
        _ ≤ 8 * W ^ 2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) := by gcongr
    exact_mod_cast Nat.le_floor hbd

/-! ### Learning Corollaries for Decision Lists (Sections 3 & 4.1) -/

/-- The concept class of length-`n` decision lists on `{0, 1}^n` restricted to a subset `S`. -/
def decisionListClassOn (n : ℕ) (S : Set (BitString n)) :
    ConceptClass {x : BitString n // x ∈ S} Bool :=
  {c | ∃ L : DecisionList n, L.length = n ∧ ∀ x : {x : BitString n // x ∈ S}, c x = L.eval x.1}

/-- The concept class of all decision lists on `{0, 1}^n` restricted to a subset `S`. -/
def allDecisionListClassOn (n : ℕ) (S : Set (BitString n)) :
    ConceptClass {x : BitString n // x ∈ S} Bool :=
  {c | ∃ L : DecisionList n, ∀ x : {x : BitString n // x ∈ S}, c x = L.eval x.1}

/-- **Corollary (Section 3, lines 227–229)**:
There exist universal constants `c_t, c_m > 0` such that for every `n ≥ 2`, Expanded-Winnow learns
the class of length-`n` decision lists on `{0, 1}^n` using at most $n^{c_t n^{1/3}}$ signed
monomial features per example and mistake bound at most $2^{c_m n^{1/3} \log n}$. -/
theorem learn_decisionLists_booleanCube :
    ∃ c_t c_m : ℝ, 0 < c_t ∧ 0 < c_m ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ (d : ℕ) (W : ℝ),
          (Fintype.card (MonomialFeature n d) : ℝ) ≤ (n : ℝ) ^ (c_t * (n : ℝ) ^ ((1 : ℝ) / 3)) ∧
          mistakeBound (expandedWinnow n d W Set.univ) (decisionListClassOn n Set.univ) ≤
            (Nat.floor ((2 : ℝ) ^ (c_m * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n)) : ℕ) := by
  obtain ⟨c_d, c_w, hcd, hcw, hcube⟩ := cube_root_decisionList_ptf
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c_t : ℝ := 2 * c_d + 2
  set c_m : ℝ := 2 * c_w + (16 * c_d + 8) / Real.log 2 + 1
  refine ⟨c_t, c_m, by positivity, by positivity, fun n hn2 => ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn13_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two hn_ge2
  set d : ℕ := Nat.floor (c_d * (n : ℝ) ^ ((1 : ℝ) / 3))
  set W : ℝ := (2 : ℝ) ^ (c_w * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n)
  have hW_ge1 : 1 ≤ W := Real.one_le_rpow one_le_two (by positivity)
  have hd_le : (d : ℝ) ≤ c_d * (n : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  refine ⟨d, W, ?_, ?_⟩
  · -- Feature count bound: `2 * (n + 1)^d ≤ n^(c_t * n^(1/3))`
    have hcard : (Fintype.card (MonomialFeature n d) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ d := by
      exact_mod_cast card_monomialFeature_le n d
    have hn1_le : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc (Fintype.card (MonomialFeature n d) : ℝ)
        ≤ 2 * ((n : ℝ) + 1) ^ d := hcard
      _ ≤ (n : ℝ) * ((n : ℝ) ^ 2) ^ d :=
          mul_le_mul hn_ge2 (pow_le_pow_left₀ (by positivity) hn1_le d)
            (by positivity) (by positivity)
      _ = (n : ℝ) ^ (2 * d + 1) := by rw [← pow_mul, pow_succ']
      _ = (n : ℝ) ^ ((2 * d + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (n : ℝ) ^ (c_t * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          simp only [c_t]; push_cast; nlinarith
  · -- Mistake bound via `expandedWinnow_mistakeBound`
    have hC : ∀ c ∈ decisionListClassOn n Set.univ,
        ∃ f : BooleanFunction n, (∀ x : {x : BitString n // x ∈ Set.univ}, c x = f x.1) ∧
          IsIntPTFOn Set.univ d W f := by
      rintro c ⟨L, hlen, hcL⟩
      obtain ⟨d₀, hd₀, hptf⟩ := hcube n L hn2 hlen
      have hd₀_le_d : d₀ ≤ d := Nat.le_floor hd₀
      exact ⟨L.eval, hcL, hptf.mono_degree hd₀_le_d⟩
    refine (expandedWinnow_mistakeBound hW_ge1 (decisionListClassOn n Set.univ) hC).trans ?_
    have hfloor : Nat.floor (8 * W ^ 2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2)) ≤
        Nat.floor ((2 : ℝ) ^ (c_m * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n)) := by
      refine Nat.floor_mono ?_
      have hlogn1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
        have h1 : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
        calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) h1
          _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
      have hfac_le : 8 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) ≤
          (2 : ℝ) ^ (((16 * c_d + 8) / Real.log 2 + 1) *
            (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) := by
        have hlin : 8 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) ≤
            (16 * c_d + 8) * ((n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) := by
          have h1 : (d : ℝ) * Real.log ((n : ℝ) + 1) ≤
              c_d * (n : ℝ) ^ ((1 : ℝ) / 3) * (2 * Real.log n) :=
            mul_le_mul hd_le hlogn1 (Real.log_nonneg (by linarith)) (by positivity)
          have h2 : Real.log 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n := by nlinarith
          linarith
        have h1 : 8 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) ≤
            Real.exp ((16 * c_d + 8) * ((n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n)) := by
          linarith [Real.add_one_le_exp ((16 * c_d + 8) * ((n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n))]
        have h2 : Real.exp ((16 * c_d + 8) * ((n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n)) =
            (2 : ℝ) ^ (((16 * c_d + 8) / Real.log 2) *
              (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) := by
          rw [Real.rpow_def_of_pos zero_lt_two]
          congr 1
          field_simp [hlog2_pos.ne']
        have h3 : ((16 * c_d + 8) / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n ≤
            ((16 * c_d + 8) / Real.log 2 + 1) * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n := by
          have hnn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n := by positivity
          nlinarith
        calc 8 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2)
            ≤ Real.exp ((16 * c_d + 8) * ((n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n)) := h1
          _ = (2 : ℝ) ^ (((16 * c_d + 8) / Real.log 2) *
                (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) := h2
          _ ≤ (2 : ℝ) ^ (((16 * c_d + 8) / Real.log 2 + 1) *
                (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two h3
      have hW2 : W ^ 2 = (2 : ℝ) ^ (2 * c_w * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) := by
        simp only [W]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
        congr 1; push_cast; ring
      calc 8 * W ^ 2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2)
          = W ^ 2 * (8 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2)) := by ring
        _ ≤ (2 : ℝ) ^ (2 * c_w * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) *
              (2 : ℝ) ^ (((16 * c_d + 8) / Real.log 2 + 1) *
                (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) := by
            rw [hW2]
            exact mul_le_mul_of_nonneg_left hfac_le (by positivity)
        _ = (2 : ℝ) ^ (c_m * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) := by
            rw [← Real.rpow_add zero_lt_two]
            congr 1; simp only [c_m]; ring
    exact_mod_cast hfloor

/-- **Corollary (Section 4.1, lines 262–264)**:
There exist universal constants `c_t, c_m > 0` such that for every `n ≥ 2` and `k ≥ 1`,
Expanded-Winnow learns the class of decision lists on the Hamming ball $\{0, 1\}^n_{\le k}$
using at most $n^{c_t \sqrt{k}}$ signed monomial features per example and mistake bound at most
$n^{c_m \sqrt{k}}$. -/
theorem learn_decisionLists_hammingBall :
    ∃ c_t c_m : ℝ, 0 < c_t ∧ 0 < c_m ∧
      ∀ n k : ℕ, 2 ≤ n → 1 ≤ k →
        ∃ (d : ℕ) (W : ℝ),
          (Fintype.card (MonomialFeature n d) : ℝ) ≤ (n : ℝ) ^ (c_t * Real.sqrt k) ∧
          mistakeBound (expandedWinnow n d W (hammingBall n k))
              (allDecisionListClassOn n (hammingBall n k)) ≤
            (Nat.floor ((n : ℝ) ^ (c_m * Real.sqrt k)) : ℕ) := by
  obtain ⟨c_d, c_w, hcd, hcw, hHB⟩ := ptf_decisionList_hammingBall
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c_t : ℝ := 2 * c_d + 2
  set c_m : ℝ := 2 * c_w + (16 * c_d + 8) / Real.log 2 + 1
  refine ⟨c_t, c_m, by positivity, by positivity, fun n k hn2 hk1 => ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hk1
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two hn_ge2
  set d : ℕ := Nat.floor (c_d * Real.sqrt k)
  set W : ℝ := (n : ℝ) ^ (c_w * Real.sqrt k)
  have hW_ge1 : 1 ≤ W := Real.one_le_rpow hn1 (by positivity)
  have hd_le : (d : ℝ) ≤ c_d * Real.sqrt k := Nat.floor_le (by positivity)
  refine ⟨d, W, ?_, ?_⟩
  · have hcard : (Fintype.card (MonomialFeature n d) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ d := by
      exact_mod_cast card_monomialFeature_le n d
    have hn1_le : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc (Fintype.card (MonomialFeature n d) : ℝ)
        ≤ 2 * ((n : ℝ) + 1) ^ d := hcard
      _ ≤ (n : ℝ) * ((n : ℝ) ^ 2) ^ d :=
          mul_le_mul hn_ge2 (pow_le_pow_left₀ (by positivity) hn1_le d)
            (by positivity) (by positivity)
      _ = (n : ℝ) ^ (2 * d + 1) := by rw [← pow_mul, pow_succ']
      _ = (n : ℝ) ^ ((2 * d + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (n : ℝ) ^ (c_t * Real.sqrt k) := by
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          simp only [c_t]; push_cast; nlinarith
  · have hC : ∀ c ∈ allDecisionListClassOn n (hammingBall n k),
        ∃ f : BooleanFunction n,
          (∀ x : {x : BitString n // x ∈ hammingBall n k}, c x = f x.1) ∧
          IsIntPTFOn (hammingBall n k) d W f := by
      rintro c ⟨L, hcL⟩
      obtain ⟨d₀, hd₀, hptf⟩ := hHB n k L
      have hd₀_le_d : d₀ ≤ d := Nat.le_floor hd₀
      have hmax : max (n : ℝ) 2 = (n : ℝ) := max_eq_left hn_ge2
      rw [hmax] at hptf
      exact ⟨L.eval, hcL, hptf.mono_degree hd₀_le_d⟩
    refine (expandedWinnow_mistakeBound hW_ge1
      (allDecisionListClassOn n (hammingBall n k)) hC).trans ?_
    have hfloor : Nat.floor (8 * W ^ 2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2)) ≤
        Nat.floor ((n : ℝ) ^ (c_m * Real.sqrt k)) := by
      refine Nat.floor_mono ?_
      have hlogn1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
        have h1 : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
        calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) h1
          _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
      have hlin : 8 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) ≤
          (16 * c_d + 8) * (Real.sqrt k * Real.log n) := by
        have h1 : (d : ℝ) * Real.log ((n : ℝ) + 1) ≤ c_d * Real.sqrt k * (2 * Real.log n) :=
          mul_le_mul hd_le hlogn1 (Real.log_nonneg (by linarith)) (by positivity)
        have h2 : Real.log 2 ≤ Real.sqrt k * Real.log n := by nlinarith
        linarith
      have hexp : 8 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) ≤
          (n : ℝ) ^ (((16 * c_d + 8) / Real.log 2 + 1) * Real.sqrt k) := by
        have h1 : 8 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) ≤
            Real.exp ((16 * c_d + 8) * (Real.sqrt k * Real.log n)) := by
          have := Real.add_one_le_exp ((16 * c_d + 8) * (Real.sqrt k * Real.log n))
          linarith
        have h2 : Real.exp ((16 * c_d + 8) * (Real.sqrt k * Real.log n)) =
            (n : ℝ) ^ ((16 * c_d + 8) * Real.sqrt k) := by
          rw [Real.rpow_def_of_pos hn_pos]
          congr 1; ring
        have h3 : (16 * c_d + 8) * Real.sqrt k ≤
            ((16 * c_d + 8) / Real.log 2 + 1) * Real.sqrt k := by
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log zero_lt_two h2e
              _ = 1 := Real.log_exp 1
          have hdiv : 16 * c_d + 8 ≤ (16 * c_d + 8) / Real.log 2 := by
            rw [le_div_iff₀ hlog2_pos]
            nlinarith
          nlinarith
        calc 8 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2)
            ≤ Real.exp ((16 * c_d + 8) * (Real.sqrt k * Real.log n)) := h1
          _ = (n : ℝ) ^ ((16 * c_d + 8) * Real.sqrt k) := h2
          _ ≤ (n : ℝ) ^ (((16 * c_d + 8) / Real.log 2 + 1) * Real.sqrt k) :=
              Real.rpow_le_rpow_of_exponent_le hn1 h3
      have hW2 : W ^ 2 = (n : ℝ) ^ (2 * c_w * Real.sqrt k) := by
        simp only [W]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
        congr 1; push_cast; ring
      calc 8 * W ^ 2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2)
          = W ^ 2 * (8 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2)) := by ring
        _ ≤ (n : ℝ) ^ (2 * c_w * Real.sqrt k) *
              (n : ℝ) ^ (((16 * c_d + 8) / Real.log 2 + 1) * Real.sqrt k) := by
            rw [hW2]
            exact mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (n : ℝ) ^ (c_m * Real.sqrt k) := by
            rw [← Real.rpow_add hn_pos]
            congr 1; simp only [c_m]; ring
    exact_mod_cast hfloor

end Papers.arxiv_2207_09371
