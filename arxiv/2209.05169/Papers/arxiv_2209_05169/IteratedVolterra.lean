module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Gowdridge, Nikolaos Dervilis, Keith
   Worden, "On the application of the generating series for nonlinear systems with polynomial
   stiffness", arXiv:2209.05169, https://arxiv.org/abs/2209.05169. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05169.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Iterated Integrals, Fliess Shuffle-Product Theorem, and Volterra Bridge

Formalizes the analytic iterated-integral, Fliess shuffle-product, repeated integration, and
Volterra/Duhamel convolution results from Sections 2.2, 2.3, and 4 of Gowdridge, Dervilis, and
Worden (`arXiv:2209.05169`):
- `shuffleWords_length`: binomial cardinality of `List.shuffleWords` (Section 2.1).
- `wordIteratedIntegral_ibp`, `wordIteratedIntegral_mul_eq_shuffle_sum`,
  `monomial_shuffleMul_monomial`, `wordIteratedIntegral_mul_eq_shuffleMul`: integration by parts
  (Eq. 6) and word-level Fliess/Ree shuffle product.
- `abs_listIteratedIntegral_le`, `abs_wordIteratedIntegral_le`, `summable_fliessFunctional`,
  `exp_bound_shuffleMul`, `fliessFunctional_mul_eq_shuffleMul`, `fliessFunctional_const_eq`:
  factorial bounds, absolute summability, exponential bounds under `TauCeti.WordSeries.shuffleMul`
  (`⧢`), constant-series evaluation (Eq. 48), and Fliess's Theorem 2.1 (`\label{theorem}`)
  $F_{g_1}[\xi](t)\,F_{g_2}[\xi](t) = F_{g_1 \shuffle g_2}[\xi](t)$.
- `iteratedIntOp_add`, `iteratedIntOp_const_mul`, `iteratedIntOp_iteratedDeriv_eq`,
  `polyStiffnessODE_div_leading`, `polyStiffnessODE_integrated`,
  `polyStiffnessODE_integrated_of_leading`: leading-coefficient normalization (Eq. 1) and
  $n$-fold integration of the polynomial-stiffness ODE (Eq. 22).
- `duhamelIntegral_eq_volterraConvLinear`, `volterraFullTerm_eq_stationaryVolterraTerm`: causal
  bridge to `volterraConvLinear` and `stationaryVolterraTerm`.
-/

@[expose] public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators TauCeti.WordSeries
open MeasureTheory intervalIntegral

/-! ### 1. Iterated integrals and Fliess's shuffle-product theorem (Section 2.2) -/

section IteratedIntegrals

variable {X : Type*}

/-- Binomial cardinality of the riffle shuffle list `List.shuffleWords u v` (Section 2.1). -/
theorem shuffleWords_length :
    ∀ (u v : List X),
      (List.shuffleWords u v).length = Nat.choose (u.length + v.length) u.length
  | [], _ => by simp
  | a :: _, [] => by simp
  | a :: u, b :: v => by
    simp only [List.shuffleWords_cons_cons, List.length_append, List.length_map,
      shuffleWords_length u (b :: v), shuffleWords_length (a :: u) v, List.length_cons]
    rw [show u.length + (v.length + 1) = u.length + v.length + 1 by omega,
      show u.length + 1 + v.length = u.length + v.length + 1 by omega,
      show u.length + 1 + (v.length + 1) = (u.length + v.length + 1) + 1 by omega]
    symm; exact Nat.choose_succ_succ (u.length + v.length + 1) u.length

@[simp] theorem listIteratedIntegral_nil (ξ : X → ℝ → ℝ) (t : ℝ) :
    listIteratedIntegral ξ [] t = 1 := rfl
@[simp] theorem listIteratedIntegral_cons (ξ : X → ℝ → ℝ) (a : X) (rest : List X) (t : ℝ) :
    listIteratedIntegral ξ (a :: rest) t =
      ∫ τ in (0 : ℝ)..t, deriv (ξ a) τ * listIteratedIntegral ξ rest τ := rfl
theorem listIteratedIntegral_zero (ξ : X → ℝ → ℝ) (a : X) (rest : List X) :
    listIteratedIntegral ξ (a :: rest) 0 = 0 := by
  rw [listIteratedIntegral_def_cons, intervalIntegral.integral_same]
@[simp] theorem wordIteratedIntegral_one (ξ : X → ℝ → ℝ) (t : ℝ) :
    wordIteratedIntegral ξ 1 t = 1 := rfl
theorem wordIteratedIntegral_of_mul (ξ : X → ℝ → ℝ) (a : X) (u : FreeMonoid X) (t : ℝ) :
    wordIteratedIntegral ξ (FreeMonoid.of a * u) t =
      ∫ τ in (0 : ℝ)..t, deriv (ξ a) τ * wordIteratedIntegral ξ u τ := by
  simp [wordIteratedIntegral_def, FreeMonoid.toList_mul]

/-- Continuity of $t \mapsto \int_0^t d\xi_l$ when each driving derivative is continuous. -/
theorem continuous_listIteratedIntegral (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a))) :
    ∀ l : List X, Continuous (listIteratedIntegral ξ l)
  | [] => continuous_const
  | a :: rest => by
    have hcont := (hξ a).mul (continuous_listIteratedIntegral ξ hξ rest)
    have heq : listIteratedIntegral ξ (a :: rest) =
        fun b ↦ ∫ τ in (0 : ℝ)..b, deriv (ξ a) τ * listIteratedIntegral ξ rest τ :=
      funext fun b ↦ listIteratedIntegral_def_cons ξ a rest b
    rw [heq]
    exact intervalIntegral.continuous_primitive (fun a' b' ↦ hcont.intervalIntegrable a' b') 0

/-- Fundamental Theorem of Calculus for `listIteratedIntegral ξ (a :: rest)`. -/
theorem hasDerivAt_listIteratedIntegral (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a))) (a : X) (rest : List X) (t : ℝ) :
    HasDerivAt (listIteratedIntegral ξ (a :: rest))
      (deriv (ξ a) t * listIteratedIntegral ξ rest t) t := by
  have hcont := (hξ a).mul (continuous_listIteratedIntegral ξ hξ rest)
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Integration-by-parts product identity for two nonempty iterated integrals (Eq. 6). -/
theorem wordIteratedIntegral_ibp (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a))) (a b : X) (u v : FreeMonoid X) (t : ℝ) :
    wordIteratedIntegral ξ (FreeMonoid.of a * u) t *
      wordIteratedIntegral ξ (FreeMonoid.of b * v) t =
      (∫ τ in (0 : ℝ)..t,
        deriv (ξ a) τ * wordIteratedIntegral ξ u τ *
          wordIteratedIntegral ξ (FreeMonoid.of b * v) τ) +
      (∫ τ in (0 : ℝ)..t,
        deriv (ξ b) τ * wordIteratedIntegral ξ (FreeMonoid.of a * u) τ *
          wordIteratedIntegral ξ v τ) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun τ _ ↦ hasDerivAt_listIteratedIntegral ξ hξ a u.toList τ)
    (fun τ _ ↦ hasDerivAt_listIteratedIntegral ξ hξ b v.toList τ)
    (((hξ a).mul (continuous_listIteratedIntegral ξ hξ u.toList)).intervalIntegrable 0 t)
    (((hξ b).mul (continuous_listIteratedIntegral ξ hξ v.toList)).intervalIntegrable 0 t)
  simp only [listIteratedIntegral_zero, mul_zero, sub_zero] at hibp
  have hcomm2 :
      (∫ τ in (0 : ℝ)..t,
        listIteratedIntegral ξ (a :: u.toList) τ *
          (deriv (ξ b) τ * listIteratedIntegral ξ v.toList τ)) =
      (∫ τ in (0 : ℝ)..t,
        deriv (ξ b) τ * listIteratedIntegral ξ (a :: u.toList) τ *
          listIteratedIntegral ξ v.toList τ) :=
    intervalIntegral.integral_congr fun τ _ ↦ by ring
  rw [hcomm2] at hibp
  simp only [wordIteratedIntegral_def, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    List.singleton_append]
  rw [hibp]; ring

private lemma continuous_sum_listIteratedIntegral (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a))) :
    ∀ ws : List (List X), Continuous (fun τ ↦ (ws.map (fun w ↦ listIteratedIntegral ξ w τ)).sum)
  | [] => continuous_const
  | w :: ws => by
    have hsum : (fun τ ↦ ((w :: ws).map (fun x ↦ listIteratedIntegral ξ x τ)).sum) =
        listIteratedIntegral ξ w + fun τ ↦ (ws.map (fun x ↦ listIteratedIntegral ξ x τ)).sum := by
      ext τ; simp [Pi.add_apply]
    rw [hsum]; exact (continuous_listIteratedIntegral ξ hξ w).add
      (continuous_sum_listIteratedIntegral ξ hξ ws)

private lemma listIteratedIntegral_cons_sum (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a))) (c : X) (t : ℝ) :
    ∀ ws : List (List X),
      ((ws.map (c :: ·)).map (fun w ↦ listIteratedIntegral ξ w t)).sum =
        ∫ τ in (0 : ℝ)..t, deriv (ξ c) τ * (ws.map (fun w ↦ listIteratedIntegral ξ w τ)).sum
  | [] => by simp
  | w :: ws => by
    simp only [List.map_cons, List.sum_cons, listIteratedIntegral_cons, mul_add,
      listIteratedIntegral_cons_sum ξ hξ c t ws]
    exact (intervalIntegral.integral_add
      (((hξ c).mul (continuous_listIteratedIntegral ξ hξ w)).intervalIntegrable 0 t)
      (((hξ c).mul (continuous_sum_listIteratedIntegral ξ hξ ws)).intervalIntegrable 0 t)).symm

private lemma listIteratedIntegral_mul_eq_shuffle_sum (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a))) :
    ∀ (u v : List X) (t : ℝ),
      listIteratedIntegral ξ u t * listIteratedIntegral ξ v t =
        ((List.shuffleWords u v).map (fun w ↦ listIteratedIntegral ξ w t)).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: u, b :: v, t => by
    have hibp := wordIteratedIntegral_ibp ξ hξ a b (FreeMonoid.ofList u) (FreeMonoid.ofList v) t
    simp only [wordIteratedIntegral_def, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.singleton_append] at hibp
    have h1 : (((List.shuffleWords u (b :: v)).map (a :: ·)).map
          (fun w ↦ listIteratedIntegral ξ w t)).sum =
        ∫ τ in (0 : ℝ)..t,
          deriv (ξ a) τ * listIteratedIntegral ξ u τ * listIteratedIntegral ξ (b :: v) τ := by
      rw [listIteratedIntegral_cons_sum ξ hξ a t]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        rw [mul_assoc, listIteratedIntegral_mul_eq_shuffle_sum ξ hξ u (b :: v) τ]
    have h2 : (((List.shuffleWords (a :: u) v).map (b :: ·)).map
          (fun w ↦ listIteratedIntegral ξ w t)).sum =
        ∫ τ in (0 : ℝ)..t,
          deriv (ξ b) τ * listIteratedIntegral ξ (a :: u) τ * listIteratedIntegral ξ v τ := by
      rw [listIteratedIntegral_cons_sum ξ hξ b t]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        rw [mul_assoc, listIteratedIntegral_mul_eq_shuffle_sum ξ hξ (a :: u) v τ]
    rw [hibp, List.shuffleWords_cons_cons, List.map_append, List.sum_append, h1, h2]

/-- Fliess's / Ree's shuffle-product theorem for iterated integrals:
$I_u(t) I_v(t) = I_{u \shuffle v}(t)$. -/
theorem wordIteratedIntegral_mul_eq_shuffle_sum (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a))) (u v : FreeMonoid X) (t : ℝ) :
    wordIteratedIntegral ξ u t * wordIteratedIntegral ξ v t =
      ((List.shuffleWords u.toList v.toList).map
        (fun l ↦ wordIteratedIntegral ξ (FreeMonoid.ofList l) t)).sum :=
  listIteratedIntegral_mul_eq_shuffle_sum ξ hξ u.toList v.toList t

private lemma monomial_cons_one {R : Type*} [Semiring R] (c : X) (l : List X) :
    TauCeti.WordSeries.monomial (FreeMonoid.ofList (c :: l)) (1 : R) =
      TauCeti.WordSeries.X c * TauCeti.WordSeries.monomial (FreeMonoid.ofList l) (1 : R) := by
  rw [← TauCeti.WordSeries.list_prod_X (c :: l), List.map_cons, List.prod_cons,
    TauCeti.WordSeries.list_prod_X]

private lemma X_mul_monomial_list_sum {R : Type*} [Semiring R] (c : X) :
    ∀ ls : List (List X),
      TauCeti.WordSeries.X c *
          (ls.map (fun l ↦ TauCeti.WordSeries.monomial (FreeMonoid.ofList l) (1 : R))).sum =
        ((ls.map (c :: ·)).map
          (fun l ↦ TauCeti.WordSeries.monomial (FreeMonoid.ofList l) (1 : R))).sum
  | [] => by simp
  | l :: ls => by
    simp only [List.map_cons, List.sum_cons, mul_add, monomial_cons_one]
    rw [X_mul_monomial_list_sum c ls]

private lemma shuffleWords_monomial_eq {R : Type*} [CommSemiring R] :
    ∀ (ul vl : List X),
      TauCeti.WordSeries.monomial (FreeMonoid.ofList ul) (1 : R) ⧢
          TauCeti.WordSeries.monomial (FreeMonoid.ofList vl) (1 : R) =
        ((List.shuffleWords ul vl).map
          (fun l ↦ TauCeti.WordSeries.monomial (FreeMonoid.ofList l) (1 : R))).sum
  | [], _ => by
    rw [← TauCeti.WordSeries.list_prod_X ([] : List X), List.map_nil, List.prod_nil,
      TauCeti.WordSeries.one_shuffleMul]; simp
  | _ :: _, [] => by
    rw [← TauCeti.WordSeries.list_prod_X ([] : List X), List.map_nil, List.prod_nil,
      TauCeti.WordSeries.shuffleMul_one]; simp
  | a :: ul, b :: vl => by
    rw [monomial_cons_one a ul, monomial_cons_one b vl,
      TauCeti.WordSeries.X_mul_shuffleMul_X_mul, ← monomial_cons_one b vl,
      ← monomial_cons_one a ul, shuffleWords_monomial_eq ul (b :: vl),
      shuffleWords_monomial_eq (a :: ul) vl, X_mul_monomial_list_sum a,
      X_mul_monomial_list_sum b, List.shuffleWords_cons_cons, List.map_append, List.sum_append]

/-- Shuffle product `⧢` of two word monomials equals the sum over
`List.shuffleWords u.toList v.toList`. -/
theorem monomial_shuffleMul_monomial {R : Type*} [CommSemiring R] (u v : FreeMonoid X) :
    TauCeti.WordSeries.monomial u (1 : R) ⧢ TauCeti.WordSeries.monomial v (1 : R) =
      ((List.shuffleWords u.toList v.toList).map
        (fun l ↦ TauCeti.WordSeries.monomial (FreeMonoid.ofList l) (1 : R))).sum := by
  conv_lhs => rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v]
  exact shuffleWords_monomial_eq u.toList v.toList

private lemma list_map_wordIteratedIntegral_sum_subset [DecidableEq X]
    (ξ : X → ℝ → ℝ) (t : ℝ) (S : Finset (FreeMonoid X)) :
    ∀ (L : List (List X)), (∀ l ∈ L, FreeMonoid.ofList l ∈ S) →
      (L.map (fun l ↦ wordIteratedIntegral ξ (FreeMonoid.ofList l) t)).sum =
        ∑ w ∈ S, ((L.count w.toList : ℝ) * wordIteratedIntegral ξ w t)
  | [], _ => by simp
  | l :: L, hL => by
    have hl : FreeMonoid.ofList l ∈ S := hL l List.mem_cons_self
    have ih := list_map_wordIteratedIntegral_sum_subset ξ t S L
      fun l' hl' ↦ hL l' (List.mem_cons_of_mem l hl')
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [add_comm (∑ x ∈ S, _), add_right_cancel_iff]
    symm
    rw [Finset.sum_eq_single (FreeMonoid.ofList l)]
    · simp
    · intro w _ hne
      have hne' : l ≠ w.toList := fun h ↦ hne (FreeMonoid.ext h.symm)
      simp [hne']
    · intro hnotmem
      exact False.elim (hnotmem hl)

/-- Word-level Fliess/Ree shuffle-product theorem via `TauCeti.WordSeries.shuffleMul` (`⧢`). -/
theorem wordIteratedIntegral_mul_eq_shuffleMul (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a))) (u v : FreeMonoid X)
    (S : Finset (FreeMonoid X))
    (hS : ∀ l ∈ List.shuffleWords u.toList v.toList, FreeMonoid.ofList l ∈ S) (t : ℝ) :
    wordIteratedIntegral ξ u t * wordIteratedIntegral ξ v t =
      ∑ w ∈ S,
        TauCeti.WordSeries.coeff w
          (TauCeti.WordSeries.monomial u (1 : ℝ) ⧢ TauCeti.WordSeries.monomial v (1 : ℝ)) *
          wordIteratedIntegral ξ w t := by
  classical
  rw [wordIteratedIntegral_mul_eq_shuffle_sum ξ hξ u v t,
    list_map_wordIteratedIntegral_sum_subset ξ t S (List.shuffleWords u.toList v.toList) hS]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [TauCeti.WordSeries.coeff_monomial_shuffleMul_monomial, mul_one, mul_one]

/-- Factorial upper bound on list-indexed iterated integrals for all $t \in \mathbb{R}$. -/
theorem abs_listIteratedIntegral_le (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M) :
    ∀ (l : List X) (t : ℝ),
      |listIteratedIntegral ξ l t| ≤ (M * |t|) ^ l.length / (l.length.factorial : ℝ)
  | [], _ => by simp
  | a :: rest, t => by
    set k := rest.length
    have hcont_f := (hξ a).mul (continuous_listIteratedIntegral ξ hξ rest)
    have hpt : ∀ τ : ℝ, |deriv (ξ a) τ * listIteratedIntegral ξ rest τ| ≤
        (M ^ (k + 1) / (k.factorial : ℝ)) * |τ| ^ k := fun τ ↦ by
      rw [abs_mul]
      calc |deriv (ξ a) τ| * |listIteratedIntegral ξ rest τ|
          ≤ M * ((M * |τ|) ^ k / (k.factorial : ℝ)) := by
            gcongr
            · exact hM a τ
            · exact abs_listIteratedIntegral_le ξ hξ hM0 hM rest τ
        _ = (M ^ (k + 1) / (k.factorial : ℝ)) * |τ| ^ k := by rw [mul_pow, pow_succ']; ring
    have hfact : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * ((k : ℝ) + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]
    rcases le_total 0 t with ht | ht
    · calc |listIteratedIntegral ξ (a :: rest) t|
          ≤ ∫ τ in (0 : ℝ)..t, |deriv (ξ a) τ * listIteratedIntegral ξ rest τ| :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ ≤ ∫ τ in (0 : ℝ)..t, (M ^ (k + 1) / (k.factorial : ℝ)) * τ ^ k :=
            intervalIntegral.integral_mono_on ht (hcont_f.abs.intervalIntegrable 0 t)
              ((continuous_const.mul (continuous_pow k)).intervalIntegrable 0 t)
              fun τ hτ ↦ by simpa only [abs_of_nonneg hτ.1] using hpt τ
        _ = (M * |t|) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [intervalIntegral.integral_const_mul, integral_pow, abs_of_nonneg ht,
              zero_pow (Nat.succ_ne_zero k), sub_zero, mul_pow, hfact, div_mul_div_comm]
    · have hpow_neg : (∫ τ in t..0, (-τ) ^ k) = (-t) ^ (k + 1) / ((k : ℝ) + 1) := by
        rw [intervalIntegral.integral_comp_neg (fun r : ℝ ↦ r ^ k) (a := t) (b := 0), integral_pow]
        simp [zero_pow (Nat.succ_ne_zero k)]
      calc |listIteratedIntegral ξ (a :: rest) t|
          = |∫ τ in t..0, deriv (ξ a) τ * listIteratedIntegral ξ rest τ| := by
            rw [listIteratedIntegral_cons, intervalIntegral.integral_symm 0 t, abs_neg]
        _ ≤ ∫ τ in t..0, |deriv (ξ a) τ * listIteratedIntegral ξ rest τ| :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ ≤ ∫ τ in t..0, (M ^ (k + 1) / (k.factorial : ℝ)) * (-τ) ^ k :=
            intervalIntegral.integral_mono_on ht (hcont_f.abs.intervalIntegrable t 0)
              ((continuous_const.mul (continuous_neg.pow k)).intervalIntegrable t 0)
              fun τ hτ ↦ by simpa only [abs_of_nonpos hτ.2] using hpt τ
        _ = (M * |t|) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [intervalIntegral.integral_const_mul, hpow_neg, abs_of_nonpos ht, mul_pow,
              hfact, div_mul_div_comm]

/-- Factorial upper bound on word-indexed iterated integrals $|I_w(t)| \le (M|t|)^{|w|} / |w|!$. -/
theorem abs_wordIteratedIntegral_le (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (w : FreeMonoid X) (t : ℝ) :
    |wordIteratedIntegral ξ w t| ≤
      (M * |t|) ^ w.toList.length / (w.toList.length.factorial : ℝ) :=
  abs_listIteratedIntegral_le ξ hξ hM0 hM w.toList t

private lemma card_wordsOfLength [Fintype X] (n : ℕ) :
    (TauCeti.WordSeries.wordsOfLength (ι := X) n).card = (Fintype.card X) ^ n := by
  classical
  have heq : TauCeti.WordSeries.wordsOfLength (ι := X) n =
      (Finset.univ : Finset (Fin n → X)).image (fun f ↦ FreeMonoid.ofList (List.ofFn f)) := by
    ext u
    simp only [TauCeti.WordSeries.mem_wordsOfLength, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hk ↦ ⟨fun j ↦ u.toList[j.1]'(by omega), FreeMonoid.ext ?_⟩,
      by rintro ⟨f, rfl⟩; simp⟩
    rw [FreeMonoid.toList_ofList]
    exact List.ext_getElem (by simp [hk]) (fun _ _ _ ↦ by simp)
  rw [heq, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  exact fun _ _ h ↦ List.ofFn_injective (congrArg FreeMonoid.toList h)

/-- Norm-summability of the homogeneous degree-$n$ slices of `fliessFunctional g ξ t`. -/
theorem summable_fliessFunctional_norm [Fintype X] (g : TauCeti.WordSeries X ℝ)
    (ξ : X → ℝ → ℝ) (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M C K : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length)
    (t : ℝ) :
    Summable (fun n : ℕ ↦
      ‖∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
        TauCeti.WordSeries.coeff w g * wordIteratedIntegral ξ w t‖) := by
  set r : ℝ := (Fintype.card X : ℝ) * K * M * |t|
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial r).mul_left C)
  calc ‖∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
          TauCeti.WordSeries.coeff w g * wordIteratedIntegral ξ w t‖
      ≤ ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
          ‖TauCeti.WordSeries.coeff w g * wordIteratedIntegral ξ w t‖ := norm_sum_le _ _
    _ ≤ ∑ _w ∈ TauCeti.WordSeries.wordsOfLength n,
          (C * K ^ n) * ((M * |t|) ^ n / (n.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hlen : w.toList.length = n := TauCeti.WordSeries.mem_wordsOfLength.mp hw
        rw [Real.norm_eq_abs, abs_mul, ← hlen]
        exact mul_le_mul (hg w) (abs_wordIteratedIntegral_le ξ hξ hM0 hM w t)
          (abs_nonneg _) (mul_nonneg hC0 (pow_nonneg hK0 _))
    _ = C * (r ^ n / (n.factorial : ℝ)) := by
        rw [Finset.sum_const, card_wordsOfLength, nsmul_eq_mul, Nat.cast_pow]
        simp only [r, mul_pow]; ring

/-- Absolute summability of `fliessFunctional g ξ t` for exponentially bounded series $g$. -/
theorem summable_fliessFunctional [Fintype X] (g : TauCeti.WordSeries X ℝ)
    (ξ : X → ℝ → ℝ) (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M C K : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length)
    (t : ℝ) :
    Summable (fun n : ℕ ↦
      ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
        TauCeti.WordSeries.coeff w g * wordIteratedIntegral ξ w t) :=
  (summable_fliessFunctional_norm g ξ hξ hM0 hM hC0 hK0 hg t).of_norm

private lemma sum_unshuffleSplits_pow (K₁ K₂ : ℝ) :
    ∀ l : List X,
      ((List.unshuffleSplits l).map (fun p ↦ K₁ ^ p.1.length * K₂ ^ p.2.length)).sum =
        (K₁ + K₂) ^ l.length
  | [] => by simp
  | a :: l => by
    simp only [List.unshuffleSplits_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.length_cons, pow_succ']
    have h1 : ((List.unshuffleSplits l).map
          (fun x ↦ K₁ * K₁ ^ x.1.length * K₂ ^ x.2.length)).sum =
        K₁ * ((List.unshuffleSplits l).map (fun x ↦ K₁ ^ x.1.length * K₂ ^ x.2.length)).sum := by
      induction (List.unshuffleSplits l) with
      | nil => simp
      | cons p ps ih => simp only [List.map_cons, List.sum_cons, mul_add, ← mul_assoc]; rw [ih]
    have h2 : ((List.unshuffleSplits l).map
          (fun x ↦ K₁ ^ x.1.length * (K₂ * K₂ ^ x.2.length))).sum =
        K₂ * ((List.unshuffleSplits l).map (fun x ↦ K₁ ^ x.1.length * K₂ ^ x.2.length)).sum := by
      induction (List.unshuffleSplits l) with
      | nil => simp
      | cons p ps ih =>
        have hs : K₁ ^ p.1.length * (K₂ * K₂ ^ p.2.length) =
            K₂ * (K₁ ^ p.1.length * K₂ ^ p.2.length) := by ring
        simp only [List.map_cons, List.sum_cons, hs, mul_add]; rw [ih]
    rw [h1, h2, sum_unshuffleSplits_pow K₁ K₂ l, ← add_mul]

/-- Exponential growth bound is preserved under `TauCeti.WordSeries.shuffleMul` (`⧢`). -/
theorem exp_bound_shuffleMul (g₁ g₂ : TauCeti.WordSeries X ℝ)
    {C₁ K₁ C₂ K₂ : ℝ} (hC₁ : 0 ≤ C₁) (hK₁ : 0 ≤ K₁)
    (hg₁ : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g₁| ≤ C₁ * K₁ ^ w.toList.length)
    (hg₂ : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g₂| ≤ C₂ * K₂ ^ w.toList.length)
    (w : FreeMonoid X) :
    |TauCeti.WordSeries.coeff w (g₁ ⧢ g₂)| ≤ (C₁ * C₂) * (K₁ + K₂) ^ w.toList.length := by
  rw [TauCeti.WordSeries.coeff_shuffleMul]
  have hsum_le : ∀ L : List (List X × List X),
      |((L.map (fun p ↦ TauCeti.WordSeries.coeff (FreeMonoid.ofList p.1) g₁ *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList p.2) g₂)).sum)| ≤
      (C₁ * C₂) * ((L.map (fun p ↦ K₁ ^ p.1.length * K₂ ^ p.2.length)).sum) := by
    intro L; induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih)
      rw [abs_mul]
      calc |TauCeti.WordSeries.coeff (FreeMonoid.ofList p.1) g₁| *
              |TauCeti.WordSeries.coeff (FreeMonoid.ofList p.2) g₂|
          ≤ (C₁ * K₁ ^ p.1.length) * (C₂ * K₂ ^ p.2.length) :=
            mul_le_mul (by simpa using hg₁ (FreeMonoid.ofList p.1))
              (by simpa using hg₂ (FreeMonoid.ofList p.2))
              (abs_nonneg _) (mul_nonneg hC₁ (pow_nonneg hK₁ _))
        _ = (C₁ * C₂) * (K₁ ^ p.1.length * K₂ ^ p.2.length) := by ring
  exact (hsum_le (List.unshuffleSplits w.toList)).trans_eq
    (by rw [sum_unshuffleSplits_pow K₁ K₂ w.toList])

private lemma coeff_unshuffle_list_eq_antidiagonal [Fintype X] [DecidableEq X]
    (g₁ g₂ : TauCeti.WordSeries X ℝ) (n : ℕ) :
    ∀ (L : List (List X × List X)), (∀ p ∈ L, p.1.length + p.2.length = n) →
      ((L.map (fun p ↦ TauCeti.WordSeries.coeff (FreeMonoid.ofList p.1) g₁ *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList p.2) g₂)).sum) =
      ∑ pq ∈ Finset.antidiagonal n,
        ∑ u ∈ TauCeti.WordSeries.wordsOfLength pq.1,
          ∑ v ∈ TauCeti.WordSeries.wordsOfLength pq.2,
            ((L.count (u.toList, v.toList) : ℝ) *
              (TauCeti.WordSeries.coeff u g₁ * TauCeti.WordSeries.coeff v g₂))
  | [], _ => by simp
  | p :: L, hL => by
    have hpq : (p.1.length, p.2.length) ∈ Finset.antidiagonal n :=
      Finset.mem_antidiagonal.mpr (hL p List.mem_cons_self)
    have hu : FreeMonoid.ofList p.1 ∈ TauCeti.WordSeries.wordsOfLength p.1.length := by
      simp [TauCeti.WordSeries.mem_wordsOfLength]
    have hv : FreeMonoid.ofList p.2 ∈ TauCeti.WordSeries.wordsOfLength p.2.length := by
      simp [TauCeti.WordSeries.mem_wordsOfLength]
    have ih := coeff_unshuffle_list_eq_antidiagonal g₁ g₂ n L
      fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [add_comm (∑ x ∈ Finset.antidiagonal n, _), add_right_cancel_iff]
    symm
    rw [Finset.sum_eq_single (p.1.length, p.2.length)]
    · rw [Finset.sum_eq_single (FreeMonoid.ofList p.1)]
      · rw [Finset.sum_eq_single (FreeMonoid.ofList p.2)]
        · simp
        · intro v _ hvne
          have hne : p ≠ (p.1, v.toList) := fun h ↦
            hvne (FreeMonoid.ext (Prod.mk.inj h).2.symm)
          simp [hne]
        · intro hnm; exact False.elim (hnm hv)
      · intro u _ hune
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hne : p ≠ (u.toList, v.toList) := fun h ↦
          hune (FreeMonoid.ext (Prod.mk.inj h).1.symm)
        simp [hne]
      · intro hnm; exact False.elim (hnm hu)
    · intro pq _ hpqne
      refine Finset.sum_eq_zero fun u hu' ↦ Finset.sum_eq_zero fun v hv' ↦ ?_
      have hu_len := (TauCeti.WordSeries.mem_wordsOfLength.mp hu').symm
      have hv_len := (TauCeti.WordSeries.mem_wordsOfLength.mp hv').symm
      have hne : p ≠ (u.toList, v.toList) := fun h ↦ by
        cases h
        exact hpqne (Prod.ext hu_len hv_len)
      simp [hne]
    · intro hnm; exact False.elim (hnm hpq)

private lemma fliessFunctional_antidiagonal_eq [Fintype X]
    (g₁ g₂ : TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a))) (t : ℝ) (n : ℕ) :
    (∑ pq ∈ Finset.antidiagonal n,
      (∑ u ∈ TauCeti.WordSeries.wordsOfLength pq.1,
        TauCeti.WordSeries.coeff u g₁ * wordIteratedIntegral ξ u t) *
      (∑ v ∈ TauCeti.WordSeries.wordsOfLength pq.2,
        TauCeti.WordSeries.coeff v g₂ * wordIteratedIntegral ξ v t)) =
      ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
        TauCeti.WordSeries.coeff w (g₁ ⧢ g₂) * wordIteratedIntegral ξ w t := by
  classical
  have hterm : ∀ pq ∈ Finset.antidiagonal n,
      (∑ u ∈ TauCeti.WordSeries.wordsOfLength pq.1,
        TauCeti.WordSeries.coeff u g₁ * wordIteratedIntegral ξ u t) *
      (∑ v ∈ TauCeti.WordSeries.wordsOfLength pq.2,
        TauCeti.WordSeries.coeff v g₂ * wordIteratedIntegral ξ v t) =
      ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
        (∑ u ∈ TauCeti.WordSeries.wordsOfLength pq.1,
          ∑ v ∈ TauCeti.WordSeries.wordsOfLength pq.2,
            ((List.unshuffleSplits w.toList).count (u.toList, v.toList) : ℝ) *
              (TauCeti.WordSeries.coeff u g₁ * TauCeti.WordSeries.coeff v g₂)) *
        wordIteratedIntegral ξ w t := by
    intro pq hpq
    have hpqn : pq.1 + pq.2 = n := Finset.mem_antidiagonal.mp hpq
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have huv : ∀ u ∈ TauCeti.WordSeries.wordsOfLength pq.1,
        ∀ v ∈ TauCeti.WordSeries.wordsOfLength pq.2,
          (TauCeti.WordSeries.coeff u g₁ * wordIteratedIntegral ξ u t) *
            (TauCeti.WordSeries.coeff v g₂ * wordIteratedIntegral ξ v t) =
          ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
            ((List.unshuffleSplits w.toList).count (u.toList, v.toList) : ℝ) *
              (TauCeti.WordSeries.coeff u g₁ * TauCeti.WordSeries.coeff v g₂) *
              wordIteratedIntegral ξ w t := by
      intro u hu v hv
      have hulen : u.toList.length = pq.1 := TauCeti.WordSeries.mem_wordsOfLength.mp hu
      have hvlen : v.toList.length = pq.2 := TauCeti.WordSeries.mem_wordsOfLength.mp hv
      calc (TauCeti.WordSeries.coeff u g₁ * wordIteratedIntegral ξ u t) *
            (TauCeti.WordSeries.coeff v g₂ * wordIteratedIntegral ξ v t)
          = (TauCeti.WordSeries.coeff u g₁ * TauCeti.WordSeries.coeff v g₂) *
              (wordIteratedIntegral ξ u t * wordIteratedIntegral ξ v t) := by ring
        _ = (TauCeti.WordSeries.coeff u g₁ * TauCeti.WordSeries.coeff v g₂) *
              ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
                (((List.shuffleWords u.toList v.toList).count w.toList : ℝ) *
                  wordIteratedIntegral ξ w t) := by
            rw [wordIteratedIntegral_mul_eq_shuffle_sum ξ hξ u v t,
              list_map_wordIteratedIntegral_sum_subset ξ t (TauCeti.WordSeries.wordsOfLength n)]
            · intro l hl; rw [TauCeti.WordSeries.mem_wordsOfLength, FreeMonoid.toList_ofList]
              have hll := List.length_mem_shuffleWords hl; omega
        _ = ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
              ((List.unshuffleSplits w.toList).count (u.toList, v.toList) : ℝ) *
                (TauCeti.WordSeries.coeff u g₁ * TauCeti.WordSeries.coeff v g₂) *
                wordIteratedIntegral ξ w t := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [← List.count_unshuffleSplits_eq_count_shuffleWords]
            ring
    calc ∑ u ∈ TauCeti.WordSeries.wordsOfLength pq.1,
          ∑ v ∈ TauCeti.WordSeries.wordsOfLength pq.2,
            (TauCeti.WordSeries.coeff u g₁ * wordIteratedIntegral ξ u t) *
              (TauCeti.WordSeries.coeff v g₂ * wordIteratedIntegral ξ v t)
        = ∑ u ∈ TauCeti.WordSeries.wordsOfLength pq.1,
            ∑ v ∈ TauCeti.WordSeries.wordsOfLength pq.2,
              ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
                ((List.unshuffleSplits w.toList).count (u.toList, v.toList) : ℝ) *
                  (TauCeti.WordSeries.coeff u g₁ * TauCeti.WordSeries.coeff v g₂) *
                  wordIteratedIntegral ξ w t :=
          Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ huv u hu v hv
      _ = ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
            (∑ u ∈ TauCeti.WordSeries.wordsOfLength pq.1,
              ∑ v ∈ TauCeti.WordSeries.wordsOfLength pq.2,
                ((List.unshuffleSplits w.toList).count (u.toList, v.toList) : ℝ) *
                  (TauCeti.WordSeries.coeff u g₁ * TauCeti.WordSeries.coeff v g₂)) *
              wordIteratedIntegral ξ w t := by
          simp_rw [Finset.sum_comm (s := TauCeti.WordSeries.wordsOfLength pq.2)
            (t := TauCeti.WordSeries.wordsOfLength n)]
          rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwlen : w.toList.length = n := TauCeti.WordSeries.mem_wordsOfLength.mp hw
  rw [← Finset.sum_mul, TauCeti.WordSeries.coeff_shuffleMul,
    coeff_unshuffle_list_eq_antidiagonal g₁ g₂ n (List.unshuffleSplits w.toList)]
  · intro p hp; have hp' := List.length_add_length_of_mem_unshuffleSplits hp; omega

/-- Full Fliess Analytic Causal Functional Theorem (Section 2.2, Theorem 2.1 `\label{theorem}`):
$F_{g_1}[\xi](t) \cdot F_{g_2}[\xi](t) = F_{g_1 \shuffle g_2}[\xi](t)$. -/
theorem fliessFunctional_mul_eq_shuffleMul [Fintype X]
    (g₁ g₂ : TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M C₁ K₁ C₂ K₂ : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hC₁ : 0 ≤ C₁) (hK₁ : 0 ≤ K₁) (hC₂ : 0 ≤ C₂) (hK₂ : 0 ≤ K₂)
    (hg₁ : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g₁| ≤ C₁ * K₁ ^ w.toList.length)
    (hg₂ : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g₂| ≤ C₂ * K₂ ^ w.toList.length)
    (t : ℝ) :
    fliessFunctional g₁ ξ t * fliessFunctional g₂ ξ t =
      fliessFunctional (g₁ ⧢ g₂) ξ t := by
  have hn₁ := summable_fliessFunctional_norm g₁ ξ hξ hM0 hM hC₁ hK₁ hg₁ t
  have hn₂ := summable_fliessFunctional_norm g₂ ξ hξ hM0 hM hC₂ hK₂ hg₂ t
  have hprod : Summable (fun pq : ℕ × ℕ ↦
      (∑ u ∈ TauCeti.WordSeries.wordsOfLength pq.1,
        TauCeti.WordSeries.coeff u g₁ * wordIteratedIntegral ξ u t) *
      (∑ v ∈ TauCeti.WordSeries.wordsOfLength pq.2,
        TauCeti.WordSeries.coeff v g₂ * wordIteratedIntegral ξ v t)) :=
    Summable.of_norm_bounded
      (hn₁.mul_of_nonneg hn₂ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      (fun _ ↦ by rw [norm_mul])
  rw [fliessFunctional_def, fliessFunctional_def, fliessFunctional_def,
    Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hn₁.of_norm hn₂.of_norm hprod]
  exact tsum_congr fun n ↦ fliessFunctional_antidiagonal_eq g₁ g₂ ξ hξ t n

/-- Constant generating-series term evaluation (Section 5, Eq. 48: $g_0 \Leftrightarrow y_0 = h_0$).
Evaluating `fliessFunctional` on a scalar multiple `c • 1` yields the constant `c`. -/
@[simp] theorem fliessFunctional_const_eq [Fintype X] (c : ℝ) (ξ : X → ℝ → ℝ) (t : ℝ) :
    fliessFunctional (c • (1 : TauCeti.WordSeries X ℝ)) ξ t = c := by
  classical
  rw [fliessFunctional_def, tsum_eq_single 0]
  · have hw0 : TauCeti.WordSeries.wordsOfLength (ι := X) 0 = {(1 : FreeMonoid X)} := by
      ext w
      simp only [TauCeti.WordSeries.mem_wordsOfLength, Finset.mem_singleton]
      exact ⟨fun h ↦ FreeMonoid.toListEquiv.injective (List.length_eq_zero_iff.mp h),
        fun h ↦ by subst h; simp⟩
    simp [hw0]
  · intro n hn
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hlen : w.toList.length = n := TauCeti.WordSeries.mem_wordsOfLength.mp hw
    have hne : w ≠ 1 := fun h ↦ hn (by subst h; simpa using hlen.symm)
    simp [TauCeti.WordSeries.coeff_smul, TauCeti.WordSeries.coeff_one, hne]

end IteratedIntegrals

/-! ### 2. Repeated integration of polynomial-stiffness ODEs (Section 4, Eq. 22) -/

section RepeatedIntegration

@[simp] theorem iteratedIntOp_zero (f : ℝ → ℝ) (t : ℝ) : iteratedIntOp 0 f t = f t := rfl
@[simp] theorem iteratedIntOp_succ (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedIntOp (n + 1) f t = ∫ τ in (0 : ℝ)..t, iteratedIntOp n f τ := rfl

private lemma iteratedIntOp_succ_right :
    ∀ (n : ℕ) (f : ℝ → ℝ) (t : ℝ),
      iteratedIntOp (n + 1) f t = iteratedIntOp n (fun τ ↦ ∫ r in (0 : ℝ)..τ, f r) t
  | 0, _, _ => rfl
  | n + 1, f, t => by
    simp only [iteratedIntOp_succ]
    exact intervalIntegral.integral_congr fun τ _ ↦ iteratedIntOp_succ_right n f τ

private lemma continuous_iteratedIntOp (f : ℝ → ℝ) (hf : Continuous f) :
    ∀ n : ℕ, Continuous (iteratedIntOp n f)
  | 0 => hf
  | n + 1 => by
    have ih := continuous_iteratedIntOp f hf n
    have heq : iteratedIntOp (n + 1) f = fun b ↦ ∫ τ in (0 : ℝ)..b, iteratedIntOp n f τ :=
      funext fun b ↦ iteratedIntOp_def_succ n f b
    rw [heq]
    exact intervalIntegral.continuous_primitive (fun a b ↦ ih.intervalIntegrable a b) 0

private lemma contDiff_iteratedDeriv_of_contDiff :
    ∀ (k n : ℕ) (y : ℝ → ℝ),
      ContDiff ℝ ((k + n : ℕ) : WithTop ℕ∞) y →
        ContDiff ℝ (k : WithTop ℕ∞) (iteratedDeriv n y)
  | _, 0, _, hy => by simpa using hy
  | k, n + 1, y, hy => by
    have hy' : ContDiff ℝ (((k + n : ℕ) : WithTop ℕ∞) + 1) y := by
      have heq : ((k + (n + 1) : ℕ) : WithTop ℕ∞) = ((k + n : ℕ) : WithTop ℕ∞) + 1 := by
        rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
      rwa [heq] at hy
    rw [iteratedDeriv_succ']
    exact contDiff_iteratedDeriv_of_contDiff k n (deriv y) (contDiff_succ_iff_deriv.mp hy').2.2

theorem iteratedIntOp_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    ∀ (n : ℕ) (t : ℝ),
      iteratedIntOp n (fun s ↦ f s + g s) t = iteratedIntOp n f t + iteratedIntOp n g t
  | 0, _ => rfl
  | n + 1, t => by
    simp only [iteratedIntOp_succ, iteratedIntOp_add f g hf hg n]
    exact intervalIntegral.integral_add
      ((continuous_iteratedIntOp f hf n).intervalIntegrable 0 t)
      ((continuous_iteratedIntOp g hg n).intervalIntegrable 0 t)

theorem iteratedIntOp_const_mul (c : ℝ) (f : ℝ → ℝ) :
    ∀ (n : ℕ) (t : ℝ), iteratedIntOp n (fun s ↦ c * f s) t = c * iteratedIntOp n f t
  | 0, _ => rfl
  | n + 1, t => by
    simp only [iteratedIntOp_succ, iteratedIntOp_const_mul c f n]
    exact intervalIntegral.integral_const_mul c (iteratedIntOp n f)

/-- $n$-fold integration of $y^{(n)}$ recovers $y(t)$ when $y^{(k)}(0) = 0$ for $k < n$. -/
theorem iteratedIntOp_iteratedDeriv_eq :
    ∀ (n : ℕ) (y : ℝ → ℝ),
      ContDiff ℝ n y →
      (∀ k < n, iteratedDeriv k y 0 = 0) →
      ∀ t : ℝ, iteratedIntOp n (iteratedDeriv n y) t = y t
  | 0, y, _, _, t => by simp
  | n + 1, y, hy, h0, t => by
    have hcd_n : ContDiff ℝ (1 : ℕ) (iteratedDeriv n y) :=
      contDiff_iteratedDeriv_of_contDiff 1 n y (by rwa [Nat.add_comm n 1] at hy)
    have hint_eq : ∀ τ : ℝ, (∫ s in (0 : ℝ)..τ, iteratedDeriv (n + 1) y s) =
        iteratedDeriv n y τ := fun τ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ by rw [iteratedDeriv_succ]; exact
          (hcd_n.differentiable (by decide)).differentiableAt.hasDerivAt)
        ((hy.continuous_iteratedDeriv (n + 1) le_rfl).intervalIntegrable 0 τ),
        h0 n (Nat.lt_succ_self n), sub_zero]
    have hcongr : ∀ (k : ℕ) (s : ℝ),
        iteratedIntOp k (fun τ ↦ ∫ r in (0 : ℝ)..τ, iteratedDeriv (n + 1) y r) s =
          iteratedIntOp k (iteratedDeriv n y) s := by
      intro k; induction k with
      | zero => exact hint_eq
      | succ k ihk => intro s; simp only [iteratedIntOp_succ]; exact
          intervalIntegral.integral_congr fun τ _ ↦ ihk τ
    rw [iteratedIntOp_succ_right, hcongr n t]
    exact iteratedIntOp_iteratedDeriv_eq n y (hy.of_le (Nat.cast_le.mpr (Nat.le_succ n)))
      (fun k hk ↦ h0 k (Nat.lt_succ_of_lt hk)) t

private lemma continuous_sum_finset (S : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun s ↦ ∑ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a S' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma iteratedIntOp_sum (S : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    ∀ (k : ℕ) (s : ℝ),
      iteratedIntOp k (fun τ ↦ ∑ i ∈ S, f i τ) s = ∑ i ∈ S, iteratedIntOp k (f i) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k s; simp only [Finset.sum_empty]
    induction k generalizing s with | zero => rfl | succ k ihk => simp [iteratedIntOp_succ, ihk]
  | @insert a S' ha ih =>
    intro k s; simp only [Finset.sum_insert ha]
    rw [iteratedIntOp_add (f a) (fun τ ↦ ∑ i ∈ S', f i τ)
      (hf a (Finset.mem_insert_self a S'))
      (continuous_sum_finset S' f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) k s,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) k s]

/-- Dividing the general polynomial-stiffness ODE (Section 1, Eq. 1 `\label{eq:diff system}`)
by a nonzero leading coefficient $l_n \neq 0$ yields the normalized monic form with leading
coefficient $1$. -/
theorem polyStiffnessODE_div_leading (n m : ℕ) (l ε : ℕ → ℝ) (hl : l n ≠ 0)
    (y u : ℝ → ℝ)
    (hode : ∀ t : ℝ,
      ∑ i ∈ Finset.range (n + 1), l i * iteratedDeriv i y t +
        ∑ j ∈ Finset.Icc 2 m, ε j * (y t) ^ j = u t)
    (t : ℝ) :
    iteratedDeriv n y t +
      ∑ i ∈ Finset.range n, (l i / l n) * iteratedDeriv i y t +
      ∑ j ∈ Finset.Icc 2 m, (ε j / l n) * (y t) ^ j = u t / l n := by
  have h := congrArg (· / l n) (hode t)
  rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range n, l i * iteratedDeriv i y t)] at h
  simp only [add_div, Finset.sum_div] at h
  rw [mul_div_cancel_left₀ _ hl] at h
  simp only [div_mul_eq_mul_div] at h ⊢
  exact h

/-- Integral form of the polynomial-stiffness ODE (Section 4, Eq. 22 `\label{eq:gen_int}`). -/
theorem polyStiffnessODE_integrated (n m : ℕ) (l ε : ℕ → ℝ) (y u : ℝ → ℝ)
    (hy : ContDiff ℝ n y)
    (h0 : ∀ k < n, iteratedDeriv k y 0 = 0)
    (hode : ∀ t : ℝ,
      iteratedDeriv n y t +
        ∑ i ∈ Finset.range n, l i * iteratedDeriv i y t +
        ∑ j ∈ Finset.Icc 2 m, ε j * (y t) ^ j = u t)
    (t : ℝ) :
    y t +
      ∑ i ∈ Finset.range n, l i * iteratedIntOp (n - i) y t +
      ∑ j ∈ Finset.Icc 2 m, ε j * iteratedIntOp n (fun s ↦ (y s) ^ j) t =
      iteratedIntOp n u t := by
  have h2 : ∀ i ∈ Finset.range n,
      iteratedIntOp n (iteratedDeriv i y) t = iteratedIntOp (n - i) y t := by
    intro i hi; have hin : i < n := Finset.mem_range.mp hi
    have hrec : ∀ (k : ℕ) (s : ℝ),
        iteratedIntOp (k + i) (iteratedDeriv i y) s = iteratedIntOp k y s := by
      intro k; induction k with
      | zero =>
        intro s; rw [zero_add]
        exact iteratedIntOp_iteratedDeriv_eq i y (hy.of_le (Nat.cast_le.mpr (Nat.le_of_lt hin)))
          (fun m hm ↦ h0 m (lt_trans hm hin)) s
      | succ k ihk =>
        intro s; rw [Nat.succ_add, iteratedIntOp_succ, iteratedIntOp_succ]
        exact intervalIntegral.integral_congr fun τ _ ↦ ihk τ
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_lt hin)]
    exact hrec (n - i) t
  have hcont_n : Continuous (iteratedDeriv n y) := hy.continuous_iteratedDeriv n le_rfl
  have hcont_i : ∀ i ∈ Finset.range n, Continuous (fun s ↦ l i * iteratedDeriv i y s) :=
    fun i hi ↦ continuous_const.mul ((hy.of_le (Nat.cast_le.mpr
      (Nat.le_of_lt (Finset.mem_range.mp hi)))).continuous_iteratedDeriv i le_rfl)
  have hcont_j : ∀ j ∈ Finset.Icc 2 m, Continuous (fun s ↦ ε j * (y s) ^ j) :=
    fun j _ ↦ continuous_const.mul (hy.continuous.pow j)
  have hfun : u = fun s ↦
      (iteratedDeriv n y s + ∑ i ∈ Finset.range n, l i * iteratedDeriv i y s) +
        ∑ j ∈ Finset.Icc 2 m, ε j * (y s) ^ j := by ext s; exact (hode s).symm
  have hadd1 := iteratedIntOp_add
    (fun s ↦ iteratedDeriv n y s + ∑ i ∈ Finset.range n, l i * iteratedDeriv i y s)
    (fun s ↦ ∑ j ∈ Finset.Icc 2 m, ε j * (y s) ^ j)
    (hcont_n.add (continuous_sum_finset _ _ hcont_i))
    (continuous_sum_finset _ _ hcont_j) n t
  have hadd2 := iteratedIntOp_add (iteratedDeriv n y)
    (fun s ↦ ∑ i ∈ Finset.range n, l i * iteratedDeriv i y s)
    hcont_n (continuous_sum_finset _ _ hcont_i) n t
  rw [hfun, hadd1, hadd2, iteratedIntOp_iteratedDeriv_eq n y hy h0 t,
    iteratedIntOp_sum _ _ hcont_i n t, iteratedIntOp_sum _ _ hcont_j n t]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [iteratedIntOp_const_mul, h2 i hi]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [iteratedIntOp_const_mul]

/-- Integral form of the general polynomial-stiffness ODE (Section 1, Eq. 1 `\label{eq:diff system}`
and Section 4, Eq. 22 `\label{eq:gen_int}`) for arbitrary nonzero leading coefficient
$l_n \neq 0$. -/
theorem polyStiffnessODE_integrated_of_leading (n m : ℕ) (l ε : ℕ → ℝ) (hl : l n ≠ 0)
    (y u : ℝ → ℝ) (hy : ContDiff ℝ n y) (h0 : ∀ k < n, iteratedDeriv k y 0 = 0)
    (hode : ∀ t : ℝ,
      ∑ i ∈ Finset.range (n + 1), l i * iteratedDeriv i y t +
        ∑ j ∈ Finset.Icc 2 m, ε j * (y t) ^ j = u t)
    (t : ℝ) :
    y t +
      ∑ i ∈ Finset.range n, (l i / l n) * iteratedIntOp (n - i) y t +
      ∑ j ∈ Finset.Icc 2 m, (ε j / l n) * iteratedIntOp n (fun s ↦ (y s) ^ j) t =
      iteratedIntOp n (fun s ↦ u s / l n) t :=
  polyStiffnessODE_integrated n m (fun i ↦ l i / l n) (fun j ↦ ε j / l n) y
    (fun s ↦ u s / l n) hy h0 (polyStiffnessODE_div_leading n m l ε hl y u hode) t

end RepeatedIntegration

/-! ### 3. Volterra series and Duhamel bridge (Section 2.3, Eqs. 9–11) -/

section VolterraBridge

/-- Causal Duhamel convolution bridge (Section 2.3, Eq. 9). -/
theorem duhamelIntegral_eq_volterraConvLinear (h x : ℝ → ℝ)
    (hh : ∀ τ < 0, h τ = 0) (hx : ∀ s < 0, x s = 0) {t : ℝ} (ht : 0 ≤ t) :
    duhamelIntegral h x t = volterraConvLinear h x t := by
  rw [duhamelIntegral_def, volterraConvLinear_apply,
    intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (t := {(0 : ℝ)}) (fun τ hτ ↦ ?_) (measure_singleton (0 : ℝ))
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hτ ⊢
  by_contra hne; apply hτ
  by_cases hmem : τ ∈ Set.Ioc 0 t
  · simp [hmem]
  · rw [Set.indicator_of_notMem hmem]
    rcases le_or_gt τ 0 with hle | hgt
    · simp [hh τ (lt_of_le_of_ne hle hne)]
    · have hlt : t < τ := lt_of_not_ge fun hle ↦ hmem ⟨hgt, hle⟩
      simp [hx (t - τ) (by linarith)]

private lemma volterraFullTerm_zero_kernel (x : ℝ → ℝ) :
    ∀ (m : ℕ) (t : ℝ), volterraFullTerm 0 x m t = 0
  | 0, _ => rfl
  | m + 1, t => by
    have h0 : (fun (k : ℕ) (_ : Fin k → ℝ) ↦ (0 : ℝ)) = 0 := rfl
    simp only [volterraFullTerm_succ, Pi.zero_apply, h0, volterraFullTerm_zero_kernel x m t,
      zero_mul, integral_zero]

/-- Causal $n$-th order Volterra series bridge (Section 2.3, Eq. 11 `\label{eq:kern}`). -/
theorem volterraFullTerm_eq_stationaryVolterraTerm :
    ∀ (n : ℕ) (h : ∀ k : ℕ, (Fin k → ℝ) → ℝ) (x : ℝ → ℝ),
      (∀ (k : ℕ) (args : Fin k → ℝ), (∃ i, args i < 0) → h k args = 0) →
      (∀ s < 0, x s = 0) →
      ∀ {t : ℝ}, 0 ≤ t →
        volterraFullTerm h x n t = stationaryVolterraTerm n (h n) x t
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, h, x, hh, hx, t, ht => by
    rw [volterraFullTerm_succ, stationaryVolterraTerm_succ,
      intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := {(0 : ℝ)}) (fun τ hτ ↦ ?_) (measure_singleton (0 : ℝ))
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hτ ⊢
    by_contra hne; apply hτ
    by_cases hmem : τ ∈ Set.Ioc 0 t
    · simp only [hmem, Set.indicator_of_mem]; congr 1
      refine volterraFullTerm_eq_stationaryVolterraTerm n
        (fun k args ↦ h (k + 1) (Fin.cons τ args)) x ?_ hx ht
      intro k args ⟨i, hi⟩
      exact hh (k + 1) (Fin.cons τ args) ⟨i.succ, by simpa using hi⟩
    · rw [Set.indicator_of_notMem hmem]
      rcases le_or_gt τ 0 with hle | hgt
      · have hzero : (fun (k : ℕ) (args : Fin k → ℝ) ↦ h (k + 1) (Fin.cons τ args)) = 0 := by
          ext k args
          exact hh (k + 1) (Fin.cons τ args) ⟨0, by simpa using lt_of_le_of_ne hle hne⟩
        rw [hzero, volterraFullTerm_zero_kernel, zero_mul]
      · have hlt : t < τ := lt_of_not_ge fun hle ↦ hmem ⟨hgt, hle⟩
        simp [hx (t - τ) (by linarith)]

end VolterraBridge

end Papers.arxiv_2209_05169
