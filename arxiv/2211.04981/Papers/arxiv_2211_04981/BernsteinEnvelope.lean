module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talya Eden, Shyam Narayanan, Jakub Tětek,
   "Sampling an Edge in Sublinear Time Exactly and Optimally", arXiv:2211.04981,
   https://arxiv.org/abs/2211.04981. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04981.CoinAlgorithm
public import Papers.arxiv_2211_04981.Hypergeom
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nacu–Peres Dyadic Bernstein-Envelope Engine

This module formalizes the Nacu–Peres (2005) dyadic Bernstein-envelope construction turning any
monotone dyadic envelope `(a, b)` on grid sizes `n_m = n₀ * 2 ^ m` into an exact Bernoulli factory
`DyadicEnvelope.toAlgorithm : CoinAlgorithm Bool` with exponentially decaying trial-count tail.

## Main definitions

* `Papers.arxiv_2211_04981.BernsteinEnvelope.DyadicEnvelope`: certified monotone dyadic
  Bernstein envelope `(a, b)` on grid sizes `n₀ * 2 ^ m`.
* `Papers.arxiv_2211_04981.BernsteinEnvelope.DyadicEnvelope.toAlgorithm`: `CoinAlgorithm Bool`
  realizing any `DyadicEnvelope` with state space `ℕ × ℕ × ℕ` (stage, remaining flips, head count).

## Main results

* `DyadicEnvelope.toAlgorithm_run_true`, `DyadicEnvelope.toAlgorithm_run_none`: exact stage-`m`
  output and survival probabilities as Bernstein polynomial evaluations.
* `DyadicEnvelope.toAlgorithm_hasExpTail`, `DyadicEnvelope.toAlgorithm_generates`: exponential
  trial-count tail and exact Bernoulli simulation from envelope gap bounds.
-/

public section

open scoped ENNReal unitInterval BigOperators
open Filter Topology Finset

namespace Papers.arxiv_2211_04981

namespace BernsteinEnvelope

/-! ### Forward iteration semantics for `CoinAlgorithm` -/

private theorem tsum_sum_ennreal {α β : Type*} (f : α ⊕ β → ℝ≥0∞) :
    ∑' x : α ⊕ β, f x = (∑' a : α, f (.inl a)) + ∑' b : β, f (.inr b) := by
  classical
  have h := Summable.tsum_add_tsum_compl (s := Set.range (Sum.inl : α → α ⊕ β)) (f := f)
    CompleteLattice.summable CompleteLattice.summable
  rw [← h]
  congr 1
  · exact ((Equiv.ofInjective Sum.inl Sum.inl_injective).tsum_eq (fun x ↦ f x.1)).symm
  · let e : β ≃ ↑(Set.range (Sum.inl : α → α ⊕ β))ᶜ :=
      { toFun := fun b ↦ ⟨.inr b, by rintro ⟨a, h⟩; cases h⟩
        invFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl a => absurd ⟨a, rfl⟩ hx
          | .inr b => b
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          cases x with
          | inl a => exact absurd ⟨a, rfl⟩ hx
          | inr b => rfl }
    exact (e.tsum_eq (fun x ↦ f x.1)).symm

private noncomputable def stepDist {α : Type} (A : CoinAlgorithm α) (c : PMF Bool)
    (μ : PMF (α ⊕ A.State)) : PMF (α ⊕ A.State) :=
  μ.bind fun
    | .inl a => PMF.pure (.inl a)
    | .inr s => c.bind fun b ↦ A.step s b

private noncomputable def iterDist {α : Type} (A : CoinAlgorithm α) (c : PMF Bool) :
    ℕ → PMF (α ⊕ A.State)
  | 0 => A.init
  | n + 1 => stepDist A c (iterDist A c n)

private theorem bind_runFrom_eq_iterDist {α : Type} (A : CoinAlgorithm α) (c : PMF Bool) :
    ∀ (n : ℕ) (μ : PMF (α ⊕ A.State)),
      μ.bind (CoinAlgorithm.runFrom A.step c n) =
        ((stepDist A c)^[n] μ).map (Sum.elim some fun _ ↦ none)
  | 0, μ => by
    simp only [Function.iterate_zero, id_eq, PMF.map]
    refine congrArg μ.bind (funext fun x ↦ ?_)
    cases x <;> simp
  | n + 1, μ => by
    rw [Function.iterate_succ_apply, ← bind_runFrom_eq_iterDist A c n (stepDist A c μ)]
    dsimp [stepDist]
    rw [PMF.bind_bind]
    refine congrArg μ.bind (funext fun x ↦ ?_)
    cases x with
    | inl a => rw [PMF.pure_bind, CoinAlgorithm.runFrom_inl, CoinAlgorithm.runFrom_inl]
    | inr s => rw [CoinAlgorithm.runFrom_succ_inr, PMF.bind_bind]

private theorem iterDist_eq_iterate {α : Type} (A : CoinAlgorithm α) (c : PMF Bool) :
    ∀ n : ℕ, iterDist A c n = (stepDist A c)^[n] A.init
  | 0 => rfl
  | n + 1 => by rw [iterDist, iterDist_eq_iterate A c n, Function.iterate_succ_apply']

private theorem run_eq_iterDist_map {α : Type} (A : CoinAlgorithm α) (c : PMF Bool) (n : ℕ) :
    A.run c n = (iterDist A c n).map (Sum.elim some fun _ ↦ none) := by
  rw [CoinAlgorithm.run_eq_bind, bind_runFrom_eq_iterDist, ← iterDist_eq_iterate]

private theorem run_none_eq_tsum_iterDist {α : Type} (A : CoinAlgorithm α) (c : PMF Bool) (n : ℕ) :
    A.run c n none = ∑' s : A.State, iterDist A c n (.inr s) := by
  classical
  rw [run_eq_iterDist_map, PMF.map_apply, tsum_sum_ennreal]
  simp

private theorem run_some_eq_iterDist {α : Type} (A : CoinAlgorithm α) (c : PMF Bool) (n : ℕ)
    (a : α) :
    A.run c n (some a) = iterDist A c n (.inl a) := by
  classical
  rw [run_eq_iterDist_map, PMF.map_apply, tsum_sum_ennreal]
  simp

/-! ### Dyadic Bernstein envelope engine (`DyadicEnvelope.toAlgorithm`) -/

/-- A certified dyadic Bernstein envelope `(a, b)` on grid sizes `n_m = n₀ * 2 ^ m`. -/
structure DyadicEnvelope where
  /-- Base grid size `n₀ ≥ 1`. -/
  n₀ : ℕ
  /-- Positivity of the base grid size. -/
  hn₀ : 1 ≤ n₀
  /-- Lower envelope values `a m k` for stage `m` and head count `k ≤ n₀ * 2 ^ m`. -/
  a : ℕ → ℕ → ℝ
  /-- Upper envelope values `b m k` for stage `m` and head count `k ≤ n₀ * 2 ^ m`. -/
  b : ℕ → ℕ → ℝ
  /-- Nonnegativity of the lower envelope. -/
  a_nonneg : ∀ m k, k ≤ dyadicSize n₀ m → 0 ≤ a m k
  /-- Lower envelope lies below upper envelope. -/
  a_le_b : ∀ m k, k ≤ dyadicSize n₀ m → a m k ≤ b m k
  /-- Upper envelope is bounded by `1`. -/
  b_le_one : ∀ m k, k ≤ dyadicSize n₀ m → b m k ≤ 1
  /-- Monotonicity of the lower envelope under hypergeometric degree elevation. -/
  a_mono : ∀ m k, k ≤ dyadicSize n₀ (m + 1) → hgAvg (dyadicSize n₀ m) (a m) k ≤ a (m + 1) k
  /-- Antitonicity of the upper envelope under hypergeometric degree elevation. -/
  b_mono : ∀ m k, k ≤ dyadicSize n₀ (m + 1) → b (m + 1) k ≤ hgAvg (dyadicSize n₀ m) (b m) k

namespace DyadicEnvelope

/-- Conditional probability of outputting `true` at stage `m` with `k` heads. -/
noncomputable def qTrue (E : DyadicEnvelope) : ℕ → ℕ → ℝ
  | 0, k => E.a 0 k
  | m + 1, k =>
      let n := dyadicSize E.n₀ m
      let d := hgAvg n (E.b m) k - hgAvg n (E.a m) k
      if d = 0 then 0 else (E.a (m + 1) k - hgAvg n (E.a m) k) / d

/-- Conditional probability of outputting `false` at stage `m` with `k` heads. -/
noncomputable def qFalse (E : DyadicEnvelope) : ℕ → ℕ → ℝ
  | 0, k => 1 - E.b 0 k
  | m + 1, k =>
      let n := dyadicSize E.n₀ m
      let d := hgAvg n (E.b m) k - hgAvg n (E.a m) k
      if d = 0 then 0 else (hgAvg n (E.b m) k - E.b (m + 1) k) / d

private theorem qTrue_nonneg (E : DyadicEnvelope) (m k : ℕ) (hk : k ≤ dyadicSize E.n₀ m) :
    0 ≤ E.qTrue m k := by
  cases m with
  | zero => exact E.a_nonneg 0 k hk
  | succ m =>
    dsimp [qTrue]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sub_nonneg.mpr (E.a_mono m k hk))
        (sub_nonneg.mpr (hgAvg_mono fun i hi ↦ E.a_le_b m i hi))

private theorem qFalse_nonneg (E : DyadicEnvelope) (m k : ℕ) (hk : k ≤ dyadicSize E.n₀ m) :
    0 ≤ E.qFalse m k := by
  cases m with
  | zero => exact sub_nonneg.mpr (E.b_le_one 0 k hk)
  | succ m =>
    dsimp [qFalse]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sub_nonneg.mpr (E.b_mono m k hk))
        (sub_nonneg.mpr (hgAvg_mono fun i hi ↦ E.a_le_b m i hi))

private theorem qTrue_add_qFalse_le_one (E : DyadicEnvelope) (m k : ℕ)
    (hk : k ≤ dyadicSize E.n₀ m) :
    E.qTrue m k + E.qFalse m k ≤ 1 := by
  cases m with
  | zero => dsimp [qTrue, qFalse]; linarith [E.a_le_b 0 k hk]
  | succ m =>
    dsimp [qTrue, qFalse]
    split_ifs with hd
    · norm_num
    · have hden_pos : 0 < hgAvg (dyadicSize E.n₀ m) (E.b m) k -
          hgAvg (dyadicSize E.n₀ m) (E.a m) k :=
        lt_of_le_of_ne (sub_nonneg.mpr (hgAvg_mono fun i hi ↦ E.a_le_b m i hi)) (Ne.symm hd)
      rw [← add_div, div_le_one hden_pos]
      linarith [E.a_le_b (m + 1) k hk]

private noncomputable def ternPMF {S : Type} (p₁ p₀ : ℝ) (hp₁ : 0 ≤ p₁) (hp₀ : 0 ≤ p₀)
    (hsum : p₁ + p₀ ≤ 1) (cont : S) : PMF (Bool ⊕ S) :=
  (PMF.ofFintype
    (fun i : Fin 3 ↦
      match i with
      | ⟨0, _⟩ => ENNReal.ofReal p₁
      | ⟨1, _⟩ => ENNReal.ofReal p₀
      | ⟨2, _⟩ => ENNReal.ofReal (1 - p₁ - p₀))
    (by
      rw [Fin.sum_univ_three]
      change ENNReal.ofReal p₁ + ENNReal.ofReal p₀ + ENNReal.ofReal (1 - p₁ - p₀) = 1
      rw [← ENNReal.ofReal_add hp₁ hp₀,
        ← ENNReal.ofReal_add (add_nonneg hp₁ hp₀) (by linarith)]
      norm_num)).map fun i ↦
    match i with
    | ⟨0, _⟩ => .inl true
    | ⟨1, _⟩ => .inl false
    | ⟨2, _⟩ => .inr cont

private theorem ternPMF_inl {S : Type} (p₁ p₀ : ℝ) (hp₁ : 0 ≤ p₁) (hp₀ : 0 ≤ p₀)
    (hsum : p₁ + p₀ ≤ 1) (cont : S) (b : Bool) :
    ternPMF p₁ p₀ hp₁ hp₀ hsum cont (.inl b) = ENNReal.ofReal (if b then p₁ else p₀) := by
  classical
  cases b <;>
    simp [ternPMF, PMF.map_apply, Fin.sum_univ_three, PMF.ofFintype_apply]

private theorem ternPMF_inr {S : Type} [DecidableEq S] (p₁ p₀ : ℝ) (hp₁ : 0 ≤ p₁) (hp₀ : 0 ≤ p₀)
    (hsum : p₁ + p₀ ≤ 1) (cont s : S) :
    ternPMF p₁ p₀ hp₁ hp₀ hsum cont (.inr s) =
      if s = cont then ENNReal.ofReal (1 - p₁ - p₀) else 0 := by
  simp only [ternPMF, PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _),
    Fin.sum_univ_three, PMF.ofFintype_apply]
  simp

private abbrev EnvState := ℕ × ℕ × ℕ

/-- The Nacu–Peres Bernoulli factory `CoinAlgorithm Bool` associated with a `DyadicEnvelope`. -/
noncomputable def toAlgorithm (E : DyadicEnvelope) : CoinAlgorithm Bool where
  State := EnvState
  init := PMF.pure (.inr (0, E.n₀ - 1, 0))
  step
    | (m, r + 1, k), b => PMF.pure (.inr (m, r, k + if b then 1 else 0))
    | (m, 0, k), b =>
        let k' := k + if b then 1 else 0
        if hk : k' ≤ dyadicSize E.n₀ m then
          ternPMF (E.qTrue m k') (E.qFalse m k')
            (E.qTrue_nonneg m k' hk) (E.qFalse_nonneg m k' hk)
            (E.qTrue_add_qFalse_le_one m k' hk)
            (m + 1, dyadicSize E.n₀ m - 1, k')
        else
          PMF.pure (.inl false)

private noncomputable def envSt {E : DyadicEnvelope} (m r k : ℕ) : E.toAlgorithm.State :=
  (m, r, k)

private noncomputable def envProj {E : DyadicEnvelope} (s : E.toAlgorithm.State) : ℕ × ℕ × ℕ :=
  s

private theorem envSt_inj {E : DyadicEnvelope} {m₁ r₁ k₁ m₂ r₂ k₂ : ℕ} :
    envSt (E := E) m₁ r₁ k₁ = envSt (E := E) m₂ r₂ k₂ ↔ m₁ = m₂ ∧ r₁ = r₂ ∧ k₁ = k₂ := by
  change ((m₁, r₁, k₁) = (m₂, r₂, k₂)) ↔ _
  simp

private theorem tsum_triple_eq {m r : ℕ} (f : ℕ → ℝ≥0∞) :
    ∑' s : ℕ × ℕ × ℕ, (if s.1 = m ∧ s.2.1 = r then f s.2.2 else 0) = ∑' k : ℕ, f k := by
  rw [tsum_prod', tsum_eq_single m]
  · simp only [true_and]
    rw [tsum_prod', tsum_eq_single r]
    · simp
    · intro r' hr'; simp [hr']
  · intro m' hm'; simp [hm']

private theorem iterDist_count_steps (E : DyadicEnvelope) (p : I) (m : ℕ) :
    ∀ (t d r0 : ℕ) (w : ℕ → ℝ), (∀ i, 0 ≤ w i) →
      (∀ s : ℕ × ℕ × ℕ,
        iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) t (.inr (envSt s.1 s.2.1 s.2.2)) =
          if s.1 = m ∧ s.2.1 = r0 + d then ENNReal.ofReal (w s.2.2) else 0) →
      (∀ b : Bool, iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (t + d) (.inl b) =
        iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) t (.inl b)) ∧
      (∀ s : ℕ × ℕ × ℕ,
        iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (t + d)
          (.inr (envSt s.1 s.2.1 s.2.2)) =
          if s.1 = m ∧ s.2.1 = r0 then
            ENNReal.ofReal (∑ j ∈ range (d + 1),
              if j ≤ s.2.2 then w (s.2.2 - j) * binomProb d p j else 0)
          else 0)
  | t, 0, r0, w, _, hstart => by
    refine ⟨fun _ ↦ by simp, fun s ↦ ?_⟩
    have hs := hstart s
    rw [add_zero] at hs ⊢
    rw [hs]
    simp [binomProb_zero_zero]
  | t, d + 1, r0, w, hw, hstart => by
    have hprev := iterDist_count_steps E p m t d (r0 + 1) w hw fun s ↦ by
      simpa [Nat.add_assoc, Nat.add_comm 1 d] using hstart s
    rw [show t + (d + 1) = (t + d) + 1 by omega]
    have htd := hprev.2
    have hstep_val : ∀ (m' r' k' : ℕ) (b : Bool),
        E.toAlgorithm.step (envSt m' (r' + 1) k') b =
          PMF.pure (.inr (envSt m' r' (k' + if b then 1 else 0))) := fun _ _ _ _ ↦ rfl
    constructor
    · intro b
      rw [← hprev.1 b, iterDist, stepDist, PMF.bind_apply, tsum_sum_ennreal]
      have h1 : ∑' b' : Bool, iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (t + d)
          (.inl b') * (PMF.pure (Sum.inl b' : Bool ⊕ E.toAlgorithm.State)) (.inl b) =
          iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (t + d) (.inl b) := by
        classical
        rw [tsum_eq_single b]
        · simp
        · intro b' hb'; simp [Ne.symm hb']
      have h2 : ∑' s : E.toAlgorithm.State,
          iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (t + d) (.inr s) *
            ((Cslib.Probability.PMF.coin p).bind fun bit ↦ E.toAlgorithm.step s bit) (.inl b) =
          0 := by
        refine tsum_eq_zero_iff.mpr fun s ↦ ?_
        have htd' := htd (envProj s)
        change iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (t + d) (.inr s) = _ at htd'
        rw [htd']
        split_ifs with hs
        · rcases s with ⟨m', r', k'⟩; dsimp only [envProj] at hs
          obtain ⟨hm', hr'⟩ := hs; subst m'; subst r'
          change _ * ((Cslib.Probability.PMF.coin p).bind fun bit ↦
            E.toAlgorithm.step (envSt m (r0 + 1) k') bit) (.inl b) = 0
          simp [hstep_val, PMF.bind_apply]
        · simp
      rw [h1, h2, add_zero]
    · intro s
      rw [iterDist, stepDist, PMF.bind_apply, tsum_sum_ennreal]
      have h1 : ∑' b' : Bool, iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (t + d)
          (.inl b') *
            (PMF.pure (Sum.inl b' : Bool ⊕ E.toAlgorithm.State))
              (.inr (envSt s.1 s.2.1 s.2.2)) = 0 := by simp
      rw [h1, zero_add]
      set W : ℕ → ℝ := fun k ↦
        ∑ j ∈ range (d + 1), if j ≤ k then w (k - j) * binomProb d p j else 0
      have hW_nn : ∀ k, 0 ≤ W k := fun k ↦ sum_nonneg fun j _ ↦ by
        split_ifs
        · exact mul_nonneg (hw _) (binomProb_nonneg p.2.1 p.2.2)
        · exact le_rfl
      rcases s with ⟨m', r', k'⟩
      by_cases hmr : m' = m ∧ r' = r0
      · obtain ⟨rfl, rfl⟩ := hmr
        simp only [true_and, ↓reduceIte]
        have hterm : ∀ s' : ℕ × ℕ × ℕ,
            iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (t + d)
                (.inr (envSt s'.1 s'.2.1 s'.2.2)) *
              ((Cslib.Probability.PMF.coin p).bind fun bit ↦
                E.toAlgorithm.step (envSt s'.1 s'.2.1 s'.2.2) bit)
                (.inr (envSt m' r' k')) =
            if s'.1 = m' ∧ s'.2.1 = r' + 1 then
              ENNReal.ofReal (W s'.2.2) *
                ((if s'.2.2 + 1 = k' then ENNReal.ofReal (p : ℝ) else 0) +
                 (if s'.2.2 = k' then ENNReal.ofReal (1 - (p : ℝ)) else 0))
            else 0 := by
          intro s'
          rw [htd s']
          by_cases hs' : s'.1 = m' ∧ s'.2.1 = r' + 1
          · simp only [hs']
            rcases s' with ⟨m1, r1, k1⟩; dsimp only at hs'
            obtain ⟨hm1, hr1⟩ := hs'; subst m1; subst r1
            congr 1
            rw [PMF.bind_apply, tsum_bool]
            simp only [hstep_val, Cslib.Probability.PMF.coin_apply, PMF.pure_apply,
              Sum.inr.injEq, ↓reduceIte, Bool.false_eq_true, add_zero, envSt_inj, true_and]
            simp [eq_comm, add_comm]
          · simp [hs']
        change ∑' s' : ℕ × ℕ × ℕ,
          iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (t + d)
              (.inr (envSt s'.1 s'.2.1 s'.2.2)) *
            ((Cslib.Probability.PMF.coin p).bind fun bit ↦
              E.toAlgorithm.step (envSt s'.1 s'.2.1 s'.2.2) bit)
              (.inr (envSt m' r' k')) = _
        simp_rw [hterm]
        rw [tsum_triple_eq (f := fun k1 ↦ ENNReal.ofReal (W k1) *
          ((if k1 + 1 = k' then ENNReal.ofReal (p : ℝ) else 0) +
           (if k1 = k' then ENNReal.ofReal (1 - (p : ℝ)) else 0)))]
        simp_rw [mul_add, tsum_add]
        have hsum1 : ∑' k1 : ℕ, ENNReal.ofReal (W k1) *
            (if k1 + 1 = k' then ENNReal.ofReal (p : ℝ) else 0) =
            if 1 ≤ k' then ENNReal.ofReal (W (k' - 1) * (p : ℝ)) else 0 := by
          by_cases hk1 : 1 ≤ k'
          · simp only [hk1, ↓reduceIte]
            rw [tsum_eq_single (k' - 1)]
            · simp [Nat.sub_add_cancel hk1, ENNReal.ofReal_mul (hW_nn _)]
            · intro k1 hk1'; simp [show k1 + 1 ≠ k' by omega]
          · simp only [hk1, ↓reduceIte]
            exact tsum_eq_zero_iff.mpr fun k1 ↦ by simp [show k1 + 1 ≠ k' by omega]
        have hsum2 : ∑' k1 : ℕ, ENNReal.ofReal (W k1) *
            (if k1 = k' then ENNReal.ofReal (1 - (p : ℝ)) else 0) =
            ENNReal.ofReal (W k' * (1 - (p : ℝ))) := by
          rw [tsum_eq_single k']
          · simp [ENNReal.ofReal_mul (hW_nn k')]
          · intro k1 hk1'; simp [hk1']
        rw [hsum1, hsum2, ← pascal_conv_step d w (p : ℝ) k']
        have hnn1 : 0 ≤ if 1 ≤ k' then W (k' - 1) * (p : ℝ) else 0 := by
          split_ifs
          · exact mul_nonneg (hW_nn _) p.2.1
          · exact le_rfl
        rw [ENNReal.ofReal_add hnn1 (mul_nonneg (hW_nn k') (sub_nonneg.mpr p.2.2))]
        congr 1
        split_ifs <;> simp
      · simp only [hmr, ↓reduceIte]
        change ∑' s' : ℕ × ℕ × ℕ,
          iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (t + d)
              (.inr (envSt s'.1 s'.2.1 s'.2.2)) *
            ((Cslib.Probability.PMF.coin p).bind fun bit ↦
              E.toAlgorithm.step (envSt s'.1 s'.2.1 s'.2.2) bit)
              (.inr (envSt m' r' k')) = 0
        refine tsum_eq_zero_iff.mpr fun s' ↦ ?_
        rw [htd s']
        by_cases hs' : s'.1 = m ∧ s'.2.1 = r0 + 1
        · simp only [hs']
          rcases s' with ⟨m1, r1, k1⟩; dsimp only at hs'
          obtain ⟨hm1, hr1⟩ := hs'; subst m1; subst r1
          have hne : ∀ bit : Bool,
              E.toAlgorithm.step (envSt m (r0 + 1) k1) bit (.inr (envSt m' r' k')) = 0 := by
            intro bit
            rw [hstep_val, PMF.pure_apply]
            have : ¬ envSt (E := E) m' r' k' = envSt m r0 (k1 + if bit then 1 else 0) := by
              rw [envSt_inj]; intro h; exact hmr ⟨h.1, h.2.1⟩
            simp [this]
          simp [PMF.bind_apply, hne]
        · simp [hs']

private theorem iterDist_decision_step (E : DyadicEnvelope) (p : I) (t m d : ℕ)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hsupp : ∀ i, i > d → w i = 0)
    (hpre : ∀ s : ℕ × ℕ × ℕ,
      iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) t (.inr (envSt s.1 s.2.1 s.2.2)) =
        if s.1 = m ∧ s.2.1 = 0 then ENNReal.ofReal (w s.2.2) else 0)
    (hd_eq : d + 1 = dyadicSize E.n₀ m) :
    let W' : ℕ → ℝ := fun k ↦
      (if 1 ≤ k then w (k - 1) * (p : ℝ) else 0) + w k * (1 - (p : ℝ))
    (∀ out : Bool,
      iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (t + 1) (.inl out) =
        iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) t (.inl out) +
          ENNReal.ofReal (∑ k ∈ range (dyadicSize E.n₀ m + 1),
            W' k * (if out then E.qTrue m k else E.qFalse m k))) ∧
    ∀ s : ℕ × ℕ × ℕ,
      iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (t + 1)
          (.inr (envSt s.1 s.2.1 s.2.2)) =
        if s.1 = m + 1 ∧ s.2.1 = dyadicSize E.n₀ m - 1 ∧ s.2.2 ≤ dyadicSize E.n₀ m then
          ENNReal.ofReal (W' s.2.2 * (1 - E.qTrue m s.2.2 - E.qFalse m s.2.2))
        else 0 := by
  intro W'
  have hstep0 : ∀ (k : ℕ) (b : Bool) (hk : k ≤ d),
      let k' := k + if b then 1 else 0
      let hk' : k' ≤ dyadicSize E.n₀ m := by cases b <;> dsimp [k'] <;> omega
      E.toAlgorithm.step (envSt m 0 k) b =
        ternPMF (E.qTrue m k') (E.qFalse m k')
          (E.qTrue_nonneg m k' hk') (E.qFalse_nonneg m k' hk')
          (E.qTrue_add_qFalse_le_one m k' hk')
          (envSt (m + 1) (dyadicSize E.n₀ m - 1) k') := by
    intro k b hk k' hk'
    change (if h : k' ≤ dyadicSize E.n₀ m then _ else _) = _
    simp only [hk', ↓reduceDIte]
    rfl
  have hemb : ∀ x : Bool ⊕ E.toAlgorithm.State,
      ∑' s : E.toAlgorithm.State,
          iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) t (.inr s) *
            ((Cslib.Probability.PMF.coin p).bind fun b ↦ E.toAlgorithm.step s b) x =
        ∑ k ∈ range (d + 1), ENNReal.ofReal (w k) *
          ((Cslib.Probability.PMF.coin p).bind fun b ↦ E.toAlgorithm.step (envSt m 0 k) b) x := by
    intro x
    change ∑' s : ℕ × ℕ × ℕ,
      iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) t (.inr (envSt s.1 s.2.1 s.2.2)) *
        ((Cslib.Probability.PMF.coin p).bind fun b ↦
          E.toAlgorithm.step (envSt s.1 s.2.1 s.2.2) b) x = _
    have h1 : ∀ s : ℕ × ℕ × ℕ,
        iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) t (.inr (envSt s.1 s.2.1 s.2.2)) *
            ((Cslib.Probability.PMF.coin p).bind fun b ↦
              E.toAlgorithm.step (envSt s.1 s.2.1 s.2.2) b) x =
          if s.1 = m ∧ s.2.1 = 0 then ENNReal.ofReal (w s.2.2) *
            ((Cslib.Probability.PMF.coin p).bind fun b ↦
              E.toAlgorithm.step (envSt m 0 s.2.2) b) x
          else 0 := by
      intro s
      rw [hpre s]
      split_ifs with hs
      · rcases s with ⟨a, b, c⟩; dsimp only at hs; obtain ⟨ha, hb⟩ := hs; subst ha; subst hb; rfl
      · simp
    simp_rw [h1]
    rw [tsum_triple_eq (f := fun k ↦ ENNReal.ofReal (w k) *
      ((Cslib.Probability.PMF.coin p).bind fun b ↦ E.toAlgorithm.step (envSt m 0 k) b) x)]
    exact tsum_eq_sum fun k hk ↦ by
      have hgt : k > d := by by_contra h; exact hk (mem_range.mpr (by omega))
      simp [hsupp k hgt]
  constructor
  · intro out
    rw [iterDist, stepDist, PMF.bind_apply, tsum_sum_ennreal]
    have h1 : ∑' b' : Bool, iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) t (.inl b') *
        (PMF.pure (Sum.inl b' : Bool ⊕ E.toAlgorithm.State)) (.inl out) =
        iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) t (.inl out) := by
      classical
      rw [tsum_eq_single out]
      · simp
      · intro b' hb'; simp [Ne.symm hb']
    rw [h1, hemb (.inl out)]
    congr 1
    set q : ℕ → ℝ := fun k ↦ if out then E.qTrue m k else E.qFalse m k
    have hq_nn : ∀ k ≤ dyadicSize E.n₀ m, 0 ≤ q k := fun k hk ↦ by
      cases out
      · exact E.qFalse_nonneg m k hk
      · exact E.qTrue_nonneg m k hk
    have hterm : ∀ k ∈ range (d + 1),
        ENNReal.ofReal (w k) *
          ((Cslib.Probability.PMF.coin p).bind fun b ↦
            E.toAlgorithm.step (envSt m 0 k) b) (.inl out) =
        ENNReal.ofReal (w k * (p : ℝ) * q (k + 1) + w k * (1 - (p : ℝ)) * q k) := by
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [PMF.bind_apply, tsum_bool, hstep0 k true hkd, hstep0 k false hkd]
      simp only [↓reduceIte, Bool.false_eq_true, add_zero, ternPMF_inl,
        Cslib.Probability.PMF.coin_apply]
      have hnn1 : 0 ≤ w k * (p : ℝ) * q (k + 1) :=
        mul_nonneg (mul_nonneg (hw k) p.2.1) (hq_nn (k + 1) (by omega))
      have hnn2 : 0 ≤ w k * (1 - (p : ℝ)) * q k :=
        mul_nonneg (mul_nonneg (hw k) (sub_nonneg.mpr p.2.2)) (hq_nn k (by omega))
      rw [ENNReal.ofReal_add hnn1 hnn2, ENNReal.ofReal_mul (mul_nonneg (hw k) p.2.1),
        ENNReal.ofReal_mul (hw k), ENNReal.ofReal_mul (mul_nonneg (hw k) (sub_nonneg.mpr p.2.2)),
        ENNReal.ofReal_mul (hw k)]
      dsimp [q]; ring
    rw [sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun k hk ↦ by
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
      exact add_nonneg
        (mul_nonneg (mul_nonneg (hw k) p.2.1) (hq_nn (k + 1) (by omega)))
        (mul_nonneg (mul_nonneg (hw k) (sub_nonneg.mpr p.2.2)) (hq_nn k (by omega)))]
    congr 1
    rw [← hd_eq, sum_add_distrib]
    have hs1 : ∑ k ∈ range (d + 1), w k * (p : ℝ) * q (k + 1) =
        ∑ k ∈ range (d + 1 + 1), (if 1 ≤ k then w (k - 1) * (p : ℝ) else 0) * q k := by
      rw [sum_range_succ' (fun k ↦ (if 1 ≤ k then w (k - 1) * (p : ℝ) else 0) * q k)]
      simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero]
      exact sum_congr rfl fun k _ ↦ by simp
    have hs2 : ∑ k ∈ range (d + 1), w k * (1 - (p : ℝ)) * q k =
        ∑ k ∈ range (d + 1 + 1), w k * (1 - (p : ℝ)) * q k := by
      symm
      rw [sum_range_succ (fun k ↦ w k * (1 - (p : ℝ)) * q k), hsupp (d + 1) (by omega)]; simp
    rw [hs1, hs2, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by dsimp [W', q]; ring
  · intro s
    rw [iterDist, stepDist, PMF.bind_apply, tsum_sum_ennreal]
    have h1 : ∑' b' : Bool, iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) t (.inl b') *
        (PMF.pure (Sum.inl b' : Bool ⊕ E.toAlgorithm.State)) (.inr (envSt s.1 s.2.1 s.2.2)) =
        0 := by simp
    rw [h1, zero_add, hemb (.inr (envSt s.1 s.2.1 s.2.2))]
    rcases s with ⟨m', r', k'⟩
    by_cases hcond : m' = m + 1 ∧ r' = dyadicSize E.n₀ m - 1 ∧ k' ≤ dyadicSize E.n₀ m
    · obtain ⟨rfl, rfl, hk'⟩ := hcond
      simp only [hk', and_self, ↓reduceIte]
      have hrem : 0 ≤ 1 - E.qTrue m k' - E.qFalse m k' := by
        linarith [E.qTrue_add_qFalse_le_one m k' hk']
      have hterm : ∀ k ∈ range (d + 1),
          ENNReal.ofReal (w k) *
            ((Cslib.Probability.PMF.coin p).bind fun b ↦
              E.toAlgorithm.step (envSt m 0 k) b)
              (.inr (envSt (m + 1) (dyadicSize E.n₀ m - 1) k')) =
          ENNReal.ofReal ((if k + 1 = k' then w k * (p : ℝ) else 0) *
              (1 - E.qTrue m k' - E.qFalse m k') +
            (if k = k' then w k * (1 - (p : ℝ)) else 0) *
              (1 - E.qTrue m k' - E.qFalse m k')) := by
        intro k hk
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [PMF.bind_apply, tsum_bool, hstep0 k true hkd, hstep0 k false hkd]
        classical
        simp only [↓reduceIte, Bool.false_eq_true, add_zero, ternPMF_inr,
          Cslib.Probability.PMF.coin_apply]
        have heq1 : (envSt (E := E) (m + 1) (dyadicSize E.n₀ m - 1) k' =
            envSt (m + 1) (dyadicSize E.n₀ m - 1) (k + 1)) ↔ (k' = k + 1) := by
          simp [envSt_inj]
        have heq2 : (envSt (E := E) (m + 1) (dyadicSize E.n₀ m - 1) k' =
            envSt (m + 1) (dyadicSize E.n₀ m - 1) k) ↔ (k' = k) := by
          simp [envSt_inj]
        simp only [heq1, heq2]
        by_cases h1 : k' = k + 1 <;> by_cases h2 : k' = k
        · omega
        · subst k'
          simp only [↓reduceIte, show ¬ k + 1 = k by omega, show ¬ k = k + 1 by omega,
            zero_mul, add_zero, mul_zero, zero_add]
          rw [ENNReal.ofReal_mul (mul_nonneg (hw k) p.2.1), ENNReal.ofReal_mul (hw k)]; ring
        · subst k'
          simp only [↓reduceIte, show ¬ k = k + 1 by omega, show ¬ k + 1 = k by omega,
            zero_mul, zero_add, mul_zero, add_zero]
          rw [ENNReal.ofReal_mul (mul_nonneg (hw k) (sub_nonneg.mpr p.2.2)),
            ENNReal.ofReal_mul (hw k)]; ring
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      have hterm_nn : ∀ k ∈ range (d + 1),
          0 ≤ (if k + 1 = k' then w k * (p : ℝ) else 0) * (1 - E.qTrue m k' - E.qFalse m k') +
            (if k = k' then w k * (1 - (p : ℝ)) else 0) * (1 - E.qTrue m k' - E.qFalse m k') := by
        intro k _
        refine add_nonneg ?_ ?_
        · split_ifs
          · exact mul_nonneg (mul_nonneg (hw k) p.2.1) hrem
          · simp
        · split_ifs
          · exact mul_nonneg (mul_nonneg (hw k) (sub_nonneg.mpr p.2.2)) hrem
          · simp
      rw [sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hterm_nn]
      congr 1
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← add_mul]
      congr 1
      dsimp [W']
      congr 1
      · by_cases hk1 : 1 ≤ k'
        · simp only [hk1, ↓reduceIte]
          rw [sum_eq_single (k' - 1)]
          · simp [Nat.sub_add_cancel hk1]
          · intro k _ hk; simp [show k + 1 ≠ k' by omega]
          · intro hmem; exfalso; exact hmem (mem_range.mpr (by omega))
        · simp only [hk1, ↓reduceIte]
          exact sum_eq_zero fun k _ ↦ by simp [show k + 1 ≠ k' by omega]
      · by_cases hkd' : k' ≤ d
        · rw [sum_eq_single k']
          · simp
          · intro k _ hk; simp [hk]
          · intro hmem; exfalso; exact hmem (mem_range.mpr (by omega))
        · rw [hsupp k' (by omega), zero_mul]
          exact sum_eq_zero fun k hk ↦ by
            have := mem_range.mp hk; simp [show k ≠ k' by omega]
    · simp only [hcond, ↓reduceIte]
      refine sum_eq_zero fun k hk ↦ ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [PMF.bind_apply, tsum_bool, hstep0 k true hkd, hstep0 k false hkd]
      classical
      simp only [↓reduceIte, Bool.false_eq_true, add_zero, ternPMF_inr]
      have hne1 : ¬ envSt (E := E) m' r' k' = envSt (m + 1) (dyadicSize E.n₀ m - 1) (k + 1) := by
        rw [envSt_inj]; rintro ⟨rfl, rfl, rfl⟩; exact hcond ⟨rfl, rfl, by omega⟩
      have hne2 : ¬ envSt (E := E) m' r' k' = envSt (m + 1) (dyadicSize E.n₀ m - 1) k := by
        rw [envSt_inj]; rintro ⟨rfl, rfl, rfl⟩; exact hcond ⟨rfl, rfl, by omega⟩
      simp [hne1, hne2]

/-- Exact stage-`m` distribution invariant for `E.toAlgorithm` on `coin p`. -/
private theorem iterDist_stage (E : DyadicEnvelope) (p : I) :
    ∀ m : ℕ,
      iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (dyadicSize E.n₀ m) (.inl true) =
        ENNReal.ofReal (bernEval (dyadicSize E.n₀ m) (E.a m) p) ∧
      iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (dyadicSize E.n₀ m) (.inl false) =
        ENNReal.ofReal (1 - bernEval (dyadicSize E.n₀ m) (E.b m) p) ∧
      ∀ s : ℕ × ℕ × ℕ,
        iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (dyadicSize E.n₀ m)
            (.inr (envSt s.1 s.2.1 s.2.2)) =
          if s.1 = m + 1 ∧ s.2.1 = dyadicSize E.n₀ m - 1 ∧ s.2.2 ≤ dyadicSize E.n₀ m then
            ENNReal.ofReal (binomProb (dyadicSize E.n₀ m) p s.2.2 *
              (E.b m s.2.2 - E.a m s.2.2))
          else 0
  | 0 => by
    have hn0 : 1 ≤ E.n₀ := E.hn₀
    have hcount := iterDist_count_steps E p 0 0 (E.n₀ - 1) 0
      (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ by split_ifs <;> norm_num) (by
        intro s
        change (PMF.pure (Sum.inr (envSt 0 (E.n₀ - 1) 0) : Bool ⊕ E.toAlgorithm.State))
          (.inr (envSt s.1 s.2.1 s.2.2)) = _
        rcases s with ⟨m', r', k'⟩
        by_cases h : m' = 0 ∧ r' = E.n₀ - 1
        · obtain ⟨rfl, rfl⟩ := h
          by_cases hk0 : k' = 0
          · subst hk0; simp
          · simp only [zero_add, and_self, ↓reduceIte, hk0, ENNReal.ofReal_zero, PMF.pure_apply,
              Sum.inr.injEq, envSt_inj, true_and]
        · have hne : ¬ envSt (E := E) m' r' k' = envSt 0 (E.n₀ - 1) 0 := by
            rw [envSt_inj]; intro heq; exact h ⟨heq.1, heq.2.1⟩
          simp [PMF.pure_apply, h, hne])
    simp only [zero_add] at hcount
    set w0 : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0
    set w1 : ℕ → ℝ := fun k ↦
      ∑ j ∈ range (E.n₀ - 1 + 1), if j ≤ k then w0 (k - j) * binomProb (E.n₀ - 1) p j else 0
    have hw1_nn : ∀ k, 0 ≤ w1 k := fun k ↦ sum_nonneg fun j _ ↦ by
      split_ifs
      · exact mul_nonneg (by dsimp [w0]; split_ifs <;> norm_num) (binomProb_nonneg p.2.1 p.2.2)
      · exact le_rfl
    have hw1_supp : ∀ k, k > E.n₀ - 1 → w1 k = 0 := by
      intro k hk
      refine sum_eq_zero fun j hj ↦ ?_
      have hjd : j ≤ E.n₀ - 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      split_ifs with hjk
      · simp [w0, show k - j ≠ 0 by omega]
      · rfl
    have hdec := iterDist_decision_step E p (E.n₀ - 1) 0 (E.n₀ - 1) w1 hw1_nn hw1_supp
      hcount.2 (by rw [dyadicSize_zero]; omega)
    have hW'_eq : ∀ k ≤ E.n₀,
        ((if 1 ≤ k then w1 (k - 1) * (p : ℝ) else 0) + w1 k * (1 - (p : ℝ))) =
          binomProb E.n₀ p k := by
      intro k hk
      rw [pascal_conv_step (E.n₀ - 1) w0 (p : ℝ) k, show E.n₀ - 1 + 1 = E.n₀ by omega]
      rw [sum_eq_single k]
      · simp [w0]
      · intro j _ hjk; split_ifs with hjle
        · simp [w0, show k - j ≠ 0 by omega]
        · rfl
      · intro hmem; exfalso; exact hmem (mem_range.mpr (Nat.lt_succ_of_le hk))
    have h0_inl : ∀ b : Bool,
        iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (E.n₀ - 1) (.inl b) = 0 := by
      intro b; rw [hcount.1 b]
      change (PMF.pure (Sum.inr (envSt 0 (E.n₀ - 1) 0) : Bool ⊕ E.toAlgorithm.State)) (.inl b) = 0
      simp
    have hsz0 : dyadicSize E.n₀ 0 = E.n₀ := dyadicSize_zero E.n₀
    rw [hsz0]
    have hstep_n0 : E.n₀ = E.n₀ - 1 + 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep_n0, hdec.1 true, h0_inl true, zero_add]
      simp only [↓reduceIte, hsz0]
      congr 1
      rw [bernEval_eq_sum, ← hstep_n0]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [hW'_eq k (Nat.lt_succ_iff.mp (mem_range.mp hk))]; rfl
    · rw [hstep_n0, hdec.1 false, h0_inl false, zero_add]
      simp only [Bool.false_eq_true, ↓reduceIte, hsz0]
      congr 1
      have h1 : 1 - bernEval E.n₀ (E.b 0) p =
          ∑ k ∈ range (E.n₀ + 1), binomProb E.n₀ p k * (1 - E.b 0 k) := by
        rw [bernEval_eq_sum]; simp_rw [mul_sub, mul_one, sum_sub_distrib, sum_binomProb_eq_one]
      rw [← hstep_n0, h1]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [hW'_eq k (Nat.lt_succ_iff.mp (mem_range.mp hk))]; rfl
    · intro s
      rw [hstep_n0, hdec.2 s]
      simp only [hsz0, ← hstep_n0]
      by_cases hs : s.1 = 0 + 1 ∧ s.2.1 = E.n₀ - 1 ∧ s.2.2 ≤ E.n₀
      · rw [ite_eq_left hs, ite_eq_left hs]
        congr 1
        rw [hW'_eq s.2.2 hs.2.2]
        dsimp [qTrue, qFalse]; ring
      · simp [hs]
  | m + 1 => by
    have ih := iterDist_stage E p m
    set n := dyadicSize E.n₀ m
    have hn1 : 1 ≤ n := dyadicSize_pos E.hn₀ m
    set w0 : ℕ → ℝ := fun i ↦ if i ≤ n then binomProb n p i * (E.b m i - E.a m i) else 0
    have hw0_nn : ∀ i, 0 ≤ w0 i := fun i ↦ by
      dsimp [w0]
      split_ifs with hi
      · exact mul_nonneg (binomProb_nonneg p.2.1 p.2.2) (sub_nonneg.mpr (E.a_le_b m i hi))
      · exact le_rfl
    have hcount := iterDist_count_steps E p (m + 1) n (n - 1) 0 w0 hw0_nn (by
      intro s
      rw [ih.2.2 s, zero_add]
      by_cases h1 : s.1 = m + 1 ∧ s.2.1 = n - 1
      · by_cases h2 : s.2.2 ≤ n <;> simp [h1.1, h1.2, h2, w0]
      · simp only [h1, ↓reduceIte]
        have hnot : ¬ (s.1 = m + 1 ∧ s.2.1 = n - 1 ∧ s.2.2 ≤ n) := fun h ↦ h1 ⟨h.1, h.2.1⟩
        simp [hnot])
    set w1 : ℕ → ℝ := fun k ↦
      ∑ j ∈ range (n - 1 + 1), if j ≤ k then w0 (k - j) * binomProb (n - 1) p j else 0
    have hw1_nn : ∀ k, 0 ≤ w1 k := fun k ↦ sum_nonneg fun j _ ↦ by
      split_ifs
      · exact mul_nonneg (hw0_nn _) (binomProb_nonneg p.2.1 p.2.2)
      · exact le_rfl
    have hw1_supp : ∀ k, k > 2 * n - 1 → w1 k = 0 := by
      intro k hk
      refine sum_eq_zero fun j hj ↦ ?_
      have hjd : j ≤ n - 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      split_ifs with hjk
      · simp [w0, show ¬ k - j ≤ n by omega]
      · rfl
    have hdec := iterDist_decision_step E p (n + (n - 1)) (m + 1) (2 * n - 1) w1 hw1_nn hw1_supp
      hcount.2 (by rw [dyadicSize_succ]; omega)
    have hW'_eq : ∀ k ≤ 2 * n,
        ((if 1 ≤ k then w1 (k - 1) * (p : ℝ) else 0) + w1 k * (1 - (p : ℝ))) =
          binomProb (2 * n) p k * (hgAvg n (E.b m) k - hgAvg n (E.a m) k) := by
      intro k hk
      rw [pascal_conv_step (n - 1) w0 (p : ℝ) k, show n - 1 + 1 = n by omega]
      have hreidx : ∑ j ∈ range (n + 1), (if j ≤ k then w0 (k - j) * binomProb n p j else 0) =
          ∑ i ∈ range (n + 1), (if i ≤ k then w0 i * binomProb n p (k - i) else 0) := by
        have hs1 : ∑ j ∈ range (n + 1), (if j ≤ k then w0 (k - j) * binomProb n p j else 0) =
            ∑ j ∈ range (k + 1), w0 (k - j) * binomProb n p j := by
          by_cases hkn : k ≤ n
          · rw [← sum_subset (range_mono (Nat.succ_le_succ hkn))]
            · exact sum_congr rfl fun j hj ↦ by simp [Nat.lt_succ_iff.mp (mem_range.mp hj)]
            · intro j _ hj; simp [show ¬ j ≤ k by intro h; exact hj (mem_range.mpr (by omega))]
          · rw [sum_subset (range_mono (show n + 1 ≤ k + 1 by omega))]
            · exact sum_congr rfl fun j hj ↦ by simp [show j ≤ k by have := mem_range.mp hj; omega]
            · intro j _ hj
              have hgt : n < j := by by_contra h; exact hj (mem_range.mpr (by omega))
              simp [binomProb_eq_zero_of_lt hgt]
        have hs2 : ∑ i ∈ range (n + 1), (if i ≤ k then w0 i * binomProb n p (k - i) else 0) =
            ∑ i ∈ range (k + 1), w0 i * binomProb n p (k - i) := by
          by_cases hkn : k ≤ n
          · rw [← sum_subset (range_mono (Nat.succ_le_succ hkn))]
            · exact sum_congr rfl fun i hi ↦ by simp [Nat.lt_succ_iff.mp (mem_range.mp hi)]
            · intro i _ hi; simp [show ¬ i ≤ k by intro h; exact hi (mem_range.mpr (by omega))]
          · rw [sum_subset (range_mono (show n + 1 ≤ k + 1 by omega))]
            · exact sum_congr rfl fun i hi ↦ by simp [show i ≤ k by have := mem_range.mp hi; omega]
            · intro i _ hi
              simp [w0, show ¬ i ≤ n by intro h; exact hi (mem_range.mpr (by omega))]
        rw [hs1, hs2, ← sum_range_reflect (fun i ↦ w0 i * binomProb n p (k - i)) (k + 1)]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [show k + 1 - 1 - j = k - j by omega, Nat.sub_sub_self hjk]
      rw [hreidx, ← hgAvg_sub, hgAvg_eq_sum, mul_sum]
      have hch_pos : ((2 * n).choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne'
      refine sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      by_cases hik : i ≤ k
      · simp only [hik, ↓reduceIte, w0, hin, hgWeight_eq_ite]
        by_cases hkin : k - i ≤ n
        · simp only [binomProb_eq_choose_mul]
          have hexp1 : (p : ℝ) ^ k = (p : ℝ) ^ i * (p : ℝ) ^ (k - i) := by
            rw [← pow_add, Nat.add_sub_cancel' hik]
          have hexp2 : (1 - (p : ℝ)) ^ (2 * n - k) =
              (1 - (p : ℝ)) ^ (n - i) * (1 - (p : ℝ)) ^ (n - (k - i)) := by
            rw [← pow_add]; congr 1; omega
          rw [hexp1, hexp2]; field_simp [hch_pos]
        · simp [binomProb_eq_zero_of_lt (show n < k - i by omega),
            Nat.choose_eq_zero_of_lt (show n < k - i by omega)]
      · simp [hgWeight_eq_zero_of_gt hik, hik]
    have hsz2 : dyadicSize E.n₀ (m + 1) = 2 * n := dyadicSize_succ E.n₀ m
    have hsz : 2 * n = n + (n - 1) + 1 := by omega
    rw [hsz2]
    refine ⟨?_, ?_, ?_⟩
    · rw [hsz, hdec.1 true, hcount.1 true, ih.1]
      simp only [↓reduceIte, hsz2]
      have hterm : ∀ k ∈ range (2 * n + 1),
          ((if 1 ≤ k then w1 (k - 1) * (p : ℝ) else 0) + w1 k * (1 - (p : ℝ))) *
            E.qTrue (m + 1) k =
          binomProb (2 * n) p k * (E.a (m + 1) k - hgAvg n (E.a m) k) := by
        intro k hk
        have hk2n : k ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [hW'_eq k hk2n]; dsimp [qTrue]
        split_ifs with hd
        · have h1 := E.a_mono m k (by rw [dyadicSize_succ]; exact hk2n)
          have h2 := E.a_le_b (m + 1) k (by rw [dyadicSize_succ]; exact hk2n)
          have h3 := E.b_mono m k (by rw [dyadicSize_succ]; exact hk2n)
          rw [hd, show E.a (m + 1) k - hgAvg n (E.a m) k = 0 by linarith]; ring
        · rw [mul_assoc, mul_div_cancel₀ _ hd]
      rw [sum_congr rfl fun k hk ↦ hterm k hk]
      have hnn1 : 0 ≤ bernEval n (E.a m) p :=
        sum_nonneg fun k hk ↦ mul_nonneg (binomProb_nonneg p.2.1 p.2.2)
          (E.a_nonneg m k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
      have hnn2 : 0 ≤ ∑ k ∈ range (2 * n + 1),
          binomProb (2 * n) p k * (E.a (m + 1) k - hgAvg n (E.a m) k) :=
        sum_nonneg fun k hk ↦ mul_nonneg (binomProb_nonneg p.2.1 p.2.2)
          (sub_nonneg.mpr (E.a_mono m k (by
            rw [dyadicSize_succ]
            exact Nat.lt_succ_iff.mp (mem_range.mp hk))))
      rw [← ENNReal.ofReal_add hnn1 hnn2]
      congr 1
      have hsub : ∑ k ∈ range (2 * n + 1),
            binomProb (2 * n) p k * (E.a (m + 1) k - hgAvg n (E.a m) k) =
          bernEval (2 * n) (E.a (m + 1)) p - bernEval (2 * n) (hgAvg n (E.a m)) p := by
        rw [← bernEval_eq_sum, bernEval_sub]
      rw [hsub, bernEval_hgAvg, ← hsz]; ring
    · rw [hsz, hdec.1 false, hcount.1 false, ih.2.1]
      simp only [Bool.false_eq_true, ↓reduceIte, hsz2]
      have hterm : ∀ k ∈ range (2 * n + 1),
          ((if 1 ≤ k then w1 (k - 1) * (p : ℝ) else 0) + w1 k * (1 - (p : ℝ))) *
            E.qFalse (m + 1) k =
          binomProb (2 * n) p k * (hgAvg n (E.b m) k - E.b (m + 1) k) := by
        intro k hk
        have hk2n : k ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [hW'_eq k hk2n]; dsimp [qFalse]
        split_ifs with hd
        · have h1 := E.a_mono m k (by rw [dyadicSize_succ]; exact hk2n)
          have h2 := E.a_le_b (m + 1) k (by rw [dyadicSize_succ]; exact hk2n)
          have h3 := E.b_mono m k (by rw [dyadicSize_succ]; exact hk2n)
          rw [hd, show hgAvg n (E.b m) k - E.b (m + 1) k = 0 by linarith]; ring
        · rw [mul_assoc, mul_div_cancel₀ _ hd]
      rw [sum_congr rfl fun k hk ↦ hterm k hk]
      have hnn1 : 0 ≤ 1 - bernEval n (E.b m) p := by
        rw [sub_nonneg, ← sum_binomProb_eq_one n p]
        exact sum_le_sum fun k hk ↦ mul_le_of_le_one_right (binomProb_nonneg p.2.1 p.2.2)
          (E.b_le_one m k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
      have hnn2 : 0 ≤ ∑ k ∈ range (2 * n + 1),
          binomProb (2 * n) p k * (hgAvg n (E.b m) k - E.b (m + 1) k) :=
        sum_nonneg fun k hk ↦ mul_nonneg (binomProb_nonneg p.2.1 p.2.2)
          (sub_nonneg.mpr (E.b_mono m k (by
            rw [dyadicSize_succ]
            exact Nat.lt_succ_iff.mp (mem_range.mp hk))))
      rw [← ENNReal.ofReal_add hnn1 hnn2]
      congr 1
      have hsub : ∑ k ∈ range (2 * n + 1),
            binomProb (2 * n) p k * (hgAvg n (E.b m) k - E.b (m + 1) k) =
          bernEval (2 * n) (hgAvg n (E.b m)) p - bernEval (2 * n) (E.b (m + 1)) p := by
        rw [← bernEval_eq_sum, bernEval_sub]
      rw [hsub, bernEval_hgAvg, ← hsz]; ring
    · intro s
      rw [hsz, hdec.2 s]
      simp only [hsz2, ← hsz]
      by_cases hs : s.1 = m + 1 + 1 ∧ s.2.1 = 2 * n - 1 ∧ s.2.2 ≤ 2 * n
      · rw [ite_eq_left hs, ite_eq_left hs]
        congr 1
        rw [hW'_eq s.2.2 hs.2.2]; dsimp [qTrue, qFalse]
        split_ifs with hd
        · have h1 := E.a_mono m s.2.2 (by rw [dyadicSize_succ]; exact hs.2.2)
          have h2 := E.a_le_b (m + 1) s.2.2 (by rw [dyadicSize_succ]; exact hs.2.2)
          have h3 := E.b_mono m s.2.2 (by rw [dyadicSize_succ]; exact hs.2.2)
          rw [hd, show E.b (m + 1) s.2.2 - E.a (m + 1) s.2.2 = 0 by linarith]; ring
        · change binomProb (2 * n) (p : ℝ) s.2.2 *
              (hgAvg (dyadicSize E.n₀ m) (E.b m) s.2.2 - hgAvg (dyadicSize E.n₀ m) (E.a m) s.2.2) *
              _ = _
          field_simp [hd]; ring
      · simp [hs]

theorem toAlgorithm_run_true (E : DyadicEnvelope) (p : I) (m : ℕ) :
    E.toAlgorithm.run (Cslib.Probability.PMF.coin p) (dyadicSize E.n₀ m) (some true) =
      ENNReal.ofReal (bernEval (dyadicSize E.n₀ m) (E.a m) p) := by
  rw [run_some_eq_iterDist]
  exact (iterDist_stage E p m).1

theorem toAlgorithm_run_none (E : DyadicEnvelope) (p : I) (m : ℕ) :
    E.toAlgorithm.run (Cslib.Probability.PMF.coin p) (dyadicSize E.n₀ m) none =
      ENNReal.ofReal (bernEval (dyadicSize E.n₀ m) (fun k ↦ E.b m k - E.a m k) p) := by
  rw [run_none_eq_tsum_iterDist]
  change ∑' s : ℕ × ℕ × ℕ,
    iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (dyadicSize E.n₀ m)
      (.inr (envSt s.1 s.2.1 s.2.2)) = _
  have hrew : ∀ s : ℕ × ℕ × ℕ,
      iterDist E.toAlgorithm (Cslib.Probability.PMF.coin p) (dyadicSize E.n₀ m)
          (.inr (envSt s.1 s.2.1 s.2.2)) =
        if s.1 = m + 1 ∧ s.2.1 = dyadicSize E.n₀ m - 1 then
          if s.2.2 ≤ dyadicSize E.n₀ m then
            ENNReal.ofReal (binomProb (dyadicSize E.n₀ m) p s.2.2 * (E.b m s.2.2 - E.a m s.2.2))
          else 0
        else 0 := by
    intro s
    rw [(iterDist_stage E p m).2.2 s]
    by_cases h1 : s.1 = m + 1 ∧ s.2.1 = dyadicSize E.n₀ m - 1
    · by_cases h2 : s.2.2 ≤ dyadicSize E.n₀ m <;> simp [h1.1, h1.2, h2]
    · have hnot : ¬ (s.1 = m + 1 ∧ s.2.1 = dyadicSize E.n₀ m - 1 ∧
          s.2.2 ≤ dyadicSize E.n₀ m) := fun h ↦ h1 ⟨h.1, h.2.1⟩
      simp [h1, hnot]
  simp_rw [hrew]
  rw [tsum_triple_eq (f := fun k ↦ if k ≤ dyadicSize E.n₀ m then
    ENNReal.ofReal (binomProb (dyadicSize E.n₀ m) p k * (E.b m k - E.a m k)) else 0)]
  rw [tsum_eq_sum (s := range (dyadicSize E.n₀ m + 1)) fun k hk ↦ by
    simp [show ¬ k ≤ dyadicSize E.n₀ m by intro h; exact hk (mem_range.mpr (Nat.lt_succ_of_le h))]]
  rw [sum_congr rfl fun k hk ↦ ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k hk ↦ mul_nonneg (binomProb_nonneg p.2.1 p.2.2)
    (sub_nonneg.mpr (E.a_le_b m k (Nat.lt_succ_iff.mp (mem_range.mp hk))))]
  rfl

/-- Exponential envelope gap implies an exponential trial-count tail for `E.toAlgorithm`. -/
theorem toAlgorithm_hasExpTail (E : DyadicEnvelope) (p : I) {C₀ ρ₀ : ℝ}
    (hC₀ : 1 ≤ C₀) (hρ₀0 : 0 < ρ₀) (hρ₀1 : ρ₀ < 1)
    (hgap : ∀ m : ℕ,
      bernEval (dyadicSize E.n₀ m) (fun k ↦ E.b m k - E.a m k) p ≤
        C₀ * ρ₀ ^ (dyadicSize E.n₀ m)) :
    E.toAlgorithm.HasExpTail (Cslib.Probability.PMF.coin p)
      (max C₀ (1 / ρ₀ ^ E.n₀)) (Real.sqrt ρ₀) := by
  intro k
  set C := max C₀ (1 / ρ₀ ^ E.n₀)
  set ρ := Real.sqrt ρ₀
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρ₀0
  have hρ_le : ρ ≤ 1 := by rw [Real.sqrt_le_one]; exact hρ₀1.le
  by_cases hk : k < E.n₀
  · refine le_trans (PMF.coe_le_one _ _) ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : ρ₀ ^ E.n₀ ≤ ρ ^ k := by
      rw [show ρ₀ ^ E.n₀ = ρ ^ (2 * E.n₀) by rw [pow_mul, Real.sq_sqrt hρ₀0.le]]
      exact pow_le_pow_of_le_one hρ_pos.le hρ_le (by omega)
    have hpos : 0 < ρ₀ ^ E.n₀ := pow_pos hρ₀0 E.n₀
    calc (1 : ℝ) = (1 / ρ₀ ^ E.n₀) * ρ₀ ^ E.n₀ := by field_simp [hpos.ne']
      _ ≤ C * ρ ^ k := mul_le_mul (le_max_right _ _) hpow hpos.le
          (le_trans (by positivity) (le_max_right _ _))
  · push Not at hk
    have hex : ∃ m : ℕ, dyadicSize E.n₀ m ≤ k ∧ k < dyadicSize E.n₀ (m + 1) := by
      have hex_gt : ∃ m : ℕ, k < dyadicSize E.n₀ m := by
        refine ⟨k + 1, ?_⟩
        have hmul : 1 * (k + 1) ≤ E.n₀ * 2 ^ (k + 1) :=
          Nat.mul_le_mul E.hn₀ (Nat.le_of_lt Nat.lt_two_pow_self)
        rw [dyadicSize_eq_mul_two_pow]; omega
      classical
      let M := Nat.find hex_gt
      have hM_gt : k < dyadicSize E.n₀ M := Nat.find_spec hex_gt
      have hM_pos : 0 < M := by
        by_contra h0
        have hM0 : M = 0 := by omega
        rw [hM0, dyadicSize_zero] at hM_gt; omega
      refine ⟨M - 1, ?_, ?_⟩
      · have hnot := Nat.find_min hex_gt (show M - 1 < M by omega); omega
      · rwa [show M - 1 + 1 = M by omega]
    obtain ⟨m, hml, hmu⟩ := hex
    have hanti : E.toAlgorithm.run (Cslib.Probability.PMF.coin p) k none ≤
        E.toAlgorithm.run (Cslib.Probability.PMF.coin p) (dyadicSize E.n₀ m) none :=
      E.toAlgorithm.antitone_run_none (Cslib.Probability.PMF.coin p) hml
    rw [toAlgorithm_run_none] at hanti
    refine le_trans hanti (ENNReal.ofReal_le_ofReal ?_)
    have hpow : ρ₀ ^ dyadicSize E.n₀ m ≤ ρ ^ k := by
      rw [show ρ₀ ^ dyadicSize E.n₀ m = ρ ^ (2 * dyadicSize E.n₀ m) by
        rw [pow_mul, Real.sq_sqrt hρ₀0.le]]
      rw [dyadicSize_succ] at hmu
      exact pow_le_pow_of_le_one hρ_pos.le hρ_le hmu.le
    calc
      bernEval (dyadicSize E.n₀ m) (fun j ↦ E.b m j - E.a m j) p
          ≤ C₀ * ρ₀ ^ dyadicSize E.n₀ m := hgap m
      _ ≤ C * ρ ^ k := mul_le_mul (le_max_left _ _) hpow (pow_nonneg hρ₀0.le _)
          (le_trans (by linarith) (le_max_left _ _))

/-- If the envelope brackets `q` and its gap tends to `0`, then `E.toAlgorithm` generates `coin q`.
-/
theorem toAlgorithm_generates (E : DyadicEnvelope) (p q : I)
    (hnone : Tendsto (fun n ↦ E.toAlgorithm.run (Cslib.Probability.PMF.coin p) n none)
      atTop (𝓝 0))
    (ha_le : ∀ m, bernEval (dyadicSize E.n₀ m) (E.a m) p ≤ (q : ℝ))
    (hq_le : ∀ m, (q : ℝ) ≤ bernEval (dyadicSize E.n₀ m) (E.b m) p)
    (hgap : Tendsto (fun m ↦ bernEval (dyadicSize E.n₀ m) (fun k ↦ E.b m k - E.a m k) p)
      atTop (𝓝 0)) :
    E.toAlgorithm.Generates (Cslib.Probability.PMF.coin p) (Cslib.Probability.PMF.coin q) := by
  refine CoinAlgorithm.generates_coin_of_tendsto_true hnone ?_
  rw [CoinAlgorithm.outputProb_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    have hm : n ≤ dyadicSize E.n₀ n := by
      calc n = 1 * n := (one_mul n).symm
        _ ≤ E.n₀ * 2 ^ n := Nat.mul_le_mul E.hn₀ (Nat.le_of_lt Nat.lt_two_pow_self)
    calc
      E.toAlgorithm.run (Cslib.Probability.PMF.coin p) n (some true)
          ≤ E.toAlgorithm.run (Cslib.Probability.PMF.coin p) (dyadicSize E.n₀ n) (some true) :=
            E.toAlgorithm.monotone_run_some _ true hm
      _ = ENNReal.ofReal (bernEval (dyadicSize E.n₀ n) (E.a n) p) := toAlgorithm_run_true E p n
      _ ≤ ENNReal.ofReal (q : ℝ) := ENNReal.ofReal_le_ofReal (ha_le n)
  · have hlim_a : Tendsto (fun m ↦ bernEval (dyadicSize E.n₀ m) (E.a m) p) atTop (𝓝 (q : ℝ)) := by
      have hlow : ∀ m, (q : ℝ) - bernEval (dyadicSize E.n₀ m) (fun k ↦ E.b m k - E.a m k) p ≤
          bernEval (dyadicSize E.n₀ m) (E.a m) p := by
        intro m
        have hsub : bernEval (dyadicSize E.n₀ m) (fun k ↦ E.b m k - E.a m k) p =
            bernEval (dyadicSize E.n₀ m) (E.b m) p - bernEval (dyadicSize E.n₀ m) (E.a m) p :=
          bernEval_sub _ _ _ _
        linarith [hq_le m]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hgap) tendsto_const_nhds hlow ha_le
    have hlim_of : Tendsto
        (fun m ↦ E.toAlgorithm.run (Cslib.Probability.PMF.coin p) (dyadicSize E.n₀ m) (some true))
        atTop (𝓝 (ENNReal.ofReal (q : ℝ))) := by
      simp_rw [toAlgorithm_run_true]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_a
    exact le_of_tendsto hlim_of (Eventually.of_forall fun m ↦
      le_iSup (fun n ↦ E.toAlgorithm.run (Cslib.Probability.PMF.coin p) n (some true))
        (dyadicSize E.n₀ m))

end DyadicEnvelope

end BernsteinEnvelope

end Papers.arxiv_2211_04981
