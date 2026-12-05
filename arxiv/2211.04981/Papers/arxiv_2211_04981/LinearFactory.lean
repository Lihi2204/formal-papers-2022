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

public import Papers.arxiv_2211_04981.CoinCompose
public import Papers.arxiv_2211_04981.DoubleFactory
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Linear, Affine, and Reciprocal Bernoulli Factories

Building on `DoubleFactory` (`p ↦ 2p`) and `CoinCompose` (`CoinAlgorithm.compose`), this module
constructs exact Bernoulli factories with uniform exponential trial-count tails for:

* `oneFlipAffine`: 1-flip convex combinations `p ↦ p * α + (1 - p) * β`;
* `scaleFactory`: `p ↦ C * p` on `[0, (1 - η) / C]`;
* `affineFactory`: `p ↦ a * p + b` on `{p ∈ [0, 1] | a * p + b ∈ [η, 1 - η]}`;
* `invFactory`: `r ↦ ε / (2 * r)` on `[ε, 1]`.

## Main definitions

* `Papers.arxiv_2211_04981.LinearFactory.oneFlipAffine`: 1-flip convex combination factory.
* `Papers.arxiv_2211_04981.LinearFactory.scaleFactory`: exact scaling factory `p ↦ C * p`.
* `Papers.arxiv_2211_04981.LinearFactory.affineFactory`: exact affine factory `p ↦ a * p + b`.
* `Papers.arxiv_2211_04981.LinearFactory.geomAndLoop`: geometric loop `y ↦ q / (1 - (1 - q) * y)`.
* `Papers.arxiv_2211_04981.LinearFactory.invFactory`: exact reciprocal factory `r ↦ ε / (2 * r)`.

## Main results

* `mix_hasExpTail`, `mix_generates`
* `scaleFactory_hasExpTail`, `scaleFactory_generates`
* `affineFactory_hasExpTail`, `affineFactory_generates`
* `invFactory_hasExpTail`, `invFactory_generates`
-/

public section

open scoped ENNReal unitInterval BigOperators
open Filter Topology Finset

namespace Papers.arxiv_2211_04981

namespace LinearFactory

/-! ### Auxiliary combinator lemmas -/

/-- Uniform exponential tail is preserved by discrete mixtures. -/
theorem mix_hasExpTail {ι α : Type} {w : PMF ι} {A : ι → CoinAlgorithm α} {c : PMF Bool}
    {C ρ : ℝ} (hA : ∀ i, (A i).HasExpTail c C ρ) :
    (CoinAlgorithm.mix w A).HasExpTail c C ρ := by
  intro k
  rw [CoinAlgorithm.run_mix, PMF.bind_apply]
  calc
    ∑' i : ι, w i * (A i).run c k none
        ≤ ∑' i : ι, w i * ENNReal.ofReal (C * ρ ^ k) :=
          tsum_le_tsum fun i ↦ mul_le_mul_right (hA i k) (w i)
    _ = (∑' i : ι, w i) * ENNReal.ofReal (C * ρ ^ k) := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (C * ρ ^ k) := by rw [w.tsum_coe, one_mul]

/-- Output distribution of a discrete mixture of coin algorithms. -/
theorem mix_generates {ι α : Type} {w : PMF ι} {A : ι → CoinAlgorithm α} {c : PMF Bool}
    {q : ι → PMF α} (hA : ∀ i, (A i).Generates c (q i)) :
    (CoinAlgorithm.mix w A).Generates c (w.bind q) := by
  intro a
  rw [CoinAlgorithm.outputProb_mix, PMF.bind_apply]
  exact tsum_congr fun i ↦ by rw [hA i a]

/-- One-flip affine coin: read one oracle bit `b` and output `Bern(α)` if `b`, else `Bern(β)`. -/
noncomputable def oneFlipAffine (α β : I) : CoinAlgorithm Bool where
  State := Unit
  init := PMF.pure (.inr ())
  step _ b := (Cslib.Probability.PMF.coin (if b then α else β)).map Sum.inl

theorem run_oneFlipAffine_zero (α β : I) (c : PMF Bool) :
    (oneFlipAffine α β).run c 0 = PMF.pure none := by
  simp [CoinAlgorithm.run_eq_bind, oneFlipAffine]

theorem run_oneFlipAffine_succ (α β : I) (c : PMF Bool) (n : ℕ) :
    (oneFlipAffine α β).run c (n + 1) =
      c.bind fun b ↦ (Cslib.Probability.PMF.coin (if b then α else β)).map some := by
  simp only [CoinAlgorithm.run_eq_bind, oneFlipAffine, PMF.pure_bind,
    CoinAlgorithm.runFrom_succ_inr, PMF.bind_map]
  refine congrArg c.bind (funext fun b ↦ ?_)
  have hcomp : (CoinAlgorithm.runFrom
      (fun (_ : Unit) (b : Bool) ↦
        (Cslib.Probability.PMF.coin (if b then α else β)).map Sum.inl) c n ∘ Sum.inl) =
      fun a ↦ PMF.pure (some a) :=
    funext fun a ↦ CoinAlgorithm.runFrom_inl _ c n a
  rw [hcomp]
  rfl

theorem oneFlipAffine_hasExpTail (α β : I) (c : PMF Bool) :
    (oneFlipAffine α β).HasExpTail c 2 (1 / 2) := by
  intro k
  cases k with
  | zero =>
    rw [run_oneFlipAffine_zero, PMF.pure_apply_self, pow_zero, mul_one]
    exact le_trans (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) le_rfl
  | succ k =>
    rw [run_oneFlipAffine_succ, PMF.bind_apply]
    simp [PMF.map_apply]

theorem oneFlipAffine_generates (α β p : I) :
    (oneFlipAffine α β).Generates (Cslib.Probability.PMF.coin p)
      (Cslib.Probability.PMF.coin ⟨(p : ℝ) * α + (1 - (p : ℝ)) * β,
        add_nonneg (mul_nonneg p.2.1 α.2.1) (mul_nonneg (sub_nonneg.mpr p.2.2) β.2.1),
        by nlinarith [p.2.1, p.2.2, α.2.1, α.2.2, β.2.1, β.2.2]⟩) := by
  have hnone : Tendsto (fun n ↦ (oneFlipAffine α β).run (Cslib.Probability.PMF.coin p) n none)
      atTop (𝓝 0) :=
    CoinAlgorithm.tendsto_run_none_of_hasExpTail (by norm_num) (by norm_num)
      (oneFlipAffine_hasExpTail α β _)
  refine CoinAlgorithm.generates_coin_of_tendsto_true hnone ?_
  rw [CoinAlgorithm.outputProb_eq_iSup]
  have h1 : (oneFlipAffine α β).run (Cslib.Probability.PMF.coin p) 1 (some true) =
      ENNReal.ofReal ((p : ℝ) * α + (1 - (p : ℝ)) * β) := by
    rw [run_oneFlipAffine_succ, PMF.bind_apply, tsum_bool]
    simp only [PMF.map_apply, Option.some.injEq, tsum_bool, Bool.true_eq_false, ↓reduceIte,
      Bool.false_eq_true, zero_add, Cslib.Probability.PMF.coin_apply]
    rw [← ENNReal.ofReal_mul p.2.1, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2), add_comm,
      ← ENNReal.ofReal_add (mul_nonneg p.2.1 α.2.1) (mul_nonneg (sub_nonneg.mpr p.2.2) β.2.1)]
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    cases n with
    | zero => rw [run_oneFlipAffine_zero]; simp
    | succ n => rw [← h1]; simp [run_oneFlipAffine_succ]
  · rw [← h1]
    exact le_iSup (fun n ↦ (oneFlipAffine α β).run (Cslib.Probability.PMF.coin p) n (some true)) 1

/-! ### Linear scaling factory (`p ↦ C * p`) -/

private noncomputable def scaleAlpha {C : ℝ} (hC : 0 < C) : I :=
  let m : ℕ := Nat.ceil C
  ⟨C / (2 : ℝ) ^ m, div_nonneg hC.le (by positivity),
    (div_le_one (by positivity)).mpr
      (le_trans (Nat.le_ceil C) (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self))⟩

private noncomputable def iterDouble (α : I) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ℕ → CoinAlgorithm Bool
  | 0 => oneFlipAffine α ⟨0, le_rfl, zero_le_one⟩
  | j + 1 => CoinAlgorithm.compose (BernsteinEnvelope.doubleFactory hε0 hε1)
      (iterDouble α hε0 hε1 j)

/-- Exact scaling factory mapping `Bern(p)` to `Bern(C * p)` on `[0, (1 - η) / C]`. -/
noncomputable def scaleFactory {C η : ℝ} (hC : 0 < C) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    CoinAlgorithm Bool :=
  iterDouble (scaleAlpha hC) (ε := η / 4) (by linarith) (by linarith) (Nat.ceil C)

private theorem iterDouble_val_le_one {C η : ℝ} (hC : 0 < C) (hη0 : 0 < η) {j : ℕ}
    (hj : j ≤ Nat.ceil C) {p : I} (hp : (p : ℝ) ≤ (1 - η) / C) :
    (2 : ℝ) ^ j * ((scaleAlpha hC : ℝ) * (p : ℝ)) ≤ 1 := by
  have hCp : C * (p : ℝ) ≤ 1 - η := by linarith [(le_div_iff₀ hC).mp hp]
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (Nat.ceil C) := pow_le_pow_right₀ (by norm_num) hj
  have hdiv : (2 : ℝ) ^ j / (2 : ℝ) ^ (Nat.ceil C) ≤ 1 := (div_le_one (by positivity)).mpr hpow
  have hval : (2 : ℝ) ^ j * ((scaleAlpha hC : ℝ) * (p : ℝ)) =
      ((2 : ℝ) ^ j / (2 : ℝ) ^ (Nat.ceil C)) * (C * (p : ℝ)) := by
    dsimp [scaleAlpha]; ring
  rw [hval]
  nlinarith [mul_nonneg hC.le p.2.1]

private theorem iterDouble_spec {C η : ℝ} (hC : 0 < C) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∀ j (hj : j ≤ Nat.ceil C), ∃ K ≥ (1 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (p : I) (hp : (p : ℝ) ≤ (1 - η) / C),
        (iterDouble (scaleAlpha hC) (ε := η / 4) (by linarith) (by linarith) j).HasExpTail
          (Cslib.Probability.PMF.coin p) K ρ ∧
        (iterDouble (scaleAlpha hC) (ε := η / 4) (by linarith) (by linarith) j).Generates
          (Cslib.Probability.PMF.coin p)
          (Cslib.Probability.PMF.coin ⟨(2 : ℝ) ^ j * ((scaleAlpha hC : ℝ) * (p : ℝ)),
            mul_nonneg (by positivity) (mul_nonneg (scaleAlpha hC).2.1 p.2.1),
            iterDouble_val_le_one hC hη0 hj hp⟩) := by
  intro j
  induction j with
  | zero =>
    intro hj
    refine ⟨2, by norm_num, 1 / 2, by norm_num, by norm_num, fun p hp ↦ ?_⟩
    refine ⟨oneFlipAffine_hasExpTail _ _ _, ?_⟩
    have hgen := oneFlipAffine_generates (scaleAlpha hC) ⟨0, le_rfl, zero_le_one⟩ p
    have heq : (⟨(p : ℝ) * (scaleAlpha hC : ℝ) + (1 - (p : ℝ)) * (0 : ℝ),
        add_nonneg (mul_nonneg p.2.1 (scaleAlpha hC).2.1)
          (mul_nonneg (sub_nonneg.mpr p.2.2) le_rfl),
        by nlinarith [p.2.1, p.2.2, (scaleAlpha hC).2.1, (scaleAlpha hC).2.2]⟩ : I) =
        ⟨(2 : ℝ) ^ 0 * ((scaleAlpha hC : ℝ) * (p : ℝ)),
          mul_nonneg (by positivity) (mul_nonneg (scaleAlpha hC).2.1 p.2.1),
          iterDouble_val_le_one hC hη0 hj hp⟩ := by
      ext; simp [mul_comm]
    rw [heq] at hgen
    exact hgen
  | succ j ih =>
    intro hjm
    obtain ⟨Kj, hKj, ρj, hρj0, hρj1, hj⟩ := ih (Nat.le_of_succ_le hjm)
    obtain ⟨Cd, hCd, ρd, hρd0, hρd1, hd⟩ :=
      BernsteinEnvelope.doubleFactory_hasExpTail (ε := η / 4) (by linarith) (by linarith)
    obtain ⟨K', hK', ρ', hρ'0, hρ'1, hcomp⟩ :=
      CoinAlgorithm.compose_hasExpTail_constants hCd hρd0 hρd1 hKj hρj0 hρj1
    refine ⟨K', hK', ρ', hρ'0, hρ'1, fun p hp ↦ ?_⟩
    obtain ⟨htail_j, hgen_j⟩ := hj p hp
    have hCp : C * (p : ℝ) ≤ 1 - η := by linarith [(le_div_iff₀ hC).mp hp]
    have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (Nat.ceil C) := pow_le_pow_right₀ (by norm_num) hjm
    have hqj_le : (2 : ℝ) ^ j * ((scaleAlpha hC : ℝ) * (p : ℝ)) ≤ 1 / 2 - 2 * (η / 4) := by
      have h1 : 2 * ((2 : ℝ) ^ j * ((scaleAlpha hC : ℝ) * (p : ℝ))) =
          ((2 : ℝ) ^ (j + 1) / (2 : ℝ) ^ (Nat.ceil C)) * (C * (p : ℝ)) := by
        dsimp [scaleAlpha]; rw [pow_succ]; ring
      have hdiv : (2 : ℝ) ^ (j + 1) / (2 : ℝ) ^ (Nat.ceil C) ≤ 1 :=
        (div_le_one (by positivity)).mpr hpow
      nlinarith [mul_nonneg hC.le p.2.1]
    set qj : I := ⟨(2 : ℝ) ^ j * ((scaleAlpha hC : ℝ) * (p : ℝ)),
      mul_nonneg (by positivity) (mul_nonneg (scaleAlpha hC).2.1 p.2.1),
      iterDouble_val_le_one hC hη0 (Nat.le_of_succ_le hjm) hp⟩
    have htail' :
        (iterDouble (scaleAlpha hC) (ε := η / 4) (by linarith) (by linarith) (j + 1)).HasExpTail
          (Cslib.Probability.PMF.coin p) K' ρ' :=
      hcomp _ _ (Cslib.Probability.PMF.coin p) (Cslib.Probability.PMF.coin qj)
        hgen_j (hd qj hqj_le) htail_j
    refine ⟨htail', ?_⟩
    have hnone := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρ'0.le hρ'1 htail'
    have hd_gen := BernsteinEnvelope.doubleFactory_generates (ε := η / 4) (by linarith)
      (by linarith) qj hqj_le
    have hgen' := CoinAlgorithm.compose_generates hnone hgen_j hd_gen
    have hIeq : (⟨2 * (qj : ℝ), by linarith [qj.2.1], by linarith⟩ : I) =
        ⟨(2 : ℝ) ^ (j + 1) * ((scaleAlpha hC : ℝ) * (p : ℝ)),
          mul_nonneg (by positivity) (mul_nonneg (scaleAlpha hC).2.1 p.2.1),
          iterDouble_val_le_one hC hη0 hjm hp⟩ := by
      ext; dsimp [qj]; rw [pow_succ]; ring
    rwa [hIeq] at hgen'

/-- Uniform exponential trial-count tail for `scaleFactory`. -/
theorem scaleFactory_hasExpTail {C η : ℝ} (hC : 0 < C) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ K ≥ (1 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ p : I, (p : ℝ) ≤ (1 - η) / C →
        (scaleFactory hC hη0 hη1).HasExpTail (Cslib.Probability.PMF.coin p) K ρ := by
  obtain ⟨K, hK, ρ, hρ0, hρ1, hspec⟩ := iterDouble_spec hC hη0 hη1 (Nat.ceil C) le_rfl
  exact ⟨K, hK, ρ, hρ0, hρ1, fun p hp ↦ (hspec p hp).1⟩

/-- Exactness of `scaleFactory`: generates `Bern(C * p)` for `p ≤ (1 - η) / C`. -/
theorem scaleFactory_generates {C η : ℝ} (hC : 0 < C) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (p : I) (hp : (p : ℝ) ≤ (1 - η) / C) :
    (scaleFactory hC hη0 hη1).Generates (Cslib.Probability.PMF.coin p)
      (Cslib.Probability.PMF.coin ⟨C * (p : ℝ), mul_nonneg hC.le p.2.1, by
        have := (le_div_iff₀ hC).mp hp; linarith⟩) := by
  obtain ⟨_, _, _, _, _, hspec⟩ := iterDouble_spec hC hη0 hη1 (Nat.ceil C) le_rfl
  have hgen := (hspec p hp).2
  have h2ne : ((2 : ℝ) ^ (Nat.ceil C)) ≠ 0 := by positivity
  have hIeq : (⟨(2 : ℝ) ^ (Nat.ceil C) * ((scaleAlpha hC : ℝ) * (p : ℝ)),
      mul_nonneg (by positivity) (mul_nonneg (scaleAlpha hC).2.1 p.2.1),
      iterDouble_val_le_one hC hη0 le_rfl hp⟩ : I) =
      ⟨C * (p : ℝ), mul_nonneg hC.le p.2.1, by have := (le_div_iff₀ hC).mp hp; linarith⟩ := by
    ext; dsimp [scaleAlpha]; field_simp [h2ne]
  simpa [scaleFactory, hIeq] using hgen

/-! ### Affine Bernoulli factory (`p ↦ a * p + b`) -/

/-- Step factory `x ↦ 2 * x - 1/2 = 1 - (3/2) * (1 - (4/3) * x)` on `[1/4 + η/2, 3/4 - η/2]`. -/
private noncomputable def affineStep {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    CoinAlgorithm Bool :=
  (CoinAlgorithm.compose
    (scaleFactory (C := 3 / 2) (η := η / 2) (by norm_num) (by linarith) (by linarith))
    (scaleFactory (C := 4 / 3) (η := η / 3) (by norm_num) (by linarith) (by linarith)).not).not

private theorem affineStep_spec {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ K ≥ (1 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (x : I) (hx0 : 1 / 4 + η / 2 ≤ (x : ℝ)) (hx1 : (x : ℝ) ≤ 3 / 4 - η / 2),
        (affineStep hη0 hη1).HasExpTail (Cslib.Probability.PMF.coin x) K ρ ∧
        (affineStep hη0 hη1).Generates (Cslib.Probability.PMF.coin x)
          (Cslib.Probability.PMF.coin ⟨2 * (x : ℝ) - 1 / 2, by linarith, by linarith⟩) := by
  obtain ⟨K₁, hK₁, ρ₁, hρ₁0, hρ₁1, hs₁⟩ :=
    scaleFactory_hasExpTail (C := 4 / 3) (η := η / 3) (by norm_num) (by linarith) (by linarith)
  obtain ⟨K₂, hK₂, ρ₂, hρ₂0, hρ₂1, hs₂⟩ :=
    scaleFactory_hasExpTail (C := 3 / 2) (η := η / 2) (by norm_num) (by linarith) (by linarith)
  obtain ⟨K, hK, ρ, hρ0, hρ1, hcomp⟩ :=
    CoinAlgorithm.compose_hasExpTail_constants hK₂ hρ₂0 hρ₂1 hK₁ hρ₁0 hρ₁1
  refine ⟨K, hK, ρ, hρ0, hρ1, fun x hx0 hx1 ↦ ?_⟩
  have hx_le : (x : ℝ) ≤ (1 - η / 3) / (4 / 3) := by linarith
  have h1_tail := CoinAlgorithm.not_hasExpTail (hs₁ x hx_le)
  have h1_gen := CoinAlgorithm.not_generates
    (scaleFactory_generates (C := 4 / 3) (η := η / 3) (by norm_num) (by linarith) (by linarith)
      x hx_le)
  set y : I := unitInterval.symm ⟨4 / 3 * (x : ℝ), by linarith [x.2.1], by linarith⟩
  have hy_val : (y : ℝ) = 1 - 4 / 3 * (x : ℝ) := rfl
  have hy_le : (y : ℝ) ≤ (1 - η / 2) / (3 / 2) := by rw [hy_val]; linarith
  have htail_comp := hcomp _ _ (Cslib.Probability.PMF.coin x) (Cslib.Probability.PMF.coin y)
    h1_gen (hs₂ y hy_le) h1_tail
  have htail := CoinAlgorithm.not_hasExpTail htail_comp
  refine ⟨htail, ?_⟩
  have hnone := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρ0.le hρ1 htail_comp
  have h2_gen := scaleFactory_generates (C := 3 / 2) (η := η / 2) (by norm_num) (by linarith)
    (by linarith) y hy_le
  have hgen := CoinAlgorithm.not_generates (CoinAlgorithm.compose_generates hnone h1_gen h2_gen)
  have hIeq : unitInterval.symm ⟨3 / 2 * (y : ℝ), by linarith [y.2.1], by rw [hy_val]; linarith⟩ =
      ⟨2 * (x : ℝ) - 1 / 2, by linarith, by linarith⟩ := by
    ext; change 1 - 3 / 2 * (1 - 4 / 3 * (x : ℝ)) = 2 * (x : ℝ) - 1 / 2; ring
  rwa [hIeq] at hgen

private noncomputable def affineK (a b : ℝ) : ℕ :=
  Nat.ceil (4 * (|a| + |b| + 1))

private noncomputable def affineAlpha (a b : ℝ) : I :=
  let k := affineK a b
  have hk : 4 * (|a| + |b| + 1) ≤ (2 : ℝ) ^ k :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  ⟨1 / 2 + (a + b - 1 / 2) / (2 : ℝ) ^ k, by
    have h1 : -(2 : ℝ) ^ k / 4 ≤ a + b - 1 / 2 := by
      have := neg_abs_le a; have := neg_abs_le b; linarith
    have h2 : -(1 / 4 : ℝ) ≤ (a + b - 1 / 2) / (2 : ℝ) ^ k := by
      rw [le_div_iff₀ h2k_pos]; linarith
    linarith, by
    have h1 : a + b - 1 / 2 ≤ (2 : ℝ) ^ k / 4 := by
      have := le_abs_self a; have := le_abs_self b; linarith
    have h2 : (a + b - 1 / 2) / (2 : ℝ) ^ k ≤ 1 / 4 := by
      rw [div_le_iff₀ h2k_pos]; linarith
    linarith⟩

private noncomputable def affineBeta (a b : ℝ) : I :=
  let k := affineK a b
  have hk : 4 * (|a| + |b| + 1) ≤ (2 : ℝ) ^ k :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  ⟨1 / 2 + (b - 1 / 2) / (2 : ℝ) ^ k, by
    have h1 : -(2 : ℝ) ^ k / 4 ≤ b - 1 / 2 := by
      have := abs_nonneg a; have := neg_abs_le b; linarith
    have h2 : -(1 / 4 : ℝ) ≤ (b - 1 / 2) / (2 : ℝ) ^ k := by
      rw [le_div_iff₀ h2k_pos]; linarith
    linarith, by
    have h1 : b - 1 / 2 ≤ (2 : ℝ) ^ k / 4 := by
      have := abs_nonneg a; have := le_abs_self b; linarith
    have h2 : (b - 1 / 2) / (2 : ℝ) ^ k ≤ 1 / 4 := by
      rw [div_le_iff₀ h2k_pos]; linarith
    linarith⟩

private noncomputable def iterAffine (α β : I) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ℕ → CoinAlgorithm Bool
  | 0 => oneFlipAffine α β
  | j + 1 => CoinAlgorithm.compose (affineStep hη0 hη1) (iterAffine α β hη0 hη1 j)

/-- Exact affine Bernoulli factory `p ↦ a * p + b` on `{p ∈ [0, 1] | a * p + b ∈ [η, 1 - η]}`. -/
noncomputable def affineFactory (a b : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    CoinAlgorithm Bool :=
  iterAffine (affineAlpha a b) (affineBeta a b) hη0 hη1 (affineK a b)

private theorem iterAffine_val_mem {a b η : ℝ} (hη0 : 0 < η) {j k : ℕ} (hjk : j ≤ k)
    {p : I} (hp0 : η ≤ a * (p : ℝ) + b) (hp1 : a * (p : ℝ) + b ≤ 1 - η) :
    0 ≤ 1 / 2 + (a * (p : ℝ) + b - 1 / 2) * ((2 : ℝ) ^ j / (2 : ℝ) ^ k) ∧
      1 / 2 + (a * (p : ℝ) + b - 1 / 2) * ((2 : ℝ) ^ j / (2 : ℝ) ^ k) ≤ 1 := by
  have hdiv_le : (2 : ℝ) ^ j / (2 : ℝ) ^ k ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hjk)
  have hdiv_nn : 0 ≤ (2 : ℝ) ^ j / (2 : ℝ) ^ k := by positivity
  exact ⟨by nlinarith, by nlinarith⟩

private theorem iterAffine_spec (a b : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∀ j (hjk : j ≤ affineK a b), ∃ K ≥ (1 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (p : I) (hp0 : η ≤ a * (p : ℝ) + b) (hp1 : a * (p : ℝ) + b ≤ 1 - η),
        (iterAffine (affineAlpha a b) (affineBeta a b) hη0 hη1 j).HasExpTail
          (Cslib.Probability.PMF.coin p) K ρ ∧
        (iterAffine (affineAlpha a b) (affineBeta a b) hη0 hη1 j).Generates
          (Cslib.Probability.PMF.coin p)
          (Cslib.Probability.PMF.coin
            ⟨1 / 2 + (a * (p : ℝ) + b - 1 / 2) * ((2 : ℝ) ^ j / (2 : ℝ) ^ (affineK a b)),
              (iterAffine_val_mem hη0 hjk hp0 hp1).1,
              (iterAffine_val_mem hη0 hjk hp0 hp1).2⟩) := by
  intro j
  induction j with
  | zero =>
    intro hjk
    refine ⟨2, by norm_num, 1 / 2, by norm_num, by norm_num, fun p hp0 hp1 ↦ ?_⟩
    refine ⟨oneFlipAffine_hasExpTail _ _ _, ?_⟩
    have hgen := oneFlipAffine_generates (affineAlpha a b) (affineBeta a b) p
    have hIeq : (⟨(p : ℝ) * (affineAlpha a b : ℝ) + (1 - (p : ℝ)) * (affineBeta a b : ℝ),
        add_nonneg (mul_nonneg p.2.1 (affineAlpha a b).2.1)
          (mul_nonneg (sub_nonneg.mpr p.2.2) (affineBeta a b).2.1),
        by nlinarith [p.2.1, p.2.2, (affineAlpha a b).2.1, (affineAlpha a b).2.2,
          (affineBeta a b).2.1, (affineBeta a b).2.2]⟩ : I) =
        ⟨1 / 2 + (a * (p : ℝ) + b - 1 / 2) * ((2 : ℝ) ^ 0 / (2 : ℝ) ^ (affineK a b)),
          (iterAffine_val_mem hη0 hjk hp0 hp1).1,
          (iterAffine_val_mem hη0 hjk hp0 hp1).2⟩ := by
      ext; dsimp [affineAlpha, affineBeta]; ring
    simpa [iterAffine, hIeq] using hgen
  | succ j ih =>
    intro hjk
    obtain ⟨Kj, hKj, ρj, hρj0, hρj1, hj⟩ := ih (Nat.le_of_succ_le hjk)
    obtain ⟨Ks, hKs, ρs, hρs0, hρs1, hs⟩ := affineStep_spec hη0 hη1
    obtain ⟨K', hK', ρ', hρ'0, hρ'1, hcomp⟩ :=
      CoinAlgorithm.compose_hasExpTail_constants hKs hρs0 hρs1 hKj hρj0 hρj1
    refine ⟨K', hK', ρ', hρ'0, hρ'1, fun p hp0 hp1 ↦ ?_⟩
    obtain ⟨htail_j, hgen_j⟩ := hj p hp0 hp1
    have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (affineK a b) := pow_le_pow_right₀ (by norm_num) hjk
    have hhalf : (2 : ℝ) ^ j / (2 : ℝ) ^ (affineK a b) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
      linarith
    have hdiv_nn : 0 ≤ (2 : ℝ) ^ j / (2 : ℝ) ^ (affineK a b) := by positivity
    set qj : I := ⟨1 / 2 + (a * (p : ℝ) + b - 1 / 2) * ((2 : ℝ) ^ j / (2 : ℝ) ^ (affineK a b)),
      (iterAffine_val_mem hη0 (Nat.le_of_succ_le hjk) hp0 hp1).1,
      (iterAffine_val_mem hη0 (Nat.le_of_succ_le hjk) hp0 hp1).2⟩
    have hqj0 : 1 / 4 + η / 2 ≤ (qj : ℝ) := by dsimp [qj]; nlinarith
    have hqj1 : (qj : ℝ) ≤ 3 / 4 - η / 2 := by dsimp [qj]; nlinarith
    obtain ⟨hs_tail, hs_gen⟩ := hs qj hqj0 hqj1
    have htail' := hcomp _ _ (Cslib.Probability.PMF.coin p) (Cslib.Probability.PMF.coin qj)
      hgen_j hs_tail htail_j
    refine ⟨htail', ?_⟩
    have hnone := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρ'0.le hρ'1 htail'
    have hgen' := CoinAlgorithm.compose_generates hnone hgen_j hs_gen
    have hIeq : (⟨2 * (qj : ℝ) - 1 / 2, by linarith, by linarith⟩ : I) =
        ⟨1 / 2 + (a * (p : ℝ) + b - 1 / 2) * ((2 : ℝ) ^ (j + 1) / (2 : ℝ) ^ (affineK a b)),
          (iterAffine_val_mem hη0 hjk hp0 hp1).1,
          (iterAffine_val_mem hη0 hjk hp0 hp1).2⟩ := by
      ext; dsimp [qj]; rw [pow_succ]; ring
    rwa [hIeq] at hgen'

/-- Uniform exponential trial-count tail for `affineFactory`. -/
theorem affineFactory_hasExpTail (a b : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ K ≥ (1 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ p : I, η ≤ a * (p : ℝ) + b → a * (p : ℝ) + b ≤ 1 - η →
        (affineFactory a b hη0 hη1).HasExpTail (Cslib.Probability.PMF.coin p) K ρ := by
  obtain ⟨K, hK, ρ, hρ0, hρ1, hspec⟩ := iterAffine_spec a b hη0 hη1 (affineK a b) le_rfl
  exact ⟨K, hK, ρ, hρ0, hρ1, fun p hp0 hp1 ↦ (hspec p hp0 hp1).1⟩

/-- Exactness of `affineFactory`: generates `Bern(a * p + b)` whenever `a * p + b ∈ [η, 1 - η]`. -/
theorem affineFactory_generates (a b : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (p : I) (hp0 : η ≤ a * (p : ℝ) + b) (hp1 : a * (p : ℝ) + b ≤ 1 - η) :
    (affineFactory a b hη0 hη1).Generates (Cslib.Probability.PMF.coin p)
      (Cslib.Probability.PMF.coin ⟨a * (p : ℝ) + b, by linarith, by linarith⟩) := by
  obtain ⟨_, _, _, _, _, hspec⟩ := iterAffine_spec a b hη0 hη1 (affineK a b) le_rfl
  have hgen := (hspec p hp0 hp1).2
  have h2ne : ((2 : ℝ) ^ (affineK a b)) ≠ 0 := by positivity
  have hIeq : (⟨1 / 2 + (a * (p : ℝ) + b - 1 / 2) *
      ((2 : ℝ) ^ (affineK a b) / (2 : ℝ) ^ (affineK a b)),
      (iterAffine_val_mem hη0 le_rfl hp0 hp1).1,
      (iterAffine_val_mem hη0 le_rfl hp0 hp1).2⟩ : I) =
      ⟨a * (p : ℝ) + b, by linarith, by linarith⟩ := by
    ext; dsimp only; rw [div_self h2ne]; ring
  simpa [affineFactory, hIeq] using hgen

/-! ### Geometric loop and reciprocal factory (`r ↦ ε / (2 * r)`) -/

/-- One-state loop simulating `y ↦ q / (1 - (1 - q) * y)` by flipping `Bern(q)` to accept
and querying `y` to continue. -/
noncomputable def geomAndLoop (q : I) : CoinAlgorithm Bool where
  State := Unit
  init := (Cslib.Probability.PMF.coin q).map fun b ↦ if b then .inl true else .inr ()
  step _ coinBit :=
    if coinBit then
      (Cslib.Probability.PMF.coin q).map fun b ↦ if b then .inl true else .inr ()
    else PMF.pure (.inl false)

private theorem runFrom_geomAndLoop_none (q y : I) (s : (geomAndLoop q).State) :
    ∀ n : ℕ,
      CoinAlgorithm.runFrom (geomAndLoop q).step (Cslib.Probability.PMF.coin y) n
        (.inr s) none =
        ENNReal.ofReal (((1 - (q : ℝ)) * (y : ℝ)) ^ n)
  | 0 => by simp [CoinAlgorithm.runFrom_zero_inr]
  | n + 1 => by
    rw [CoinAlgorithm.runFrom_succ_inr, PMF.bind_apply, tsum_bool]
    have hf : (geomAndLoop q).step s false = PMF.pure (.inl false) := rfl
    have ht : (geomAndLoop q).step s true =
        (Cslib.Probability.PMF.coin q).map
          fun b ↦ if b then .inl true else .inr s := by
      cases s; rfl
    rw [hf, ht, PMF.pure_bind, CoinAlgorithm.runFrom_inl, PMF.pure_apply]
    simp only [reduceCtorEq, ↓reduceIte, mul_zero, zero_add, PMF.bind_map, PMF.bind_apply,
      tsum_bool, Function.comp_apply, Bool.false_eq_true, CoinAlgorithm.runFrom_inl, PMF.pure_apply,
      mul_zero, add_zero, Cslib.Probability.PMF.coin_apply]
    rw [runFrom_geomAndLoop_none q y s n, ← ENNReal.ofReal_mul (sub_nonneg.mpr q.2.2),
      ← ENNReal.ofReal_mul y.2.1]
    congr 1; rw [pow_succ]; ring

private theorem runFrom_geomAndLoop_true (q y : I) (s : (geomAndLoop q).State) :
    ∀ n : ℕ,
      CoinAlgorithm.runFrom (geomAndLoop q).step (Cslib.Probability.PMF.coin y) n
        (.inr s) (some true) =
        ∑ k ∈ range n, ENNReal.ofReal ((y : ℝ) * (q : ℝ) * ((1 - (q : ℝ)) * (y : ℝ)) ^ k)
  | 0 => by simp [CoinAlgorithm.runFrom_zero_inr]
  | n + 1 => by
    rw [CoinAlgorithm.runFrom_succ_inr, PMF.bind_apply, tsum_bool]
    have hf : (geomAndLoop q).step s false = PMF.pure (.inl false) := rfl
    have ht : (geomAndLoop q).step s true =
        (Cslib.Probability.PMF.coin q).map
          fun b ↦ if b then .inl true else .inr s := by
      cases s; rfl
    rw [hf, ht, PMF.pure_bind, CoinAlgorithm.runFrom_inl, PMF.pure_apply]
    simp only [Option.some.injEq, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, mul_zero,
      zero_add, PMF.bind_map, PMF.bind_apply, tsum_bool, Function.comp_apply,
      CoinAlgorithm.runFrom_inl, PMF.pure_apply_self, mul_one, Cslib.Probability.PMF.coin_apply]
    rw [runFrom_geomAndLoop_true q y s n, sum_range_succ', mul_add, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun k _ ↦ ?_
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr q.2.2), ← ENNReal.ofReal_mul y.2.1]
      congr 1; rw [pow_succ]; ring
    · rw [← ENNReal.ofReal_mul y.2.1]; congr 1; ring

theorem geomAndLoop_hasExpTail {q : I} (hq0 : 0 < (q : ℝ)) (y : I) :
    (geomAndLoop q).HasExpTail (Cslib.Probability.PMF.coin y) 1 (1 - (q : ℝ)) := by
  intro k
  rw [CoinAlgorithm.run_eq_bind]
  let s : (geomAndLoop q).State := ()
  have hinit : (geomAndLoop q).init =
      (Cslib.Probability.PMF.coin q).map
        fun b ↦ if b then .inl true else .inr s := rfl
  rw [hinit, PMF.bind_map, PMF.bind_apply, tsum_bool]
  simp only [Function.comp_apply, ↓reduceIte, Bool.false_eq_true, CoinAlgorithm.runFrom_inl,
    PMF.pure_apply, reduceCtorEq, mul_zero, add_zero, Cslib.Probability.PMF.coin_apply]
  rw [runFrom_geomAndLoop_none q y s k, ← ENNReal.ofReal_mul (sub_nonneg.mpr q.2.2)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ((1 - (q : ℝ)) * (y : ℝ)) ^ k ≤ (1 - (q : ℝ)) ^ k :=
    pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr q.2.2) y.2.1)
      (mul_le_of_le_one_right (sub_nonneg.mpr q.2.2) y.2.2) k
  have h2 : (1 - (q : ℝ)) * ((1 - (q : ℝ)) * (y : ℝ)) ^ k ≤ 1 * (1 - (q : ℝ)) ^ k :=
    mul_le_mul (by linarith [hq0]) h1
      (pow_nonneg (mul_nonneg (sub_nonneg.mpr q.2.2) y.2.1) k) zero_le_one
  exact h2

theorem geomAndLoop_generates {q : I} (hq0 : 0 < (q : ℝ)) (y : I) :
    (geomAndLoop q).Generates (Cslib.Probability.PMF.coin y)
      (Cslib.Probability.PMF.coin ⟨(q : ℝ) / (1 - (1 - (q : ℝ)) * (y : ℝ)),
        div_nonneg q.2.1 (by nlinarith [q.2.1, q.2.2, y.2.1, y.2.2]),
        (div_le_one (by nlinarith [hq0, q.2.2, y.2.1, y.2.2])).mpr
          (by nlinarith [q.2.1, q.2.2, y.2.1, y.2.2])⟩) := by
  have hnone := CoinAlgorithm.tendsto_run_none_of_hasExpTail (sub_nonneg.mpr q.2.2)
    (by linarith) (geomAndLoop_hasExpTail hq0 y)
  refine CoinAlgorithm.generates_coin_of_tendsto_true hnone ?_
  have hrun : ∀ n : ℕ, (geomAndLoop q).run (Cslib.Probability.PMF.coin y) n (some true) =
      ∑ k ∈ range (n + 1), ENNReal.ofReal ((q : ℝ) * ((1 - (q : ℝ)) * (y : ℝ)) ^ k) := by
    intro n
    rw [CoinAlgorithm.run_eq_bind]
    let s : (geomAndLoop q).State := ()
    have hinit : (geomAndLoop q).init =
        (Cslib.Probability.PMF.coin q).map
          fun b ↦ if b then .inl true else .inr s := rfl
    rw [hinit, PMF.bind_map, PMF.bind_apply, tsum_bool]
    simp only [Function.comp_apply, ↓reduceIte, Bool.false_eq_true, CoinAlgorithm.runFrom_inl,
      PMF.pure_apply_self, mul_one, Cslib.Probability.PMF.coin_apply]
    rw [runFrom_geomAndLoop_true q y s n, sum_range_succ', mul_sum]
    congr 1
    · refine sum_congr rfl fun k _ ↦ ?_
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr q.2.2)]
      congr 1; rw [pow_succ]; ring
    · simp
  rw [CoinAlgorithm.outputProb_eq_iSup]
  simp_rw [hrun]
  set f : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((q : ℝ) * ((1 - (q : ℝ)) * (y : ℝ)) ^ k)
  have hsup : (⨆ n : ℕ, ∑ k ∈ range (n + 1), f k) = ∑' k : ℕ, f k := by
    rw [ENNReal.tsum_eq_iSup_nat]
    apply le_antisymm
    · exact iSup_le fun n ↦ le_iSup (fun m ↦ ∑ k ∈ range m, f k) (n + 1)
    · refine iSup_le fun m ↦ ?_
      refine le_trans ?_ (le_iSup (fun n ↦ ∑ k ∈ range (n + 1), f k) m)
      exact sum_le_sum_of_subset (range_mono (Nat.le_succ m))
  rw [hsup]
  have hden_pos : 0 < 1 - (1 - (q : ℝ)) * (y : ℝ) := by nlinarith [hq0, q.2.2, y.2.1, y.2.2]
  calc
    ∑' k : ℕ, f k
        = ∑' k : ℕ, ENNReal.ofReal (q : ℝ) * (ENNReal.ofReal ((1 - (q : ℝ)) * (y : ℝ))) ^ k := by
          refine tsum_congr fun k ↦ ?_
          dsimp [f]
          rw [ENNReal.ofReal_mul q.2.1,
            ENNReal.ofReal_pow (mul_nonneg (sub_nonneg.mpr q.2.2) y.2.1)]
    _ = ENNReal.ofReal (q : ℝ) * (1 - ENNReal.ofReal ((1 - (q : ℝ)) * (y : ℝ)))⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal ((q : ℝ) / (1 - (1 - (q : ℝ)) * (y : ℝ))) := by
          rw [← ENNReal.ofReal_one,
            ← ENNReal.ofReal_sub 1 (mul_nonneg (sub_nonneg.mpr q.2.2) y.2.1),
            ← ENNReal.ofReal_inv_of_pos hden_pos, ← ENNReal.ofReal_mul q.2.1, div_eq_mul_inv]

/-- Exact reciprocal factory mapping `Bern(r)` to `Bern(ε / (2 * r))` for `r ∈ [ε, 1]`. -/
noncomputable def invFactory {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : CoinAlgorithm Bool :=
  CoinAlgorithm.compose
    (geomAndLoop ⟨ε / 2, by linarith, by linarith⟩)
    (CoinAlgorithm.compose
      (scaleFactory (C := (1 - ε / 2)⁻¹) (η := ε / 2)
        (inv_pos.mpr (by linarith)) (by linarith) (by linarith))
      CoinAlgorithm.singleFlip.not)

/-- Uniform exponential trial-count tail for `invFactory` on `[ε, 1]`. -/
theorem invFactory_hasExpTail {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K ≥ (1 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ r : I, ε ≤ (r : ℝ) →
        (invFactory hε0 hε1).HasExpTail (Cslib.Probability.PMF.coin r) K ρ := by
  obtain ⟨Ks, hKs, ρs, hρs0, hρs1, hs⟩ :=
    scaleFactory_hasExpTail (C := (1 - ε / 2)⁻¹) (η := ε / 2)
      (inv_pos.mpr (by linarith)) (by linarith) (by linarith)
  obtain ⟨Ki, hKi, ρi, hρi0, hρi1, hci⟩ :=
    CoinAlgorithm.compose_hasExpTail_constants hKs hρs0 hρs1 le_rfl
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨K, hK, ρ, hρ0, hρ1, hco⟩ :=
    CoinAlgorithm.compose_hasExpTail_constants le_rfl (by linarith : 0 < 1 - ε / 2)
      (by linarith : 1 - ε / 2 < 1) hKi hρi0 hρi1
  refine ⟨K, hK, ρ, hρ0, hρ1, fun r hr ↦ ?_⟩
  have h1r_le : (unitInterval.symm r : ℝ) ≤ (1 - ε / 2) / (1 - ε / 2)⁻¹ := by
    rw [div_inv_eq_mul]
    change 1 - (r : ℝ) ≤ (1 - ε / 2) * (1 - ε / 2)
    nlinarith
  have hnot_tail :
      CoinAlgorithm.singleFlip.not.HasExpTail (Cslib.Probability.PMF.coin r) 1 (1 / 2) :=
    CoinAlgorithm.not_hasExpTail (CoinAlgorithm.singleFlip_hasExpTail _ (1 / 2))
  have hnot_gen : CoinAlgorithm.singleFlip.not.Generates (Cslib.Probability.PMF.coin r)
      (Cslib.Probability.PMF.coin (unitInterval.symm r)) :=
    CoinAlgorithm.not_generates (CoinAlgorithm.singleFlip_generates _)
  have hinner_tail := hci _ _ _ _ hnot_gen (hs (unitInterval.symm r) h1r_le) hnot_tail
  have hinner_none := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρi0.le hρi1 hinner_tail
  have hinner_gen := CoinAlgorithm.compose_generates hinner_none hnot_gen
    (scaleFactory_generates (C := (1 - ε / 2)⁻¹) (η := ε / 2) (inv_pos.mpr (by linarith))
      (by linarith) (by linarith) (unitInterval.symm r) h1r_le)
  exact hco _ _ _ _ hinner_gen
    (geomAndLoop_hasExpTail (q := ⟨ε / 2, by linarith, by linarith⟩) (by linarith) _)
    hinner_tail

/-- Exactness of `invFactory`: generates `Bern(ε / (2 * r))` for every `r ∈ [ε, 1]`. -/
theorem invFactory_generates {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (r : I) (hr : ε ≤ (r : ℝ)) :
    (invFactory hε0 hε1).Generates (Cslib.Probability.PMF.coin r)
      (Cslib.Probability.PMF.coin ⟨ε / (2 * (r : ℝ)), div_nonneg hε0.le (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩) := by
  obtain ⟨_, _, _, hρ0, hρ1, htail⟩ := invFactory_hasExpTail hε0 hε1
  have hnone := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρ0.le hρ1 (htail r hr)
  obtain ⟨Ks, hKs, ρs, hρs0, hρs1, hs⟩ :=
    scaleFactory_hasExpTail (C := (1 - ε / 2)⁻¹) (η := ε / 2)
      (inv_pos.mpr (by linarith)) (by linarith) (by linarith)
  obtain ⟨_, _, _, hρi0, hρi1, hci⟩ :=
    CoinAlgorithm.compose_hasExpTail_constants hKs hρs0 hρs1 le_rfl
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h1r_le : (unitInterval.symm r : ℝ) ≤ (1 - ε / 2) / (1 - ε / 2)⁻¹ := by
    rw [div_inv_eq_mul]; change 1 - (r : ℝ) ≤ (1 - ε / 2) * (1 - ε / 2); nlinarith
  have hnot_tail :
      CoinAlgorithm.singleFlip.not.HasExpTail (Cslib.Probability.PMF.coin r) 1 (1 / 2) :=
    CoinAlgorithm.not_hasExpTail (CoinAlgorithm.singleFlip_hasExpTail _ (1 / 2))
  have hnot_gen := CoinAlgorithm.not_generates
    (CoinAlgorithm.singleFlip_generates (Cslib.Probability.PMF.coin r))
  have hinner_tail := hci _ _ _ _ hnot_gen (hs (unitInterval.symm r) h1r_le) hnot_tail
  have hinner_none := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρi0.le hρi1 hinner_tail
  have hinner_gen := CoinAlgorithm.compose_generates hinner_none hnot_gen
    (scaleFactory_generates (C := (1 - ε / 2)⁻¹) (η := ε / 2) (inv_pos.mpr (by linarith))
      (by linarith) (by linarith) (unitInterval.symm r) h1r_le)
  set yval : I := ⟨(1 - ε / 2)⁻¹ * (unitInterval.symm r : ℝ),
    mul_nonneg (inv_nonneg.mpr (by linarith)) (unitInterval.symm r).2.1,
    by have := (le_div_iff₀ (inv_pos.mpr (by linarith : 0 < 1 - ε / 2))).mp h1r_le; linarith⟩
  have houter_gen := geomAndLoop_generates (q := ⟨ε / 2, by linarith, by linarith⟩)
    (by linarith) yval
  have hgen := CoinAlgorithm.compose_generates hnone hinner_gen houter_gen
  have hden_eq : 1 - (1 - ε / 2) * (yval : ℝ) = (r : ℝ) := by
    dsimp [yval]
    have hne : (1 - ε / 2 : ℝ) ≠ 0 := by linarith
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    ring
  have hIeq : (⟨ε / 2 / (1 - (1 - ε / 2) * (yval : ℝ)),
      by rw [hden_eq]; exact div_nonneg (by linarith) (by linarith),
      by rw [hden_eq, div_le_one (by linarith)]; linarith⟩ : I) =
      ⟨ε / (2 * (r : ℝ)), div_nonneg hε0.le (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩ := by
    ext; dsimp only; rw [hden_eq]; ring
  rwa [hIeq] at hgen

end LinearFactory

end Papers.arxiv_2211_04981
