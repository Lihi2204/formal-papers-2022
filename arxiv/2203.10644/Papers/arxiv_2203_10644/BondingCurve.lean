module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard Heaton, Sam Green, "Equitable
   Continuous Organizations with Self-Assessed Valuations", arXiv:2203.10644,
   https://arxiv.org/abs/2203.10644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bonding Curves, Trade Integrals, and Efficiency Notions

Formalizes Section 2 of Howard Heaton and Sam Green, *Equitable Continuous Organizations with
Self-Assessed Valuations* (`arXiv:2203.10644v1`): bonding curves on $[0, \infty)$, the integral
mint/burn pricing equation, standard linear and power bonding curves, investment efficiency, and
allocative efficiency.

## Main declarations

- `Papers.arxiv_2203_10644.BondingCurve`: a continuous, strictly increasing function
  $p : [0, \infty) \to \mathbb{R}$ with $p(0) = 0$.
- `Papers.arxiv_2203_10644.linearBondingCurve`: the linear bonding curve $p(s) = k s$ ($k > 0$).
- `Papers.arxiv_2203_10644.powerBondingCurve`: the power bonding curve $p(s) = k s^\gamma$
  ($k, \gamma > 0$).
- `Papers.arxiv_2203_10644.tradeAmount`: the payment or reward integral
  $m = \int_s^{s+x} p(\zeta)\,\mathrm{d}\zeta$.
- `Papers.arxiv_2203_10644.IsInvestmentEfficient`: $e$-investment efficiency on $[0, S]$.
- `Papers.arxiv_2203_10644.IsAllocativeEfficient`: $\varepsilon$-allocative efficiency on
  $[0, S]$.

## Source correspondence

- Definition 2.1 (`Bonding Curve`) → `BondingCurve`.
- Equation (1) (`eq: buy-sell-equation`) → `tradeAmount`.
- Definition 2.2 (`Investment Efficiency`) → `IsInvestmentEfficient`.
- Definition 2.3 (`Allocative Efficiency`) → `IsAllocativeEfficient`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10644

open Set MeasureTheory intervalIntegral

/-- A bonding curve `p : [0, ∞) → ℝ` is continuous and strictly increasing on `[0, ∞)` and
satisfies `p 0 = 0`. -/
@[ext]
structure BondingCurve where
  /-- Underlying real-valued price function of share supply. -/
  toFun : ℝ → ℝ
  /-- Continuity of the bonding curve on `[0, ∞)`. -/
  continuousOn' : ContinuousOn toFun (Ici 0)
  /-- Strict monotonicity of the bonding curve on `[0, ∞)`. -/
  strictMonoOn' : StrictMonoOn toFun (Ici 0)
  /-- Zero price at zero share supply. -/
  map_zero' : toFun 0 = 0

instance : CoeFun BondingCurve (fun _ ↦ ℝ → ℝ) where
  coe p := p.toFun

namespace BondingCurve

@[simp]
theorem coe_mk (f : ℝ → ℝ) (hc : ContinuousOn f (Ici 0)) (hm : StrictMonoOn f (Ici 0))
    (hz : f 0 = 0) :
    ((⟨f, hc, hm, hz⟩ : BondingCurve) : ℝ → ℝ) = f := rfl

@[simp]
theorem map_zero (p : BondingCurve) : p 0 = 0 :=
  p.map_zero'

theorem continuousOn (p : BondingCurve) : ContinuousOn p (Ici 0) :=
  p.continuousOn'

theorem strictMonoOn (p : BondingCurve) : StrictMonoOn p (Ici 0) :=
  p.strictMonoOn'

theorem nonneg (p : BondingCurve) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ p s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp
  · rw [← p.map_zero]
    exact le_of_lt (p.strictMonoOn self_mem_Ici hs hpos)

theorem pos_of_pos (p : BondingCurve) {s : ℝ} (hs : 0 < s) : 0 < p s := by
  rw [← p.map_zero]
  exact p.strictMonoOn self_mem_Ici (le_of_lt hs) hs

theorem lt_iff_lt (p : BondingCurve) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    p s₁ < p s₂ ↔ s₁ < s₂ :=
  p.strictMonoOn.lt_iff_lt hs₁ hs₂

theorem le_iff_le (p : BondingCurve) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    p s₁ ≤ p s₂ ↔ s₁ ≤ s₂ :=
  p.strictMonoOn.le_iff_le hs₁ hs₂

theorem intervalIntegrable (p : BondingCurve) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable p volume a b := by
  refine ContinuousOn.intervalIntegrable (p.continuousOn.mono ?_)
  intro ζ hζ
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hζ
    exact le_trans ha hζ.1
  · rw [uIcc_of_ge hba] at hζ
    exact le_trans hb hζ.1

end BondingCurve

/-- The linear bonding curve `p(s) = k * s` for slope `k > 0`. -/
def linearBondingCurve (k : ℝ) (hk : 0 < k) : BondingCurve where
  toFun s := k * s
  continuousOn' := (continuous_const.mul continuous_id).continuousOn
  strictMonoOn' _ _ _ _ h := mul_lt_mul_of_pos_left h hk
  map_zero' := mul_zero k

@[simp]
theorem linearBondingCurve_apply (k : ℝ) (hk : 0 < k) (s : ℝ) :
    linearBondingCurve k hk s = k * s := rfl

/-- The power bonding curve `p(s) = k * s ^ γ` for scale `k > 0` and exponent `γ > 0`. -/
noncomputable def powerBondingCurve (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) : BondingCurve where
  toFun s := k * s ^ γ
  continuousOn' :=
    Continuous.continuousOn
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (le_of_lt hγ)))
  strictMonoOn' _ hs₁ _ _ h :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hs₁ h hγ) hk
  map_zero' := by simp [ne_of_gt hγ]

@[simp]
theorem powerBondingCurve_apply (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) (s : ℝ) :
    powerBondingCurve k γ hk hγ s = k * s ^ γ := rfl

/-- Payment (`x > 0`) or signed reward (`x < 0`) associated with changing share supply from `s`
to `s + x` along a bonding curve `p`: `m = ∫ ζ in s..(s + x), p ζ`. -/
noncomputable def tradeAmount (p : BondingCurve) (s x : ℝ) : ℝ :=
  ∫ ζ in s..(s + x), p ζ

theorem tradeAmount_def (p : BondingCurve) (s x : ℝ) :
    tradeAmount p s x = ∫ ζ in s..(s + x), p ζ := rfl

@[simp]
theorem tradeAmount_zero (p : BondingCurve) (s : ℝ) :
    tradeAmount p s 0 = 0 := by
  simp [tradeAmount]

theorem tradeAmount_pos_of_mint (p : BondingCurve) {s x : ℝ} (hs : 0 ≤ s) (hx : 0 < x) :
    0 < tradeAmount p s x := by
  rw [tradeAmount]
  refine integral_pos (by linarith) ?_ (fun ζ hζ ↦ p.nonneg (by linarith [hζ.1]))
    ⟨s + x, right_mem_Icc.mpr (by linarith), p.pos_of_pos (by linarith)⟩
  exact p.continuousOn.mono fun ζ hζ ↦ le_trans hs hζ.1

theorem tradeAmount_neg_of_burn (p : BondingCurve) {s x : ℝ} (hxs : 0 ≤ s + x) (hx : x < 0) :
    tradeAmount p s x < 0 := by
  rw [tradeAmount, integral_symm, neg_lt_zero]
  refine integral_pos (by linarith) ?_ (fun ζ hζ ↦ p.nonneg (by linarith [hζ.1]))
    ⟨s, right_mem_Icc.mpr (by linarith), p.pos_of_pos (by linarith)⟩
  exact p.continuousOn.mono fun ζ hζ ↦ le_trans hxs hζ.1

theorem neg_tradeAmount_burn_eq (p : BondingCurve) (s x : ℝ) :
    -tradeAmount p s x = ∫ ζ in (s + x)..s, p ζ := by
  rw [tradeAmount, integral_symm, neg_neg]

theorem abs_tradeAmount_burn (p : BondingCurve) {s x : ℝ} (hxs : 0 ≤ s + x) (hx : x ≤ 0) :
    |tradeAmount p s x| = -tradeAmount p s x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · exact abs_of_neg (tradeAmount_neg_of_burn p hxs hlt)

theorem tradeAmount_add (p : BondingCurve) {s x y : ℝ}
    (hs : 0 ≤ s) (hsx : 0 ≤ s + x) (hsxy : 0 ≤ s + x + y) :
    tradeAmount p s (x + y) = tradeAmount p s x + tradeAmount p (s + x) y := by
  simp only [tradeAmount, ← add_assoc]
  exact (integral_add_adjacent_intervals
    (p.intervalIntegrable hs hsx) (p.intervalIntegrable hsx hsxy)).symm

/-- Minting `x` tokens at supply `s` and immediately burning `-x` tokens at supply `s + x`
along the same bonding curve `p` yields a reward equal to the original payment. -/
theorem tradeAmount_mint_burn_cancel (p : BondingCurve) {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    -tradeAmount p (s + x) (-x) = tradeAmount p s x := by
  have h := tradeAmount_add (y := -x) p hs (by linarith) (by linarith)
  have hzero : x + -x = 0 := add_neg_cancel x
  rw [hzero, tradeAmount_zero] at h
  linarith

/-- Given a bonding curve `p` diverging to `+∞` as `s → +∞`, any payment `m ≥ 0` at supply
`s ≥ 0` admits a unique token mint amount `x ≥ 0` solving `tradeAmount p s x = m`. -/
theorem existsUnique_mint_of_tendsto_atTop (p : BondingCurve)
    (htop : Filter.Tendsto p Filter.atTop Filter.atTop) {s m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) :
    ∃! x : ℝ, 0 ≤ x ∧ tradeAmount p s x = m := by
  rcases eq_or_lt_of_le hm with rfl | hmpos
  · refine ⟨0, ⟨le_rfl, tradeAmount_zero p s⟩, ?_⟩
    rintro y ⟨hy, hym⟩
    by_contra hne
    have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hne)
    exact ne_of_gt (tradeAmount_pos_of_mint p hs hypos) hym
  · obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htop (m + 1))
    let M : ℝ := max (s + 1) (max S₁ (s + m + 1))
    have hM1 : s + 1 ≤ M := le_max_left _ _
    have hMS₁ : S₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hpM : m + 1 ≤ p M := hS₁ M hMS₁
    have hMpos : 0 < M := by linarith
    have hint : tradeAmount p s (M + 1 - s) ≥ m + 1 := by
      have hge1 : tradeAmount p s (M + 1 - s) =
          tradeAmount p s (M - s) + tradeAmount p M 1 := by
        have h := tradeAmount_add (x := M - s) (y := 1) p hs (by linarith) (by linarith)
        have h1 : M - s + 1 = M + 1 - s := by ring
        have h2 : s + (M - s) = M := by ring
        rwa [h1, h2] at h
      have hnonneg : 0 ≤ tradeAmount p s (M - s) := by
        rcases eq_or_lt_of_le (show 0 ≤ M - s by linarith) with h0 | hpos
        · rw [← h0, tradeAmount_zero]
        · exact le_of_lt (tradeAmount_pos_of_mint p hs hpos)
      have htail : m + 1 ≤ tradeAmount p M 1 := by
        rw [tradeAmount]
        have hconst : ∫ _ in M..(M + 1), (m + 1) = m + 1 := by simp
        rw [← hconst]
        refine integral_mono_on (by linarith) intervalIntegrable_const
          (p.intervalIntegrable (le_of_lt hMpos) (by linarith)) ?_
        intro ζ hζ
        exact le_trans hpM ((p.le_iff_le (le_of_lt hMpos) (by linarith [hζ.1])).mpr hζ.1)
      linarith
    let f : ℝ → ℝ := fun x ↦ tradeAmount p s x
    have hf_cont : ContinuousOn f (Icc 0 (M + 1 - s)) := by
      have hprim : ContinuousOn (fun u ↦ ∫ ζ in s..u, p ζ) (Icc s (M + 1)) := by
        have hintOn : IntegrableOn p (uIcc s (M + 1)) volume := by
          rw [uIcc_of_le (by linarith)]
          exact (p.continuousOn.mono fun ζ (hζ : ζ ∈ Icc s (M + 1)) ↦
            le_trans hs hζ.1).integrableOn_Icc
        exact (intervalIntegral.continuousOn_primitive_interval (a := s) (b := M + 1)
          hintOn).mono (by rw [uIcc_of_le (by linarith)])
      exact hprim.comp (continuous_const.add continuous_id).continuousOn
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hf0 : f 0 ≤ m := by simp [f, le_of_lt hmpos]
    have hf1 : m ≤ f (M + 1 - s) := by linarith [hint]
    obtain ⟨x, hxIcc, hxm⟩ := intermediate_value_Icc (by linarith) hf_cont ⟨hf0, hf1⟩
    dsimp [f] at hxm
    refine ⟨x, ⟨hxIcc.1, hxm⟩, ?_⟩
    rintro y ⟨hy, hym⟩
    by_contra hne
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hdiff : y = x + (y - x) := by ring
      have hadd :=
        tradeAmount_add (x := x) (y := y - x) p hs (by linarith [hxIcc.1]) (by linarith)
      rw [← hdiff, hxm, hym] at hadd
      have hpos :=
        tradeAmount_pos_of_mint (s := s + x) p (by linarith [hxIcc.1]) (sub_pos.mpr hxy)
      linarith
    · exact hne rfl
    · have hdiff : x = y + (x - y) := by ring
      have hadd :=
        tradeAmount_add (x := y) (y := x - y) p hs (by linarith) (by linarith [hxIcc.1])
      rw [← hdiff, hxm, hym] at hadd
      have hpos :=
        tradeAmount_pos_of_mint (s := s + y) p (by linarith) (sub_pos.mpr hyx)
      linarith

/-- Definition 2.2: A bonding curve `p` is `e`-investment efficient on `[0, S]` provided
`e s ≤ p s` for all `s ∈ [0, S]`. -/
def IsInvestmentEfficient (e : ℝ → ℝ) (p : BondingCurve) (S : ℝ) : Prop :=
  ∀ s ∈ Icc 0 S, e s ≤ p s

@[simp]
theorem isInvestmentEfficient_iff (e : ℝ → ℝ) (p : BondingCurve) (S : ℝ) :
    IsInvestmentEfficient e p S ↔ ∀ s ∈ Icc 0 S, e s ≤ p s :=
  Iff.rfl

/-- Definition 2.3: For tolerance `ε > 0`, assessment `a ≥ 0`, and share supply `S > 0`, a
bonding curve `p` is `ε`-allocatively efficient on `[0, S]` provided `p s ≤ a + ε` for all
`s ∈ [0, S]`. -/
def IsAllocativeEfficient (p : BondingCurve) (a ε S : ℝ) : Prop :=
  ∀ s ∈ Icc 0 S, p s ≤ a + ε

@[simp]
theorem isAllocativeEfficient_iff (p : BondingCurve) (a ε S : ℝ) :
    IsAllocativeEfficient p a ε S ↔ ∀ s ∈ Icc 0 S, p s ≤ a + ε :=
  Iff.rfl

theorem IsAllocativeEfficient.mono_tol {p : BondingCurve} {a ε₁ ε₂ S : ℝ}
    (h : IsAllocativeEfficient p a ε₁ S) (hε : ε₁ ≤ ε₂) :
    IsAllocativeEfficient p a ε₂ S :=
  fun s hs ↦ le_trans (h s hs) (by linarith)

theorem IsInvestmentEfficient.mono_ref {e₁ e₂ : ℝ → ℝ} {p : BondingCurve} {S : ℝ}
    (h : IsInvestmentEfficient e₂ p S) (he : ∀ s ∈ Icc 0 S, e₁ s ≤ e₂ s) :
    IsInvestmentEfficient e₁ p S :=
  fun s hs ↦ le_trans (he s hs) (h s hs)

end Papers.arxiv_2203_10644

end
