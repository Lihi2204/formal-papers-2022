module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Gao Chen, Yuchen Ding, "Quantitative
   results of the Romanov type representation functions", arXiv:2204.12287 (v1),
   https://arxiv.org/abs/2204.12287, DOI: https://doi.org/10.1093/qmath/haad022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import PaperLib.NumberTheory.PrimeClusters.WellDistributed
public import Mathlib.Data.Nat.MaxPrimeFac
public import Papers.arxiv_2204_12287.BeattyProgression

import PaperLib.NumberTheory.DiophantineApproximation.IrrationalityType
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2204_12287.BeattyPrimeTransfer
import Papers.arxiv_2204_12287.WellDistributedUniv

/-!
# Maynard Well-Distribution Hypothesis on Shifted Beatty Sequences

This module bridges the Begunts--Goryashin dyadic progression bounds (`BeattyProgression`) and
uniform dyadic Beatty prime-count transfer (`BeattyPrimeTransfer`) with
`LinearClusters.proposition_pro` and `LinearClusters.linearFormPrimeCount_lower_bound` to verify
hypothesis (`Int.IsMaynardWellDistributed`) on shifted Beatty sets
$\mathcal{A} = \{\lfloor \beta k + \gamma \rfloor : k \ge 1\}$ (`Beatty.shiftedSet β γ`),
uniformly in $\gamma \in [0, \beta)$ for slopes $\beta > 1$ with bounded partial quotients, inside
`Papers.arxiv_2204_12287.Beatty`.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

- `Beatty.dyadicCount_shiftedSet_eq_card_filter`,
  `Beatty.dyadicModCount_shiftedSet_eq_card_filter`: exact identification between
  `Int.dyadicCount` / `Int.dyadicModCount` on `Beatty.shiftedSet β γ` and the filtered index counts
  from `BeattyProgression`.
- `Beatty.abs_dyadicCount_shiftedSet_sub_le`,
  `Beatty.exists_abs_dyadicModCount_shiftedSet_sub_le_uniform`: uniform-in-$\gamma$ dyadic and
  progression discrepancy bounds on `Beatty.shiftedSet β γ`.
- `Beatty.shiftedSet_linearFormPrimeCount_lower_bound_uniform`: uniform-in-$\gamma$ prime-count
  lower bound $\mathcal{P}_{L, \mathcal{A}}[x] \ge \frac{u}{2 \beta \varphi(u)} \frac{x}{\log x}$
  for coprime linear forms along `Beatty.shiftedSet β γ`.
- `Beatty.shiftedSet_proposition_pro_uniform`, `Beatty.shiftedSet_proposition_pro`: Section 5
  analogue of Proposition `\ref{Pro}` verifying `Int.IsMaynardWellDistributed 4 (shiftedSet β γ)`
  at level $\theta \in (0, 1/4]$ uniformly in $\gamma \in [0, \beta)$.

## Source correspondence

- `main.tex`, Section 5 (lines 1002–1076): verification of
  Proposition `\ref{Pro}` (`{\bf Hypothesis 1}`) for
  $\mathcal{A} = \{\lfloor \beta k + \gamma \rfloor\}_{k=1}^\infty$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12287.Beatty

open Finset Real

/-! ### 1. Dyadic Beatty Count Bridges and Uniform Bounds -/

/-- Exact filter-cardinality expression for `Int.dyadicModCount (shiftedSet β γ) X d a` when
$\beta > 1$ and $\gamma \ge 0$. -/
theorem dyadicModCount_shiftedSet_eq_card_filter {β γ : ℝ} (hβ1 : 1 < β) (hγ0 : 0 ≤ γ)
    (X : ℝ) (d : ℕ) (a : ℤ) :
    Int.dyadicModCount (shiftedSet β γ) X d a =
      ((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
        X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧
          (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X ∧
            ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (d : ℤ)])).card := by
  classical
  rw [Int.dyadicModCount_def, ← Set.ncard_coe_finset,
    ← ncard_shiftedSet_dyadic_modEq_eq_card_filter hβ1 hγ0 X d a]
  congr 1
  ext m
  simp only [Finset.mem_coe, Finset.mem_filter, Int.mem_dyadicFinset_iff, Set.mem_ofPred_eq]
  tauto

/-- Exact filter-cardinality expression for `Int.dyadicCount (shiftedSet β γ) X` when $\beta > 1$
and $\gamma \ge 0$. -/
theorem dyadicCount_shiftedSet_eq_card_filter {β γ : ℝ} (hβ1 : 1 < β) (hγ0 : 0 ≤ γ)
    (X : ℝ) :
    Int.dyadicCount (shiftedSet β γ) X =
      ((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦
        X ≤ (⌊β * (n : ℝ) + γ⌋ : ℝ) ∧ (⌊β * (n : ℝ) + γ⌋ : ℝ) < 2 * X)).card := by
  have h := dyadicModCount_shiftedSet_eq_card_filter hβ1 hγ0 X 1 0
  rw [Int.dyadicModCount_one_right] at h
  refine h.trans (congrArg Finset.card (Finset.filter_congr fun n _ ↦ ?_))
  simp [Int.modEq_one]

/-- Unfiltered dyadic count bound $|\mathcal{A}[X] - X / \beta| \le 3$ for $\mathcal{A} =
\mathrm{shiftedSet}(\beta, \gamma)$ with $\beta > 1$, $0 \le \gamma < \beta$, and $X > 0$. -/
theorem abs_dyadicCount_shiftedSet_sub_le {β γ X : ℝ} (hβ1 : 1 < β) (hγ0 : 0 ≤ γ)
    (hγβ : γ < β) (hX : 0 < X) :
    |(Int.dyadicCount (shiftedSet β γ) X : ℝ) - X / β| ≤ 3 := by
  rw [dyadicCount_shiftedSet_eq_card_filter hβ1 hγ0 X]
  exact abs_card_shiftedSeq_dyadic_sub_le hβ1 hγ0 hγβ hX

/-- Uniform-in-$\gamma \in [0, \beta)$ dyadic Beatty progression discrepancy bound
$|\mathcal{A}[X; d, a] - X / (\beta d)| \le C d (\log X)^3$ for $\beta > 1$ with bounded
partial quotients, all $d \ge 1$, and all $X \ge 2$. -/
theorem exists_abs_dyadicModCount_shiftedSet_sub_le_uniform {β : ℝ} (hβ1 : 1 < β)
    (hbpq : Real.HasBoundedPartialQuotients β) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 ≤ γ → γ < β →
      ∀ (d : ℕ) (a : ℤ), 1 ≤ d → ∀ X : ℝ, 2 ≤ X →
        |(Int.dyadicModCount (shiftedSet β γ) X d a : ℝ) - X / (β * (d : ℝ))| ≤
          C * (d : ℝ) * (Real.log X) ^ 3 := by
  obtain ⟨C, hC, h⟩ := exists_card_shiftedSeq_dyadic_modEq_sub_le_uniform hβ1 hbpq
  refine ⟨C, hC, fun γ hγ0 hγβ d a hd1 X hX ↦ ?_⟩
  rw [dyadicModCount_shiftedSet_eq_card_filter hβ1 hγ0 X d a]
  exact h γ hγ0 hγβ d a hd1 X hX

/-! ### 2. Analytic Growth and `NNReal` Supremum Helpers -/

private lemma log_le_rpow_div_beatty {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    Real.log u ≤ u ^ δ / δ := by
  have h1 : Real.log (u ^ δ) ≤ u ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu δ)
  rw [Real.log_rpow hu] at h1
  rw [le_div_iff₀ hδ]
  linarith

private lemma exists_log_rpow_le_rpow_beatty {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∃ X : ℝ, 2 ≤ X ∧ ∀ x : ℝ, X ≤ x → (Real.log x) ^ α ≤ x ^ r := by
  let δ : ℝ := r / (2 * α)
  have hδ : 0 < δ := by positivity
  let X : ℝ := max 2 ((1 / δ) ^ (1 / δ))
  refine ⟨X, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hxδ : 1 / δ ≤ x ^ δ := by
    have h0 : 0 ≤ 1 / δ := by positivity
    have h := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) ((le_max_right _ _).trans hx) hδ.le
    rwa [← Real.rpow_mul h0, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
  have hlog : Real.log x ≤ x ^ (2 * δ) := by
    calc Real.log x ≤ x ^ δ / δ := log_le_rpow_div_beatty hδ hx_pos
      _ = (1 / δ) * x ^ δ := by ring
      _ ≤ x ^ δ * x ^ δ := mul_le_mul_of_nonneg_right hxδ (Real.rpow_nonneg hx_pos.le δ)
      _ = x ^ (2 * δ) := by rw [← Real.rpow_add hx_pos]; ring_nf
  have hpow := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog hα.le
  refine hpow.trans_eq ?_
  rw [← Real.rpow_mul hx_pos.le]
  congr 1
  dsimp [δ]
  field_simp [hα.ne']

private lemma exists_const_mul_log_rpow_cluster_le_rpow {C m r α : ℝ}
    (_hC : 0 ≤ C) (hm : 0 ≤ m) (hr : 0 < r) (hα : α < 1 / 4) :
    ∃ X : ℝ, Real.exp 2 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∀ k : ℕ, (k : ℝ) ≤ (Real.log x) ^ α →
      C * (Real.log x) ^ (100 * (k : ℝ) ^ 2 + m) ≤ x ^ r := by
  let β₀ : ℝ := max α 0
  have hβ₀_nn : 0 ≤ β₀ := le_max_right α 0
  have hβ₀_lt : β₀ < 1 / 4 := max_lt hα (by norm_num)
  let δ : ℝ := (1 / 2 - 2 * β₀) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let L₁ : ℝ := max 2 (((100 + m) / (δ * (r / 2))) ^ (1 / δ))
  let L₂ : ℝ := max L₁ (Real.log (max 1 C) / (r / 2))
  let X : ℝ := Real.exp L₂
  have hL₂_ge2 : 2 ≤ L₂ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨X, Real.exp_le_exp.mpr hL₂_ge2, fun x hx k hk ↦ ?_⟩
  have hL_ge : L₂ ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos L₂) hx
    rwa [Real.log_exp] at this
  have hL₁_le : L₁ ≤ Real.log x := (le_max_left _ _).trans hL_ge
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L₂) hx
  have hL_ge2 : 2 ≤ Real.log x := (le_max_left _ _).trans hL₁_le
  have hL_pos : 0 < Real.log x := by linarith
  have hL_ge1 : 1 ≤ Real.log x := by linarith
  have hk_le_L : (k : ℝ) ≤ (Real.log x) ^ β₀ :=
    hk.trans (Real.rpow_le_rpow_of_exponent_le hL_ge1 (le_max_left α 0))
  have hk_sq : (k : ℝ) ^ 2 ≤ (Real.log x) ^ (2 * β₀) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_L 2
    rwa [← Real.rpow_natCast ((Real.log x) ^ β₀) 2, ← Real.rpow_mul hL_pos.le,
      mul_comm β₀] at h
  have hm_le : m ≤ m * (Real.log x) ^ (2 * β₀) :=
    le_mul_of_one_le_right hm (Real.one_le_rpow hL_ge1 (by positivity))
  have hcoeff_le : 100 * (k : ℝ) ^ 2 + m ≤ (100 + m) * (Real.log x) ^ (2 * β₀) := by
    linarith only [hk_sq, hm_le]
  have hLδ_ge : (100 + m) / (δ * (r / 2)) ≤ (Real.log x) ^ δ := by
    have h0 : 0 ≤ (100 + m) / (δ * (r / 2)) := by positivity
    have h := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) ((le_max_right _ _).trans hL₁_le) hδ.le
    rwa [← Real.rpow_mul h0, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
  have hlogL_le : Real.log (Real.log x) ≤ (Real.log x) ^ δ / δ :=
    log_le_rpow_div_beatty hδ hL_pos
  have hlogL_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL_ge1
  have hpow_half : (Real.log x) ^ (2 * β₀) * (Real.log x) ^ δ * (Real.log x) ^ δ =
      (Real.log x) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
    congr 1; dsimp [δ]; ring
  have hL_half_le : (Real.log x) ^ (1 / 2 : ℝ) ≤ Real.log x := by
    have h := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h
  have hexp_bound : (100 * (k : ℝ) ^ 2 + m) * Real.log (Real.log x) ≤ (r / 2) * Real.log x := by
    calc (100 * (k : ℝ) ^ 2 + m) * Real.log (Real.log x)
        ≤ ((100 + m) * (Real.log x) ^ (2 * β₀)) * ((Real.log x) ^ δ / δ) :=
          mul_le_mul hcoeff_le hlogL_le hlogL_nn (by positivity)
      _ = (r / 2) * ((100 + m) / (δ * (r / 2))) *
            ((Real.log x) ^ (2 * β₀) * (Real.log x) ^ δ) := by
          field_simp [hδ.ne', hr.ne']
      _ ≤ (r / 2) * (Real.log x) ^ δ * ((Real.log x) ^ (2 * β₀) * (Real.log x) ^ δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLδ_ge (by positivity))
            (by positivity)
      _ = (r / 2) * ((Real.log x) ^ (2 * β₀) * (Real.log x) ^ δ * (Real.log x) ^ δ) := by ring
      _ = (r / 2) * (Real.log x) ^ (1 / 2 : ℝ) := by rw [hpow_half]
      _ ≤ (r / 2) * Real.log x := mul_le_mul_of_nonneg_left hL_half_le (by positivity)
  have hrpow_log : (Real.log x) ^ (100 * (k : ℝ) ^ 2 + m) ≤ x ^ (r / 2) := by
    rw [Real.rpow_def_of_pos hL_pos, Real.rpow_def_of_pos hx_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hexp_bound])
  have hC_le : C ≤ x ^ (r / 2) := by
    have hlogC : Real.log (max 1 C) / (r / 2) ≤ Real.log x := (le_max_right _ _).trans hL_ge
    have hmul : Real.log (max 1 C) ≤ (r / 2) * Real.log x := by
      have := (div_le_iff₀ (by positivity : 0 < r / 2)).mp hlogC
      linarith only [this]
    calc C ≤ max 1 C := le_max_right 1 C
      _ = Real.exp (Real.log (max 1 C)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log x * (r / 2)) := Real.exp_le_exp.mpr (by linarith only [hmul])
      _ = x ^ (r / 2) := (Real.rpow_def_of_pos hx_pos (r / 2)).symm
  have hx_split : x ^ (r / 2) * x ^ (r / 2) = x ^ r := by
    rw [← Real.rpow_add hx_pos]; ring_nf
  calc C * (Real.log x) ^ (100 * (k : ℝ) ^ 2 + m)
      ≤ x ^ (r / 2) * x ^ (r / 2) := mul_le_mul hC_le hrpow_log (by positivity) (by positivity)
    _ = x ^ r := hx_split

private lemma coe_sup_toNNReal_le {α : Type*} (S : Finset α) (f : α → ℝ) {E : ℝ}
    (hE : 0 ≤ E) (h : ∀ a ∈ S, f a ≤ E) :
    ((S.sup fun a ↦ Real.toNNReal (f a) : NNReal) : ℝ) ≤ E := by
  exact (NNReal.coe_le_coe (r₂ := ⟨E, hE⟩)).mpr
    (Finset.sup_le fun a ha ↦ Real.toNNReal_le_iff_le_coe.mpr (h a ha))

private lemma coe_sup_toNNReal_le_linear {α : Type*} (S : Finset α) (f g : α → ℝ)
    {c E : ℝ} (hc : 0 ≤ c) (hE : 0 ≤ E) (h : ∀ a ∈ S, f a ≤ c * g a + E) :
    ((S.sup fun a ↦ Real.toNNReal (f a) : NNReal) : ℝ) ≤
      c * ((S.sup fun a ↦ Real.toNNReal (g a) : NNReal) : ℝ) + E := by
  set G : ℝ := ((S.sup fun a ↦ Real.toNNReal (g a) : NNReal) : ℝ)
  have hG_nn : 0 ≤ G := NNReal.coe_nonneg _
  refine coe_sup_toNNReal_le S f (by positivity) fun a ha ↦ ?_
  have hga_le : g a ≤ G :=
    (Real.le_coe_toNNReal (g a)).trans
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun a ↦ Real.toNNReal (g a)) ha))
  exact (h a ha).trans (add_le_add (mul_le_mul_of_nonneg_left hga_le hc) le_rfl)

/-! ### 3. Verification of `Int.IsMaynardWellDistributed` on Shifted Beatty Sets -/

private lemma shiftedSet_cond1_and_cond3 {β γ C_bg θ x : ℝ} {k : ℕ}
    (hβ1 : 1 < β) (hγ0 : 0 ≤ γ) (hγβ : γ < β) (hC_bg : 0 < C_bg)
    (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hx2 : 2 ≤ x) (hx_6beta : 6 * β ≤ x)
    (hlogx1 : 1 ≤ Real.log x)
    (hbg : ∀ (d : ℕ) (a : ℤ), 1 ≤ d →
      |(Int.dyadicModCount (shiftedSet β γ) x d a : ℝ) - x / (β * (d : ℝ))| ≤
        C_bg * (d : ℝ) * (Real.log x) ^ 3)
    (hc1 : (C_bg + 3) * (2 * β) * (Real.log x) ^ (100 * (k : ℝ) ^ 2 + 3) ≤ x ^ (1 / 2 : ℝ))
    (hc3 : 2 * β * C_bg * (Real.log x) ^ 3 ≤ x ^ (1 / 2 : ℝ)) :
    (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
        (((Finset.range q).sup fun a : ℕ ↦
          Real.toNNReal |(Int.dyadicModCount (shiftedSet β γ) x q a : ℝ) -
            (Int.dyadicCount (shiftedSet β γ) x : ℝ) / (q : ℝ)| : NNReal) : ℝ)) ≤
      4 * ((Int.dyadicCount (shiftedSet β γ) x : ℝ) / (Real.log x) ^ (100 * k ^ 2)) ∧
    (∀ q : ℕ, 1 ≤ q → (q : ℝ) < x ^ θ → ∀ a : ℤ,
      (Int.dyadicModCount (shiftedSet β γ) x q a : ℝ) ≤
        4 * ((Int.dyadicCount (shiftedSet β γ) x : ℝ) / (q : ℝ))) := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hdyad_sub := abs_dyadicCount_shiftedSet_sub_le hβ1 hγ0 hγβ hx_pos
  have hx_div_ge6 : 6 ≤ x / β := (le_div_iff₀ hβ_pos).mpr (by linarith)
  have hdyad_lb : x / (2 * β) ≤ (Int.dyadicCount (shiftedSet β γ) x : ℝ) := by
    have h1 := (abs_le.mp hdyad_sub).1
    have h2 : x / β - 3 ≥ x / (2 * β) := by
      have : x / β = 2 * (x / (2 * β)) := by ring
      linarith
    linarith
  have hx_2θ : x ^ (2 * θ) ≤ x ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hpow_pos : 0 < (Real.log x) ^ (100 * k ^ 2) := pow_pos hlogx_pos _
  constructor
  · let E : ℝ := (C_bg + 3) * x ^ θ * (Real.log x) ^ 3
    have hE_nn : 0 ≤ E := by positivity
    have hsum_le :
        (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
          (((Finset.range q).sup fun a : ℕ ↦
            Real.toNNReal |(Int.dyadicModCount (shiftedSet β γ) x q a : ℝ) -
              (Int.dyadicCount (shiftedSet β γ) x : ℝ) / (q : ℝ)| : NNReal) : ℝ)) ≤
          (⌊x ^ θ⌋₊ : ℝ) * E := by
      calc _ ≤ ∑ _q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, E := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
            have hq_le : (q : ℝ) ≤ x ^ θ :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity))
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
            refine coe_sup_toNNReal_le _ _ hE_nn fun a _ ↦ ?_
            have hsplit : (Int.dyadicModCount (shiftedSet β γ) x q (a : ℤ) : ℝ) -
                (Int.dyadicCount (shiftedSet β γ) x : ℝ) / (q : ℝ) =
                ((Int.dyadicModCount (shiftedSet β γ) x q (a : ℤ) : ℝ) - x / (β * (q : ℝ))) +
                  (x / β - (Int.dyadicCount (shiftedSet β γ) x : ℝ)) / (q : ℝ) := by
              field_simp [hβ_pos.ne', hq_pos.ne']
              ring
            rw [hsplit]
            have h1 := hbg q (a : ℤ) hq1
            have h2 : |(x / β - (Int.dyadicCount (shiftedSet β γ) x : ℝ)) / (q : ℝ)| ≤ 3 := by
              rw [abs_div, abs_of_pos hq_pos, abs_sub_comm]
              exact (div_le_iff₀ hq_pos).mpr
                (hdyad_sub.trans (le_mul_of_one_le_right (by norm_num) (by exact_mod_cast hq1)))
            have h3 : 3 ≤ 3 * (q : ℝ) * (Real.log x) ^ 3 := by
              have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
              have hl3 : (1 : ℝ) ≤ (Real.log x) ^ 3 := one_le_pow₀ hlogx1
              have : 1 ≤ (q : ℝ) * (Real.log x) ^ 3 := one_le_mul_of_one_le_of_one_le hqR hl3
              linarith
            have hterm1 : C_bg * (q : ℝ) * (Real.log x) ^ 3 ≤ C_bg * x ^ θ * (Real.log x) ^ 3 := by
              gcongr
            have hterm2 : 3 ≤ 3 * x ^ θ * (Real.log x) ^ 3 := by
              have h1x : 1 ≤ x ^ θ := Real.one_le_rpow hx1 hθ0.le
              have hl3 : (1 : ℝ) ≤ (Real.log x) ^ 3 := one_le_pow₀ hlogx1
              have : 1 ≤ x ^ θ * (Real.log x) ^ 3 := one_le_mul_of_one_le_of_one_le h1x hl3
              linarith
            calc |((Int.dyadicModCount (shiftedSet β γ) x q (a : ℤ) : ℝ) - x / (β * (q : ℝ))) +
                  (x / β - (Int.dyadicCount (shiftedSet β γ) x : ℝ)) / (q : ℝ)|
                ≤ |(Int.dyadicModCount (shiftedSet β γ) x q (a : ℤ) : ℝ) - x / (β * (q : ℝ))| +
                    |(x / β - (Int.dyadicCount (shiftedSet β γ) x : ℝ)) / (q : ℝ)| :=
                  abs_add_le _ _
              _ ≤ C_bg * (q : ℝ) * (Real.log x) ^ 3 + 3 := add_le_add h1 h2
              _ ≤ C_bg * x ^ θ * (Real.log x) ^ 3 + 3 * x ^ θ * (Real.log x) ^ 3 :=
                  add_le_add hterm1 hterm2
              _ = E := by dsimp [E]; ring
        _ = (⌊x ^ θ⌋₊ : ℝ) * E := by simp [Nat.card_Icc]
    have hfl_le : (⌊x ^ θ⌋₊ : ℝ) ≤ x ^ θ := Nat.floor_le (by positivity)
    have hprod_le : (⌊x ^ θ⌋₊ : ℝ) * E ≤ (C_bg + 3) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 3 := by
      calc (⌊x ^ θ⌋₊ : ℝ) * E ≤ x ^ θ * E := mul_le_mul_of_nonneg_right hfl_le hE_nn
        _ = (C_bg + 3) * (x ^ θ * x ^ θ) * (Real.log x) ^ 3 := by dsimp [E]; ring
        _ = (C_bg + 3) * x ^ (2 * θ) * (Real.log x) ^ 3 := by
            rw [← Real.rpow_add hx_pos, show θ + θ = 2 * θ by ring]
        _ ≤ (C_bg + 3) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 3 := by gcongr
    have hcmp : (C_bg + 3) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 3 ≤
        4 * ((Int.dyadicCount (shiftedSet β γ) x : ℝ) / (Real.log x) ^ (100 * k ^ 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ hpow_pos]
      have hpow_add : (Real.log x) ^ 3 * (Real.log x) ^ (100 * k ^ 2) =
          (Real.log x) ^ (100 * (k : ℝ) ^ 2 + 3) := by
        rw [← Real.rpow_natCast (Real.log x) 3, ← Real.rpow_natCast (Real.log x) (100 * k ^ 2),
          ← Real.rpow_add hlogx_pos]
        congr 1; push_cast; ring
      have hx_split : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
        rw [← Real.rpow_add hx_pos]; norm_num
      calc (C_bg + 3) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 3 * (Real.log x) ^ (100 * k ^ 2)
          = x ^ (1 / 2 : ℝ) * ((C_bg + 3) * ((Real.log x) ^ 3 * (Real.log x) ^ (100 * k ^ 2))) := by
            ring
        _ = x ^ (1 / 2 : ℝ) * ((C_bg + 3) * (Real.log x) ^ (100 * (k : ℝ) ^ 2 + 3)) := by
            rw [hpow_add]
        _ ≤ x ^ (1 / 2 : ℝ) * (x ^ (1 / 2 : ℝ) / (2 * β)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx_pos.le _)
            rw [le_div_iff₀ (by positivity)]
            linarith only [hc1]
        _ = x / (2 * β) := by rw [← mul_div_assoc, hx_split]
        _ ≤ 4 * (Int.dyadicCount (shiftedSet β γ) x : ℝ) := by linarith only [hdyad_lb,
            (by positivity : 0 ≤ (Int.dyadicCount (shiftedSet β γ) x : ℝ))]
    exact hsum_le.trans (hprod_le.trans hcmp)
  · intro q hq1 hqx a
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have h1 := (abs_le.mp (hbg q a hq1)).2
    have hq_sq : (q : ℝ) * (q : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have h1_lt : (q : ℝ) * (q : ℝ) ≤ x ^ θ * x ^ θ :=
        mul_le_mul hqx.le hqx.le hq_pos.le (by positivity)
      have hadd : x ^ θ * x ^ θ = x ^ (2 * θ) := by
        rw [← Real.rpow_add hx_pos, show θ + θ = 2 * θ by ring]
      linarith only [h1_lt, hadd, hx_2θ]
    have hx_split : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have herr_le : C_bg * (q : ℝ) * (Real.log x) ^ 3 ≤ x / (2 * β * (q : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc C_bg * (q : ℝ) * (Real.log x) ^ 3 * (2 * β * (q : ℝ))
          = ((q : ℝ) * (q : ℝ)) * (2 * β * C_bg * (Real.log x) ^ 3) := by ring
        _ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
            mul_le_mul hq_sq hc3 (by positivity) (by positivity)
        _ = x := hx_split
    have hmain : x / (β * (q : ℝ)) ≤ 2 * ((Int.dyadicCount (shiftedSet β γ) x : ℝ) / (q : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_right hdyad_lb hq_pos.le
      calc x / (β * (q : ℝ)) = 2 * ((x / (2 * β)) / (q : ℝ)) := by ring
        _ ≤ 2 * ((Int.dyadicCount (shiftedSet β γ) x : ℝ) / (q : ℝ)) := by linarith only [hdiv]
    have herr : C_bg * (q : ℝ) * (Real.log x) ^ 3 ≤
        (Int.dyadicCount (shiftedSet β γ) x : ℝ) / (q : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hdyad_lb hq_pos.le
      calc C_bg * (q : ℝ) * (Real.log x) ^ 3 ≤ x / (2 * β * (q : ℝ)) := herr_le
        _ = (x / (2 * β)) / (q : ℝ) := by ring
        _ ≤ (Int.dyadicCount (shiftedSet β γ) x : ℝ) / (q : ℝ) := hdiv
    linarith only [h1, herr, hmain]

private lemma shiftedSet_cond2_transfer {β γ κ₂ C_tr δ_save θ x : ℝ} {k B : ℕ}
    {u : Fin k → ℕ} {v : Fin k → ℤ}
    (hβ1 : 1 < β) (hκ₂ : 0 < κ₂) (hC_tr : 0 < C_tr)
    (hδs_le_κ : δ_save ≤ κ₂) (hδs_le_half : δ_save ≤ 1 / 2)
    (hθ0 : 0 < θ) (hθ_le_ds : θ ≤ δ_save / 2) (hθ_le_κ : θ ≤ κ₂ / 2) (hθ3 : θ ≤ 1 / 3)
    (hx2 : 2 ≤ x) (hlogx1 : 1 ≤ Real.log x)
    (hα_lt_half : ∀ i : Fin k, 0 ≤ v i ∧ (v i : ℝ) ≤ x ^ (1 / 2 : ℝ))
    (hu_cond : ∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ x ^ κ₂)
    (htr : ∀ (u₀ q₀ : ℕ) (v₀ a₀ : ℤ), 1 ≤ u₀ → (u₀ : ℝ) ≤ x ^ κ₂ →
      1 ≤ q₀ → (q₀ : ℝ) ≤ x ^ κ₂ →
      |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u₀ v₀ (shiftedSet β γ) x q₀ a₀ : ℝ) -
        β⁻¹ * (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u₀ v₀ Set.univ x q₀ a₀ : ℝ)| ≤
        C_tr * x ^ (1 - κ₂) + C_tr * (((v₀ / (u₀ : ℤ)).natAbs : ℝ) + 1))
    (huniv_wd : ∀ i : Fin k,
      (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊).filter (fun q ↦ q.Coprime B),
        ((((Finset.range q).filter fun a : ℕ ↦
            IsCoprime ((u i : ℤ) * (a : ℤ) + v i) (q : ℤ)).sup fun a : ℕ ↦
          Real.toNNReal |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} (u i) (v i) Set.univ x q a :
            ℝ) - (Int.linearFormPrimeCount {p : ℕ | p.Prime} (u i) (v i) Set.univ x : ℝ) /
              (Nat.linearFormTotient (u i) q : ℝ)| : NNReal) : ℝ)) ≤
        2 * ((Int.linearFormPrimeCount {p : ℕ | p.Prime} (u i) (v i) Set.univ x : ℝ) /
          (Real.log x) ^ (100 * k ^ 2)))
    (hlb_univ : ∀ i : Fin k,
      (2 / 3 : ℝ) * (x / Real.log x) ≤
        (Int.linearFormPrimeCount {p : ℕ | p.Prime} (u i) (v i) Set.univ x : ℝ))
    (hc_NA : 18 * β * C_tr * Real.log x ≤ x ^ δ_save)
    (hc_sum : 36 * β * C_tr * (Real.log x) ^ (100 * (k : ℝ) ^ 2 + 1) ≤ x ^ (δ_save / 2)) :
    ∀ i : Fin k,
      (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B),
        ((((Finset.range q).filter fun a : ℕ ↦
            IsCoprime ((u i : ℤ) * (a : ℤ) + v i) (q : ℤ)).sup fun a : ℕ ↦
          Real.toNNReal |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} (u i) (v i)
            (shiftedSet β γ) x q a : ℝ) -
            (Int.linearFormPrimeCount {p : ℕ | p.Prime} (u i) (v i) (shiftedSet β γ) x : ℝ) /
              (Nat.linearFormTotient (u i) q : ℝ)| : NNReal) : ℝ)) ≤
        4 * ((Int.linearFormPrimeCount {p : ℕ | p.Prime} (u i) (v i) (shiftedSet β γ) x : ℝ) /
          (Real.log x) ^ (100 * k ^ 2)) := by
  intro i
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hpow_pos : 0 < (Real.log x) ^ (100 * k ^ 2) := pow_pos hlogx_pos _
  obtain ⟨hu1, hu_le⟩ := hu_cond i
  obtain ⟨hv0, hv_le⟩ := hα_lt_half i
  let P : Set ℕ := {p : ℕ | p.Prime}
  let N_A : ℝ := (Int.linearFormPrimeCount P (u i) (v i) (shiftedSet β γ) x : ℝ)
  let N_Z : ℝ := (Int.linearFormPrimeCount P (u i) (v i) Set.univ x : ℝ)
  have herr_pt : ∀ (q : ℕ) (a : ℤ), 1 ≤ q → (q : ℝ) ≤ x ^ κ₂ →
      |(Int.linearFormPrimeModCount P (u i) (v i) (shiftedSet β γ) x q a : ℝ) -
        β⁻¹ * (Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ)| ≤
        3 * C_tr * x ^ (1 - δ_save) := by
    intro q a hq1 hq_le
    have hraw := htr (u i) q (v i) a hu1 hu_le hq1 hq_le
    have hq_rpow : x ^ (1 - κ₂) ≤ x ^ (1 - δ_save) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hrem : (((v i / (u i : ℤ)).natAbs : ℝ) + 1) ≤ 2 * x ^ (1 - δ_save) := by
      have hdiv_nn : 0 ≤ v i / (u i : ℤ) := Int.ediv_nonneg hv0 (Int.natCast_nonneg (u i))
      have hv_div_le : ((v i / (u i : ℤ)).natAbs : ℝ) ≤ (v i : ℝ) := by
        have h_abs : ((v i / (u i : ℤ)).natAbs : ℤ) = v i / (u i : ℤ) :=
          Int.natAbs_of_nonneg hdiv_nn
        rw [← Int.cast_natCast ((v i / (u i : ℤ)).natAbs), h_abs]
        exact_mod_cast Int.ediv_le_self (u i : ℤ) hv0
      have hx_half : x ^ (1 / 2 : ℝ) ≤ x ^ (1 - δ_save) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have h1_le : 1 ≤ x ^ (1 - δ_save) := Real.one_le_rpow hx1 (by linarith)
      linarith only [hv_div_le, hv_le, hx_half, h1_le]
    calc |(Int.linearFormPrimeModCount P (u i) (v i) (shiftedSet β γ) x q a : ℝ) -
          β⁻¹ * (Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ)|
        ≤ C_tr * x ^ (1 - κ₂) + C_tr * (((v i / (u i : ℤ)).natAbs : ℝ) + 1) := hraw
      _ ≤ C_tr * x ^ (1 - δ_save) + C_tr * (2 * x ^ (1 - δ_save)) :=
          add_le_add (mul_le_mul_of_nonneg_left hq_rpow hC_tr.le)
            (mul_le_mul_of_nonneg_left hrem hC_tr.le)
      _ = 3 * C_tr * x ^ (1 - δ_save) := by ring
  have h1_le_κ : ((1 : ℕ) : ℝ) ≤ x ^ κ₂ := by
    rw [Nat.cast_one]; exact Real.one_le_rpow hx1 hκ₂.le
  have hNA_diff : |N_A - β⁻¹ * N_Z| ≤ 3 * C_tr * x ^ (1 - δ_save) := by
    have h0 := herr_pt 1 0 le_rfl h1_le_κ
    simpa [N_A, N_Z, Int.linearFormPrimeModCount_one_right] using h0
  have hNZ_lb : (2 / 3 : ℝ) * (x / Real.log x) ≤ N_Z := hlb_univ i
  have hx_split_s : x ^ (1 - δ_save) * x ^ δ_save = x := by
    rw [← Real.rpow_add hx_pos, show (1 - δ_save) + δ_save = 1 by ring, Real.rpow_one]
  have hNA_err_small : 3 * C_tr * x ^ (1 - δ_save) ≤ (1 / (6 * β)) * (x / Real.log x) := by
    rw [← mul_div_assoc, le_div_iff₀ hlogx_pos]
    calc 3 * C_tr * x ^ (1 - δ_save) * Real.log x
        = (1 / (6 * β)) * (x ^ (1 - δ_save) * (18 * β * C_tr * Real.log x)) := by
          field_simp [hβ_pos.ne']; ring
      _ ≤ (1 / (6 * β)) * (x ^ (1 - δ_save) * x ^ δ_save) := by
          gcongr
      _ = (1 / (6 * β)) * x := by rw [hx_split_s]
  have hNA_lb_NZ : (3 / 4 : ℝ) * (β⁻¹ * N_Z) ≤ N_A := by
    have h1 := (abs_le.mp hNA_diff).1
    have h2 : (1 / (6 * β)) * (x / Real.log x) ≤ (1 / 4 : ℝ) * (β⁻¹ * N_Z) := by
      calc (1 / (6 * β)) * (x / Real.log x)
          = (1 / 4 : ℝ) * (β⁻¹ * ((2 / 3 : ℝ) * (x / Real.log x))) := by ring
        _ ≤ (1 / 4 : ℝ) * (β⁻¹ * N_Z) := by gcongr
    linarith only [h1, hNA_err_small, h2]
  have hNA_lb_x : (1 / (2 * β)) * (x / Real.log x) ≤ N_A := by
    have h1 : (1 / (2 * β)) * (x / Real.log x) =
        (3 / 4 : ℝ) * (β⁻¹ * ((2 / 3 : ℝ) * (x / Real.log x))) := by ring
    calc (1 / (2 * β)) * (x / Real.log x) ≤ (3 / 4 : ℝ) * (β⁻¹ * N_Z) := by
          rw [h1]; gcongr
      _ ≤ N_A := hNA_lb_NZ
  have hNZ_le_NA : β⁻¹ * N_Z ≤ (4 / 3 : ℝ) * N_A := by linarith only [hNA_lb_NZ]
  have hfl_sub : Finset.Icc 1 ⌊x ^ θ⌋₊ ⊆ Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 hθ3))
  let E_pt : ℝ := 6 * C_tr * x ^ (1 - δ_save)
  have hE_pt_nn : 0 ≤ E_pt := by positivity
  have hsum_step :
      (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B),
        ((((Finset.range q).filter fun a : ℕ ↦
            IsCoprime ((u i : ℤ) * (a : ℤ) + v i) (q : ℤ)).sup fun a : ℕ ↦
          Real.toNNReal |(Int.linearFormPrimeModCount P (u i) (v i) (shiftedSet β γ) x q a : ℝ) -
            N_A / (Nat.linearFormTotient (u i) q : ℝ)| : NNReal) : ℝ)) ≤
      β⁻¹ * (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B),
        ((((Finset.range q).filter fun a : ℕ ↦
            IsCoprime ((u i : ℤ) * (a : ℤ) + v i) (q : ℤ)).sup fun a : ℕ ↦
          Real.toNNReal |(Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ) -
            N_Z / (Nat.linearFormTotient (u i) q : ℝ)| : NNReal) : ℝ)) +
        ((Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B)).card * E_pt := by
    calc _ ≤ ∑ q ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B),
          (β⁻¹ * ((((Finset.range q).filter fun a : ℕ ↦
            IsCoprime ((u i : ℤ) * (a : ℤ) + v i) (q : ℤ)).sup fun a : ℕ ↦
              Real.toNNReal |(Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ) -
                N_Z / (Nat.linearFormTotient (u i) q : ℝ)| : NNReal) : ℝ) + E_pt) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
          have hq_le_θ : (q : ℝ) ≤ x ^ θ :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2).trans
              (Nat.floor_le (by positivity))
          have hq_le_κ : (q : ℝ) ≤ x ^ κ₂ :=
            hq_le_θ.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hθ_le_κ, hκ₂]))
          refine coe_sup_toNNReal_le_linear _ _ _ (by positivity) hE_pt_nn fun a _ ↦ ?_
          have hφ1 : (1 : ℝ) ≤ (Nat.linearFormTotient (u i) q : ℝ) := by
            exact_mod_cast Nat.one_le_linearFormTotient hu1 hq1
          have hφ_pos : (0 : ℝ) < (Nat.linearFormTotient (u i) q : ℝ) := by linarith
          have hsplit :
              (Int.linearFormPrimeModCount P (u i) (v i) (shiftedSet β γ) x q a : ℝ) -
                N_A / (Nat.linearFormTotient (u i) q : ℝ) =
              ((Int.linearFormPrimeModCount P (u i) (v i) (shiftedSet β γ) x q a : ℝ) -
                β⁻¹ * (Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ)) +
              β⁻¹ * ((Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ) -
                N_Z / (Nat.linearFormTotient (u i) q : ℝ)) +
              (β⁻¹ * N_Z - N_A) / (Nat.linearFormTotient (u i) q : ℝ) := by
            field_simp [hφ_pos.ne']
            ring
          rw [hsplit]
          have htri1 := abs_add_le
            (((Int.linearFormPrimeModCount P (u i) (v i) (shiftedSet β γ) x q a : ℝ) -
                β⁻¹ * (Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ)) +
              β⁻¹ * ((Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ) -
                N_Z / (Nat.linearFormTotient (u i) q : ℝ)))
            ((β⁻¹ * N_Z - N_A) / (Nat.linearFormTotient (u i) q : ℝ))
          have htri2 := abs_add_le
            ((Int.linearFormPrimeModCount P (u i) (v i) (shiftedSet β γ) x q a : ℝ) -
              β⁻¹ * (Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ))
            (β⁻¹ * ((Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ) -
              N_Z / (Nat.linearFormTotient (u i) q : ℝ)))
          have hmod_err := herr_pt q a hq1 hq_le_κ
          have hNA_div : |(β⁻¹ * N_Z - N_A) / (Nat.linearFormTotient (u i) q : ℝ)| ≤
              3 * C_tr * x ^ (1 - δ_save) := by
            rw [abs_div, abs_of_pos hφ_pos, abs_sub_comm]
            exact (div_le_iff₀ hφ_pos).mpr
              (hNA_diff.trans (le_mul_of_one_le_right (by positivity) hφ1))
          have hmid_eq :
              |β⁻¹ * ((Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ) -
                N_Z / (Nat.linearFormTotient (u i) q : ℝ))| =
              β⁻¹ * |(Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ) -
                N_Z / (Nat.linearFormTotient (u i) q : ℝ)| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hβ_pos)]
          linarith only [htri1, htri2, hmod_err, hNA_div, hmid_eq]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hmain_term :
      β⁻¹ * (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B),
        ((((Finset.range q).filter fun a : ℕ ↦
            IsCoprime ((u i : ℤ) * (a : ℤ) + v i) (q : ℤ)).sup fun a : ℕ ↦
          Real.toNNReal |(Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ) -
            N_Z / (Nat.linearFormTotient (u i) q : ℝ)| : NNReal) : ℝ)) ≤
      (8 / 3 : ℝ) * (N_A / (Real.log x) ^ (100 * k ^ 2)) := by
    have hsub_sum :
        (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B),
          ((((Finset.range q).filter fun a : ℕ ↦
              IsCoprime ((u i : ℤ) * (a : ℤ) + v i) (q : ℤ)).sup fun a : ℕ ↦
            Real.toNNReal |(Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ) -
              N_Z / (Nat.linearFormTotient (u i) q : ℝ)| : NNReal) : ℝ)) ≤
        (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊).filter (fun q ↦ q.Coprime B),
          ((((Finset.range q).filter fun a : ℕ ↦
              IsCoprime ((u i : ℤ) * (a : ℤ) + v i) (q : ℤ)).sup fun a : ℕ ↦
            Real.toNNReal |(Int.linearFormPrimeModCount P (u i) (v i) Set.univ x q a : ℝ) -
              N_Z / (Nat.linearFormTotient (u i) q : ℝ)| : NNReal) : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hfl_sub)
        (fun _ _ _ ↦ NNReal.coe_nonneg _)
    calc _ ≤ β⁻¹ * (2 * (N_Z / (Real.log x) ^ (100 * k ^ 2))) :=
          mul_le_mul_of_nonneg_left (hsub_sum.trans (huniv_wd i)) (by positivity)
      _ = 2 * ((β⁻¹ * N_Z) / (Real.log x) ^ (100 * k ^ 2)) := by ring
      _ ≤ 2 * (((4 / 3 : ℝ) * N_A) / (Real.log x) ^ (100 * k ^ 2)) := by gcongr
      _ = (8 / 3 : ℝ) * (N_A / (Real.log x) ^ (100 * k ^ 2)) := by ring
  have herr_term :
      (((Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B)).card : ℝ) * E_pt ≤
      (1 / 3 : ℝ) * (N_A / (Real.log x) ^ (100 * k ^ 2)) := by
    have hcard_le :
        (((Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B)).card : ℝ) ≤ x ^ θ := by
      have h1 : ((Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B)).card ≤
          (Finset.Icc 1 ⌊x ^ θ⌋₊).card := Finset.card_filter_le _ _
      have h2 : ((Finset.Icc 1 ⌊x ^ θ⌋₊).card : ℝ) ≤ x ^ θ := by
        simpa [Nat.card_Icc] using Nat.floor_le (by positivity : 0 ≤ x ^ θ)
      exact (Nat.cast_le.mpr h1).trans h2
    have hx_θ_ds : x ^ θ * x ^ (1 - δ_save) ≤ x ^ (1 - δ_save / 2) := by
      rw [← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hθ_le_ds])
    have hprod_le :
        (((Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B)).card : ℝ) * E_pt ≤
          6 * C_tr * x ^ (1 - δ_save / 2) := by
      calc _ ≤ x ^ θ * E_pt := mul_le_mul_of_nonneg_right hcard_le hE_pt_nn
        _ = 6 * C_tr * (x ^ θ * x ^ (1 - δ_save)) := by dsimp [E_pt]; ring
        _ ≤ 6 * C_tr * x ^ (1 - δ_save / 2) := by gcongr
    refine hprod_le.trans ?_
    rw [← mul_div_assoc, le_div_iff₀ hpow_pos]
    have hcast_exp : ((100 * k ^ 2 : ℕ) : ℝ) + 1 = 100 * (k : ℝ) ^ 2 + 1 := by push_cast; ring
    have hpow_add : Real.log x * (Real.log x) ^ (100 * k ^ 2) =
        (Real.log x) ^ (100 * (k : ℝ) ^ 2 + 1) := by
      nth_rw 1 [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_natCast (Real.log x) (100 * k ^ 2),
        ← Real.rpow_add hlogx_pos, add_comm, hcast_exp]
    have hx_split_half : x ^ (1 - δ_save / 2) * x ^ (δ_save / 2) = x := by
      rw [← Real.rpow_add hx_pos, show (1 - δ_save / 2) + δ_save / 2 = 1 by ring, Real.rpow_one]
    calc 6 * C_tr * x ^ (1 - δ_save / 2) * (Real.log x) ^ (100 * k ^ 2)
        = (1 / 3 : ℝ) * (1 / (2 * β) * (x ^ (1 - δ_save / 2) *
            (36 * β * C_tr * (Real.log x) ^ (100 * k ^ 2)))) := by
          field_simp [hβ_pos.ne']; ring
      _ ≤ (1 / 3 : ℝ) * (1 / (2 * β) *
            (x ^ (1 - δ_save / 2) * (x ^ (δ_save / 2) / Real.log x))) := by
          gcongr
          rw [le_div_iff₀ hlogx_pos]
          calc 36 * β * C_tr * (Real.log x) ^ (100 * k ^ 2) * Real.log x
              = 36 * β * C_tr * (Real.log x * (Real.log x) ^ (100 * k ^ 2)) := by ring
            _ = 36 * β * C_tr * (Real.log x) ^ (100 * (k : ℝ) ^ 2 + 1) := by rw [hpow_add]
            _ ≤ x ^ (δ_save / 2) := hc_sum
      _ = (1 / 3 : ℝ) * ((1 / (2 * β)) * (x / Real.log x)) := by
          rw [← mul_div_assoc, hx_split_half]
      _ ≤ (1 / 3 : ℝ) * N_A := by gcongr
  have hN_A_div_nn : 0 ≤ N_A / (Real.log x) ^ (100 * k ^ 2) := by positivity
  change _ ≤ 4 * (N_A / (Real.log x) ^ (100 * k ^ 2))
  linarith only [hsum_step, hmain_term, herr_term, hN_A_div_nn]

/-- Uniform-in-$\gamma \in [0, \beta)$ prime-count lower bound for coprime linear forms
$L(n) = u n + v$ along $\mathcal{A} = \mathrm{shiftedSet}(\beta, \gamma)$: for $0 < \alpha < 1/4$,
$\eta > 0$, and $\beta > 1$ with bounded partial quotients, there exists $x_0 \ge e^{e^2}$ such that
for all $0 \le \gamma < \beta$, $x \ge x_0$, $1 \le u \le (\log x)^\eta$, and $0 \le v \le x^\alpha$
with $\gcd(u, v) = 1$,
$\mathcal{P}_{L, \mathcal{A}}[x] \ge \frac{u}{2 \beta \varphi(u)} \frac{x}{\log x}$. -/
theorem shiftedSet_linearFormPrimeCount_lower_bound_uniform {α η β : ℝ}
    (hα0 : 0 < α) (hα4 : α < 1 / 4) (hη0 : 0 < η)
    (hβ1 : 1 < β) (hbpq : Real.HasBoundedPartialQuotients β) :
    ∃ x₀ : ℝ, Real.exp (Real.exp 2) ≤ x₀ ∧
      ∀ γ : ℝ, 0 ≤ γ → γ < β →
        ∀ {x : ℝ} {u : ℕ} {v : ℤ}, x₀ ≤ x →
          1 ≤ u → (u : ℝ) ≤ (Real.log x) ^ η →
          0 ≤ v → (v : ℝ) ≤ x ^ α → IsCoprime (u : ℤ) v →
          (1 / (2 * β)) * ((u : ℝ) / (u.totient : ℝ)) * (x / Real.log x) ≤
            (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v (shiftedSet β γ) x : ℝ) := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have ht1 := isIrrationalOfType_one_of_hasBoundedPartialQuotients hbpq
  obtain ⟨κ₂, hκ₂, C_tr, hC_tr, htr⟩ :=
    exists_kappa_abs_linearFormPrimeModCount_shiftedSet_sub_le_uniform hβ1 ht1
  obtain ⟨x_lb, hx_lb_e2, hlb⟩ := LinearClusters.linearFormPrimeCount_lower_bound hα0 hα4 hη0
  let δ_save : ℝ := min κ₂ (1 / 2)
  have hδs_pos : 0 < δ_save := lt_min hκ₂ (by norm_num)
  have hδs_le_κ : δ_save ≤ κ₂ := min_le_left _ _
  have hδs_le_half : δ_save ≤ 1 / 2 := min_le_right _ _
  obtain ⟨X_u, _, hX_u⟩ := exists_log_rpow_le_rpow_beatty hη0 hκ₂
  obtain ⟨X_na, _, hX_na⟩ := exists_const_mul_log_rpow_cluster_le_rpow
    (C := 18 * β * C_tr) (m := 1) (r := δ_save) (α := 0)
    (by positivity) zero_le_one hδs_pos (by norm_num)
  let x₀ : ℝ := max (max x_lb X_u) X_na
  have hx₀_e2 : Real.exp (Real.exp 2) ≤ x₀ :=
    hx_lb_e2.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨x₀, hx₀_e2, fun γ hγ0 hγβ {x} {u} {v} hx hu1 hu_le hv0 hv_le hcop ↦ ?_⟩
  have hx_lb_le : x_lb ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_Xu_le : X_u ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_na_le : X_na ≤ x := (le_max_right _ _).trans hx
  have hx_e2 : Real.exp (Real.exp 2) ≤ x := hx₀_e2.trans hx
  have hx2 : 2 ≤ x := by
    have h1 : (2 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
    exact h1.trans ((Real.exp_le_exp.mpr h1).trans hx_e2)
  have hx_pos : 0 < x := by linarith only [hx2]
  have hx1 : 1 ≤ x := by linarith only [hx2]
  have hlogx_pos : 0 < Real.log x := by
    have h1 : Real.exp 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_e2; rwa [Real.log_exp] at this
    linarith only [h1, Real.exp_pos 2]
  have hu_κ : (u : ℝ) ≤ x ^ κ₂ := hu_le.trans (hX_u x hx_Xu_le)
  have h1_κ : ((1 : ℕ) : ℝ) ≤ x ^ κ₂ := by
    rw [Nat.cast_one]; exact Real.one_le_rpow hx1 hκ₂.le
  have htr_unfilt := htr γ hγ0 hγβ x hx2 u 1 v 0 hu1 hu_κ le_rfl h1_κ
  rw [Int.linearFormPrimeModCount_one_right, Int.linearFormPrimeModCount_one_right] at htr_unfilt
  have hdiv_le : ((v / (u : ℤ)).natAbs : ℝ) + 1 ≤ 2 * x ^ (1 - δ_save) := by
    have hdiv_nn : 0 ≤ v / (u : ℤ) := Int.ediv_nonneg hv0 (Int.natCast_nonneg u)
    have hdiv_v : ((v / (u : ℤ)).natAbs : ℝ) ≤ (v : ℝ) := by
      have h_abs : ((v / (u : ℤ)).natAbs : ℤ) = v / (u : ℤ) := Int.natAbs_of_nonneg hdiv_nn
      rw [← Int.cast_natCast ((v / (u : ℤ)).natAbs), h_abs]
      exact_mod_cast Int.ediv_le_self (u : ℤ) hv0
    have hx_α_le : x ^ α ≤ x ^ (1 - δ_save) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hα4, hδs_le_half])
    have h1_le : 1 ≤ x ^ (1 - δ_save) := Real.one_le_rpow hx1 (by linarith only [hδs_le_half])
    linarith only [hdiv_v, hv_le, hx_α_le, h1_le]
  have hx_rpow_κ : x ^ (1 - κ₂) ≤ x ^ (1 - δ_save) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδs_le_κ])
  have herr_3 :
      |(Int.linearFormPrimeCount {p : ℕ | p.Prime} u v (shiftedSet β γ) x : ℝ) -
        β⁻¹ * (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ)| ≤
        3 * C_tr * x ^ (1 - δ_save) := by
    calc |(Int.linearFormPrimeCount {p : ℕ | p.Prime} u v (shiftedSet β γ) x : ℝ) -
          β⁻¹ * (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ)|
        ≤ C_tr * x ^ (1 - κ₂) + C_tr * (((v / (u : ℤ)).natAbs : ℝ) + 1) := htr_unfilt
      _ ≤ C_tr * x ^ (1 - δ_save) + C_tr * (2 * x ^ (1 - δ_save)) :=
          add_le_add (mul_le_mul_of_nonneg_left hx_rpow_κ hC_tr.le)
            (mul_le_mul_of_nonneg_left hdiv_le hC_tr.le)
      _ = 3 * C_tr * x ^ (1 - δ_save) := by ring
  have hc_na : 18 * β * C_tr * Real.log x ≤ x ^ δ_save := by
    have h0 := hX_na x hx_na_le 0 (by simp)
    simpa using h0
  have herr_small : 3 * C_tr * x ^ (1 - δ_save) ≤ (1 / (6 * β)) * (x / Real.log x) := by
    have hx_split : x ^ (1 - δ_save) * x ^ δ_save = x := by
      rw [← Real.rpow_add hx_pos, show (1 - δ_save) + δ_save = 1 by ring, Real.rpow_one]
    rw [← mul_div_assoc, le_div_iff₀ hlogx_pos]
    calc 3 * C_tr * x ^ (1 - δ_save) * Real.log x
        = (1 / (6 * β)) * (x ^ (1 - δ_save) * (18 * β * C_tr * Real.log x)) := by
          field_simp [hβ_pos.ne']; ring
      _ ≤ (1 / (6 * β)) * (x ^ (1 - δ_save) * x ^ δ_save) := by gcongr
      _ = (1 / (6 * β)) * x := by rw [hx_split]
  have hNZ_lb := hlb hx_lb_le hu1 hu_le hv0 hv_le hcop
  have htot_pos : (0 : ℝ) < (u.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hu1)
  have hu_div_ge1 : (1 : ℝ) ≤ (u : ℝ) / (u.totient : ℝ) :=
    (one_le_div htot_pos).mpr (Nat.cast_le.mpr (Nat.totient_le u))
  have h1 := (abs_le.mp herr_3).1
  set T : ℝ := ((u : ℝ) / (u.totient : ℝ)) * (x / Real.log x)
  have hgap : (1 / (6 * β)) * (x / Real.log x) ≤ (1 / (6 * β)) * T := by
    have hxdiv_nn : 0 ≤ x / Real.log x := div_nonneg hx_pos.le hlogx_pos.le
    calc (1 / (6 * β)) * (x / Real.log x)
        = (1 / (6 * β)) * (1 * (x / Real.log x)) := by ring
      _ ≤ (1 / (6 * β)) * T := by dsimp [T]; gcongr
  have hNZ_scaled : (2 / (3 * β)) * T ≤
      β⁻¹ * (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) := by
    calc (2 / (3 * β)) * T
        = β⁻¹ * ((2 * (u : ℝ) / (3 * (u.totient : ℝ))) * (x / Real.log x)) := by
          dsimp [T]; ring
      _ ≤ β⁻¹ * (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) := by gcongr
  have hdiff_coef : (1 / (2 * β)) * T = (2 / (3 * β)) * T - (1 / (6 * β)) * T := by ring
  rw [show (1 / (2 * β)) * ((u : ℝ) / (u.totient : ℝ)) * (x / Real.log x) =
      (1 / (2 * β)) * T by dsimp [T]; ring, hdiff_coef]
  linarith only [h1, herr_small, hgap, hNZ_scaled]

/-- **Section 5 analogue of Proposition `\ref{Pro}` (uniform in $\gamma \in [0, \beta)$)**
(`main.tex` lines 1002–1003): for $0 < \alpha < 1/4$, $\eta > 0$, and $\beta > 1$ with bounded
partial quotients, there exist $\theta \in (0, 1/4]$, $c_1, C_B > 0$, and $x_0 \ge e^{e^2}$
depending only on $\alpha, \eta, \beta$ such that for all $0 \le \gamma < \beta$ and $x \ge x_0$,
there exists $B \ge 1$ with $B \le \exp(c_1 \sqrt{\log x})$ and
$|\varphi(B) / B - 1| \le C_B / \log\log x$ such that `Int.IsMaynardWellDistributed 4
(shiftedSet β γ) {p : ℕ | p.Prime} k u v B x θ` holds for every family of $k \le (\log x)^\alpha$
coprime linear forms with $1 \le u_i \le (\log x)^\eta$, $P(u_i) < 0.9 \log\log x$, and
$0 \le v_i \le x^\alpha$. -/
theorem shiftedSet_proposition_pro_uniform {α η β : ℝ}
    (hα0 : 0 < α) (hα4 : α < 1 / 4) (hη0 : 0 < η)
    (hβ1 : 1 < β) (hbpq : Real.HasBoundedPartialQuotients β) :
    ∃ θ c₁ C_B x₀ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < c₁ ∧ 0 < C_B ∧ Real.exp (Real.exp 2) ≤ x₀ ∧
      ∀ γ : ℝ, 0 ≤ γ → γ < β → ∀ x : ℝ, x₀ ≤ x →
        ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) ∧
          |(B.totient : ℝ) / (B : ℝ) - 1| ≤ C_B / Real.log (Real.log x) ∧
          ∀ {k : ℕ} {u : Fin k → ℕ} {v : Fin k → ℤ},
            (k : ℝ) ≤ (Real.log x) ^ α →
            (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ (Real.log x) ^ η ∧
              (Nat.maxPrimeFac (u i) : ℝ) < 0.9 * Real.log (Real.log x) ∧
              0 ≤ v i ∧ (v i : ℝ) ≤ x ^ α ∧ IsCoprime (u i : ℤ) (v i)) →
            Int.IsMaynardWellDistributed 4 (shiftedSet β γ) {p : ℕ | p.Prime} k u v B x θ := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have ht1 := isIrrationalOfType_one_of_hasBoundedPartialQuotients hbpq
  obtain ⟨C_bg, hC_bg, hbg⟩ := exists_abs_dyadicModCount_shiftedSet_sub_le_uniform hβ1 hbpq
  obtain ⟨κ₂, hκ₂, C_tr, hC_tr, htr⟩ :=
    exists_kappa_abs_linearFormPrimeModCount_shiftedSet_sub_le_uniform hβ1 ht1
  obtain ⟨c₁, C_B, x_pro, hc₁, hC_B, hx_pro, hpro⟩ := LinearClusters.proposition_pro hα0 hα4 hη0
  obtain ⟨x_lb, hx_lb_e2, hlb⟩ := LinearClusters.linearFormPrimeCount_lower_bound hα0 hα4 hη0
  let δ_save : ℝ := min κ₂ (1 / 2)
  have hδs_pos : 0 < δ_save := lt_min hκ₂ (by norm_num)
  have hδs_le_κ : δ_save ≤ κ₂ := min_le_left _ _
  have hδs_le_half : δ_save ≤ 1 / 2 := min_le_right _ _
  let θ : ℝ := min (1 / 4) (δ_save / 2)
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ4 : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_le_ds : θ ≤ δ_save / 2 := min_le_right _ _
  have hθ_le_κ : θ ≤ κ₂ / 2 := hθ_le_ds.trans (by linarith only [hδs_le_κ])
  have hθ3 : θ ≤ 1 / 3 := hθ4.trans (by norm_num)
  obtain ⟨X_u, _, hX_u⟩ := exists_log_rpow_le_rpow_beatty hη0 hκ₂
  obtain ⟨X_c1, _, hX_c1⟩ := exists_const_mul_log_rpow_cluster_le_rpow
    (C := (C_bg + 3) * (2 * β)) (m := 3) (r := 1 / 2) (α := α)
    (by positivity) (by norm_num) (by norm_num) hα4
  obtain ⟨X_c3, _, hX_c3⟩ := exists_const_mul_log_rpow_cluster_le_rpow
    (C := 2 * β * C_bg) (m := 3) (r := 1 / 2) (α := 0)
    (by positivity) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨X_na, _, hX_na⟩ := exists_const_mul_log_rpow_cluster_le_rpow
    (C := 18 * β * C_tr) (m := 1) (r := δ_save) (α := 0)
    (by positivity) zero_le_one hδs_pos (by norm_num)
  obtain ⟨X_sum, _, hX_sum⟩ := exists_const_mul_log_rpow_cluster_le_rpow
    (C := 36 * β * C_tr) (m := 1) (r := δ_save / 2) (α := α)
    (by positivity) zero_le_one (by positivity) hα4
  let x₀ : ℝ := max (max (max x_pro x_lb) (max X_u (6 * β)))
    (max (max X_c1 X_c3) (max X_na X_sum))
  have hx₀_e2 : Real.exp (Real.exp 2) ≤ x₀ :=
    hx_pro.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨θ, c₁, C_B, x₀, hθ0, hθ4, hc₁, hC_B, hx₀_e2, fun γ hγ0 hγβ x hx ↦ ?_⟩
  have hx_pro_le : x_pro ≤ x :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_lb_le : x_lb ≤ x :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_Xu_le : X_u ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx_6beta : 6 * β ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx_c1_le : X_c1 ≤ x :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hx
  have hx_c3_le : X_c3 ≤ x :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hx
  have hx_na_le : X_na ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx_sum_le : X_sum ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx_e2 : Real.exp (Real.exp 2) ≤ x := hx₀_e2.trans hx
  have hx2 : 2 ≤ x := by
    have h1 : (2 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
    exact h1.trans ((Real.exp_le_exp.mpr h1).trans hx_e2)
  have hx1 : 1 ≤ x := by linarith only [hx2]
  have hlogx1 : 1 ≤ Real.log x := by
    have h1 : Real.exp 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_e2; rwa [Real.log_exp] at this
    linarith only [h1, Real.add_one_le_exp (2 : ℝ)]
  obtain ⟨B, hB1, hB_le, hB_tot, hB_wd⟩ := hpro x hx_pro_le
  refine ⟨B, hB1, hB_le, hB_tot, fun {k} {u} {v} hk_le huv ↦ ?_⟩
  have hk_nn : (0 : ℝ) ≤ (Real.log x) ^ α := Real.rpow_nonneg (by linarith) α
  obtain ⟨hc1, hc3_cond⟩ := shiftedSet_cond1_and_cond3 hβ1 hγ0 hγβ hC_bg hθ0 hθ4 hx2 hx_6beta hlogx1
    (hbg γ hγ0 hγβ · · · x hx2) (hX_c1 x hx_c1_le k hk_le)
    (by simpa using hX_c3 x hx_c3_le 0 (by simp))
  have hwd_univ := hB_wd hk_le huv
  rw [Int.isMaynardWellDistributed_iff] at hwd_univ ⊢
  refine ⟨hc1, ?_, hc3_cond⟩
  refine shiftedSet_cond2_transfer hβ1 hκ₂ hC_tr hδs_le_κ hδs_le_half hθ0 hθ_le_ds
    hθ_le_κ hθ3 hx2 hlogx1 ?_ ?_ (htr γ hγ0 hγβ x hx2) hwd_univ.2.1 ?_
    (by simpa using hX_na x hx_na_le 0 (by simp)) (hX_sum x hx_sum_le k hk_le)
  · intro i
    have hv0 := (huv i).2.2.2.1
    have hv_le := (huv i).2.2.2.2.1
    exact ⟨hv0, hv_le.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hα4]))⟩
  · intro i
    exact ⟨(huv i).1, (huv i).2.1.trans (hX_u x hx_Xu_le)⟩
  · intro i
    obtain ⟨hu1, hu_le, _, hv0, hv_le, hcop⟩ := huv i
    have hlb_i := hlb hx_lb_le hu1 hu_le hv0 hv_le hcop
    have htot_pos : (0 : ℝ) < (u i).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hu1)
    have hdiv_ge1 : (1 : ℝ) ≤ (u i : ℝ) / ((u i).totient : ℝ) :=
      (one_le_div htot_pos).mpr (Nat.cast_le.mpr (Nat.totient_le (u i)))
    have hxdiv_nn : 0 ≤ x / Real.log x := div_nonneg (by positivity) (by linarith)
    calc (2 / 3 : ℝ) * (x / Real.log x)
        = (2 / 3 : ℝ) * 1 * (x / Real.log x) := by ring
      _ ≤ (2 / 3 : ℝ) * ((u i : ℝ) / ((u i).totient : ℝ)) * (x / Real.log x) := by gcongr
      _ = (2 * (u i : ℝ) / (3 * ((u i).totient : ℝ))) * (x / Real.log x) := by ring
      _ ≤ _ := hlb_i

/-- Fixed-shift Section 5 analogue of Proposition `\ref{Pro}` (`main.tex` line 1003) for
$\mathcal{A} = \{\lfloor \beta k + \gamma \rfloor\}_{k=1}^\infty$ with $0 \le \gamma < \beta$. -/
theorem shiftedSet_proposition_pro {α η β γ : ℝ}
    (hα0 : 0 < α) (hα4 : α < 1 / 4) (hη0 : 0 < η)
    (hβ1 : 1 < β) (hbpq : Real.HasBoundedPartialQuotients β) (hγ0 : 0 ≤ γ) (hγβ : γ < β) :
    ∃ θ c₁ C_B x₀ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < c₁ ∧ 0 < C_B ∧ Real.exp (Real.exp 2) ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) ∧
          |(B.totient : ℝ) / (B : ℝ) - 1| ≤ C_B / Real.log (Real.log x) ∧
          ∀ {k : ℕ} {u : Fin k → ℕ} {v : Fin k → ℤ},
            (k : ℝ) ≤ (Real.log x) ^ α →
            (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ (Real.log x) ^ η ∧
              (Nat.maxPrimeFac (u i) : ℝ) < 0.9 * Real.log (Real.log x) ∧
              0 ≤ v i ∧ (v i : ℝ) ≤ x ^ α ∧ IsCoprime (u i : ℤ) (v i)) →
            Int.IsMaynardWellDistributed 4 (shiftedSet β γ) {p : ℕ | p.Prime} k u v B x θ := by
  obtain ⟨θ, c₁, C_B, x₀, hθ0, hθ4, hc₁, hC_B, hx₀, h⟩ :=
    shiftedSet_proposition_pro_uniform hα0 hα4 hη0 hβ1 hbpq
  exact ⟨θ, c₁, C_B, x₀, hθ0, hθ4, hc₁, hC_B, hx₀, h γ hγ0 hγβ⟩

end Papers.arxiv_2204_12287.Beatty
