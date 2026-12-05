module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Pittet, Bogdan Stankov, "Coulhon
   Saloff-Coste isoperimetric inequalities for finitely generated groups", arXiv:2211.03227,
   https://arxiv.org/abs/2211.03227. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03227.MassTransport

/-!
# Coulhon–Saloff-Coste Isoperimetric Inequalities

This module formalizes the main isoperimetric inequalities and the lower bound on the optimal
Coulhon–Saloff-Coste constant $C(G, S)$ from Sections 2, 3.1, 3.2, and 4.2 of
*Coulhon Saloff-Coste isoperimetric inequalities for finitely generated groups*
(`arXiv:2211.03227`): the average-word-length and successive-ball inequality `thmaveragegrowth`,
its radius-inverse corollary `thmgrowth`, the near-optimal constant-$1$ inequality `thmepsilon`,
Pete–Correia's $1/2$-constant corollary `maincor`, the original Coulhon–Saloff-Coste inequality
`coulhonSaloffCoste_original`, the tautological value $C(G, S) = \infty$ for finite groups, and
the universal lower bound $1 \le C(G, S)$ (`one_le_optimalCSCConst`).

## Main declarations

- `Papers.«arxiv-2211.03227».thmaveragegrowth`
- `Papers.«arxiv-2211.03227».thmgrowth`
- `Papers.«arxiv-2211.03227».thmepsilon`
- `Papers.«arxiv-2211.03227».maincor`
- `Papers.«arxiv-2211.03227».coulhonSaloffCoste_original`
- `Papers.«arxiv-2211.03227».optimalCSCConst_eq_top_of_finite`
- `Papers.«arxiv-2211.03227».one_le_optimalCSCConst`

## Source correspondence

- `main.tex` §2 (lines 138–141), §3.1 (lines 178–225),
  §3.2 (lines 230–236), and §4.2 (lines 463–499):
  - `\label{thmaveragegrowth}` (line 178, proof lines 464–477): `thmaveragegrowth`.
  - `\label{thmgrowth}` (line 187, proof lines 194–199): `thmgrowth`.
  - `\label{thmepsilon}` (line 203, proof lines 480–498): `thmepsilon`.
  - `\label{maincor}` (line 218): `maincor`.
  - Original Coulhon–Saloff-Coste inequality (lines 138–141): `coulhonSaloffCoste_original`.
  - Claim $C(G, S) = \infty$ for finite groups and $C(G, S) \ge 1$ (line 236):
    `optimalCSCConst_eq_top_of_finite`, `one_le_optimalCSCConst`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2211_03227

section IsoperimetricInequalities

variable {G : Type*} [Group G]

private lemma card_wordBallReal_mul_avgWordLength (S : Finset G) (r : ℕ) :
    ((wordBallReal S (r : ℝ)).card : ℝ) * avgWordLength S r =
      ∑ g ∈ wordBallReal S (r : ℝ), (Group.wordLength (S : Set G) g : ℝ) := by
  classical
  rw [avgWordLength_def, card_wordBallReal_natCast]
  have hpos : (0 : ℝ) < (Group.wordGrowth S r : ℝ) := by
    exact_mod_cast Group.wordGrowth_pos S r
  rw [mul_div_cancel₀ _ hpos.ne', wordBallReal_natCast]

private lemma one_lt_wordGrowth_of_growthInverse_eq {S Ω : Finset G} {α : ℝ}
    (hα : 0 ≤ α) (hΩ : Ω.Nonempty) {r : ℕ}
    (hr : growthInverse S ((1 + α) * (Ω.card : ℝ)) = (r : ℕ∞)) :
    1 < Group.wordGrowth S r := by
  have hΩ_ge : (1 : ℝ) ≤ (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
  have h1α : (1 : ℝ) ≤ 1 + α := by linarith
  have hv1 : (1 : ℝ) ≤ (1 + α) * (Ω.card : ℝ) := by nlinarith
  have hlt : (1 : ℝ) < (Group.wordGrowth S r : ℝ) :=
    hv1.trans_lt (lt_wordGrowth_of_growthInverse_eq hr)
  exact_mod_cast hlt

/-- Isoperimetric inequality in terms of the average word length in $B_S(r)$ and the growth of
successive balls: for $\alpha \ge 0$, nonempty finite $\Omega \subseteq G$, and finite
$r = \Phi_S[(1 + \alpha)|\Omega|]$,
$$
\frac{\alpha}{1 + \alpha} \frac{|B_S(r - 1)|}{|B_S(r)|}
  \frac{1}{\mathbb{E}[|X_r|_S]} \le \frac{|\partial_S \Omega|}{|\Omega|}.
$$ -/
theorem thmaveragegrowth {S Ω : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) {α : ℝ} (hα : 0 ≤ α)
    (hΩ : Ω.Nonempty) (hfin : growthInverse S ((1 + α) * (Ω.card : ℝ)) < ⊤) :
    let r := (growthInverse S ((1 + α) * (Ω.card : ℝ))).toNat
    (α / (1 + α)) * (((wordBallReal S ((r : ℝ) - 1)).card : ℝ) /
        ((wordBallReal S (r : ℝ)).card : ℝ)) * (1 / avgWordLength S r) ≤
      ((innerBoundary S Ω).card : ℝ) / (Ω.card : ℝ) := by
  intro r
  have hr : growthInverse S ((1 + α) * (Ω.card : ℝ)) = (r : ℕ∞) :=
    (ENat.natCast_toNat hfin.ne).symm
  have hgt1 : 1 < Group.wordGrowth S r := one_lt_wordGrowth_of_growthInverse_eq hα hΩ hr
  have havg_pos : 0 < avgWordLength S r :=
    avgWordLength_pos_of_one_lt_wordGrowth hS.closure_eq_top hgt1
  have hball_pos : (0 : ℝ) < ((wordBallReal S (r : ℝ)).card : ℝ) := by
    rw [card_wordBallReal_natCast]
    exact_mod_cast Group.wordGrowth_pos S r
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
  have hsum_conclude :
      (Ω.card : ℝ) * (α / (1 + α) * ((wordBallReal S ((r : ℝ) - 1)).card : ℝ)) ≤
        ∑ x ∈ Ω, ((rays S Ω x (r : ℝ)).card : ℝ) := by
    calc (Ω.card : ℝ) * (α / (1 + α) * ((wordBallReal S ((r : ℝ) - 1)).card : ℝ))
        = ∑ _x ∈ Ω, α / (1 + α) * ((wordBallReal S ((r : ℝ) - 1)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Ω, ((rays S Ω x (r : ℝ)).card : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ lemmaconclude hα hfin zero_lt_one x
  have hsum_twocount :
      ∑ x ∈ Ω, ((rays S Ω x (r : ℝ)).card : ℝ) =
        ∑ g ∈ wordBallReal S (r : ℝ), ((massTransportSet Ω g).card : ℝ) := by
    exact_mod_cast lemmatwocount S Ω (r : ℝ)
  have hsum_transport :
      ∑ g ∈ wordBallReal S (r : ℝ), ((massTransportSet Ω g).card : ℝ) ≤
        ((wordBallReal S (r : ℝ)).card : ℝ) * avgWordLength S r *
          ((innerBoundary S Ω).card : ℝ) := by
    calc ∑ g ∈ wordBallReal S (r : ℝ), ((massTransportSet Ω g).card : ℝ)
        ≤ ∑ g ∈ wordBallReal S (r : ℝ),
            (Group.wordLength (S : Set G) g : ℝ) * ((innerBoundary S Ω).card : ℝ) := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          exact_mod_cast lemmatransport hS Ω g
      _ = (∑ g ∈ wordBallReal S (r : ℝ), (Group.wordLength (S : Set G) g : ℝ)) *
            ((innerBoundary S Ω).card : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = ((wordBallReal S (r : ℝ)).card : ℝ) * avgWordLength S r *
            ((innerBoundary S Ω).card : ℝ) := by
          rw [card_wordBallReal_mul_avgWordLength]
  have hprod :
      (Ω.card : ℝ) * (α / (1 + α) * ((wordBallReal S ((r : ℝ) - 1)).card : ℝ)) ≤
        ((wordBallReal S (r : ℝ)).card : ℝ) * avgWordLength S r *
          ((innerBoundary S Ω).card : ℝ) :=
    hsum_conclude.trans (hsum_twocount.le.trans hsum_transport)
  have hrew :
      (α / (1 + α)) * (((wordBallReal S ((r : ℝ) - 1)).card : ℝ) /
          ((wordBallReal S (r : ℝ)).card : ℝ)) * (1 / avgWordLength S r) =
        (α / (1 + α) * ((wordBallReal S ((r : ℝ) - 1)).card : ℝ)) /
          (((wordBallReal S (r : ℝ)).card : ℝ) * avgWordLength S r) := by
    ring
  rw [hrew, div_le_div_iff₀ (mul_pos hball_pos havg_pos) hΩ_pos]
  linarith

/-- Isoperimetric inequality in terms of the generalized growth inverse $\Phi_S$ and the growth
of successive balls: for $\alpha \ge 0$, nonempty finite $\Omega \subseteq G$, and finite
$r = \Phi_S[(1 + \alpha)|\Omega|]$,
$$
\frac{\alpha}{1 + \alpha} \frac{|B_S(r - 1)|}{|B_S(r)|} \frac{1}{r} \le
  \frac{|\partial_S \Omega|}{|\Omega|}.
$$ -/
theorem thmgrowth {S Ω : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) {α : ℝ} (hα : 0 ≤ α)
    (hΩ : Ω.Nonempty) (hfin : growthInverse S ((1 + α) * (Ω.card : ℝ)) < ⊤) :
    let r := (growthInverse S ((1 + α) * (Ω.card : ℝ))).toNat
    (α / (1 + α)) * (((wordBallReal S ((r : ℝ) - 1)).card : ℝ) /
        ((wordBallReal S (r : ℝ)).card : ℝ)) * (1 / (r : ℝ)) ≤
      ((innerBoundary S Ω).card : ℝ) / (Ω.card : ℝ) := by
  intro r
  have hr : growthInverse S ((1 + α) * (Ω.card : ℝ)) = (r : ℕ∞) :=
    (ENat.natCast_toNat hfin.ne).symm
  have hgt1 : 1 < Group.wordGrowth S r := one_lt_wordGrowth_of_growthInverse_eq hα hΩ hr
  have havg_pos : 0 < avgWordLength S r :=
    avgWordLength_pos_of_one_lt_wordGrowth hS.closure_eq_top hgt1
  have hinv_le : 1 / (r : ℝ) ≤ 1 / avgWordLength S r :=
    one_div_le_one_div_of_le havg_pos (avgWordLength_le S r)
  have hcoeff_nonneg :
      0 ≤ (α / (1 + α)) * (((wordBallReal S ((r : ℝ) - 1)).card : ℝ) /
        ((wordBallReal S (r : ℝ)).card : ℝ)) :=
    mul_nonneg (div_nonneg hα (by linarith)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_left hinv_le hcoeff_nonneg).trans (thmaveragegrowth hS hα hΩ hfin)

/-- Isoperimetric inequality with outer multiplicative constant $1 - \varepsilon$ arbitrarily close
to $1$ on an infinite group $G$: for $0 < \varepsilon < 1$ and nonempty finite
$\Omega \subseteq G$,
$$
(1 - \varepsilon) \frac{1}{\Phi_S[\varepsilon^{-1}|\Omega|]} <
  \frac{|\partial_S \Omega|}{|\Omega|}.
$$ -/
theorem thmepsilon [Infinite G] {S Ω : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΩ : Ω.Nonempty) :
    let r := (growthInverse S ((1 / ε) * (Ω.card : ℝ))).toNat
    (1 - ε) * (1 / (r : ℝ)) < ((innerBoundary S Ω).card : ℝ) / (Ω.card : ℝ) := by
  classical
  intro r
  have hfin : growthInverse S ((1 / ε) * (Ω.card : ℝ)) < ⊤ :=
    growthInverse_lt_top_of_infinite hS.closure_eq_top _
  have hr : growthInverse S ((1 / ε) * (Ω.card : ℝ)) = (r : ℕ∞) :=
    (ENat.natCast_toNat hfin.ne).symm
  let α : ℝ := (1 - ε) / ε
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hε1) hε0
  have h1α : 1 + α = 1 / ε := by
    dsimp [α]
    rw [one_add_div hε0.ne', add_sub_cancel]
  have hα_frac : α / (1 + α) = 1 - ε := by
    rw [h1α]
    dsimp [α]
    rw [div_div, mul_one_div_cancel hε0.ne', div_one]
  have hr_pos_enat : 0 < growthInverse S ((1 / ε) * (Ω.card : ℝ)) := by
    refine growthInverse_pos_of_one_le S ?_
    have hΩ_ge : (1 : ℝ) ≤ (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
    have h1_le : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
    nlinarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    rw [hr] at hr_pos_enat
    exact_mod_cast hr_pos_enat
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
  have hball_pos : (0 : ℝ) < ((wordBallReal S (r : ℝ)).card : ℝ) := by
    rw [card_wordBallReal_natCast]
    exact_mod_cast Group.wordGrowth_pos S r
  let α' : ℝ := ((wordBallReal S (r : ℝ)).card : ℝ) / (Ω.card : ℝ) - 1
  have h1α' : 1 + α' = ((wordBallReal S (r : ℝ)).card : ℝ) / (Ω.card : ℝ) := by
    dsimp [α']; ring
  have hlt_ball : (1 + α) * (Ω.card : ℝ) < ((wordBallReal S (r : ℝ)).card : ℝ) := by
    rw [h1α, card_wordBallReal_natCast]
    exact lt_wordGrowth_of_growthInverse_eq hr
  have hα_lt : α < α' := by
    have hlt_div : 1 + α < ((wordBallReal S (r : ℝ)).card : ℝ) / (Ω.card : ℝ) :=
      (lt_div_iff₀ hΩ_pos).mpr hlt_ball
    linarith
  have hα'_pos : 0 < α' := hα_pos.trans hα_lt
  have h1α'_pos : 0 < 1 + α' := by linarith
  have h1α_pos : 0 < 1 + α := by linarith
  have hcard_eq : (1 + α') * (Ω.card : ℝ) = ((wordBallReal S (r : ℝ)).card : ℝ) := by
    rw [h1α', div_mul_cancel₀ _ hΩ_pos.ne']
  have hsum_35 :
      (Ω.card : ℝ) * (α' * (Ω.card : ℝ)) ≤ ∑ x ∈ Ω, ((rays S Ω x (r : ℝ)).card : ℝ) := by
    calc (Ω.card : ℝ) * (α' * (Ω.card : ℝ))
        = ∑ _x ∈ Ω, α' * (Ω.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Ω, ((rays S Ω x (r : ℝ)).card : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ lemma35 hcard_eq.le x
  have hsum_twocount :
      ∑ x ∈ Ω, ((rays S Ω x (r : ℝ)).card : ℝ) =
        ∑ g ∈ wordBallReal S (r : ℝ), ((massTransportSet Ω g).card : ℝ) := by
    exact_mod_cast lemmatwocount S Ω (r : ℝ)
  have hsum_transport :
      ∑ g ∈ wordBallReal S (r : ℝ), ((massTransportSet Ω g).card : ℝ) ≤
        ((wordBallReal S (r : ℝ)).card : ℝ) * (r : ℝ) * ((innerBoundary S Ω).card : ℝ) := by
    calc ∑ g ∈ wordBallReal S (r : ℝ), ((massTransportSet Ω g).card : ℝ)
        ≤ ∑ g ∈ wordBallReal S (r : ℝ),
            (Group.wordLength (S : Set G) g : ℝ) * ((innerBoundary S Ω).card : ℝ) := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          exact_mod_cast lemmatransport hS Ω g
      _ ≤ ∑ _g ∈ wordBallReal S (r : ℝ), (r : ℝ) * ((innerBoundary S Ω).card : ℝ) := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          rw [wordBallReal_natCast] at hg
          have hlen : (Group.wordLength (S : Set G) g : ℝ) ≤ (r : ℝ) := by
            exact_mod_cast (Group.mem_wordBall_iff.mp hg).2
          exact mul_le_mul_of_nonneg_right hlen (Nat.cast_nonneg _)
      _ = ((wordBallReal S (r : ℝ)).card : ℝ) * (r : ℝ) * ((innerBoundary S Ω).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hfrac_lt : α / (1 + α) < α' / (1 + α') := by
    rw [div_lt_div_iff₀ h1α_pos h1α'_pos]
    nlinarith
  have hstrict :
      (Ω.card : ℝ) * ((1 - ε) * ((wordBallReal S (r : ℝ)).card : ℝ)) <
        (Ω.card : ℝ) * (α' * (Ω.card : ℝ)) := by
    have hmul :
        (1 - ε) * ((wordBallReal S (r : ℝ)).card : ℝ) < α' * (Ω.card : ℝ) := by
      rw [← hα_frac]
      calc (α / (1 + α)) * ((wordBallReal S (r : ℝ)).card : ℝ)
          < (α' / (1 + α')) * ((wordBallReal S (r : ℝ)).card : ℝ) :=
            mul_lt_mul_of_pos_right hfrac_lt hball_pos
        _ = (α' / (1 + α')) * ((1 + α') * (Ω.card : ℝ)) := by rw [hcard_eq]
        _ = α' * (Ω.card : ℝ) := by rw [← mul_assoc, div_mul_cancel₀ _ h1α'_pos.ne']
    exact mul_lt_mul_of_pos_left hmul hΩ_pos
  have hprod :
      (Ω.card : ℝ) * ((1 - ε) * ((wordBallReal S (r : ℝ)).card : ℝ)) <
        ((wordBallReal S (r : ℝ)).card : ℝ) * (r : ℝ) * ((innerBoundary S Ω).card : ℝ) :=
    hstrict.trans_le (hsum_35.trans (hsum_twocount.le.trans hsum_transport))
  have hrew :
      (1 - ε) * (1 / (r : ℝ)) =
        ((1 - ε) * ((wordBallReal S (r : ℝ)).card : ℝ)) /
          (((wordBallReal S (r : ℝ)).card : ℝ) * (r : ℝ)) := by
    rw [mul_one_div, mul_comm ((wordBallReal S (r : ℝ)).card : ℝ) (r : ℝ),
      mul_div_mul_right _ _ hball_pos.ne']
  rw [hrew, div_lt_div_iff₀ (mul_pos hball_pos hr_pos) hΩ_pos]
  linarith

/-- Improved Coulhon–Saloff-Coste inequality with outer constant $1/2$: on any infinite group $G$
with finite symmetric generating set $S$, every nonempty finite $\Omega \subseteq G$ satisfies
$$
\frac{1}{2} \frac{1}{\Phi_S[2|\Omega|]} < \frac{|\partial_S \Omega|}{|\Omega|}.
$$ -/
theorem maincor [Infinite G] {S Ω : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (hΩ : Ω.Nonempty) :
    let r := (growthInverse S (2 * (Ω.card : ℝ))).toNat
    (1 / 2 : ℝ) * (1 / (r : ℝ)) < ((innerBoundary S Ω).card : ℝ) / (Ω.card : ℝ) := by
  have h := thmepsilon hS (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hΩ
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] at h

/-- Original Coulhon–Saloff-Coste isoperimetric inequality: on any infinite group $G$ with finite
symmetric generating set $S$, every nonempty finite $\Omega \subseteq G$ satisfies
$$
\frac{1}{4 |S| \Phi_S[2|\Omega|]} \le \frac{|\partial_S \Omega|}{|\Omega|}.
$$ -/
theorem coulhonSaloffCoste_original [Infinite G] {S Ω : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (hΩ : Ω.Nonempty) :
    let r := (growthInverse S (2 * (Ω.card : ℝ))).toNat
    (1 / (4 * (S.card : ℝ))) * (1 / (r : ℝ)) ≤ ((innerBoundary S Ω).card : ℝ) / (Ω.card : ℝ) := by
  intro r
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h0' : (S : Set G) = ∅ := by simp [h0]
    rw [h0'] at hS
    exact Group.not_isSymmetricGeneratingSet_empty hS
  have hScard : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSne.card_pos
  have hcoeff : (1 / (4 * (S.card : ℝ))) ≤ (1 / 2 : ℝ) := by
    have h4S : (2 : ℝ) ≤ 4 * (S.card : ℝ) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h4S
  have hr_nonneg : 0 ≤ 1 / (r : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg r)
  exact (mul_le_mul_of_nonneg_right hcoeff hr_nonneg).trans (maincor hS hΩ).le

end IsoperimetricInequalities

section OptimalCSCConstant

variable {G : Type*} [Group G]

/-- For every finite group $G$ and finite subset $S \subseteq G$, the optimal
Coulhon–Saloff-Coste constant is $C(G, S) = \infty$. -/
theorem optimalCSCConst_eq_top_of_finite [Finite G] (S : Finset G) :
    optimalCSCConst S = ⊤ := by
  let _ : Fintype G := Fintype.ofFinite G
  have hmem : ∀ c : ℝ≥0∞, c ≠ ⊤ → c ∈ cscConstSet S := by
    intro c hc
    rw [cscConstSet_def]
    refine ⟨hc, (Fintype.card G : ℝ), Nat.cast_nonneg _, fun Ω hΩ ↦ ?_⟩
    have htop : growthInverse S ((1 + (Fintype.card G : ℝ)) * (Ω.card : ℝ)) = ⊤ := by
      rw [growthInverse_eq_top_iff]
      intro r
      have hcard_le : Group.wordGrowth S r ≤ Fintype.card G := by
        classical
        rw [← Group.card_wordBall]
        exact Finset.card_le_univ _
      have hΩ_ge : (1 : ℝ) ≤ (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
      have hle_real : (Group.wordGrowth S r : ℝ) ≤ (Fintype.card G : ℝ) := by
        exact_mod_cast hcard_le
      nlinarith
    simp [htop]
  rw [optimalCSCConst_def]
  refine le_antisymm le_top (le_of_forall_lt fun b hb ↦ ?_)
  have hb1 : b + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hb.ne, ENNReal.one_ne_top⟩
  exact (ENNReal.lt_add_right hb.ne one_ne_zero).trans_le (le_sSup (hmem (b + 1) hb1))

private lemma ofReal_one_sub_mem_cscConstSet [Infinite G] {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ENNReal.ofReal (1 - ε) ∈ cscConstSet S := by
  classical
  rw [cscConstSet_def]
  refine ⟨ENNReal.ofReal_ne_top, 1 / ε - 1, ?_, fun Ω hΩ ↦ ?_⟩
  · have : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
    linarith
  · have h1α : 1 + (1 / ε - 1) = 1 / ε := by ring
    rw [h1α]
    have hfin : growthInverse S ((1 / ε) * (Ω.card : ℝ)) < ⊤ :=
      growthInverse_lt_top_of_infinite hS.closure_eq_top _
    let r : ℕ := (growthInverse S ((1 / ε) * (Ω.card : ℝ))).toNat
    have hr : growthInverse S ((1 / ε) * (Ω.card : ℝ)) = (r : ℕ∞) :=
      (ENat.natCast_toNat hfin.ne).symm
    have hr_pos_enat : 0 < growthInverse S ((1 / ε) * (Ω.card : ℝ)) := by
      refine growthInverse_pos_of_one_le S ?_
      have hΩ_ge : (1 : ℝ) ≤ (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
      have h1_le : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
      nlinarith
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      rw [hr] at hr_pos_enat
      exact_mod_cast hr_pos_enat
    have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
    have hthm : (1 - ε) * (1 / (r : ℝ)) < ((innerBoundary S Ω).card : ℝ) / (Ω.card : ℝ) :=
      thmepsilon hS hε0 hε1 hΩ
    have hlhs :
        ENNReal.ofReal (1 - ε) / ((growthInverse S ((1 / ε) * (Ω.card : ℝ)) : ℕ∞) : ℝ≥0∞) =
          ENNReal.ofReal ((1 - ε) * (1 / (r : ℝ))) := by
      rw [hr, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_div_of_pos hr_pos, mul_one_div]
    have hrhs :
        ((innerBoundary S Ω).card : ℝ≥0∞) / (Ω.card : ℝ≥0∞) =
          ENNReal.ofReal (((innerBoundary S Ω).card : ℝ) / (Ω.card : ℝ)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos hΩ_pos]
    convert (hlhs ▸ hrhs ▸ ENNReal.ofReal_le_ofReal hthm.le)

/-- Universal lower bound on the optimal Coulhon–Saloff-Coste constant: for every finitely
generated group $G$ and finite symmetric generating set $S$, $1 \le C(G, S)$. -/
theorem one_le_optimalCSCConst {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) :
    1 ≤ optimalCSCConst S := by
  rcases finite_or_infinite G with hfin | hinf
  · rw [optimalCSCConst_eq_top_of_finite S]
    exact le_top
  · rw [optimalCSCConst_def]
    refine le_of_forall_lt fun x hx ↦ ?_
    have hx_ne : x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
    have hx_real : x.toReal < 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hx
    let ε : ℝ := (1 - x.toReal) / 2
    have hε0 : 0 < ε := by dsimp [ε]; linarith
    have hε1 : ε < 1 := by
      have hx0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
      dsimp [ε]
      linarith
    have hx_lt : x.toReal < 1 - ε := by dsimp [ε]; linarith
    have hmem := ofReal_one_sub_mem_cscConstSet hS hε0 hε1
    calc x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx_ne).symm
      _ < ENNReal.ofReal (1 - ε) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hx_lt
      _ ≤ sSup (cscConstSet S) := le_sSup hmem

end OptimalCSCConstant

end Papers.arxiv_2211_03227
