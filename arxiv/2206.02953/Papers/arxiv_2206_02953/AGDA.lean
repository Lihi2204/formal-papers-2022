module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Das, Bernhard Schölkopf, Michael
   Muehlebach, "Sampling without Replacement Leads to Faster Rates in Finite-Sum Minimax
   Optimization", arXiv:2206.02953, https://arxiv.org/abs/2206.02953. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02953.Defs
public import Papers.arxiv_2206_02953.Algorithms
public import Papers.arxiv_2206_02953.TwoSidedPL
public import Papers.arxiv_2206_02953.AGDALinearization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Convergence Analysis of AGDA-RR, AGDA-AS, and AGDA-IG

Step 3 Lyapunov contraction, multi-epoch unrolling, stepsize tuning, compact bounded-iterate
adaptation, and squared-distance convergence to the saddle set for AGDA-RR, AGDA-AS, and AGDA-IG
on smooth two-sided Polyak–Łojasiewicz (2PL) minimax problems in `arXiv:2206.02953`.

## Main declarations

- **Explicit constants**: `agdaRRConst`, `agdaASConst`.
- **One-epoch contractions (local variance)**: `agda_rr_epoch_contraction`,
  `agda_as_epoch_contraction`.
- **AGDA-RR**: `agda_rr_alpha_convergence`,
  `agda_rr_convergence`.
- **AGDA-AS / AGDA-IG**: `agda_as_alpha_convergence`,
  `agda_as_alpha_sup_convergence`, `agda_as_convergence`, `agda_as_sup_convergence`,
  `agda_ig_convergence`.
- **Bounded iterates (`supplement.tex:1390-1395`)**: `agda_rr_bounded_iterates_alpha_convergence`,
  `agda_as_bounded_iterates_alpha_convergence`.
- **Saddle-set distance (`supplement.tex:1397-1401`)**: `agda_rr_saddleDist_convergence`,
  `agda_as_saddleDist_convergence`.

## Source correspondence & errata

From `arXiv:2206.02953` (`supplement.tex`, Sections E.2–E.4; `neurips_2022.tex`, Section 4):
, , bounded-iterate
remark (`supplement.tex:1390-1395`), and saddle-distance corollary (`supplement.tex:1397-1401`).
Three statement repairs are included explicitly (counterexamples in `Counterexamples.lean`):
1. **Erratum 2**: `μ₁ ≤ l` and `μ₂ ≤ l` (for `κ ≥ 1`, `μ₁ μ₂ ≤ l²`, `n α (l + l²/μ₂) ≤ 1`).
2. **Erratum 3**: `1 ≤ V₀` and `1 < V₀ √n K` (RR) or `1 < V₀ K` (AS/IG) for `α > 0` and
   `exp (-2 log (V₀ s K)) V₀ ≤ 1 / (s² K²)`.
3. **Erratum 4**: repaired saddle-distance factor `2 l² / μ₂²` (`infDist_saddleSet_sq_le_lyapunov`).
-/

@[expose] public section

open Finset Metric Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2206_02953

/-! ### Explicit Numerical Constants -/

/-- Explicit constant `c = 330000` in the AGDA-RR rate,
bounding `(42 / 100) * 16 * (3 + (73 / 2) ^ 3)`. -/
def agdaRRConst : ℝ := 330000

/-- Explicit constant `ĉ = 4700000` in the AGDA-AS/IG rate,
bounding `2 * 16 * (2 + 3 * (73 / 2) ^ 3)`. -/
def agdaASConst : ℝ := 4700000

/-! ### Private Algebraic, Expectation, and Parameter Helpers -/

section Helpers

private theorem unifExpect_prod {Ω₁ Ω₂ : Type*} [Finite Ω₁] [Finite Ω₂] (g : Ω₁ × Ω₂ → ℝ) :
    unifExpect g = unifExpect (fun ω₁ : Ω₁ ↦ unifExpect (fun ω₂ : Ω₂ ↦ g (ω₁, ω₂))) := by
  let _ := Fintype.ofFinite Ω₁; let _ := Fintype.ofFinite Ω₂
  simp only [unifExpect_real_eq, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    Finset.mul_sum, mul_inv, mul_assoc]

private theorem unifExpect_sub {Ω : Type*} [Finite Ω] (f g : Ω → ℝ) :
    unifExpect (fun ω ↦ f ω - g ω) = unifExpect f - unifExpect g := by
  rw [show (fun ω ↦ f ω - g ω) = fun ω ↦ f ω + (-1 : ℝ) * g ω from funext fun _ ↦ by ring,
    unifExpect_add, unifExpect_const_mul]; ring

private theorem unifExpect_sub_const {Ω : Type*} [Finite Ω] [Nonempty Ω] (f : Ω → ℝ) (c : ℝ) :
    unifExpect (fun ω ↦ f ω - c) = unifExpect f - c := by rw [unifExpect_sub, unifExpect_const]

private theorem unifExpect_const_sub {Ω : Type*} [Finite Ω] [Nonempty Ω] (c : ℝ) (f : Ω → ℝ) :
    unifExpect (fun ω ↦ c - f ω) = c - unifExpect f := by rw [unifExpect_sub, unifExpect_const]

private theorem norm_sq_young_three_sevenths {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    ‖u‖ ^ 2 ≤ (10 / 7 : ℝ) * ‖v‖ ^ 2 + (10 / 3 : ℝ) * ‖u - v‖ ^ 2 := by
  have h0 : 0 ≤ ‖(3 : ℝ) • v - (7 : ℝ) • (u - v)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (by norm_num), real_inner_smul_left, real_inner_smul_right] at h0
  have hu := norm_add_sq_real v (u - v); rw [add_sub_cancel] at hu; linarith

private theorem recurrence_unroll_le_bound {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    {K : ℕ} (a : ℕ → ℝ) (hstep : ∀ m < K, a (m + 1) ≤ r * a m + C) :
    a K ≤ r ^ K * a 0 + C / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hrec : ∀ m ≤ K, a m ≤ r ^ m * a 0 + C / (1 - r) := fun m ↦ by
    induction m with
    | zero => intro _; rw [pow_zero, one_mul]; linarith [div_nonneg hC h1r.le]
    | succ k ih =>
      intro hk
      refine ((hstep k hk).trans <|
        add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) hr0) le_rfl).trans_eq ?_
      rw [pow_succ']; field_simp [h1r.ne']; ring
  exact hrec K le_rfl

private theorem agda_param_bounds {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ₁ μ₂ α : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (hα : 0 < α)
    (hα_le : α ≤ 1 / (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * n * l)) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2); let β : ℝ := η * α
    0 < β ∧ (n : ℝ) * β * l ≤ 1 / 5 ∧ (n : ℝ) * α * l ≤ 1 / 5 ∧ (n : ℝ) * β * μ₂ ≤ 1 / 5 ∧
    (n : ℝ) * α * ((l : ℝ) + (l : ℝ) ^ 2 / μ₂) ≤ 1 ∧ μ₁ * μ₂ ≤ (l : ℝ) ^ 2 ∧
    μ₁ * n * α / 2 ≤ 1 / 10 := by
  intro η β
  have hl : 0 < (l : ℝ) := lt_of_lt_of_le hμ₁ hμ₁l; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hη_ge : (73 / 2 : ℝ) ≤ η := by
    dsimp only [η]; rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * μ₂ ^ 2)]
    nlinarith [sq_nonneg ((l : ℝ) - μ₂)]
  have h5 : 5 * η * n * l * α ≤ 1 := by
    linarith [(le_div_iff₀ (show 0 < 5 * η * n * l by positivity)).1 hα_le]
  have hnβl : (n : ℝ) * β * l ≤ 1 / 5 := by dsimp only [β]; linarith
  have hnαl : (n : ℝ) * α * l ≤ 1 / 5 := by
    linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ η by linarith)
      (show 0 ≤ (n : ℝ) * α * l by positivity),
      show (n : ℝ) * α * l * η = (n : ℝ) * β * l by dsimp only [β]; ring]
  have hL_le : (l : ℝ) + (l : ℝ) ^ 2 / μ₂ ≤ 5 * η * l := by
    dsimp only [η]; refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * μ₂ ^ 2 by positivity)
    rw [show ((l : ℝ) + (l : ℝ) ^ 2 / μ₂) * (2 * μ₂ ^ 2) =
        2 * l * μ₂ ^ 2 + 2 * (l : ℝ) ^ 2 * μ₂ by field_simp [hμ₂.ne'],
      show (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * l) * (2 * μ₂ ^ 2) =
        365 * (l : ℝ) ^ 3 by field_simp [hμ₂.ne']; ring]
    nlinarith [mul_le_mul_of_nonneg_left (show μ₂ ^ 2 ≤ (l : ℝ) ^ 2 by nlinarith) hl.le,
      mul_le_mul_of_nonneg_left hμ₂l (sq_nonneg (l : ℝ))]
  exact ⟨mul_pos (by linarith) hα, hnβl, hnαl,
    (mul_le_mul_of_nonneg_left hμ₂l (by positivity)).trans hnβl,
    by linarith [mul_le_mul_of_nonneg_left hL_le (show 0 ≤ (n : ℝ) * α by positivity),
      show (n : ℝ) * α * (5 * η * l) = 5 * η * n * l * α by ring],
    by nlinarith,
    by linarith [mul_le_mul_of_nonneg_right hμ₁l (show 0 ≤ (n : ℝ) * α by positivity)]⟩

private theorem xpass_alg {n l α σ s d g gPhi gDiff dPhi dFx eR eRsq : ℝ}
    (hn : 0 < n) (hl : 0 ≤ l) (hα : 0 < α) (hd : 0 ≤ d) (hg : 0 ≤ g) (hnαl : n * α * l ≤ 1 / 5)
    (hPhi : dPhi ≤ n * α * gDiff - (n * α / 2) * gPhi + (α ^ 3 / n) * eRsq)
    (hFx : dFx ≤ (n * α + (l / 2) * n ^ 2 * α ^ 2) * g ^ 2 + (l * α ^ 4 / 2) * eRsq +
      (6 * α ^ 2 / 5) * g * eR)
    (heR : eR ≤ (2 * n ^ 2 * l / 3) * g + σ * l * n * s)
    (heRsq : eRsq ≤ (3 * n ^ 4 * l ^ 2 / 4) * g ^ 2 + d * σ ^ 2 * l ^ 2 * n ^ 2 * s ^ 2) :
    dPhi ≤ n * α * gDiff - (n * α / 2) * gPhi + (3 * n * α / 100) * g ^ 2 +
        d * n * α ^ 3 * l ^ 2 * σ ^ 2 * s ^ 2 ∧
      dFx + dPhi ≤ n * α * gDiff - (n * α / 2) * gPhi + (9 * n * α / 5) * g ^ 2 +
        (d + d / 10 + 18 / 25) * n * α ^ 3 * l ^ 2 * σ ^ 2 * s ^ 2 := by
  set u := n * α * l; set N := n * α ^ 3 * l ^ 2 * σ ^ 2 * s ^ 2
  have hu2 : u ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hnαl 2
  have hu3 : u ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hnαl 3
  have h1 : (α ^ 3 / n) * eRsq ≤ (3 * n ^ 3 * α ^ 3 * l ^ 2 / 4) * g ^ 2 + d * N :=
    (mul_le_mul_of_nonneg_left heRsq (by positivity)).trans_eq <| by
      dsimp only [N]; field_simp [hn.ne']
  have hc1 : 3 * n ^ 3 * α ^ 3 * l ^ 2 / 4 ≤ 3 * n * α / 100 := by
    rw [show 3 * n ^ 3 * α ^ 3 * l ^ 2 / 4 = (3 * n * α / 4) * u ^ 2 by dsimp only [u]; ring]
    nlinarith [show 0 < n * α by positivity]
  have hquad_r : (l * α ^ 4 / 2) * eRsq ≤
      (3 * n ^ 4 * α ^ 4 * l ^ 3 / 8) * g ^ 2 + (d / 10) * N := by
    have htail : (l * α ^ 4 / 2) * (d * σ ^ 2 * l ^ 2 * n ^ 2 * s ^ 2) ≤ (d / 10) * N := by
      rw [show (l * α ^ 4 / 2) * (d * σ ^ 2 * l ^ 2 * n ^ 2 * s ^ 2) = u * (d / 2 * N) by
        dsimp only [u, N]; ring]; nlinarith [mul_nonneg hd (show 0 ≤ N by positivity)]
    linarith [mul_le_mul_of_nonneg_left heRsq (show 0 ≤ l * α ^ 4 / 2 by positivity)]
  have hlin_r : (6 * α ^ 2 / 5) * g * eR ≤
      (n * α / 2 + 4 * n ^ 2 * α ^ 2 * l / 5) * g ^ 2 + (18 / 25 : ℝ) * N := by
    have hyoung : (6 * α ^ 2 / 5) * g * (σ * l * n * s) ≤ (n * α / 2) * g ^ 2 + (18 / 25) * N := by
      refine le_of_mul_le_mul_left ?_ (show 0 < 2 * n * α by positivity)
      dsimp only [N]; nlinarith [sq_nonneg (n * α * g - (6 / 5 : ℝ) * α ^ 2 * n * l * σ * s)]
    nlinarith [mul_le_mul_of_nonneg_left heR (show 0 ≤ (6 * α ^ 2 / 5) * g by positivity)]
  have hc2 : n * α + (l / 2) * n ^ 2 * α ^ 2 + n * α / 2 + 4 * n ^ 2 * α ^ 2 * l / 5 +
      3 * n ^ 3 * α ^ 3 * l ^ 2 / 4 + 3 * n ^ 4 * α ^ 4 * l ^ 3 / 8 ≤ 9 * n * α / 5 := by
    rw [show n * α + (l / 2) * n ^ 2 * α ^ 2 + n * α / 2 + 4 * n ^ 2 * α ^ 2 * l / 5 +
        3 * n ^ 3 * α ^ 3 * l ^ 2 / 4 + 3 * n ^ 4 * α ^ 4 * l ^ 3 / 8 =
        (n * α) * (3 / 2 + (13 / 10 : ℝ) * u + (3 / 4 : ℝ) * u ^ 2 + (3 / 8 : ℝ) * u ^ 3) by
      dsimp only [u]; ring]; nlinarith [show 0 < n * α by positivity]
  dsimp only [N] at h1 hquad_r hlin_r
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hc1 (sq_nonneg g)],
    by linarith [mul_le_mul_of_nonneg_right hc2 (sq_nonneg g)]⟩

private theorem ypass_alg {n l μ₂ β σ s d g gap dFy eS eSsq : ℝ}
    (hn : 0 < n) (hl : 0 ≤ l) (hβ : 0 < β) (hd : 0 ≤ d) (hg : 0 ≤ g) (hnβl : n * β * l ≤ 1 / 5)
    (hFy : dFy ≤ (-n * β + l * n ^ 2 * β ^ 2) * g ^ 2 + β ^ 2 * g * eS + l * β ^ 4 * eSsq)
    (heS : eS ≤ (2 * n ^ 2 * l / 3) * g + σ * l * n * s)
    (heSsq : eSsq ≤ (3 * n ^ 4 * l ^ 2 / 4) * g ^ 2 + d * σ ^ 2 * l ^ 2 * n ^ 2 * s ^ 2)
    (hpl : 2 * μ₂ * gap ≤ g ^ 2) :
    dFy ≤ -(n * β * μ₂) * gap + (d / 5 + 2) * n * β ^ 3 * l ^ 2 * σ ^ 2 * s ^ 2 := by
  set u := n * β * l; set N := n * β ^ 3 * l ^ 2 * σ ^ 2 * s ^ 2
  have hu3 : u ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hnβl 3
  have hquad_s : l * β ^ 4 * eSsq ≤ (3 * n ^ 4 * l ^ 3 * β ^ 4 / 4) * g ^ 2 + (d / 5) * N := by
    have htail : l * β ^ 4 * (d * σ ^ 2 * l ^ 2 * n ^ 2 * s ^ 2) ≤ (d / 5) * N := by
      rw [show l * β ^ 4 * (d * σ ^ 2 * l ^ 2 * n ^ 2 * s ^ 2) = u * (d * N) by
        dsimp only [u, N]; ring]; nlinarith [mul_nonneg hd (show 0 ≤ N by positivity)]
    linarith [mul_le_mul_of_nonneg_left heSsq (show 0 ≤ l * β ^ 4 by positivity)]
  have hlin_s : β ^ 2 * g * eS ≤ (n * β / 8 + 2 * n ^ 2 * β ^ 2 * l / 3) * g ^ 2 + 2 * N := by
    have hyoung : β ^ 2 * g * (σ * l * n * s) ≤ (n * β / 8) * g ^ 2 + 2 * N := by
      refine le_of_mul_le_mul_left ?_ (show 0 < 2 * n * β by positivity)
      dsimp only [N]; nlinarith [sq_nonneg ((1 / 2 : ℝ) * n * β * g - 2 * β ^ 2 * n * l * σ * s)]
    nlinarith [mul_le_mul_of_nonneg_left heS (show 0 ≤ β ^ 2 * g by positivity)]
  have hc : -n * β + l * n ^ 2 * β ^ 2 + n * β / 8 + 2 * n ^ 2 * β ^ 2 * l / 3 +
      3 * n ^ 4 * l ^ 3 * β ^ 4 / 4 ≤ -(n * β / 2) := by
    rw [show -n * β + l * n ^ 2 * β ^ 2 + n * β / 8 + 2 * n ^ 2 * β ^ 2 * l / 3 +
        3 * n ^ 4 * l ^ 3 * β ^ 4 / 4 =
        (n * β) * (-(7 / 8 : ℝ) + (5 / 3 : ℝ) * u + (3 / 4 : ℝ) * u ^ 3) by dsimp only [u]; ring]
    nlinarith [show 0 < n * β by positivity]
  dsimp only [N] at hquad_s hlin_s
  linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg g),
    show -(n * β / 2) * g ^ 2 ≤ -(n * β * μ₂) * gap by nlinarith [show 0 < n * β by positivity]]

private theorem lyapunov_step_combine {n : ℕ} {l : ℝ≥0} {μ₁ μ₂ α t : ℝ}
    {a₀ b₀ a₁ b₁ gPhiSq gFSq gDiffSq noiseA noiseB noiseY : ℝ}
    (hμ₂ : 0 < μ₂) (hμl_sq : μ₁ * μ₂ ≤ (l : ℝ) ^ 2) (hnα : 0 ≤ (n : ℝ) * α)
    (ht_eq : t = 1 - (n : ℝ) * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2) * α) * μ₂)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb₀ : 0 ≤ b₀) (hgPhi : 0 ≤ gPhiSq) (hgDiff : 0 ≤ gDiffSq)
    (hpl_phi : 2 * μ₁ * a₀ ≤ gPhiSq) (hgDiff_le : gDiffSq ≤ (2 * (l : ℝ) ^ 2 / μ₂) * b₀)
    (hyoung : gFSq ≤ (10 / 7 : ℝ) * gPhiSq + (10 / 3 : ℝ) * gDiffSq)
    (ha₁ : a₁ ≤ a₀ + (n : ℝ) * α * gDiffSq - ((n : ℝ) * α / 2) * gPhiSq +
      (3 * (n : ℝ) * α / 100) * gFSq + noiseA)
    (hb₁ : b₁ ≤ t * b₀ + t * ((n : ℝ) * α) * gDiffSq - t * ((n : ℝ) * α / 2) * gPhiSq +
      t * (9 * (n : ℝ) * α / 5) * gFSq + t * noiseB + noiseY) :
    a₁ + (1 / 10 : ℝ) * b₁ ≤ (1 - μ₁ * n * α / 2) * (a₀ + (1 / 10 : ℝ) * b₀) + noiseA +
      (1 / 10 : ℝ) * t * noiseB + (1 / 10 : ℝ) * noiseY := by
  have hsub_gF := mul_le_mul_of_nonneg_left hyoung
    (mul_nonneg hnα (show (0 : ℝ) ≤ 3 / 100 + (9 / 50 : ℝ) * t by linarith))
  have hphi_term :
      ((n : ℝ) * α * (-(1 / 2) - (1 / 20 : ℝ) * t + (3 / 100 + (9 / 50 : ℝ) * t) * (10 / 7))) *
          gPhiSq ≤ -(μ₁ * n * α / 2) * a₀ := by
    nlinarith [mul_le_mul_of_nonneg_right (show (n : ℝ) * α * (-(1 / 2 : ℝ) - (1 / 20 : ℝ) * t +
      (3 / 100 + (9 / 50 : ℝ) * t) * (10 / 7)) ≤ -(1 / 4 : ℝ) * ((n : ℝ) * α) by nlinarith) hgPhi]
  have hdiff_term :
      ((n : ℝ) * α * (1 + (1 / 10 : ℝ) * t + (3 / 100 + (9 / 50 : ℝ) * t) * (10 / 3))) * gDiffSq ≤
        (18 / 5 : ℝ) * ((l : ℝ) ^ 2 * ((n : ℝ) * α) / μ₂) * b₀ :=
    (mul_le_mul_of_nonneg_right (show (n : ℝ) * α * (1 + (1 / 10 : ℝ) * t +
        (3 / 100 + (9 / 50 : ℝ) * t) * (10 / 3)) ≤ (9 / 5 : ℝ) * ((n : ℝ) * α) by nlinarith)
      hgDiff).trans <| (mul_le_mul_of_nonneg_left hgDiff_le (by linarith)).trans_eq (by ring)
  have hb_coeff : (1 / 10 : ℝ) * t * b₀ + (18 / 5 : ℝ) * ((l : ℝ) ^ 2 * ((n : ℝ) * α) / μ₂) * b₀ ≤
      (1 - μ₁ * n * α / 2) * ((1 / 10 : ℝ) * b₀) := by
    have hratio : μ₁ * n * α ≤ (l : ℝ) ^ 2 * ((n : ℝ) * α) / μ₂ := by
      simpa [mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hμ₂).2 hμl_sq) hnα
    have hsimpl : (1 / 10 : ℝ) * t + (18 / 5 : ℝ) * ((l : ℝ) ^ 2 * ((n : ℝ) * α) / μ₂) =
        (1 / 10 : ℝ) * (1 - (1 / 2 : ℝ) * ((l : ℝ) ^ 2 * ((n : ℝ) * α) / μ₂)) := by
      rw [ht_eq]; field_simp [hμ₂.ne']; ring
    linarith [mul_le_mul_of_nonneg_right (hsimpl ▸ (show (1 / 10 : ℝ) *
      (1 - (1 / 2 : ℝ) * ((l : ℝ) ^ 2 * ((n : ℝ) * α) / μ₂)) ≤
      (1 / 10 : ℝ) * (1 - μ₁ * n * α / 2) by linarith)) hb₀]
  linarith

private theorem agda_tuned_rate_of_alpha_bound {n K : ℕ} {l : ℝ≥0} {μ₁ μ₂ σ V₀ s c₀ c₁ c₂ Cfin : ℝ}
    (hn : 0 < n) (hK : 1 ≤ K) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₁l : μ₁ ≤ (l : ℝ))
    (hμ₂l : μ₂ ≤ (l : ℝ)) (hs : 0 < s) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hCnum : c₀ * 16 * (c₁ + c₂ * (73 / 2 : ℝ) ^ 3) ≤ Cfin) (hV₁ : 1 ≤ V₀) (hlog : 1 < V₀ * s * K)
    {V_end : ℝ → ℝ}
    (hunroll : ∀ α : ℝ, 0 < α → α ≤ 1 / (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * n * l) →
      let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
      V_end α ≤ (1 - μ₁ * n * α / 2) ^ K * V₀ +
        c₀ * ((n : ℝ) ^ 2 / s ^ 2) * α ^ 2 * (l : ℝ) ^ 2 * σ ^ 2 * (c₁ + c₂ * η ^ 3) / μ₁) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2); let κ : ℝ := max ((l : ℝ) / μ₁) ((l : ℝ) / μ₂)
    let α : ℝ := min (1 / (5 * η * n * l)) (4 * Real.log (V₀ * s * K) / (μ₁ * n * K))
    0 < α ∧ α ≤ 1 / (5 * η * n * l) ∧
      V_end α ≤ Real.exp (-(K : ℝ) / (365 * κ ^ 3)) * V₀ +
        (μ₁ + Cfin * κ ^ 8 * σ ^ 2 * (Real.log (V₀ * s * K)) ^ 2) / (μ₁ * s ^ 2 * (K : ℝ) ^ 2) := by
  intro η κ α
  have hl : 0 < (l : ℝ) := lt_of_lt_of_le hμ₁ hμ₁l; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hlog_pos : 0 < Real.log (V₀ * s * K) := Real.log_pos hlog
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_le : α ≤ 1 / (5 * η * n * l) := min_le_left _ _
  refine ⟨hα_pos, hα_le, ?_⟩
  obtain ⟨_, _, _, _, _, _, hcontr⟩ := agda_param_bounds hn hμ₁ hμ₂ hμ₁l hμ₂l hα_pos hα_le
  have hV₀_pos : 0 < V₀ := lt_of_lt_of_le zero_lt_one hV₁
  have hκ₁ : (l : ℝ) / μ₁ ≤ κ := le_max_left _ _; have hκ₂ : (l : ℝ) / μ₂ ≤ κ := le_max_right _ _
  have hκ_ge1 : 1 ≤ κ := le_trans ((one_le_div hμ₁).2 hμ₁l) hκ₁
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_ge1
  have hη_le : η ≤ (73 / 2 : ℝ) * κ ^ 2 := by
    rw [show η = (73 / 2 : ℝ) * ((l : ℝ) / μ₂) ^ 2 by dsimp only [η]; ring]
    linarith [pow_le_pow_left₀ (by positivity) hκ₂ 2]
  have hdecay : (1 - μ₁ * n * α / 2) ^ K * V₀ ≤
      Real.exp (-(K : ℝ) / (365 * κ ^ 3)) * V₀ + 1 / (s ^ 2 * (K : ℝ) ^ 2) := by
    have hV_exp : (1 - μ₁ * n * α / 2) ^ K * V₀ ≤ Real.exp (-(μ₁ * n * α * K / 2)) * V₀ :=
      mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) (show 1 - μ₁ * n * α / 2 ≤
        Real.exp (-(μ₁ * n * α / 2)) by linarith [Real.add_one_le_exp (-(μ₁ * n * α / 2))]) K)
        |>.trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)) hV₀_pos.le
    rcases min_cases (1 / (5 * η * n * l)) (4 * Real.log (V₀ * s * K) / (μ₁ * n * K)) with
      ⟨hα_eq, _⟩ | ⟨hα_eq, _⟩
    · have hexp_arg : -(μ₁ * n * α * K / 2) ≤ -(K : ℝ) / (365 * κ ^ 3) := by
        rw [show μ₁ * n * α * K / 2 = (K : ℝ) / (10 * η * ((l : ℝ) / μ₁)) by
          rw [show α = 1 / (5 * η * n * l) from hα_eq]
          field_simp [hμ₁.ne', hn_pos.ne', hl.ne', hη_pos.ne']; ring, neg_div]
        exact neg_le_neg <| div_le_div_of_nonneg_left hK_pos.le (by positivity) <|
          (mul_le_mul (show 10 * η ≤ 10 * ((73 / 2 : ℝ) * κ ^ 2) by linarith) hκ₁
            (by positivity) (by positivity)).trans_eq (by ring)
      linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp_arg) hV₀_pos.le,
        show 0 ≤ 1 / (s ^ 2 * (K : ℝ) ^ 2) by positivity]
    · have hexp_val : Real.exp (-(μ₁ * n * α * K / 2)) = (V₀ ^ 2 * s ^ 2 * (K : ℝ) ^ 2)⁻¹ := by
        rw [show μ₁ * n * α * K / 2 = 2 * Real.log (V₀ * s * K) by
            rw [show α = 4 * Real.log (V₀ * s * K) / (μ₁ * n * K) from hα_eq]
            field_simp [hμ₁.ne', hn_pos.ne', hK_pos.ne']; ring,
          Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (lt_trans zero_lt_one hlog)]
        congr 1; ring
      have h1 : Real.exp (-(μ₁ * n * α * K / 2)) * V₀ ≤ 1 / (s ^ 2 * (K : ℝ) ^ 2) := by
        rw [hexp_val, one_div, show (V₀ ^ 2 * s ^ 2 * (K : ℝ) ^ 2)⁻¹ * V₀ =
            (V₀ * (s ^ 2 * (K : ℝ) ^ 2))⁻¹ by field_simp [hV₀_pos.ne', hs.ne', hK_pos.ne']]
        exact inv_anti₀ (by positivity)
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hV₁ (by positivity))
      linarith [show 0 ≤ Real.exp (-(K : ℝ) / (365 * κ ^ 3)) * V₀ by positivity]
  have hnoise_const : c₀ * 16 * ((l : ℝ) / μ₁) ^ 2 * (c₁ + c₂ * η ^ 3) ≤ Cfin * κ ^ 8 := by
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη_pos.le hη_le 3) hc₂
    rw [show ((73 / 2 : ℝ) * κ ^ 2) ^ 3 = (73 / 2 : ℝ) ^ 3 * κ ^ 6 by ring] at h2
    have hprod := mul_le_mul (pow_le_pow_left₀ (by positivity) hκ₁ 2) (show c₁ + c₂ * η ^ 3 ≤
      (c₁ + c₂ * (73 / 2 : ℝ) ^ 3) * κ ^ 6 by
        linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hκ_ge1 : (1 : ℝ) ≤ κ ^ 6) hc₁])
      (by positivity) (by positivity)
    exact (by ring : c₀ * 16 * ((l : ℝ) / μ₁) ^ 2 * (c₁ + c₂ * η ^ 3) =
        (c₀ * 16) * (((l : ℝ) / μ₁) ^ 2 * (c₁ + c₂ * η ^ 3))) ▸
      (mul_le_mul_of_nonneg_left hprod (by positivity)).trans <|
        (by ring : (c₀ * 16) * (κ ^ 2 * ((c₁ + c₂ * (73 / 2 : ℝ) ^ 3) * κ ^ 6)) =
          (c₀ * 16 * (c₁ + c₂ * (73 / 2 : ℝ) ^ 3)) * κ ^ 8) ▸
        mul_le_mul_of_nonneg_right hCnum (by positivity)
  have hnoise :
      c₀ * ((n : ℝ) ^ 2 / s ^ 2) * α ^ 2 * (l : ℝ) ^ 2 * σ ^ 2 * (c₁ + c₂ * η ^ 3) / μ₁ ≤
        Cfin * κ ^ 8 * σ ^ 2 * (Real.log (V₀ * s * K)) ^ 2 / (μ₁ * s ^ 2 * (K : ℝ) ^ 2) := by
    calc _ = α ^ 2 * (c₀ * ((n : ℝ) ^ 2 / s ^ 2) * (l : ℝ) ^ 2 * σ ^ 2 * (c₁ + c₂ * η ^ 3) / μ₁) :=
          by ring
      _ ≤ (4 * Real.log (V₀ * s * K) / (μ₁ * n * K)) ^ 2 *
            (c₀ * ((n : ℝ) ^ 2 / s ^ 2) * (l : ℝ) ^ 2 * σ ^ 2 * (c₁ + c₂ * η ^ 3) / μ₁) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hα_pos.le (min_le_right _ _) 2) (by positivity)
      _ = (c₀ * 16 * ((l : ℝ) / μ₁) ^ 2 * (c₁ + c₂ * η ^ 3)) *
            (σ ^ 2 * (Real.log (V₀ * s * K)) ^ 2 / (μ₁ * s ^ 2 * (K : ℝ) ^ 2)) := by
          field_simp [hμ₁.ne', hn_pos.ne', hs.ne', hK_pos.ne']; ring
      _ ≤ (Cfin * κ ^ 8) * (σ ^ 2 * (Real.log (V₀ * s * K)) ^ 2 / (μ₁ * s ^ 2 * (K : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hnoise_const (by positivity)
      _ = _ := by ring
  have hcomb : 1 / (s ^ 2 * (K : ℝ) ^ 2) +
      Cfin * κ ^ 8 * σ ^ 2 * (Real.log (V₀ * s * K)) ^ 2 / (μ₁ * s ^ 2 * (K : ℝ) ^ 2) =
      (μ₁ + Cfin * κ ^ 8 * σ ^ 2 * (Real.log (V₀ * s * K)) ^ 2) / (μ₁ * s ^ 2 * (K : ℝ) ^ 2) := by
    field_simp [hμ₁.ne', hs.ne', hK_pos.ne']
  have hrun := hunroll α hα_pos hα_le; dsimp only at hrun; linarith

end Helpers

/-! ### Deterministic Descent, Step 3 Contractions, and AGDA Convergence -/

section AGDAAnalysis

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  {n K : ℕ} {l : ℝ≥0} {μ₁ μ₂ σ α β : ℝ}
  {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
  {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}

private theorem bestResponse_agdaXEpoch_sub_le [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hα : 0 < α) (hnαL : (n : ℝ) * α * ((l : ℝ) + (l : ℝ) ^ 2 / μ₂) ≤ 1)
    {ySel : E₁ → E₂} (hySel : ∀ x : E₁, ySel x ∈ argmaxSet (avgObj f) x)
    (τ : Equiv.Perm (Fin n)) (x₀ : E₁) (y₀ : E₂) :
    bestResponse (avgObj f) (agdaXEpoch gx α τ x₀ y₀) - bestResponse (avgObj f) x₀ ≤
      (n : ℝ) * α *
          ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀)) - avgGradX gx (WithLp.toLp 2 (x₀, ySel x₀))‖ ^ 2 -
        ((n : ℝ) * α / 2) * ‖avgGradX gx (WithLp.toLp 2 (x₀, ySel x₀))‖ ^ 2 +
        (α ^ 3 / n) * ‖agdaXResidual gx α τ x₀ y₀‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set x₁ := agdaXEpoch gx α τ x₀ y₀; set r := agdaXResidual gx α τ x₀ y₀
  set gF := avgGradX gx (WithLp.toLp 2 (x₀, y₀))
  set gΦ := avgGradX gx (WithLp.toLp 2 (x₀, ySel x₀))
  set v := gF - (α / n) • r; set L := (l : ℝ) + (l : ℝ) ^ 2 / μ₂
  have hdesc := (hasLipschitzGrad_bestResponse (hcomp.hasLipschitzGrad_avgObj hn) h2pl hySel)
    |>.apply_le_add_inner_add_div_norm_sq x₀ x₁
  have hstep : x₁ - x₀ = -(((n : ℝ) * α) • v) := by
    rw [show x₁ - x₀ = -(((n : ℝ) * α) • gF) + (α ^ 2) • r by
        rw [show x₁ = x₀ - ((n : ℝ) * α) • gF + (α ^ 2) • r from
          agdaXEpoch_eq_linearized gx hα.ne' τ x₀ y₀]; abel]
    dsimp only [v]; rw [smul_sub, neg_sub, smul_smul, show (n : ℝ) * α * (α / n) = α ^ 2 by
      field_simp [hn_pos.ne']]; abel
  have hinner : ⟪gΦ, x₁ - x₀⟫ = -((n : ℝ) * α) * ⟪gΦ, v⟫ := by
    rw [hstep, inner_neg_right, real_inner_smul_right]; ring
  have hquad : L / 2 * ‖x₁ - x₀‖ ^ 2 ≤ ((n : ℝ) * α / 2) * ‖v‖ ^ 2 := by
    rw [hstep, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      show L / 2 * (((n : ℝ) * α) ^ 2 * ‖v‖ ^ 2) =
        ((n : ℝ) * α * L) * (((n : ℝ) * α / 2) * ‖v‖ ^ 2) by ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hnαL (by positivity)
  have hcomp_sq : -((n : ℝ) * α) * ⟪gΦ, v⟫ + ((n : ℝ) * α / 2) * ‖v‖ ^ 2 =
      ((n : ℝ) * α / 2) * ‖v - gΦ‖ ^ 2 - ((n : ℝ) * α / 2) * ‖gΦ‖ ^ 2 := by
    have hsq := norm_sub_sq_real v gΦ; rw [real_inner_comm gΦ v] at hsq; rw [hsq]; ring
  have hv_bound : ‖v - gΦ‖ ^ 2 ≤ 2 * ‖gF - gΦ‖ ^ 2 + 2 * (α / n) ^ 2 * ‖r‖ ^ 2 := by
    rw [show v - gΦ = (gF - gΦ) - (α / n) • r by dsimp only [v]; abel]
    have h1 : ‖(gF - gΦ) - (α / n) • r‖ ^ 2 ≤ 2 * ‖gF - gΦ‖ ^ 2 + 2 * ‖(α / n) • r‖ ^ 2 := by
      nlinarith [norm_add_sq_real (gF - gΦ) ((α / n) • r),
        norm_sub_sq_real (gF - gΦ) ((α / n) • r), sq_nonneg ‖(gF - gΦ) + (α / n) • r‖]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at h1; linarith
  linarith [(mul_le_mul_of_nonneg_left hv_bound (show 0 ≤ (n : ℝ) * α / 2 by positivity)).trans_eq
    (by field_simp [hn_pos.ne'] : ((n : ℝ) * α / 2) * (2 * ‖gF - gΦ‖ ^ 2 +
      2 * (α / n) ^ 2 * ‖r‖ ^ 2) = (n : ℝ) * α * ‖gF - gΦ‖ ^ 2 + (α ^ 3 / n) * ‖r‖ ^ 2)]

private theorem avgObj_sub_agdaXEpoch_le (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (hα : 0 < α) (hnαl : (n : ℝ) * α * l ≤ 1 / 5) (τ : Equiv.Perm (Fin n)) (x₀ : E₁) (y₀ : E₂) :
    avgObj f (WithLp.toLp 2 (x₀, y₀)) - avgObj f (WithLp.toLp 2 (agdaXEpoch gx α τ x₀ y₀, y₀)) ≤
      ((n : ℝ) * α + ((l : ℝ) / 2) * (n : ℝ) ^ 2 * α ^ 2) *
          ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 +
        ((l : ℝ) * α ^ 4 / 2) * ‖agdaXResidual gx α τ x₀ y₀‖ ^ 2 +
        (6 * α ^ 2 / 5) * ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ *
          ‖agdaXResidual gx α τ x₀ y₀‖ := by
  set x₁ := agdaXEpoch gx α τ x₀ y₀; set r := agdaXResidual gx α τ x₀ y₀
  set gF := avgGradX gx (WithLp.toLp 2 (x₀, y₀))
  have hneg := (hcomp.hasLipschitzGrad_avgObj hn).neg.apply_le_add_inner_add_div_norm_sq
    (WithLp.toLp 2 (x₀, y₀)) (WithLp.toLp 2 (x₁, y₀))
  simp only [Pi.neg_apply, inner_neg_left] at hneg
  rw [show ⟪WithLp.toLp 2 (gF, avgGradY gy (WithLp.toLp 2 (x₀, y₀))),
      WithLp.toLp 2 (x₁, y₀) - WithLp.toLp 2 (x₀, y₀)⟫ = ⟪gF, x₁ - x₀⟫ by
      simp [WithLp.prod_inner_apply],
    show ‖WithLp.toLp 2 (x₁, y₀) - WithLp.toLp 2 (x₀, y₀)‖ ^ 2 = ‖x₁ - x₀‖ ^ 2 by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp] at hneg
  have hstep : x₀ - x₁ = ((n : ℝ) * α) • gF - (α ^ 2) • r := by
    rw [show x₁ = x₀ - ((n : ℝ) * α) • gF + (α ^ 2) • r from
      agdaXEpoch_eq_linearized gx hα.ne' τ x₀ y₀]; abel
  rw [show -⟪gF, x₁ - x₀⟫ = (n : ℝ) * α * ‖gF‖ ^ 2 - α ^ 2 * ⟪gF, r⟫ by
      rw [show -⟪gF, x₁ - x₀⟫ = ⟪gF, x₀ - x₁⟫ by rw [← inner_neg_right, neg_sub], hstep,
        inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq],
    show ‖x₁ - x₀‖ ^ 2 = ((n : ℝ) * α) ^ 2 * ‖gF‖ ^ 2 -
        2 * ((n : ℝ) * α) * α ^ 2 * ⟪gF, r⟫ + (α ^ 2) ^ 2 * ‖r‖ ^ 2 by
      rw [norm_sub_rev, hstep, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow]; ring] at hneg
  have hcs : -⟪gF, r⟫ ≤ ‖gF‖ * ‖r‖ := by
    simpa [inner_neg_right, norm_neg] using real_inner_le_norm gF (-r)
  linarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ α ^ 2 + (l : ℝ) * n * α ^ 3 by positivity),
    mul_le_mul_of_nonneg_right
      (show α ^ 2 + (l : ℝ) * n * α ^ 3 ≤ 6 * α ^ 2 / 5 by nlinarith [sq_nonneg α])
      (show 0 ≤ ‖gF‖ * ‖r‖ by positivity)]

private theorem avgObj_sub_agdaYEpoch_le (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (hβ : 0 < β) (π : Equiv.Perm (Fin n)) (x₁ : E₁) (y₀ : E₂) :
    avgObj f (WithLp.toLp 2 (x₁, y₀)) - avgObj f (WithLp.toLp 2 (x₁, agdaYEpoch gy β π x₁ y₀)) ≤
      (-(n : ℝ) * β + (l : ℝ) * (n : ℝ) ^ 2 * β ^ 2) *
          ‖avgGradY gy (WithLp.toLp 2 (x₁, y₀))‖ ^ 2 +
        β ^ 2 * ‖avgGradY gy (WithLp.toLp 2 (x₁, y₀))‖ * ‖agdaYResidual gy β π x₁ y₀‖ +
        (l : ℝ) * β ^ 4 * ‖agdaYResidual gy β π x₁ y₀‖ ^ 2 := by
  set y₁ := agdaYEpoch gy β π x₁ y₀; set s := agdaYResidual gy β π x₁ y₀
  set gFY := avgGradY gy (WithLp.toLp 2 (x₁, y₀))
  have hneg := (hcomp.hasLipschitzGrad_avgObj hn).neg.apply_le_add_inner_add_div_norm_sq
    (WithLp.toLp 2 (x₁, y₀)) (WithLp.toLp 2 (x₁, y₁))
  simp only [Pi.neg_apply, inner_neg_left] at hneg
  rw [show ⟪WithLp.toLp 2 (avgGradX gx (WithLp.toLp 2 (x₁, y₀)), gFY),
      WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₁, y₀)⟫ = ⟪gFY, y₁ - y₀⟫ by
      simp [WithLp.prod_inner_apply],
    show ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₁, y₀)‖ ^ 2 = ‖y₁ - y₀‖ ^ 2 by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp] at hneg
  have hstep : y₁ - y₀ = ((n : ℝ) * β) • gFY + (β ^ 2) • s := by
    rw [show y₁ = y₀ + ((n : ℝ) * β) • gFY + (β ^ 2) • s from
      agdaYEpoch_eq_linearized gy hβ.ne' π x₁ y₀]; abel
  have hinner_y : -⟪gFY, y₁ - y₀⟫ ≤ -(n : ℝ) * β * ‖gFY‖ ^ 2 + β ^ 2 * ‖gFY‖ * ‖s‖ := by
    rw [hstep, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hcs : -⟪gFY, s⟫ ≤ ‖gFY‖ * ‖s‖ := by
      simpa [inner_neg_right, norm_neg] using real_inner_le_norm gFY (-s)
    nlinarith [sq_nonneg β]
  have hnsq_y : ‖y₁ - y₀‖ ^ 2 ≤ 2 * ((n : ℝ) * β) ^ 2 * ‖gFY‖ ^ 2 + 2 * (β ^ 2) ^ 2 * ‖s‖ ^ 2 := by
    rw [hstep]
    have h1 : ‖((n : ℝ) * β) • gFY + (β ^ 2) • s‖ ^ 2 ≤
        2 * ‖((n : ℝ) * β) • gFY‖ ^ 2 + 2 * ‖(β ^ 2) • s‖ ^ 2 := by
      nlinarith [norm_add_sq_real (((n : ℝ) * β) • gFY) ((β ^ 2) • s),
        norm_sub_sq_real (((n : ℝ) * β) • gFY) ((β ^ 2) • s),
        sq_nonneg ‖((n : ℝ) * β) • gFY - (β ^ 2) • s‖]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow] at h1; linarith
  linarith [mul_le_mul_of_nonneg_left hnsq_y (div_nonneg l.coe_nonneg zero_le_two)]

private theorem norm_sq_avgGradX_sub_gradPhi_le [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    {x₀ : E₁} {y₀ yStar : E₂} (hyStar : yStar ∈ argmaxSet (avgObj f) x₀) :
    ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀)) - avgGradX gx (WithLp.toLp 2 (x₀, yStar))‖ ^ 2 ≤
      (2 * (l : ℝ) ^ 2 / μ₂) *
        (bestResponse (avgObj f) x₀ - avgObj f (WithLp.toLp 2 (x₀, y₀))) := by
  have hF := hcomp.hasLipschitzGrad_avgObj hn
  obtain ⟨yHat, hyHat_min, -, hqg⟩ := pl_quadraticGrowth_exists_proj
    (fun y : E₂ ↦ (map_neg (innerSL ℝ) (avgGradY gy (WithLp.toLp 2 (x₀, y)))).symm ▸
      (hasFDerivAt_snd_of_hasLipschitzGrad hF x₀ y).neg)
    (isPolyakLojasiewicz_neg_snd h2pl x₀) y₀
  rw [gx_eq_of_mem_argmaxSet hF h2pl hyStar (mem_argmaxSet_iff.2 fun y' ↦ by
    have h : -avgObj f (WithLp.toLp 2 (x₀, yHat)) ≤ -avgObj f (WithLp.toLp 2 (x₀, y')) :=
      hyHat_min (mem_univ y')
    linarith)]
  have hlip : ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀)) - avgGradX gx (WithLp.toLp 2 (x₀, yHat))‖ ≤
      (l : ℝ) * ‖y₀ - yHat‖ := by
    have h1 := hF.lipschitz (WithLp.toLp 2 (x₀, y₀)) (WithLp.toLp 2 (x₀, yHat))
    have hfst : ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀)) - avgGradX gx (WithLp.toLp 2 (x₀, yHat))‖ ≤
        ‖WithLp.toLp 2 (avgGradX gx (WithLp.toLp 2 (x₀, y₀)),
            avgGradY gy (WithLp.toLp 2 (x₀, y₀))) -
          WithLp.toLp 2 (avgGradX gx (WithLp.toLp 2 (x₀, yHat)),
            avgGradY gy (WithLp.toLp 2 (x₀, yHat)))‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
      linarith [sq_nonneg
        ‖avgGradY gy (WithLp.toLp 2 (x₀, y₀)) - avgGradY gy (WithLp.toLp 2 (x₀, yHat))‖]
    have hdom : ‖WithLp.toLp 2 (x₀, y₀) - WithLp.toLp 2 (x₀, yHat)‖ = ‖y₀ - yHat‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    exact hfst.trans (hdom ▸ h1)
  have hy_sq : ‖y₀ - yHat‖ ^ 2 ≤
      (2 / μ₂) * (bestResponse (avgObj f) x₀ - avgObj f (WithLp.toLp 2 (x₀, y₀))) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pl.2.1]; linarith
  exact (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2 :
      ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀)) - avgGradX gx (WithLp.toLp 2 (x₀, yHat))‖ ^ 2 ≤
        (l : ℝ) ^ 2 * ‖y₀ - yHat‖ ^ 2).trans <|
    (mul_le_mul_of_nonneg_left hy_sq (sq_nonneg _)).trans_eq (by ring)

private theorem lyapunov_epoch_core [FiniteDimensional ℝ E₂] {d s cA cB a₁ b₁ dFx eR eRsq : ℝ}
    (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (hα : 0 < α)
    (hα_le : α ≤ 1 / (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * n * l))
    (x₀ : E₁) (y₀ : E₂) {ySel : E₁ → E₂} (hySel : ∀ x, ySel x ∈ argmaxSet (avgObj f) x)
    (hd : 0 ≤ d) (hcA : d + (1 / 10 : ℝ) * (d + d / 10 + 18 / 25) ≤ cA)
    (hcB : (1 / 10 : ℝ) * (d / 5 + 2) ≤ cB)
    (hPhi_raw : a₁ - (bestResponse (avgObj f) x₀ - bestResponseMin (avgObj f)) ≤
      (n : ℝ) * α * ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀)) -
          avgGradX gx (WithLp.toLp 2 (x₀, ySel x₀))‖ ^ 2 -
        ((n : ℝ) * α / 2) * ‖avgGradX gx (WithLp.toLp 2 (x₀, ySel x₀))‖ ^ 2 + (α ^ 3 / n) * eRsq)
    (hFx_raw : dFx ≤ ((n : ℝ) * α + ((l : ℝ) / 2) * (n : ℝ) ^ 2 * α ^ 2) *
        ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 +
      ((l : ℝ) * α ^ 4 / 2) * eRsq + (6 * α ^ 2 / 5) * ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ * eR)
    (heR : eR ≤ (2 * (n : ℝ) ^ 2 * l / 3) * ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ +
      σ * l * n * s)
    (heRsq : eRsq ≤ (3 * (n : ℝ) ^ 4 * (l : ℝ) ^ 2 / 4) *
      ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 + d * σ ^ 2 * (l : ℝ) ^ 2 * (n : ℝ) ^ 2 * s ^ 2)
    (hb₁_iter :
      let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
      b₁ ≤ (1 - (n : ℝ) * (η * α) * μ₂) *
          ((bestResponse (avgObj f) x₀ - avgObj f (WithLp.toLp 2 (x₀, y₀))) + dFx +
            (a₁ - (bestResponse (avgObj f) x₀ - bestResponseMin (avgObj f)))) +
        (d / 5 + 2) * n * (η * α) ^ 3 * (l : ℝ) ^ 2 * σ ^ 2 * s ^ 2) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
    a₁ + (1 / 10 : ℝ) * b₁ ≤
      (1 - μ₁ * n * α / 2) * lyapunov (avgObj f) (1 / 10) (WithLp.toLp 2 (x₀, y₀)) +
        (cA + cB * η ^ 3) * n * α ^ 3 * (l : ℝ) ^ 2 * σ ^ 2 * s ^ 2 := by
  intro η
  set β := η * α; set t := 1 - (n : ℝ) * β * μ₂; set gF := avgGradX gx (WithLp.toLp 2 (x₀, y₀))
  set gΦ := avgGradX gx (WithLp.toLp 2 (x₀, ySel x₀))
  set a₀ := bestResponse (avgObj f) x₀ - bestResponseMin (avgObj f)
  set b₀ := bestResponse (avgObj f) x₀ - avgObj f (WithLp.toLp 2 (x₀, y₀))
  obtain ⟨_, _, hnαl, hnβμ₂, _, hμl_sq, _⟩ :=
    agda_param_bounds hn h2pl.1 h2pl.2.1 hμ₁l hμ₂l hα hα_le
  have hμ₂ := h2pl.2.1
  obtain ⟨hPhi_b, hSum_b⟩ := xpass_alg (Nat.cast_pos.2 hn) l.coe_nonneg hα hd (norm_nonneg gF)
    hnαl hPhi_raw hFx_raw heR heRsq
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by
    dsimp only [t, β, η]
    linarith [show 0 ≤ (n : ℝ) * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2) * α) * μ₂ by positivity]
  set N := (n : ℝ) * α ^ 3 * (l : ℝ) ^ 2 * σ ^ 2 * s ^ 2
  have hb₀_nn : 0 ≤ b₀ := by
    dsimp only [b₀]; rw [bestResponse_eq_of_mem_argmaxSet (hySel x₀)]
    linarith [(mem_argmaxSet_iff.1 (hySel x₀)) y₀]
  have hcomb := lyapunov_step_combine (t := t) (a₀ := a₀) (a₁ := a₁) (b₁ := b₁) (noiseA := d * N)
    (noiseB := (d + d / 10 + 18 / 25) * N) (noiseY := (d / 5 + 2) * (η ^ 3 * N))
    hμ₂ hμl_sq (by positivity) rfl ht0 ht1 hb₀_nn (sq_nonneg _) (sq_nonneg _)
    ((isPolyakLojasiewicz_bestResponse h2pl hySel).two_mul_sub_le_norm_sq x₀)
    (norm_sq_avgGradX_sub_gradPhi_le hn hcomp h2pl (hySel x₀))
    (norm_sq_young_three_sevenths gF gΦ) (by dsimp only [a₀, N]; linarith) (by
      have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hSum_b b₀) ht0
      have hβ3 : (d / 5 + 2) * n * β ^ 3 * (l : ℝ) ^ 2 * σ ^ 2 * s ^ 2 =
          (d / 5 + 2) * (η ^ 3 * N) := by dsimp only [β, N]; ring
      dsimp only at hb₁_iter; dsimp only [t, N] at hmul hβ3 ⊢; linarith)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have htd := mul_le_mul_of_nonneg_right ht1 (show (0 : ℝ) ≤ d + d / 10 + 18 / 25 by linarith)
  have hnoise1 := mul_le_mul_of_nonneg_right
    (show d + (1 / 10 : ℝ) * t * (d + d / 10 + 18 / 25) ≤ cA by linarith) hN
  have hnoise2 := mul_le_mul_of_nonneg_right hcB
    (mul_nonneg (show 0 ≤ η ^ 3 by dsimp only [η]; positivity) hN)
  rw [show lyapunov (avgObj f) (1 / 10) (WithLp.toLp 2 (x₀, y₀)) = a₀ + (1 / 10 : ℝ) * b₀ by
    rw [lyapunov_apply]]
  have hring : d * N + (1 / 10 : ℝ) * t * ((d + d / 10 + 18 / 25) * N) +
      (1 / 10 : ℝ) * ((d / 5 + 2) * (η ^ 3 * N)) =
      (d + (1 / 10 : ℝ) * t * (d + d / 10 + 18 / 25)) * N +
        ((1 / 10 : ℝ) * (d / 5 + 2)) * (η ^ 3 * N) := by ring
  have hrhs : (cA + cB * η ^ 3) * n * α ^ 3 * (l : ℝ) ^ 2 * σ ^ 2 * s ^ 2 =
      cA * N + cB * (η ^ 3 * N) := by dsimp only [N]; ring
  linarith

/-! ### One-Epoch Contractions (Local Variance Form) -/

/-- **One-epoch AGDA-RR Lyapunov contraction (local variance form)**
(, Step 3): requires gradient variance bounds only at `z₀`
(for `gx`) and at `(agdaXEpoch gx α τ x₀ y₀, y₀)` (for `gy`). -/
theorem agda_rr_epoch_contraction [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (hα : 0 < α)
    (hα_le : α ≤ 1 / (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * n * l))
    (hσ : 0 ≤ σ) (z₀ : WithLp 2 (E₁ × E₂))
    (hvar_x : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gx i z₀ - avgGradX gx z₀‖ ^ 2 ≤ σ ^ 2)
    (hvar_y : ∀ τ : Equiv.Perm (Fin n),
      let x₁ := agdaXEpoch gx α τ (WithLp.ofLp z₀).1 (WithLp.ofLp z₀).2
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gy i (WithLp.toLp 2 (x₁, (WithLp.ofLp z₀).2)) -
        avgGradY gy (WithLp.toLp 2 (x₁, (WithLp.ofLp z₀).2))‖ ^ 2 ≤ σ ^ 2) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
    unifExpect (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
        lyapunov (avgObj f) (1 / 10) (agdaEpoch gx gy α (η * α) p z₀)) ≤
      (1 - μ₁ * n * α / 2) * lyapunov (avgObj f) (1 / 10) z₀ +
        (21 / 100 : ℝ) * (n : ℝ) ^ 2 * α ^ 3 * (l : ℝ) ^ 2 * σ ^ 2 * (3 + η ^ 3) := by
  intro η
  set β := η * α; set x₀ := (WithLp.ofLp z₀).1; set y₀ := (WithLp.ofLp z₀).2
  obtain ⟨hβ, hnβl, hnαl, _, hnαL, _, _⟩ :=
    agda_param_bounds hn h2pl.1 h2pl.2.1 hμ₁l hμ₂l hα hα_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; have hrt : Real.sqrt n ^ 2 = n :=
    Real.sq_sqrt hn_pos.le
  have hySel : ∀ x, Classical.choose (h2pl.2.2.1 x) ∈ argmaxSet (avgObj f) x :=
    fun x ↦ Classical.choose_spec (h2pl.2.2.1 x)
  set xPass : Equiv.Perm (Fin n) → E₁ := fun τ ↦ agdaXEpoch gx α τ x₀ y₀
  set a₁ := unifExpect (fun τ ↦ bestResponse (avgObj f) (xPass τ)) - bestResponseMin (avgObj f)
  set b₁ := unifExpect (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
    bestResponse (avgObj f) (xPass p.1) -
      avgObj f (WithLp.toLp 2 (xPass p.1, agdaYEpoch gy β p.2 (xPass p.1) y₀)))
  have hPhi_raw := unifExpect_mono fun τ ↦
    bestResponse_agdaXEpoch_sub_le hn hcomp h2pl hα hnαL hySel τ x₀ y₀
  rw [unifExpect_sub_const, unifExpect_add, unifExpect_const, unifExpect_const_mul] at hPhi_raw
  have hFx_raw := unifExpect_mono fun τ ↦ avgObj_sub_agdaXEpoch_le hn hcomp hα hnαl τ x₀ y₀
  rw [unifExpect_const_sub, unifExpect_add, unifExpect_add, unifExpect_const,
    unifExpect_const_mul, unifExpect_const_mul] at hFx_raw
  have hFy_cond : ∀ τ : Equiv.Perm (Fin n),
      bestResponse (avgObj f) (xPass τ) -
          unifExpect (fun π ↦ avgObj f (WithLp.toLp 2 (xPass τ, agdaYEpoch gy β π (xPass τ) y₀))) ≤
        (1 - (n : ℝ) * β * μ₂) *
            (bestResponse (avgObj f) (xPass τ) - avgObj f (WithLp.toLp 2 (xPass τ, y₀))) +
          (1 / 2 / 5 + 2 : ℝ) * n * β ^ 3 * (l : ℝ) ^ 2 * σ ^ 2 * Real.sqrt n ^ 2 := fun τ ↦ by
    set x₁ := xPass τ
    have hFy_raw := unifExpect_mono fun π ↦ avgObj_sub_agdaYEpoch_le hn hcomp hβ π x₁ y₀
    rw [unifExpect_const_sub, unifExpect_add, unifExpect_add, unifExpect_const,
      unifExpect_const_mul, unifExpect_const_mul] at hFy_raw
    have hEs_sq := unifExpect_norm_sq_agdaYResidual_le hn hcomp hβ hnβl x₁ y₀ (hvar_y τ)
    linarith [ypass_alg (σ := σ) (s := Real.sqrt n) (d := 1 / 2) hn_pos l.coe_nonneg hβ
      (by norm_num) (norm_nonneg _) hnβl hFy_raw
      (unifExpect_norm_agdaYResidual_le hn hcomp hβ hnβl x₁ y₀ hσ (hvar_y τ))
      (by rw [hrt]; linarith) (h2pl.2.2.2.2.2 x₁ y₀)]
  have hb₁_iter : b₁ ≤ (1 - (n : ℝ) * β * μ₂) *
        ((bestResponse (avgObj f) x₀ - avgObj f (WithLp.toLp 2 (x₀, y₀))) +
          (avgObj f (WithLp.toLp 2 (x₀, y₀)) -
            unifExpect (fun τ ↦ avgObj f (WithLp.toLp 2 (xPass τ, y₀)))) +
          (a₁ - (bestResponse (avgObj f) x₀ - bestResponseMin (avgObj f)))) +
      (1 / 2 / 5 + 2 : ℝ) * n * β ^ 3 * (l : ℝ) ^ 2 * σ ^ 2 * Real.sqrt n ^ 2 := by
    dsimp only [b₁, a₁]; rw [unifExpect_prod]; simp_rw [unifExpect_const_sub]; rw [unifExpect_sub]
    have hm := unifExpect_mono hFy_cond
    rw [unifExpect_add, unifExpect_const, unifExpect_const_mul] at hm
    simp_rw [unifExpect_sub] at hm; linarith
  have hL_eq : unifExpect (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
      lyapunov (avgObj f) (1 / 10) (agdaEpoch gx gy α β p z₀)) = a₁ + (1 / 10 : ℝ) * b₁ := by
    simp_rw [show ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        lyapunov (avgObj f) (1 / 10) (agdaEpoch gx gy α β p z₀) =
          (bestResponse (avgObj f) (xPass p.1) - bestResponseMin (avgObj f)) + (1 / 10 : ℝ) *
            (bestResponse (avgObj f) (xPass p.1) -
              avgObj f (WithLp.toLp 2 (xPass p.1, agdaYEpoch gy β p.2 (xPass p.1) y₀))) from
      fun p ↦ by rw [lyapunov_apply, agdaEpoch_def]]
    rw [unifExpect_add, unifExpect_sub_const, unifExpect_const_mul, unifExpect_prod]
    simp only [unifExpect_const]; rfl
  have hEr_sq := unifExpect_norm_sq_agdaXResidual_le hn hcomp hα hnαl x₀ y₀ hvar_x
  have hcore := lyapunov_epoch_core (σ := σ) (d := 1 / 2) (s := Real.sqrt n) (cA := 63 / 100)
    (cB := 21 / 100) (a₁ := a₁) (b₁ := b₁) hn hcomp h2pl hμ₁l hμ₂l hα hα_le x₀ y₀ hySel
    (by norm_num) (by norm_num) (by norm_num) (by dsimp only [a₁]; linarith) hFx_raw
    (unifExpect_norm_agdaXResidual_le hn hcomp hα hnαl x₀ y₀ hσ hvar_x) (by rw [hrt]; linarith)
    hb₁_iter
  rw [hL_eq]; refine hcore.trans_eq ?_; rw [hrt]; ring

/-- **One-epoch AGDA-AS Lyapunov contraction (local variance form)**
(, Step 3): deterministic bound for any pair `(τ, π)`,
requiring gradient variance bounds only at `z₀` (for `gx`) and at `(agdaXEpoch gx α τ x₀ y₀, y₀)`
(for `gy`). -/
theorem agda_as_epoch_contraction [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (hα : 0 < α)
    (hα_le : α ≤ 1 / (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * n * l))
    (hσ : 0 ≤ σ) (z₀ : WithLp 2 (E₁ × E₂)) (τ π : Equiv.Perm (Fin n))
    (hvar_x : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gx i z₀ - avgGradX gx z₀‖ ^ 2 ≤ σ ^ 2)
    (hvar_y :
      let x₁ := agdaXEpoch gx α τ (WithLp.ofLp z₀).1 (WithLp.ofLp z₀).2
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gy i (WithLp.toLp 2 (x₁, (WithLp.ofLp z₀).2)) -
        avgGradY gy (WithLp.toLp 2 (x₁, (WithLp.ofLp z₀).2))‖ ^ 2 ≤ σ ^ 2) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
    lyapunov (avgObj f) (1 / 10) (agdaEpoch gx gy α (η * α) (τ, π) z₀) ≤
      (1 - μ₁ * n * α / 2) * lyapunov (avgObj f) (1 / 10) z₀ +
        (n : ℝ) ^ 3 * α ^ 3 * (l : ℝ) ^ 2 * σ ^ 2 * (2 + 3 * η ^ 3) := by
  intro η
  set β := η * α; set x₀ := (WithLp.ofLp z₀).1; set y₀ := (WithLp.ofLp z₀).2
  obtain ⟨hβ, hnβl, hnαl, _, hnαL, _, _⟩ :=
    agda_param_bounds hn h2pl.1 h2pl.2.1 hμ₁l hμ₂l hα hα_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hySel : ∀ x, Classical.choose (h2pl.2.2.1 x) ∈ argmaxSet (avgObj f) x :=
    fun x ↦ Classical.choose_spec (h2pl.2.2.1 x)
  set x₁ := agdaXEpoch gx α τ x₀ y₀; set y₁ := agdaYEpoch gy β π x₁ y₀
  have hFy := ypass_alg (σ := σ) (s := (n : ℝ)) (d := 3 / 2) hn_pos l.coe_nonneg hβ (by norm_num)
    (norm_nonneg _) hnβl (avgObj_sub_agdaYEpoch_le hn hcomp hβ π x₁ y₀)
    (by linarith [norm_agdaYResidual_as_le hn hcomp hβ hnβl π x₁ y₀ hσ hvar_y,
      show σ * l * (n : ℝ) ^ 2 = σ * l * n * n by ring])
    (by linarith [norm_sq_agdaYResidual_as_le hn hcomp hβ hnβl π x₁ y₀ hvar_y,
      show 3 * σ ^ 2 * (l : ℝ) ^ 2 * (n : ℝ) ^ 4 / 2 =
        (3 / 2 : ℝ) * σ ^ 2 * (l : ℝ) ^ 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring])
    (h2pl.2.2.2.2.2 x₁ y₀)
  have hcore := lyapunov_epoch_core (σ := σ) (d := 3 / 2) (s := (n : ℝ)) (cA := 2) (cB := 3)
    (a₁ := bestResponse (avgObj f) x₁ - bestResponseMin (avgObj f))
    (b₁ := bestResponse (avgObj f) x₁ - avgObj f (WithLp.toLp 2 (x₁, y₁)))
    hn hcomp h2pl hμ₁l hμ₂l hα hα_le x₀ y₀ hySel (by norm_num) (by norm_num) (by norm_num)
    (by linarith [bestResponse_agdaXEpoch_sub_le hn hcomp h2pl hα hnαL hySel τ x₀ y₀])
    (avgObj_sub_agdaXEpoch_le hn hcomp hα hnαl τ x₀ y₀)
    (by linarith [norm_agdaXResidual_as_le hn hcomp hα hnαl τ x₀ y₀ hσ hvar_x,
      show σ * l * (n : ℝ) ^ 2 = σ * l * n * n by ring])
    (by linarith [norm_sq_agdaXResidual_as_le hn hcomp hα hnαl τ x₀ y₀ hvar_x,
      show 3 * σ ^ 2 * (l : ℝ) ^ 2 * (n : ℝ) ^ 4 / 2 =
        (3 / 2 : ℝ) * σ ^ 2 * (l : ℝ) ^ 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring])
    (by dsimp only; linarith)
  rw [show lyapunov (avgObj f) (1 / 10) (agdaEpoch gx gy α β (τ, π) z₀) =
      (bestResponse (avgObj f) x₁ - bestResponseMin (avgObj f)) +
        (1 / 10 : ℝ) * (bestResponse (avgObj f) x₁ - avgObj f (WithLp.toLp 2 (x₁, y₁))) by
    rw [lyapunov_apply, agdaEpoch_def]]
  exact hcore.trans_eq (by ring)

/-! ### Multi-Epoch Unrolling Helpers -/

private theorem agda_rr_unroll_of_local_var [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (hα : 0 < α)
    (hα_le : α ≤ 1 / (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * n * l))
    (hσ : 0 ≤ σ) (z₀ : WithLp 2 (E₁ × E₂))
    (hvar : ∀ (m : ℕ) (_ : m < K) (ps : Fin m → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)),
      let z := agdaWorRun gx gy α (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2) * α) ps z₀
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gx i z - avgGradX gx z‖ ^ 2 ≤ σ ^ 2) ∧
        ∀ τ : Equiv.Perm (Fin n),
          let x₁ := agdaXEpoch gx α τ (WithLp.ofLp z).1 (WithLp.ofLp z).2
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gy i (WithLp.toLp 2 (x₁, (WithLp.ofLp z).2)) -
            avgGradY gy (WithLp.toLp 2 (x₁, (WithLp.ofLp z).2))‖ ^ 2 ≤ σ ^ 2) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
    unifExpect (fun ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
        lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α (η * α) ps z₀)) ≤
      (1 - μ₁ * n * α / 2) ^ K * lyapunov (avgObj f) (1 / 10) z₀ +
        (42 / 100 : ℝ) * n * α ^ 2 * (l : ℝ) ^ 2 * σ ^ 2 * (3 + η ^ 3) / μ₁ := by
  intro η
  obtain ⟨_, _, _, _, _, _, hcontr⟩ := agda_param_bounds hn h2pl.1 h2pl.2.1 hμ₁l hμ₂l hα hα_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set r := 1 - μ₁ * n * α / 2
  set C := (21 / 100 : ℝ) * (n : ℝ) ^ 2 * α ^ 3 * (l : ℝ) ^ 2 * σ ^ 2 * (3 + η ^ 3)
  let a : ℕ → ℝ := fun m ↦ unifExpect (fun ps : Fin m → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
    lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α (η * α) ps z₀))
  have hK := recurrence_unroll_le_bound (r := r) (C := C) (by dsimp only [r]; linarith)
    (by dsimp only [r]; linarith [show 0 < μ₁ * n * α / 2 by have := h2pl.1; positivity])
    (by dsimp only [C]; positivity) a fun m hm ↦ by
      dsimp only [a]; rw [unifExpect_fin_succ]
      simp_rw [show ∀ (prev : Fin m → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) (last),
          agdaWorRun gx gy α (η * α) (Fin.snoc prev last) z₀ =
            agdaEpoch gx gy α (η * α) last (agdaWorRun gx gy α (η * α) prev z₀) from
        fun prev last ↦ by
          rw [agdaWorRun_succ, Fin.snoc_last]; congr 2; funext j; simp only [Fin.snoc_castSucc]]
      have hmono := unifExpect_mono fun prev : Fin m → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
        agda_rr_epoch_contraction hn hcomp h2pl hμ₁l hμ₂l hα hα_le hσ
          (agdaWorRun gx gy α (η * α) prev z₀) (hvar m hm prev).1 (hvar m hm prev).2
      rwa [unifExpect_add, unifExpect_const_mul, unifExpect_const] at hmono
  rw [show a 0 = lyapunov (avgObj f) (1 / 10) z₀ by
      simp only [a, agdaWorRun_zero, unifExpect_const],
    show C / (1 - r) = (42 / 100 : ℝ) * n * α ^ 2 * (l : ℝ) ^ 2 * σ ^ 2 * (3 + η ^ 3) / μ₁ by
      dsimp only [C, r]; field_simp [h2pl.1.ne', hn_pos.ne', hα.ne']; ring] at hK
  exact hK

private theorem agda_as_unroll_of_local_var [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (hα : 0 < α)
    (hα_le : α ≤ 1 / (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * n * l))
    (hσ : 0 ≤ σ) (z₀ : WithLp 2 (E₁ × E₂))
    (ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    (hvar : ∀ k : Fin K,
      let z := agdaWorRun gx gy α (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2) * α)
        (fun j : Fin k.1 ↦ ps ⟨j.1, lt_trans j.2 k.2⟩) z₀
      let x₁ := agdaXEpoch gx α (ps k).1 (WithLp.ofLp z).1 (WithLp.ofLp z).2
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gx i z - avgGradX gx z‖ ^ 2 ≤ σ ^ 2) ∧
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gy i (WithLp.toLp 2 (x₁, (WithLp.ofLp z).2)) -
          avgGradY gy (WithLp.toLp 2 (x₁, (WithLp.ofLp z).2))‖ ^ 2 ≤ σ ^ 2) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
    lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α (η * α) ps z₀) ≤
      (1 - μ₁ * n * α / 2) ^ K * lyapunov (avgObj f) (1 / 10) z₀ +
        2 * (n : ℝ) ^ 2 * α ^ 2 * (l : ℝ) ^ 2 * σ ^ 2 * (2 + 3 * η ^ 3) / μ₁ := by
  intro η
  obtain ⟨_, _, _, _, _, _, hcontr⟩ := agda_param_bounds hn h2pl.1 h2pl.2.1 hμ₁l hμ₂l hα hα_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set r := 1 - μ₁ * n * α / 2
  set C := (n : ℝ) ^ 3 * α ^ 3 * (l : ℝ) ^ 2 * σ ^ 2 * (2 + 3 * η ^ 3)
  let a : ℕ → ℝ := fun m ↦ if hm : m ≤ K then
    lyapunov (avgObj f) (1 / 10)
      (agdaWorRun gx gy α (η * α) (fun j : Fin m ↦ ps ⟨j.1, lt_of_lt_of_le j.2 hm⟩) z₀) else 0
  have hK := recurrence_unroll_le_bound (r := r) (C := C) (by dsimp only [r]; linarith)
    (by dsimp only [r]; linarith [show 0 < μ₁ * n * α / 2 by have := h2pl.1; positivity])
    (by dsimp only [C]; positivity) a fun m hm ↦ by
      have hm_le : m ≤ K := Nat.le_of_lt hm; have hm1_le : m + 1 ≤ K := hm
      simp only [a, hm_le, hm1_le, ↓reduceDIte]; rw [agdaWorRun_succ]
      exact agda_as_epoch_contraction hn hcomp h2pl hμ₁l hμ₂l hα hα_le hσ _ (ps ⟨m, hm⟩).1
        (ps ⟨m, hm⟩).2 (hvar ⟨m, hm⟩).1 (hvar ⟨m, hm⟩).2
  rw [show a K = lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α (η * α) ps z₀) by
      simp only [a, le_rfl, ↓reduceDIte],
    show a 0 = lyapunov (avgObj f) (1 / 10) z₀ by
      simp only [a, Nat.zero_le, ↓reduceDIte, agdaWorRun_zero],
    show C / (1 - r) = 2 * (n : ℝ) ^ 2 * α ^ 2 * (l : ℝ) ^ 2 * σ ^ 2 * (2 + 3 * η ^ 3) / μ₁ by
      dsimp only [C, r]; field_simp [h2pl.1.ne', hn_pos.ne', hα.ne']; ring] at hK
  exact hK

/-! ### AGDA-RR, AGDA-AS, and AGDA-IG Convergence (`app-thm:agda-rr-convergence`,
`app-thm:agda-as-convergence`) -/

/-- **AGDA-RR multi-epoch convergence for fixed stepsize `α`**
(, first display). -/
theorem agda_rr_alpha_convergence [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hbgv : HasBoundedGradVariance σ (fun i ↦ gradOperator (gx i) (gy i)))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (hα : 0 < α)
    (hα_le : α ≤ 1 / (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * n * l)) (z₀ : WithLp 2 (E₁ × E₂)) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
    unifExpect (fun ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
        lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α (η * α) ps z₀)) ≤
      (1 - μ₁ * n * α / 2) ^ K * lyapunov (avgObj f) (1 / 10) z₀ +
        (42 / 100 : ℝ) * n * α ^ 2 * (l : ℝ) ^ 2 * σ ^ 2 * (3 + η ^ 3) / μ₁ :=
  agda_rr_unroll_of_local_var hn hcomp h2pl hμ₁l hμ₂l hα hα_le hbgv.1.le z₀
    (fun _ _ _ ↦ ⟨hbgv.bound_x _, fun _ ↦ hbgv.bound_y _⟩)

/-- **AGDA-RR last-iterate convergence rate** (, second
display, with repaired `μ₁ ≤ l`, `μ₂ ≤ l`, `1 ≤ V₀`, and `1 < V₀ √n K`). -/
theorem agda_rr_convergence [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hK : 1 ≤ K) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hbgv : HasBoundedGradVariance σ (fun i ↦ gradOperator (gx i) (gy i)))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (z₀ : WithLp 2 (E₁ × E₂))
    (hV₁ : 1 ≤ lyapunov (avgObj f) (1 / 10) z₀)
    (hlog : 1 < lyapunov (avgObj f) (1 / 10) z₀ * Real.sqrt n * K) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2); let κ : ℝ := max ((l : ℝ) / μ₁) ((l : ℝ) / μ₂)
    let V₀ : ℝ := lyapunov (avgObj f) (1 / 10) z₀
    let α : ℝ := min (1 / (5 * η * n * l)) (4 * Real.log (V₀ * Real.sqrt n * K) / (μ₁ * n * K))
    0 < α ∧ α ≤ 1 / (5 * η * n * l) ∧
      unifExpect (fun ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
          lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α (η * α) ps z₀)) ≤
        Real.exp (-(K : ℝ) / (365 * κ ^ 3)) * V₀ +
          (μ₁ + agdaRRConst * κ ^ 8 * σ ^ 2 * (Real.log (V₀ * Real.sqrt n * K)) ^ 2) /
            (μ₁ * n * (K : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; have hrt : Real.sqrt n ^ 2 = n :=
    Real.sq_sqrt hn_pos.le
  have hres := agda_tuned_rate_of_alpha_bound (σ := σ) (V₀ := lyapunov (avgObj f) (1 / 10) z₀)
    (s := Real.sqrt n) (c₀ := 42 / 100) (c₁ := 3) (c₂ := 1) (Cfin := agdaRRConst)
    (V_end := fun α ↦ unifExpect (fun ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
      lyapunov (avgObj f) (1 / 10)
        (agdaWorRun gx gy α (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2) * α) ps z₀)))
    hn hK h2pl.1 h2pl.2.1 hμ₁l hμ₂l (Real.sqrt_pos.2 hn_pos) (by norm_num) (by norm_num)
    (by norm_num) (by unfold agdaRRConst; norm_num) hV₁ hlog fun α hα hα_le ↦ by
      have hdiv : (n : ℝ) ^ 2 / Real.sqrt n ^ 2 = n := by rw [hrt]; field_simp [hn_pos.ne']
      dsimp only; rw [hdiv, one_mul]
      exact agda_rr_alpha_convergence hn hcomp h2pl hbgv hμ₁l hμ₂l hα hα_le z₀
  simpa only [hrt] using hres

/-- **AGDA-AS pointwise multi-epoch convergence for fixed stepsize `α`**
(, first display). -/
theorem agda_as_alpha_convergence [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hbgv : HasBoundedGradVariance σ (fun i ↦ gradOperator (gx i) (gy i)))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (hα : 0 < α)
    (hα_le : α ≤ 1 / (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * n * l))
    (z₀ : WithLp 2 (E₁ × E₂)) (ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
    lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α (η * α) ps z₀) ≤
      (1 - μ₁ * n * α / 2) ^ K * lyapunov (avgObj f) (1 / 10) z₀ +
        2 * (n : ℝ) ^ 2 * α ^ 2 * (l : ℝ) ^ 2 * σ ^ 2 * (2 + 3 * η ^ 3) / μ₁ :=
  agda_as_unroll_of_local_var hn hcomp h2pl hμ₁l hμ₂l hα hα_le hbgv.1.le z₀ ps
    (fun _ ↦ ⟨hbgv.bound_x _, hbgv.bound_y _⟩)

/-- **AGDA-AS worst-case (supremum over schedules) convergence for fixed stepsize `α`**
(, first display). -/
theorem agda_as_alpha_sup_convergence [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hbgv : HasBoundedGradVariance σ (fun i ↦ gradOperator (gx i) (gy i)))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (hα : 0 < α)
    (hα_le : α ≤ 1 / (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * n * l)) (z₀ : WithLp 2 (E₁ × E₂)) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
    Finset.univ.sup' Finset.univ_nonempty
        (fun ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
          lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α (η * α) ps z₀)) ≤
      (1 - μ₁ * n * α / 2) ^ K * lyapunov (avgObj f) (1 / 10) z₀ +
        2 * (n : ℝ) ^ 2 * α ^ 2 * (l : ℝ) ^ 2 * σ ^ 2 * (2 + 3 * η ^ 3) / μ₁ :=
  Finset.sup'_le _ _ fun ps _ ↦
    agda_as_alpha_convergence hn hcomp h2pl hbgv hμ₁l hμ₂l hα hα_le z₀ ps

/-- **AGDA-AS pointwise last-iterate convergence rate** (,
second display, with repaired `μ₁ ≤ l`, `μ₂ ≤ l`, `1 ≤ V₀`, and `1 < V₀ K`). -/
theorem agda_as_convergence [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hK : 1 ≤ K) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hbgv : HasBoundedGradVariance σ (fun i ↦ gradOperator (gx i) (gy i)))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (z₀ : WithLp 2 (E₁ × E₂))
    (hV₁ : 1 ≤ lyapunov (avgObj f) (1 / 10) z₀) (hlog : 1 < lyapunov (avgObj f) (1 / 10) z₀ * K)
    (ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2); let κ : ℝ := max ((l : ℝ) / μ₁) ((l : ℝ) / μ₂)
    let V₀ : ℝ := lyapunov (avgObj f) (1 / 10) z₀
    let α : ℝ := min (1 / (5 * η * n * l)) (4 * Real.log (V₀ * K) / (μ₁ * n * K))
    0 < α ∧ α ≤ 1 / (5 * η * n * l) ∧
      lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α (η * α) ps z₀) ≤
        Real.exp (-(K : ℝ) / (365 * κ ^ 3)) * V₀ +
          (μ₁ + agdaASConst * κ ^ 8 * σ ^ 2 * (Real.log (V₀ * K)) ^ 2) / (μ₁ * (K : ℝ) ^ 2) := by
  have hres := agda_tuned_rate_of_alpha_bound (σ := σ) (V₀ := lyapunov (avgObj f) (1 / 10) z₀)
    (s := 1) (c₀ := 2) (c₁ := 2) (c₂ := 3) (Cfin := agdaASConst)
    (V_end := fun α ↦ lyapunov (avgObj f) (1 / 10)
      (agdaWorRun gx gy α (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2) * α) ps z₀))
    hn hK h2pl.1 h2pl.2.1 hμ₁l hμ₂l zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (by unfold agdaASConst; norm_num) hV₁ (by simpa only [mul_one] using hlog) fun α hα hα_le ↦ by
      simpa only [one_pow, div_one] using
        agda_as_alpha_convergence hn hcomp h2pl hbgv hμ₁l hμ₂l hα hα_le z₀ ps
  simpa only [mul_one, one_pow] using hres

/-- **AGDA-AS worst-case (supremum over schedules) last-iterate convergence rate**
(, second display). -/
theorem agda_as_sup_convergence [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hK : 1 ≤ K) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hbgv : HasBoundedGradVariance σ (fun i ↦ gradOperator (gx i) (gy i)))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (z₀ : WithLp 2 (E₁ × E₂))
    (hV₁ : 1 ≤ lyapunov (avgObj f) (1 / 10) z₀) (hlog : 1 < lyapunov (avgObj f) (1 / 10) z₀ * K) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2); let κ : ℝ := max ((l : ℝ) / μ₁) ((l : ℝ) / μ₂)
    let V₀ : ℝ := lyapunov (avgObj f) (1 / 10) z₀
    let α : ℝ := min (1 / (5 * η * n * l)) (4 * Real.log (V₀ * K) / (μ₁ * n * K))
    0 < α ∧ α ≤ 1 / (5 * η * n * l) ∧
      Finset.univ.sup' Finset.univ_nonempty
          (fun ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
            lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α (η * α) ps z₀)) ≤
        Real.exp (-(K : ℝ) / (365 * κ ^ 3)) * V₀ +
          (μ₁ + agdaASConst * κ ^ 8 * σ ^ 2 * (Real.log (V₀ * K)) ^ 2) / (μ₁ * (K : ℝ) ^ 2) := by
  have h1 := agda_as_convergence hn hK hcomp h2pl hbgv hμ₁l hμ₂l z₀ hV₁ hlog (fun _ ↦ (1, 1))
  exact ⟨h1.1, h1.2.1, Finset.sup'_le _ _ fun ps _ ↦
    (agda_as_convergence hn hK hcomp h2pl hbgv hμ₁l hμ₂l z₀ hV₁ hlog ps).2.2⟩

/-- **AGDA-IG convergence rate** (`neurips_2022.tex:493`): specialization of `agda_as_convergence`
to the deterministic incremental-gradient schedule `ps = fun _ ↦ (1, 1)`. -/
theorem agda_ig_convergence [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hK : 1 ≤ K) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hbgv : HasBoundedGradVariance σ (fun i ↦ gradOperator (gx i) (gy i)))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (z₀ : WithLp 2 (E₁ × E₂))
    (hV₁ : 1 ≤ lyapunov (avgObj f) (1 / 10) z₀) (hlog : 1 < lyapunov (avgObj f) (1 / 10) z₀ * K) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2); let κ : ℝ := max ((l : ℝ) / μ₁) ((l : ℝ) / μ₂)
    let V₀ : ℝ := lyapunov (avgObj f) (1 / 10) z₀
    let α : ℝ := min (1 / (5 * η * n * l)) (4 * Real.log (V₀ * K) / (μ₁ * n * K))
    0 < α ∧ α ≤ 1 / (5 * η * n * l) ∧
      lyapunov (avgObj f) (1 / 10)
          (agdaWorRun gx gy α (η * α) (fun _ : Fin K ↦ ((1 : Equiv.Perm (Fin n)), 1)) z₀) ≤
        Real.exp (-(K : ℝ) / (365 * κ ^ 3)) * V₀ +
          (μ₁ + agdaASConst * κ ^ 8 * σ ^ 2 * (Real.log (V₀ * K)) ^ 2) / (μ₁ * (K : ℝ) ^ 2) :=
  agda_as_convergence hn hK hcomp h2pl hbgv hμ₁l hμ₂l z₀ hV₁ hlog (fun _ ↦ (1, 1))

/-! ### Compact Bounded-Iterate Adaptation (`supplement.tex:1390-1395`) -/

private theorem var_xy_le_joint_var (z : WithLp 2 (E₁ × E₂)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gx i z - avgGradX gx z‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖gradOperator (gx i) (gy i) z -
          avgOperator (fun j ↦ gradOperator (gx j) (gy j)) z‖ ^ 2 ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gy i z - avgGradY gy z‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖gradOperator (gx i) (gy i) z -
          avgOperator (fun j ↦ gradOperator (gx j) (gy j)) z‖ ^ 2 := by
  have hpt : ∀ i : Fin n, ‖gradOperator (gx i) (gy i) z -
      avgOperator (fun j ↦ gradOperator (gx j) (gy j)) z‖ ^ 2 =
      ‖gx i z - avgGradX gx z‖ ^ 2 + ‖gy i z - avgGradY gy z‖ ^ 2 := fun i ↦ by
    rw [avgOperator_gradOperator_eq, gradOperator_apply, gradOperator_apply,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
      WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd,
      show ‖-gy i z - -avgGradY gy z‖ = ‖gy i z - avgGradY gy z‖ by rw [← norm_neg]; congr 1; abel]
  exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
      rw [hpt i]; linarith [sq_nonneg ‖gy i z - avgGradY gy z‖]) (by positivity),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
      rw [hpt i]; linarith [sq_nonneg ‖gx i z - avgGradX gx z‖]) (by positivity)⟩

/-- Local gradient-variance function `G_σ(z) = (1 / n) ∑ i, ‖ω_i(z) - ν(z)‖²`
(`supplement.tex:1390`). -/
noncomputable def localGradVariance {n : ℕ}
    (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂)
    (z : WithLp 2 (E₁ × E₂)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖gradOperator (gx i) (gy i) z -
      avgOperator (fun j ↦ gradOperator (gx j) (gy j)) z‖ ^ 2

/-- Compact-set gradient-variance bound `σ = √(sup_{z ∈ W} G_σ(z))`
(`supplement.tex:1390`), fixed solely by `(gx, gy, W)` independently of `K`, `α`, and `z₀`. -/
noncomputable def compactGradVariance {n : ℕ}
    (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂)
    (W : Set (WithLp 2 (E₁ × E₂))) : ℝ :=
  Real.sqrt (sSup (localGradVariance gx gy '' W))

/-- `compactGradVariance` is always nonnegative. -/
theorem compactGradVariance_nonneg {n : ℕ}
    (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂)
    (W : Set (WithLp 2 (E₁ × E₂))) : 0 ≤ compactGradVariance gx gy W :=
  Real.sqrt_nonneg _

/-- On any compact nonempty set `W` under component smoothness, `compactGradVariance gx gy W`
satisfies `∀ z ∈ W, localGradVariance gx gy z ≤ (compactGradVariance gx gy W) ^ 2`. -/
theorem compactGradVariance_spec (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    {W : Set (WithLp 2 (E₁ × E₂))} (hW : IsCompact W) (hW_ne : W.Nonempty) :
    ∀ z ∈ W, localGradVariance gx gy z ≤ (compactGradVariance gx gy W) ^ 2 := by
  have hcont_avg : Continuous (avgOperator (fun j ↦ gradOperator (gx j) (gy j))) :=
    (lipschitzWith_avgOperator hn fun i ↦ hcomp.lipschitzWith_gradOperator i).continuous
  have hcont_term : ∀ i : Fin n, Continuous (fun z : WithLp 2 (E₁ × E₂) ↦
      ‖gradOperator (gx i) (gy i) z - avgOperator (fun j ↦ gradOperator (gx j) (gy j)) z‖ ^ 2) :=
    fun i ↦ ((((hcomp.lipschitzWith_gradOperator i).continuous).sub hcont_avg).norm).pow 2
  have hcont_sum : ∀ s : Finset (Fin n), Continuous (fun z : WithLp 2 (E₁ × E₂) ↦ ∑ i ∈ s,
      ‖gradOperator (gx i) (gy i) z - avgOperator (fun j ↦ gradOperator (gx j) (gy j)) z‖ ^ 2) := by
    classical
    intro s; refine Finset.induction_on s
      (by simpa only [Finset.sum_empty] using (continuous_const : Continuous fun _ ↦ (0 : ℝ)))
      fun a t hat ht ↦ by
        simpa only [Finset.sum_insert hat] using Continuous.fun_add (hcont_term a) ht
  obtain ⟨zMax, hzMax_mem, hzMax⟩ :=
    hW.exists_isMaxOn hW_ne (continuous_const.mul (hcont_sum univ)).continuousOn
  have hbdd : BddAbove (localGradVariance gx gy '' W) :=
    ⟨localGradVariance gx gy zMax, by rintro _ ⟨z, hz, rfl⟩; exact hzMax hz⟩
  have hne : (localGradVariance gx gy '' W).Nonempty := ⟨_, zMax, hzMax_mem, rfl⟩
  have hsup : sSup (localGradVariance gx gy '' W) = localGradVariance gx gy zMax :=
    le_antisymm (csSup_le hne <| by rintro _ ⟨z, hz, rfl⟩; exact hzMax hz)
      (le_csSup hbdd ⟨zMax, hzMax_mem, rfl⟩)
  intro z hz
  dsimp only [compactGradVariance]
  rw [hsup, Real.sq_sqrt (show 0 ≤ localGradVariance gx gy zMax by
    dsimp only [localGradVariance]; positivity)]
  exact hzMax hz

/-- **AGDA-RR convergence under compact bounded iterates** (`supplement.tex:1390-1395`):
for the deterministic compact-set variance bound `σ = compactGradVariance gx gy W`, establishes the
exact AGDA-RR fixed-stepsize rate without assuming global `HasBoundedGradVariance`. -/
theorem agda_rr_bounded_iterates_alpha_convergence [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (hα : 0 < α)
    (hα_le : α ≤ 1 / (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * n * l)) (z₀ : WithLp 2 (E₁ × E₂))
    {W : Set (WithLp 2 (E₁ × E₂))} (hW : IsCompact W) (hW_ne : W.Nonempty)
    (hW_iter : ∀ (ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) (k : Fin K),
      let z := agdaWorRun gx gy α (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2) * α)
        (fun j : Fin k.1 ↦ ps ⟨j.1, lt_trans j.2 k.2⟩) z₀
      z ∈ W ∧ WithLp.toLp 2 (agdaXEpoch gx α (ps k).1 (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        (WithLp.ofLp z).2) ∈ W) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
    let σ : ℝ := compactGradVariance gx gy W
    0 ≤ σ ∧
      (∀ z ∈ W, localGradVariance gx gy z ≤ σ ^ 2) ∧
      unifExpect (fun ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
          lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α (η * α) ps z₀)) ≤
        (1 - μ₁ * n * α / 2) ^ K * lyapunov (avgObj f) (1 / 10) z₀ +
          (42 / 100 : ℝ) * n * α ^ 2 * (l : ℝ) ^ 2 * σ ^ 2 * (3 + η ^ 3) / μ₁ := by
  intro η σ
  have hσ : 0 ≤ σ := compactGradVariance_nonneg gx gy W
  have hσW : ∀ z ∈ W, localGradVariance gx gy z ≤ σ ^ 2 :=
    compactGradVariance_spec hn hcomp hW hW_ne
  refine ⟨hσ, hσW, agda_rr_unroll_of_local_var hn hcomp h2pl hμ₁l hμ₂l hα hα_le hσ z₀
    fun m hm prev ↦ ?_⟩
  have hpad : ∀ τ : Equiv.Perm (Fin n),
      let z := agdaWorRun gx gy α (η * α) prev z₀
      z ∈ W ∧ WithLp.toLp 2 (agdaXEpoch gx α τ (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        (WithLp.ofLp z).2) ∈ W := fun τ ↦ by
    let ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) := fun j ↦
      if h : j.1 < m then prev ⟨j.1, h⟩ else (τ, 1)
    simpa only [show (fun j : Fin m ↦ ps ⟨j.1, lt_trans j.2 hm⟩) = prev from
        funext fun j ↦ by simp only [ps, j.2, ↓reduceDIte],
      show (ps ⟨m, hm⟩).1 = τ by simp only [ps, lt_irrefl, ↓reduceDIte]] using hW_iter ps ⟨m, hm⟩
  exact ⟨(var_xy_le_joint_var _).1.trans (hσW _ (hpad 1).1),
    fun τ ↦ (var_xy_le_joint_var _).2.trans (hσW _ (hpad τ).2)⟩

/-- **AGDA-AS convergence under compact bounded iterates** (`supplement.tex:1395`):
for the deterministic compact-set variance bound `σ = compactGradVariance gx gy W`, establishes the
exact AGDA-AS fixed-stepsize rate without assuming global `HasBoundedGradVariance`. -/
theorem agda_as_bounded_iterates_alpha_convergence [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (hα : 0 < α)
    (hα_le : α ≤ 1 / (5 * (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)) * n * l))
    (z₀ : WithLp 2 (E₁ × E₂)) (ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    {W : Set (WithLp 2 (E₁ × E₂))} (hW : IsCompact W) (hW_ne : W.Nonempty)
    (hW_iter : ∀ k : Fin K,
      let z := agdaWorRun gx gy α (73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2) * α)
        (fun j : Fin k.1 ↦ ps ⟨j.1, lt_trans j.2 k.2⟩) z₀
      z ∈ W ∧ WithLp.toLp 2 (agdaXEpoch gx α (ps k).1 (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        (WithLp.ofLp z).2) ∈ W) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2)
    let σ : ℝ := compactGradVariance gx gy W
    0 ≤ σ ∧
      (∀ z ∈ W, localGradVariance gx gy z ≤ σ ^ 2) ∧
      lyapunov (avgObj f) (1 / 10) (agdaWorRun gx gy α (η * α) ps z₀) ≤
        (1 - μ₁ * n * α / 2) ^ K * lyapunov (avgObj f) (1 / 10) z₀ +
          2 * (n : ℝ) ^ 2 * α ^ 2 * (l : ℝ) ^ 2 * σ ^ 2 * (2 + 3 * η ^ 3) / μ₁ := by
  intro η σ
  have hσ : 0 ≤ σ := compactGradVariance_nonneg gx gy W
  have hσW : ∀ z ∈ W, localGradVariance gx gy z ≤ σ ^ 2 :=
    compactGradVariance_spec hn hcomp hW hW_ne
  exact ⟨hσ, hσW, agda_as_unroll_of_local_var hn hcomp h2pl hμ₁l hμ₂l hα hα_le hσ z₀ ps fun k ↦
    ⟨(var_xy_le_joint_var _).1.trans (hσW _ (hW_iter k).1),
      (var_xy_le_joint_var _).2.trans (hσW _ (hW_iter k).2)⟩⟩

/-! ### Convergence in Squared Distance to the Saddle Set (`supplement.tex:1397-1401`) -/

/-- **AGDA-RR expected convergence in squared distance to the saddle set**
(`supplement.tex:1397-1401`, using `infDist_saddleSet_sq_le_lyapunov`). -/
theorem agda_rr_saddleDist_convergence [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hK : 1 ≤ K) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hbgv : HasBoundedGradVariance σ (fun i ↦ gradOperator (gx i) (gy i)))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (z₀ : WithLp 2 (E₁ × E₂))
    (hV₁ : 1 ≤ lyapunov (avgObj f) (1 / 10) z₀)
    (hlog : 1 < lyapunov (avgObj f) (1 / 10) z₀ * Real.sqrt n * K) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2); let κ : ℝ := max ((l : ℝ) / μ₁) ((l : ℝ) / μ₂)
    let V₀ : ℝ := lyapunov (avgObj f) (1 / 10) z₀
    let α : ℝ := min (1 / (5 * η * n * l)) (4 * Real.log (V₀ * Real.sqrt n * K) / (μ₁ * n * K))
    let M : ℝ := max ((2 / μ₁) * (2 * (l : ℝ) ^ 2 / μ₂ ^ 2 + 1)) (4 / ((1 / 10 : ℝ) * μ₂))
    unifExpect (fun ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
        Metric.infDist (agdaWorRun gx gy α (η * α) ps z₀) (saddleSet (avgObj f)) ^ 2) ≤
      M * (Real.exp (-(K : ℝ) / (365 * κ ^ 3)) * V₀ +
        (μ₁ + agdaRRConst * κ ^ 8 * σ ^ 2 * (Real.log (V₀ * Real.sqrt n * K)) ^ 2) /
          (μ₁ * n * (K : ℝ) ^ 2)) := by
  intro η κ V₀ α M
  have hM : 0 ≤ M := le_trans (by have := h2pl.2.1; positivity) (le_max_right _ _)
  refine (unifExpect_mono fun _ ↦ infDist_saddleSet_sq_le_lyapunov
    (hcomp.hasLipschitzGrad_avgObj hn) h2pl (by norm_num : (0 : ℝ) < 1 / 10) _).trans ?_
  rw [unifExpect_const_mul]
  exact mul_le_mul_of_nonneg_left
    (agda_rr_convergence hn hK hcomp h2pl hbgv hμ₁l hμ₂l z₀ hV₁ hlog).2.2 hM

/-- **AGDA-AS worst-case convergence in squared distance to the saddle set**
(`supplement.tex:1401`, using `infDist_saddleSet_sq_le_lyapunov`). -/
theorem agda_as_saddleDist_convergence [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hn : 0 < n) (hK : 1 ≤ K) (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    (h2pl : IsTwoSidedPL μ₁ μ₂ (avgObj f) (avgGradX gx) (avgGradY gy))
    (hbgv : HasBoundedGradVariance σ (fun i ↦ gradOperator (gx i) (gy i)))
    (hμ₁l : μ₁ ≤ (l : ℝ)) (hμ₂l : μ₂ ≤ (l : ℝ)) (z₀ : WithLp 2 (E₁ × E₂))
    (hV₁ : 1 ≤ lyapunov (avgObj f) (1 / 10) z₀) (hlog : 1 < lyapunov (avgObj f) (1 / 10) z₀ * K) :
    let η : ℝ := 73 * (l : ℝ) ^ 2 / (2 * μ₂ ^ 2); let κ : ℝ := max ((l : ℝ) / μ₁) ((l : ℝ) / μ₂)
    let V₀ : ℝ := lyapunov (avgObj f) (1 / 10) z₀
    let α : ℝ := min (1 / (5 * η * n * l)) (4 * Real.log (V₀ * K) / (μ₁ * n * K))
    let M : ℝ := max ((2 / μ₁) * (2 * (l : ℝ) ^ 2 / μ₂ ^ 2 + 1)) (4 / ((1 / 10 : ℝ) * μ₂))
    Finset.univ.sup' Finset.univ_nonempty
        (fun ps : Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
          Metric.infDist (agdaWorRun gx gy α (η * α) ps z₀) (saddleSet (avgObj f)) ^ 2) ≤
      M * (Real.exp (-(K : ℝ) / (365 * κ ^ 3)) * V₀ +
        (μ₁ + agdaASConst * κ ^ 8 * σ ^ 2 * (Real.log (V₀ * K)) ^ 2) / (μ₁ * (K : ℝ) ^ 2)) := by
  intro η κ V₀ α M
  have hM : 0 ≤ M := le_trans (by have := h2pl.2.1; positivity) (le_max_right _ _)
  exact Finset.sup'_le _ _ fun ps _ ↦
    (infDist_saddleSet_sq_le_lyapunov (hcomp.hasLipschitzGrad_avgObj hn) h2pl
      (by norm_num : (0 : ℝ) < 1 / 10) _).trans <|
    mul_le_mul_of_nonneg_left
      (agda_as_convergence hn hK hcomp h2pl hbgv hμ₁l hμ₂l z₀ hV₁ hlog ps).2.2 hM

end AGDAAnalysis

end Papers.arxiv_2206_02953
