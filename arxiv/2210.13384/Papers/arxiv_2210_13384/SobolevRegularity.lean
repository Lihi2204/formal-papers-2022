module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sally Zhu, Zhenhao Li, "On the Smoothness
   and Regularity of the Chess Billiard Flow and the Poincar'e Problem", arXiv:2210.13384,
   https://arxiv.org/abs/2210.13384. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TorusSobolev.FractionalEmbedding
public import Papers.arxiv_2210_13384.PoincarePDE

import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Fractional Sobolev Transfer and Two-Dimensional Embedding for the Poincaré Problem

Formalization of Section 2.4 and Section 3.3 of
Sally Zhu (under the direction of Zhenhao Li), *On the Smoothness and Regularity of the Chess
Billiard Flow and the Poincaré Problem* (`arXiv:2210.13384v1`,
`paper.tex`, lines 169–196 and 349–375):

- Synthesized Fourier series solution `poincareIVPSolution` to the Poincaré initial-value problem
  on $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$;
- Fractional Sobolev regularity transfer: if $f \in H^s(\mathbb{T}^2)$ and
  $r(\lambda)$ is $\beta$-Diophantine, then $u(t) \in H^{s - 1 - \beta}(\mathbb{T}^2)$ (and
  sharply $u(t) \in H^{s - \beta}(\mathbb{T}^2)$), both for general modewise IVP solutions and
  directly for the synthesized `FracSobolev` element;
- Two-dimensional Sobolev-to-$C^q$ embedding: $H^\sigma(\mathbb{T}^2)
  \hookrightarrow C^q(\mathbb{T}^2)$ for $q < \sigma - 1$, together with a borderline
  counterexample at $\sigma = q + 1$.

## Main declarations

- `Papers.arxiv_2210_13384.poincareIVPSolution`,
  `Papers.arxiv_2210_13384.poincareIVPSolution_def`,
  `Papers.arxiv_2210_13384.poincareIVPSolution_apply`: synthesized Fourier series solution.
- `Papers.arxiv_2210_13384.torusBracketSq_finTwo_eq`,
  `Papers.arxiv_2210_13384.mFourierCoeff_congr_ae_finTwo`: two-dimensional Japanese bracket
  expansion and almost-everywhere invariance of Fourier coefficients.
- `Papers.arxiv_2210_13384.summable_torusBracketSq_rpow_mul_norm_poincareIVPMode_sq`,
  `Papers.arxiv_2210_13384.summable_torusBracketSq_rpow_mul_norm_poincareIVPMode_sq_sharp`,
  `Papers.arxiv_2210_13384.memFracSobolev_of_isModewisePoincareIVP`,
  `Papers.arxiv_2210_13384.memFracSobolev_sharp_of_isModewisePoincareIVP`,
  `Papers.arxiv_2210_13384.memFracSobolev_poincareIVPSolution`,
  `Papers.arxiv_2210_13384.memFracSobolev_poincareIVPSolution_ae_eq`,
  `Papers.arxiv_2210_13384.memFracSobolev_sharp_poincareIVPSolution`,
  `Papers.arxiv_2210_13384.memFracSobolev_sharp_poincareIVPSolution_ae_eq`: Sobolev regularity
  transfer.
- `Papers.arxiv_2210_13384.exists_contDiff_eq_ae_finTwo_of_memFracSobolev`,
  `Papers.arxiv_2210_13384.counterexample_prop_htoc_borderline`: two-dimensional Sobolev-to-$C^q$
  embedding and critical-borderline counterexample.

## Source correspondence

- `paper.tex` (`\label{prop:htoc}`, lines 192–194):
  `Papers.arxiv_2210_13384.exists_contDiff_eq_ae_finTwo_of_memFracSobolev`,
  `Papers.arxiv_2210_13384.counterexample_prop_htoc_borderline`.
- `paper.tex` (`\label{lemma:ftouh}`, lines 353–375):
  `Papers.arxiv_2210_13384.summable_torusBracketSq_rpow_mul_norm_poincareIVPMode_sq`,
  `Papers.arxiv_2210_13384.summable_torusBracketSq_rpow_mul_norm_poincareIVPMode_sq_sharp`,
  `Papers.arxiv_2210_13384.memFracSobolev_of_isModewisePoincareIVP`,
  `Papers.arxiv_2210_13384.memFracSobolev_sharp_of_isModewisePoincareIVP`,
  `Papers.arxiv_2210_13384.memFracSobolev_poincareIVPSolution`,
  `Papers.arxiv_2210_13384.memFracSobolev_poincareIVPSolution_ae_eq`,
  `Papers.arxiv_2210_13384.memFracSobolev_sharp_poincareIVPSolution`,
  `Papers.arxiv_2210_13384.memFracSobolev_sharp_poincareIVPSolution_ae_eq`.

## Formalization Notes

1. Proposition 2.6 (`\label{prop:htoc}`, `paper.tex` line 193) states that $g \in H^s$ implies
   $g \in C^{s-1}$. On $\mathbb{T}^2$ ($d = 2$), supercritical Sobolev embedding
   $H^\sigma(\mathbb{T}^2) \hookrightarrow C^q(\mathbb{T}^2)$ requires $\sigma > d/2 + q = 1 + q$,
   i.e. $q < \sigma - 1$, and fails at the critical borderline $\sigma = q + 1$
   (`counterexample_prop_htoc_borderline`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_13384

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ContDiff Real

/-! ### 1. Synthesized Fourier Series Solution and Sobolev Transfer (Lemma 3.4) -/

section SobolevTransfer

/-- Synthesized Fourier series solution
$\sum_{k \in \mathbb{Z}^2} \hat{u}_{\mathrm{IVP}}(t, k)\,e_k(z)$ to the Poincaré initial-value
problem on $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$. -/
def poincareIVPSolution (f : UnitAddTorus (Fin 2) → ℂ) (lam : ℝ) (t : ℝ)
    (z : UnitAddTorus (Fin 2)) : ℂ :=
  ∑' k : Fin 2 → ℤ, poincareIVPMode (mFourierCoeff f k) lam k t * mFourier k z

/-- Definitional unfolding of `poincareIVPSolution`. -/
lemma poincareIVPSolution_def (f : UnitAddTorus (Fin 2) → ℂ) (lam : ℝ) :
    poincareIVPSolution f lam = fun (t : ℝ) (z : UnitAddTorus (Fin 2)) ↦
      ∑' k : Fin 2 → ℤ, poincareIVPMode (mFourierCoeff f k) lam k t * mFourier k z := rfl

/-- Pointwise evaluation of `poincareIVPSolution`. -/
@[simp, grind =]
lemma poincareIVPSolution_apply (f : UnitAddTorus (Fin 2) → ℂ) (lam t : ℝ)
    (z : UnitAddTorus (Fin 2)) :
    poincareIVPSolution f lam t z =
      ∑' k : Fin 2 → ℤ, poincareIVPMode (mFourierCoeff f k) lam k t * mFourier k z := rfl

/-- Explicit expansion of the Japanese bracket squared on $\mathbb{Z}^2$. -/
lemma torusBracketSq_finTwo_eq (k : Fin 2 → ℤ) :
    UnitAddTorus.torusBracketSq k = 1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
  rw [UnitAddTorus.torusBracketSq_apply, Fin.sum_univ_two]
  ring

/-- Almost-everywhere equal functions on $\mathbb{T}^2$ have identical Fourier coefficients. -/
lemma mFourierCoeff_congr_ae_finTwo {g₁ g₂ : UnitAddTorus (Fin 2) → ℂ}
    (h : g₁ =ᵐ[volume] g₂) (k : Fin 2 → ℤ) :
    mFourierCoeff g₁ k = mFourierCoeff g₂ k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Weighted Fourier summability of order `s - 1 - β` for `poincareIVPMode`:
when $0 < \lambda < 1$, $r(\lambda)$ is $\beta$-Diophantine, and $F \in H^s(\mathbb{T}^2)$, the
modewise Poincaré IVP coefficients satisfy
$\sum_{k \in \mathbb{Z}^2} \langle k \rangle^{2(s - 1 - \beta)} |\hat{u}(t, k)|^2 < \infty$. -/
theorem summable_torusBracketSq_rpow_mul_norm_poincareIVPMode_sq {lam β s : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    {F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))}
    (hF : UnitAddTorus.MemFracSobolev s F) (t : ℝ) :
    Summable fun k : Fin 2 → ℤ ↦
      UnitAddTorus.torusBracketSq k ^ (s - 1 - β) *
        ‖poincareIVPMode (mFourierCoeff F k) lam k t‖ ^ 2 := by
  obtain ⟨C', hC'_pos, hbound⟩ := norm_poincareIVPMode_le h0 h1 hD
  have h1β : 0 ≤ 1 + β := by linarith [hD.nonneg_beta]
  have hF_sum := (UnitAddTorus.memFracSobolev_iff s F).1 hF
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (UnitAddTorus.torusBracketSq_rpow_nonneg _ k) (sq_nonneg _))
    (fun k ↦ ?_) (hF_sum.mul_left (C' ^ 2))
  have hb := hbound (mFourierCoeff F k) k t
  have hsq : ‖poincareIVPMode (mFourierCoeff F k) lam k t‖ ^ 2 ≤
      C' ^ 2 * UnitAddTorus.torusBracketSq k ^ (1 + β) * ‖mFourierCoeff F k‖ ^ 2 := by
    have h1' := pow_le_pow_left₀ (norm_nonneg _) hb 2
    refine h1'.trans_eq ?_
    have hbr_nn : 0 ≤ 1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by positivity
    have hpow2 : (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) ^ (1 + β)) ^ 2 =
        UnitAddTorus.torusBracketSq k ^ (1 + β) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.sqrt_nonneg _), mul_comm,
        Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_natCast, Real.sq_sqrt hbr_nn,
        ← torusBracketSq_finTwo_eq]
    rw [mul_pow, mul_pow, hpow2]
    ring
  calc UnitAddTorus.torusBracketSq k ^ (s - 1 - β) *
        ‖poincareIVPMode (mFourierCoeff F k) lam k t‖ ^ 2
      ≤ UnitAddTorus.torusBracketSq k ^ (s - 1 - β) *
          (C' ^ 2 * UnitAddTorus.torusBracketSq k ^ (1 + β) * ‖mFourierCoeff F k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (UnitAddTorus.torusBracketSq_rpow_nonneg _ k)
    _ = C' ^ 2 *
          ((UnitAddTorus.torusBracketSq k ^ (s - 1 - β) *
              UnitAddTorus.torusBracketSq k ^ (1 + β)) * ‖mFourierCoeff F k‖ ^ 2) := by ring
    _ = C' ^ 2 * (UnitAddTorus.torusBracketSq k ^ s * ‖mFourierCoeff F k‖ ^ 2) := by
        rw [← UnitAddTorus.torusBracketSq_rpow_add]
        congr 3; ring

/-- Sharp weighted Fourier summability of order `s - β` for `poincareIVPMode`: using the sharper
exponent-$\beta$ symbol bound, $F \in H^s(\mathbb{T}^2)$ implies
$\sum_{k \in \mathbb{Z}^2} \langle k \rangle^{2(s - \beta)} |\hat{u}(t, k)|^2 < \infty$. -/
theorem summable_torusBracketSq_rpow_mul_norm_poincareIVPMode_sq_sharp {lam β s : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    {F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))}
    (hF : UnitAddTorus.MemFracSobolev s F) (t : ℝ) :
    Summable fun k : Fin 2 → ℤ ↦
      UnitAddTorus.torusBracketSq k ^ (s - β) *
        ‖poincareIVPMode (mFourierCoeff F k) lam k t‖ ^ 2 := by
  obtain ⟨C'', hC''_pos, hbound⟩ := norm_poincareIVPMode_sharp_le h0 h1 hD
  have hβ : 0 ≤ β := hD.nonneg_beta
  have hF_sum := (UnitAddTorus.memFracSobolev_iff s F).1 hF
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (UnitAddTorus.torusBracketSq_rpow_nonneg _ k) (sq_nonneg _))
    (fun k ↦ ?_) (hF_sum.mul_left (C'' ^ 2))
  have hb := hbound (mFourierCoeff F k) k t
  have hsq : ‖poincareIVPMode (mFourierCoeff F k) lam k t‖ ^ 2 ≤
      C'' ^ 2 * UnitAddTorus.torusBracketSq k ^ β * ‖mFourierCoeff F k‖ ^ 2 := by
    have h1' := pow_le_pow_left₀ (norm_nonneg _) hb 2
    refine h1'.trans_eq ?_
    have hbr_nn : 0 ≤ 1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by positivity
    have hpow2 : (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) ^ β) ^ 2 =
        UnitAddTorus.torusBracketSq k ^ β := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.sqrt_nonneg _), mul_comm,
        Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_natCast, Real.sq_sqrt hbr_nn,
        ← torusBracketSq_finTwo_eq]
    rw [mul_pow, mul_pow, hpow2]
    ring
  calc UnitAddTorus.torusBracketSq k ^ (s - β) *
        ‖poincareIVPMode (mFourierCoeff F k) lam k t‖ ^ 2
      ≤ UnitAddTorus.torusBracketSq k ^ (s - β) *
          (C'' ^ 2 * UnitAddTorus.torusBracketSq k ^ β * ‖mFourierCoeff F k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (UnitAddTorus.torusBracketSq_rpow_nonneg _ k)
    _ = C'' ^ 2 *
          ((UnitAddTorus.torusBracketSq k ^ (s - β) *
              UnitAddTorus.torusBracketSq k ^ β) * ‖mFourierCoeff F k‖ ^ 2) := by ring
    _ = C'' ^ 2 * (UnitAddTorus.torusBracketSq k ^ s * ‖mFourierCoeff F k‖ ^ 2) := by
        rw [← UnitAddTorus.torusBracketSq_rpow_add]
        congr 3; ring

private lemma summable_of_eq_on_ne_zero {g₁ g₂ : (Fin 2 → ℤ) → ℝ}
    (h : ∀ k : Fin 2 → ℤ, k ≠ 0 → g₁ k = g₂ k) (hg₁ : Summable g₁) : Summable g₂ := by
  have hcompl : Summable (fun x : {k : Fin 2 → ℤ // k ∉ ({0} : Finset (Fin 2 → ℤ))} ↦ g₂ x.1) := by
    have h1 := (Finset.summable_compl_iff ({0} : Finset (Fin 2 → ℤ))).2 hg₁
    refine h1.congr fun x ↦ ?_
    have hx : x.1 ≠ 0 := by simpa using x.2
    exact h x.1 hx
  exact (Finset.summable_compl_iff ({0} : Finset (Fin 2 → ℤ))).1 hcompl

/-- Lemma 3.4: if $u$ solves the modewise Poincaré initial-value problem on
$\mathbb{T}^2$ with $\beta$-Diophantine square rotation number and $f \in H^s(\mathbb{T}^2)$, then
for every time $t$, $u(t) \in H^{s - 1 - \beta}(\mathbb{T}^2)$. -/
theorem memFracSobolev_of_isModewisePoincareIVP {f : UnitAddTorus (Fin 2) → ℂ} {lam β s : ℝ}
    {u : ℝ → UnitAddTorus (Fin 2) → ℂ} (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantine β (squareRotNumber lam)) (hu : IsModewisePoincareIVP f lam u)
    {F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))} (hfF : f =ᵐ[volume] F)
    (hF : UnitAddTorus.MemFracSobolev s F) (t : ℝ)
    {Ut : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))} (huUt : u t =ᵐ[volume] Ut) :
    UnitAddTorus.MemFracSobolev (s - 1 - β) Ut := by
  rw [UnitAddTorus.memFracSobolev_iff]
  refine summable_of_eq_on_ne_zero (fun k hk ↦ ?_)
    (summable_torusBracketSq_rpow_mul_norm_poincareIVPMode_sq h0 h1 hD hF t)
  have hcoeff : mFourierCoeff Ut k = poincareIVPMode (mFourierCoeff F k) lam k t := by
    rw [← mFourierCoeff_congr_ae_finTwo huUt k,
      eq_poincareIVPMode_of_isModewisePoincareIVP h0 h1 hD.irrational hu hk t,
      mFourierCoeff_congr_ae_finTwo hfF k]
  rw [hcoeff]

/-- Sharp form of Lemma 3.4: under the same hypotheses, $u(t)$ belongs to
$H^{s - \beta}(\mathbb{T}^2)$. -/
theorem memFracSobolev_sharp_of_isModewisePoincareIVP {f : UnitAddTorus (Fin 2) → ℂ} {lam β s : ℝ}
    {u : ℝ → UnitAddTorus (Fin 2) → ℂ} (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantine β (squareRotNumber lam)) (hu : IsModewisePoincareIVP f lam u)
    {F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))} (hfF : f =ᵐ[volume] F)
    (hF : UnitAddTorus.MemFracSobolev s F) (t : ℝ)
    {Ut : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))} (huUt : u t =ᵐ[volume] Ut) :
    UnitAddTorus.MemFracSobolev (s - β) Ut := by
  rw [UnitAddTorus.memFracSobolev_iff]
  refine summable_of_eq_on_ne_zero (fun k hk ↦ ?_)
    (summable_torusBracketSq_rpow_mul_norm_poincareIVPMode_sq_sharp h0 h1 hD hF t)
  have hcoeff : mFourierCoeff Ut k = poincareIVPMode (mFourierCoeff F k) lam k t := by
    rw [← mFourierCoeff_congr_ae_finTwo huUt k,
      eq_poincareIVPMode_of_isModewisePoincareIVP h0 h1 hD.irrational hu hk t,
      mFourierCoeff_congr_ae_finTwo hfF k]
  rw [hcoeff]

private def poincareIVPFracSobolev (f : UnitAddTorus (Fin 2) → ℂ) (lam t σ : ℝ) (hσ : 0 ≤ σ)
    (hsum : Summable fun k : Fin 2 → ℤ ↦
      UnitAddTorus.torusBracketSq k ^ σ *
        ‖poincareIVPMode (mFourierCoeff f k) lam k t‖ ^ 2) :
    UnitAddTorus.FracSobolev (Fin 2) σ :=
  UnitAddTorus.FracSobolev.ofCoefficientsOfNonneg hσ
    (fun k ↦ poincareIVPMode (mFourierCoeff f k) lam k t) hsum

private lemma sobolevRep_poincareIVPFracSobolev_eq (f : UnitAddTorus (Fin 2) → ℂ)
    (lam t σ : ℝ) (hσ : 0 ≤ σ)
    (hsum : Summable fun k : Fin 2 → ℤ ↦
      UnitAddTorus.torusBracketSq k ^ σ *
        ‖poincareIVPMode (mFourierCoeff f k) lam k t‖ ^ 2)
    (z : UnitAddTorus (Fin 2)) :
    UnitAddTorus.sobolevRep (poincareIVPFracSobolev f lam t σ hσ hsum).val z =
      poincareIVPSolution f lam t z := by
  rw [UnitAddTorus.sobolevRep_apply, poincareIVPSolution_apply]
  refine tsum_congr fun k ↦ ?_
  dsimp only [poincareIVPFracSobolev]
  rw [UnitAddTorus.FracSobolev.mFourierCoeff_ofCoefficientsOfNonneg]

/-- Direct `FracSobolev` construction for `poincareIVPSolution` at order `s - 1 - β` whenever
`0 ≤ s - 1 - β`: produces `U : FracSobolev (Fin 2) (s - 1 - β)` whose Fourier coefficients equal
`poincareIVPMode (mFourierCoeff F k) lam k t`. -/
theorem memFracSobolev_poincareIVPSolution {lam β s : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    {F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))}
    (hF : UnitAddTorus.MemFracSobolev s F) (hσ : 0 ≤ s - 1 - β) (t : ℝ) :
    ∃ U : UnitAddTorus.FracSobolev (Fin 2) (s - 1 - β),
      ∀ k : Fin 2 → ℤ,
        mFourierCoeff U.val k = poincareIVPMode (mFourierCoeff F k) lam k t := by
  have hsum := summable_torusBracketSq_rpow_mul_norm_poincareIVPMode_sq h0 h1 hD hF t
  refine ⟨poincareIVPFracSobolev (F : UnitAddTorus (Fin 2) → ℂ) lam t (s - 1 - β) hσ hsum,
    fun k ↦ ?_⟩
  dsimp only [poincareIVPFracSobolev]
  exact UnitAddTorus.FracSobolev.mFourierCoeff_ofCoefficientsOfNonneg hσ _ hsum k

/-- Direct `FracSobolev` realization of `poincareIVPSolution` in the supercritical regime
`1 < s - 1 - β`: produces `U : FracSobolev (Fin 2) (s - 1 - β)` agreeing almost everywhere with
`poincareIVPSolution (F : UnitAddTorus (Fin 2) → ℂ) lam t`. -/
theorem memFracSobolev_poincareIVPSolution_ae_eq {lam β s : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    {F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))}
    (hF : UnitAddTorus.MemFracSobolev s F) (hσ : 1 < s - 1 - β) (t : ℝ) :
    ∃ U : UnitAddTorus.FracSobolev (Fin 2) (s - 1 - β),
      (U.val : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume]
        poincareIVPSolution (F : UnitAddTorus (Fin 2) → ℂ) lam t := by
  have hsum := summable_torusBracketSq_rpow_mul_norm_poincareIVPMode_sq h0 h1 hD hF t
  let U :=
    poincareIVPFracSobolev (F : UnitAddTorus (Fin 2) → ℂ) lam t (s - 1 - β) (by linarith) hsum
  have hcard : (Fintype.card (Fin 2) : ℝ) / 2 < s - 1 - β := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  refine ⟨U, Filter.EventuallyEq.trans (UnitAddTorus.sobolevRep_ae_eq hcard U.mem)
    (Filter.Eventually.of_forall fun z ↦ ?_)⟩
  exact sobolevRep_poincareIVPFracSobolev_eq
    (F : UnitAddTorus (Fin 2) → ℂ) lam t (s - 1 - β) (by linarith) hsum z

/-- Sharp direct `FracSobolev` construction for `poincareIVPSolution` at order `s - β` whenever
`0 ≤ s - β`. -/
theorem memFracSobolev_sharp_poincareIVPSolution {lam β s : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    {F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))}
    (hF : UnitAddTorus.MemFracSobolev s F) (hσ : 0 ≤ s - β) (t : ℝ) :
    ∃ U : UnitAddTorus.FracSobolev (Fin 2) (s - β),
      ∀ k : Fin 2 → ℤ,
        mFourierCoeff U.val k = poincareIVPMode (mFourierCoeff F k) lam k t := by
  have hsum := summable_torusBracketSq_rpow_mul_norm_poincareIVPMode_sq_sharp h0 h1 hD hF t
  refine ⟨poincareIVPFracSobolev (F : UnitAddTorus (Fin 2) → ℂ) lam t (s - β) hσ hsum,
    fun k ↦ ?_⟩
  dsimp only [poincareIVPFracSobolev]
  exact UnitAddTorus.FracSobolev.mFourierCoeff_ofCoefficientsOfNonneg hσ _ hsum k

/-- Sharp direct `FracSobolev` realization of `poincareIVPSolution` in the supercritical regime
`1 < s - β`. -/
theorem memFracSobolev_sharp_poincareIVPSolution_ae_eq {lam β s : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    {F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))}
    (hF : UnitAddTorus.MemFracSobolev s F) (hσ : 1 < s - β) (t : ℝ) :
    ∃ U : UnitAddTorus.FracSobolev (Fin 2) (s - β),
      (U.val : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume]
        poincareIVPSolution (F : UnitAddTorus (Fin 2) → ℂ) lam t := by
  have hsum := summable_torusBracketSq_rpow_mul_norm_poincareIVPMode_sq_sharp h0 h1 hD hF t
  let U := poincareIVPFracSobolev (F : UnitAddTorus (Fin 2) → ℂ) lam t (s - β) (by linarith) hsum
  have hcard : (Fintype.card (Fin 2) : ℝ) / 2 < s - β := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  refine ⟨U, Filter.EventuallyEq.trans (UnitAddTorus.sobolevRep_ae_eq hcard U.mem)
    (Filter.Eventually.of_forall fun z ↦ ?_)⟩
  exact sobolevRep_poincareIVPFracSobolev_eq
    (F : UnitAddTorus (Fin 2) → ℂ) lam t (s - β) (by linarith) hsum z

end SobolevTransfer

/-! ### 2. Two-Dimensional Sobolev-to-$C^q$ Embedding (Proposition 2.6) -/

section SobolevToContDiff

/-- Proposition 2.6 (`\label{prop:htoc}`, repaired threshold on $\mathbb{T}^2$): if
$g \in H^\sigma(\mathbb{T}^2)$ and $q \in \mathbb{N}$ satisfies $q < \sigma - 1$, then $g$ agrees
almost everywhere with `UnitAddTorus.sobolevRep g`, whose periodic lift is $C^q(\mathbb{R}^2;
\mathbb{C})$. -/
theorem exists_contDiff_eq_ae_finTwo_of_memFracSobolev {σ : ℝ} {q : ℕ} (hq : (q : ℝ) < σ - 1)
    {g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))}
    (hg : UnitAddTorus.MemFracSobolev σ g) :
    (ContDiff ℝ q fun x : Fin 2 → ℝ ↦ UnitAddTorus.sobolevRep g fun j ↦ (x j : UnitAddCircle)) ∧
      UnitAddTorus.sobolevRep g =ᵐ[volume] g := by
  have hcard : (q : ℝ) + (Fintype.card (Fin 2) : ℝ) / 2 < σ := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hcard0 : (Fintype.card (Fin 2) : ℝ) / 2 < σ := by
    have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  exact ⟨UnitAddTorus.contDiff_sobolevRep_lift hcard hg,
    Filter.EventuallyEq.symm (UnitAddTorus.sobolevRep_ae_eq hcard0 hg)⟩

/-- Critical-borderline counterexample to Proposition 2.6: for every
$q \in \mathbb{N}$, there exists $g \in H^{1 + q}(\mathbb{T}^2)$ admitting no representative with
$C^q$ periodic lift. -/
theorem counterexample_prop_htoc_borderline (q : ℕ) :
    ∃ u : UnitAddTorus.FracSobolev (Fin 2) (1 + (q : ℝ)),
      ¬ ∃ g : UnitAddTorus (Fin 2) → ℂ,
        (ContDiff ℝ q fun x : Fin 2 → ℝ ↦ g fun j ↦ (x j : UnitAddCircle)) ∧
          u.val =ᵐ[volume] g := by
  obtain ⟨u, hu⟩ := UnitAddTorus.exists_memFracSobolev_critical_not_ae_contDiff (d := Fin 2) q
  have hdim : (Fintype.card (Fin 2) : ℝ) / 2 + (q : ℝ) = 1 + (q : ℝ) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    norm_num
  let u' : UnitAddTorus.FracSobolev (Fin 2) (1 + (q : ℝ)) := ⟨u.val, hdim ▸ u.mem⟩
  refine ⟨u', ?_⟩
  rintro ⟨g, hg_cd, hg_ae⟩
  exact hu ⟨g, hg_cd, hg_ae⟩

end SobolevToContDiff

end Papers.arxiv_2210_13384
