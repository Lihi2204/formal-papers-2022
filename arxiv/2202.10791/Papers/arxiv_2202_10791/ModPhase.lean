module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.ModPhaseNorm
public import PaperLib.MeasureTheory.Function.Lp.Dual

import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Banach Structure, Embeddings, Duality, and Density on $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$

This module constructs the Banach space $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ ($1 \le p \le
\infty$), proves its isometric identification with $\ell^p(\mathbb{Z}^n \times \mathbb{Z}^n)$,
monotone embeddings $M^p \hookrightarrow M^q$, dual identification $(M^p)' \simeq M^{p'}$ for
$1 \le p < \infty$, pairing bounds, and density of finitely supported modes
($M^1 \cap M^\infty$) in $M^p$ ($1 \le p < \infty$).

## Main declarations

* `Papers.arxiv_2202_10791.SchwartzPhaseDual.ofEllP`,
  `Papers.arxiv_2202_10791.ModPhase`: phase-space modulation space
  $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$.
* `Papers.arxiv_2202_10791.ModPhase.toEllP`: linear isometry equivalence
  $M^p(\mathbb{Z}^n \times \mathbb{T}^n) \simeq \ell^p(\mathbb{Z}^n \times \mathbb{Z}^n)$.
* `Papers.arxiv_2202_10791.ModPhase.mono`,
  `Papers.arxiv_2202_10791.ModPhase.toDualEquiv`,
  `Papers.arxiv_2202_10791.ModPhase.pairing`: inclusions, duality $(M^p)' \simeq M^{p'}$,
  and Hölder pairing bounds.
* `Papers.arxiv_2202_10791.ModPhase.exists_finset_approx`: density of finitely supported
  modes in $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ ($1 \le p < \infty$).

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Section 4 (`main.tex:316-397, 450-460, 569-592`): Banach structure, inclusions, duality,
    and approximation by $M^1 \cap M^\infty$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

private lemma one_add_l1NormReal_pos {n : ℕ} (k : Lat n) : 0 < 1 + l1NormReal k := by
  linarith [l1NormReal_nonneg k]

/-! ### 1. Banach Space $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ and Isometric Mode Model -/

private def ofEllPLinear {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : PhaseEllP n p) :
    SchwartzPhase n →ₗ[ℂ] ℂ where
  toFun G := ∑' q : Lat n × Lat n, f q * UnitAddTorus.mFourierCoeff (G q.1) q.2
  map_add' G₁ G₂ := by
    have hs1 : Summable fun q : Lat n × Lat n ↦ f q * UnitAddTorus.mFourierCoeff (G₁ q.1) q.2 :=
      (G₁.summable_mFourierCoeff.mul_left ‖f‖).of_norm_bounded fun q ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' f q) (norm_nonneg _)
    have hs2 : Summable fun q : Lat n × Lat n ↦ f q * UnitAddTorus.mFourierCoeff (G₂ q.1) q.2 :=
      (G₂.summable_mFourierCoeff.mul_left ‖f‖).of_norm_bounded fun q ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' f q) (norm_nonneg _)
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun q ↦ ?_
    have ha : (G₁ + G₂) q.1 = G₁ q.1 + G₂ q.1 := by ext w; simp [SchwartzPhase.add_apply]
    rw [ha, UnitAddTorus.mFourierCoeff_add
      ((G₁.continuous_slice q.1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((G₂.continuous_slice q.1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)), mul_add]
  map_smul' c G := by
    have hs : Summable fun q : Lat n × Lat n ↦ f q * UnitAddTorus.mFourierCoeff (G q.1) q.2 :=
      (G.summable_mFourierCoeff.mul_left ‖f‖).of_norm_bounded fun q ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' f q) (norm_nonneg _)
    rw [RingHom.id_apply, smul_eq_mul, ← hs.tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    have hscl : (c • G) q.1 = c • G q.1 := by ext w; simp [SchwartzPhase.smul_apply]
    rw [hscl, UnitAddTorus.mFourierCoeff_smul, smul_eq_mul]
    ring

/-- Tempered distribution on $\mathbb{Z}^n \times \mathbb{T}^n$ induced by an $\ell^p$ mode
sequence $f \in \ell^p(\mathbb{Z}^n \times \mathbb{Z}^n)$. -/
def SchwartzPhaseDual.ofEllP {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : PhaseEllP n p) :
    SchwartzPhaseDual n where
  toLinearMap := ofEllPLinear f
  cont := by
    let S : Finset (ℕ × ℕ) := {(n + 1, 0), (n + 1, n + 1)}
    let aFun : Lat n → ℝ := fun m ↦ ((1 + l1NormReal m) ^ (n + 1))⁻¹
    let bFun : Lat n → ℝ := fun r ↦ ((1 + ‖r‖) ^ (n + 1))⁻¹
    let w : Lat n × Lat n → ℝ := fun q ↦ aFun q.1 * bFun q.2
    have ha_sum : Summable aFun := summable_inv_one_add_l1NormReal_pow n
    have hb_sum : Summable bFun := by
      simpa [bFun] using TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin n)
    have hw_sum : Summable w := Summable.mul_of_nonneg ha_sum hb_sum
      (by intro m; dsimp only [aFun]; have := one_add_l1NormReal_pos m; positivity)
      (by intro r; dsimp only [bFun]; positivity)
    let C₀ : ℝ := ‖f‖ * (2 ^ (n + 1) * max 1 ((2 * Real.pi) ^ (n + 1))⁻¹) * ∑' q, w q
    have hC₀ : 0 ≤ C₀ := mul_nonneg (mul_nonneg (norm_nonneg f) (by positivity))
      (tsum_nonneg fun q ↦ by
        dsimp only [w, aFun, bFun]; have := one_add_l1NormReal_pos q.1; positivity)
    refine (withSeminorms_schwartzPhase n).continuous_normedSpace_rng ℂ (ofEllPLinear f)
      ⟨S, ⟨C₀, hC₀⟩, fun G ↦ ?_⟩
    let M : ℝ := S.sup (schwartzPhaseSeminormFamily n) G
    have hM0 : 0 ≤ M := apply_nonneg _ _
    have hM0' : schwartzPhaseSeminorm n (n + 1, 0) G ≤ M := by
      rw [← schwartzPhaseSeminormFamily_apply]
      exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzPhaseSeminormFamily n)
        (Finset.mem_insert_self _ _)) G
    have hM1' : schwartzPhaseSeminorm n (n + 1, n + 1) G ≤ M := by
      rw [← schwartzPhaseSeminormFamily_apply]
      exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzPhaseSeminormFamily n)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) G
    have hcoeff : ∀ q : Lat n × Lat n,
        ‖UnitAddTorus.mFourierCoeff (G q.1) q.2‖ ≤
          (2 ^ (n + 1) * max 1 ((2 * Real.pi) ^ (n + 1))⁻¹) * M * w q := fun ⟨m, r⟩ ↦ by
      have hm_pos := one_add_l1NormReal_pos m
      have hkm : ∀ x : Fin n → ℝ,
          ‖iteratedFDeriv ℝ (n + 1) (fun y ↦ G m fun i ↦ (y i : UnitAddCircle)) x‖ ≤
            M / (1 + l1NormReal m) ^ (n + 1) := fun x ↦ by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact (le_schwartzPhaseSeminorm (n + 1, n + 1) G m x).trans hM1'
      have hsup0 : ∀ z : Torus n, ‖G m z‖ ≤ M / (1 + l1NormReal m) ^ (n + 1) := fun z ↦ by
        obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
        have h0 := (le_schwartzPhaseSeminorm (n + 1, 0) G m x).trans hM0'
        simp only [norm_iteratedFDeriv_zero] at h0
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact h0
      by_cases hr : r = 0
      · subst hr
        have h0 := TauCeti.UnitAddTorus.norm_mFourierCoeff_le hsup0 0
        have hw0 : w (m, 0) = ((1 + l1NormReal m) ^ (n + 1))⁻¹ := by simp [w, aFun, bFun]
        rw [hw0, ← div_eq_mul_inv]
        calc ‖UnitAddTorus.mFourierCoeff (G m) 0‖
            ≤ M / (1 + l1NormReal m) ^ (n + 1) := h0
          _ = 1 * (M / (1 + l1NormReal m) ^ (n + 1)) := by ring
          _ ≤ (2 ^ (n + 1) * max 1 ((2 * Real.pi) ^ (n + 1))⁻¹) *
                (M / (1 + l1NormReal m) ^ (n + 1)) := by
              gcongr
              have hp2 : (1 : ℝ) ≤ 2 ^ (n + 1) :=
                one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n + 1)
              calc (1 : ℝ) ≤ 2 ^ (n + 1) * 1 := by linarith
                _ ≤ 2 ^ (n + 1) * max 1 ((2 * Real.pi) ^ (n + 1))⁻¹ := by
                    gcongr; exact le_max_left _ _
          _ = (2 ^ (n + 1) * max 1 ((2 * Real.pi) ^ (n + 1))⁻¹) * M *
                ((1 + l1NormReal m) ^ (n + 1))⁻¹ := by ring
      · have hr1 : 1 ≤ ‖r‖ := by
          have hne : ∃ i : Fin n, r i ≠ 0 := by
            by_contra h; push Not at h; exact hr (funext h)
          obtain ⟨i, hi⟩ := hne
          have h1 : (1 : ℝ) ≤ |(r i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
          exact h1.trans ((Int.norm_eq_abs _).symm ▸ norm_le_pi_norm r i)
        have hrpos : 0 < ‖r‖ := by linarith
        have hdecay := TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le
          ((G.contDiff m).of_le (mod_cast le_top)) hkm r
        have h1r : (2 ^ (n + 1) * ‖r‖ ^ (n + 1))⁻¹ ≤ ((1 + ‖r‖) ^ (n + 1))⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
        have hpi : (2 * Real.pi * ‖r‖) ^ (n + 1) = (2 * Real.pi) ^ (n + 1) * ‖r‖ ^ (n + 1) := by
          rw [mul_pow]
        calc ‖UnitAddTorus.mFourierCoeff (G m) r‖
            = ((2 * Real.pi * ‖r‖) ^ (n + 1) * ‖UnitAddTorus.mFourierCoeff (G m) r‖) *
                ((2 * Real.pi) ^ (n + 1))⁻¹ * (‖r‖ ^ (n + 1))⁻¹ := by
              rw [hpi]; field_simp [Real.pi_pos.ne', hrpos.ne']
          _ ≤ (M / (1 + l1NormReal m) ^ (n + 1)) * ((2 * Real.pi) ^ (n + 1))⁻¹ *
                (‖r‖ ^ (n + 1))⁻¹ := by
              gcongr
          _ = (2 ^ (n + 1) * ((2 * Real.pi) ^ (n + 1))⁻¹) * M *
                ((1 + l1NormReal m) ^ (n + 1))⁻¹ * (2 ^ (n + 1) * ‖r‖ ^ (n + 1))⁻¹ := by
              field_simp
          _ ≤ (2 ^ (n + 1) * max 1 ((2 * Real.pi) ^ (n + 1))⁻¹) * M *
                ((1 + l1NormReal m) ^ (n + 1))⁻¹ * ((1 + ‖r‖) ^ (n + 1))⁻¹ := by
              gcongr; exact le_max_right _ _
          _ = (2 ^ (n + 1) * max 1 ((2 * Real.pi) ^ (n + 1))⁻¹) * M * w (m, r) := by
              simp only [w, aFun, bFun]; ring
    have hs : Summable fun q : Lat n × Lat n ↦ ‖f q * UnitAddTorus.mFourierCoeff (G q.1) q.2‖ :=
      (G.summable_mFourierCoeff.mul_left ‖f‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' f q) (norm_nonneg _)
    calc ‖ofEllPLinear f G‖
        ≤ ∑' q : Lat n × Lat n, ‖f q * UnitAddTorus.mFourierCoeff (G q.1) q.2‖ :=
          norm_tsum_le_tsum_norm hs
      _ ≤ ∑' q : Lat n × Lat n,
            (‖f‖ * ((2 ^ (n + 1) * max 1 ((2 * Real.pi) ^ (n + 1))⁻¹) * M)) * w q := by
          refine Summable.tsum_le_tsum (fun q ↦ ?_) hs (hw_sum.mul_left _)
          rw [norm_mul]
          calc ‖f q‖ * ‖UnitAddTorus.mFourierCoeff (G q.1) q.2‖
              ≤ ‖f‖ * ((2 ^ (n + 1) * max 1 ((2 * Real.pi) ^ (n + 1))⁻¹) * M * w q) :=
                mul_le_mul (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' f q)
                  (hcoeff q) (norm_nonneg _) (by positivity)
            _ = _ := by ring
      _ = C₀ * M := by rw [tsum_mul_left]; simp only [C₀]; ring

@[simp]
theorem SchwartzPhaseDual.ofEllP_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : PhaseEllP n p)
    (G : SchwartzPhase n) :
    SchwartzPhaseDual.ofEllP f G =
      ∑' q : Lat n × Lat n, f q * UnitAddTorus.mFourierCoeff (G q.1) q.2 := by
  rw [SchwartzPhaseDual.ofEllP]
  rfl

/-- The phase-space modulation space $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$
($1 \le p \le \infty$). -/
structure ModPhase (n : ℕ) (p : ℝ≥0∞) where
  /-- Underlying tempered phase-space distribution in $\mathcal{S}'(\mathbb{Z}^n \times
  \mathbb{T}^n)$. -/
  toDual : SchwartzPhaseDual n
  memLp' : modPhaseMem (stdPhaseWindow n) p toDual

@[ext]
theorem ModPhase.ext {n : ℕ} {p : ℝ≥0∞} {ς₁ ς₂ : ModPhase n p}
    (h : ς₁.toDual = ς₂.toDual) : ς₁ = ς₂ := by
  cases ς₁; cases ς₂; simp only [ModPhase.mk.injEq]; exact h

instance instZero_modPhase (n : ℕ) (p : ℝ≥0∞) : Zero (ModPhase n p) where
  zero := ⟨0, by rw [modPhaseMem_def, show stftPhaseDual (stdPhaseWindow n) 0 = 0 from by
    ext Z; simp [stftPhaseDual_def]]; exact MemLp.zero⟩

instance instAdd_modPhase (n : ℕ) (p : ℝ≥0∞) : Add (ModPhase n p) where
  add ς₁ ς₂ := ⟨ς₁.toDual + ς₂.toDual, by
    rw [modPhaseMem_def, show stftPhaseDual (stdPhaseWindow n) (ς₁.toDual + ς₂.toDual) =
      stftPhaseDual (stdPhaseWindow n) ς₁.toDual + stftPhaseDual (stdPhaseWindow n) ς₂.toDual from
      by ext Z; simp [stftPhaseDual_def]]
    exact ((modPhaseMem_def _ _ _).mp ς₁.memLp').add ((modPhaseMem_def _ _ _).mp ς₂.memLp')⟩

instance instNeg_modPhase (n : ℕ) (p : ℝ≥0∞) : Neg (ModPhase n p) where
  neg ς := ⟨-ς.toDual, by
    rw [modPhaseMem_def, show stftPhaseDual (stdPhaseWindow n) (-ς.toDual) =
      -stftPhaseDual (stdPhaseWindow n) ς.toDual from by ext Z; simp [stftPhaseDual_def]]
    exact ((modPhaseMem_def _ _ _).mp ς.memLp').neg⟩

instance instSub_modPhase (n : ℕ) (p : ℝ≥0∞) : Sub (ModPhase n p) where
  sub ς₁ ς₂ := ⟨ς₁.toDual - ς₂.toDual, by
    rw [modPhaseMem_def, show stftPhaseDual (stdPhaseWindow n) (ς₁.toDual - ς₂.toDual) =
      stftPhaseDual (stdPhaseWindow n) ς₁.toDual - stftPhaseDual (stdPhaseWindow n) ς₂.toDual from
      by ext Z; simp [stftPhaseDual_def]]
    exact ((modPhaseMem_def _ _ _).mp ς₁.memLp').sub ((modPhaseMem_def _ _ _).mp ς₂.memLp')⟩

instance instSMul_modPhase (n : ℕ) (p : ℝ≥0∞) : SMul ℂ (ModPhase n p) where
  smul c ς := ⟨c • ς.toDual, by
    rw [modPhaseMem_def, show stftPhaseDual (stdPhaseWindow n) (c • ς.toDual) =
      c • stftPhaseDual (stdPhaseWindow n) ς.toDual from by ext Z; simp [stftPhaseDual_def]]
    exact ((modPhaseMem_def _ _ _).mp ς.memLp').const_smul c⟩

@[simp]
theorem ModPhase.toDual_zero (n : ℕ) (p : ℝ≥0∞) : (0 : ModPhase n p).toDual = 0 := rfl

@[simp]
theorem ModPhase.toDual_add {n : ℕ} {p : ℝ≥0∞} (ς₁ ς₂ : ModPhase n p) :
    (ς₁ + ς₂).toDual = ς₁.toDual + ς₂.toDual := rfl

@[simp]
theorem ModPhase.toDual_neg {n : ℕ} {p : ℝ≥0∞} (ς : ModPhase n p) :
    (-ς).toDual = -ς.toDual := rfl

@[simp]
theorem ModPhase.toDual_sub {n : ℕ} {p : ℝ≥0∞} (ς₁ ς₂ : ModPhase n p) :
    (ς₁ - ς₂).toDual = ς₁.toDual - ς₂.toDual := rfl

@[simp]
theorem ModPhase.toDual_smul {n : ℕ} {p : ℝ≥0∞} (c : ℂ) (ς : ModPhase n p) :
    (c • ς).toDual = c • ς.toDual := rfl

instance instAddCommGroup_modPhase (n : ℕ) (p : ℝ≥0∞) : AddCommGroup (ModPhase n p) where
  add_assoc a b c := by apply ModPhase.ext; exact add_assoc _ _ _
  zero_add a := by apply ModPhase.ext; exact zero_add _
  add_zero a := by apply ModPhase.ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply ModPhase.ext; exact neg_add_cancel _
  add_comm a b := by apply ModPhase.ext; exact add_comm _ _
  sub_eq_add_neg a b := by apply ModPhase.ext; exact sub_eq_add_neg _ _

instance instModule_modPhase (n : ℕ) (p : ℝ≥0∞) : Module ℂ (ModPhase n p) where
  one_smul a := by apply ModPhase.ext; exact one_smul _ _
  mul_smul c d a := by apply ModPhase.ext; exact mul_smul _ _ _
  smul_zero c := by apply ModPhase.ext; exact smul_zero _
  smul_add c a b := by apply ModPhase.ext; exact smul_add _ _ _
  add_smul c d a := by apply ModPhase.ext; exact add_smul _ _ _
  zero_smul a := by apply ModPhase.ext; exact zero_smul _ _

private def modPhaseToEllPFun {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p) :
    PhaseEllP n p :=
  ⟨fun q ↦ ς.toDual (SchwartzPhase.single q.1 q.2), by
    have hmem := ς.memLp'
    rw [modPhaseMem_def, MemLp, ← modPhaseENorm_def,
      modPhaseENorm_stdPhaseWindow Fact.out ς.toDual] at hmem
    exact (memLp_count_iff_memℓp (fun q : Lat n × Lat n ↦ ς.toDual (SchwartzPhase.single q.1 q.2))
      Fact.out).mp hmem⟩

private def modPhaseOfEllPFun {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : PhaseEllP n p) :
    ModPhase n p :=
  ⟨SchwartzPhaseDual.ofEllP f, by
    rw [modPhaseMem_def, MemLp, ← modPhaseENorm_def, modPhaseENorm_stdPhaseWindow Fact.out]
    have heq : (fun q : Lat n × Lat n ↦
        SchwartzPhaseDual.ofEllP f (SchwartzPhase.single q.1 q.2)) = ⇑f := by
      funext ⟨k₀, r₀⟩
      rw [SchwartzPhaseDual.ofEllP_apply, tsum_eq_single (k₀, r₀)]
      · have hs : SchwartzPhase.single k₀ r₀ k₀ = UnitAddTorus.mFourier r₀ := by
          ext w; simp [SchwartzPhase.single_apply]
        rw [hs, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
        simp
      · rintro ⟨m, r⟩ hmr
        by_cases hkm : m = k₀
        · have hrq : r ≠ r₀ := fun h ↦ hmr (by rw [hkm, h])
          have hs : SchwartzPhase.single k₀ r₀ m = UnitAddTorus.mFourier r₀ := by
            ext w; simp [SchwartzPhase.single_apply, hkm]
          rw [hs, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_of_ne hrq, mul_zero]
        · have hs : SchwartzPhase.single k₀ r₀ m = 0 := by
            ext w; simp [SchwartzPhase.single_apply, hkm]
          rw [hs, show (0 : Torus n → ℂ) = (0 : ℂ) • (0 : Torus n → ℂ) from by simp,
            UnitAddTorus.mFourierCoeff_smul]
          simp
    rw [heq, eLpNorm_count_eq_ofReal_norm f]
    exact ENNReal.ofReal_lt_top⟩

private def modPhaseEllPLinearEquiv (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ModPhase n p ≃ₗ[ℂ] PhaseEllP n p where
  toFun := modPhaseToEllPFun
  invFun := modPhaseOfEllPFun
  map_add' _ _ := by ext q; rfl
  map_smul' _ _ := by ext q; rfl
  left_inv ς := by
    apply ModPhase.ext
    apply ContinuousLinearMap.ext
    intro G
    change (modPhaseOfEllPFun (modPhaseToEllPFun ς)).toDual G = ς.toDual G
    dsimp only [modPhaseOfEllPFun]
    rw [SchwartzPhaseDual.ofEllP_apply]
    have hsum := SchwartzPhase.eq_tsum_single ς.toDual G
    rw [← hsum.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    simp [modPhaseToEllPFun, mul_comm]
  right_inv f := by
    ext ⟨k₀, r₀⟩
    simp only [modPhaseToEllPFun, modPhaseOfEllPFun, SchwartzPhaseDual.ofEllP_apply]
    rw [tsum_eq_single (k₀, r₀)]
    · have hs : SchwartzPhase.single k₀ r₀ k₀ = UnitAddTorus.mFourier r₀ := by
        ext w; simp [SchwartzPhase.single_apply]
      rw [hs, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
      simp
    · rintro ⟨m, r⟩ hmr
      by_cases hkm : m = k₀
      · have hrq : r ≠ r₀ := fun h ↦ hmr (by rw [hkm, h])
        have hs : SchwartzPhase.single k₀ r₀ m = UnitAddTorus.mFourier r₀ := by
          ext w; simp [SchwartzPhase.single_apply, hkm]
        rw [hs, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_of_ne hrq, mul_zero]
      · have hs : SchwartzPhase.single k₀ r₀ m = 0 := by
          ext w; simp [SchwartzPhase.single_apply, hkm]
        rw [hs, show (0 : Torus n → ℂ) = (0 : ℂ) • (0 : Torus n → ℂ) from by simp,
          UnitAddTorus.mFourierCoeff_smul]
        simp

instance instNorm_modPhase (n : ℕ) (p : ℝ≥0∞) : Norm (ModPhase n p) where
  norm ς := modPhaseNorm (stdPhaseWindow n) p ς.toDual

private lemma modPhaseNorm_eq_ellP {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p) :
    ‖ς‖ = ‖modPhaseEllPLinearEquiv n p ς‖ := by
  change modPhaseNorm (stdPhaseWindow n) p ς.toDual = _
  rw [modPhaseNorm_def, modPhaseENorm_stdPhaseWindow Fact.out ς.toDual]
  change (eLpNorm (⇑(modPhaseEllPLinearEquiv n p ς)) p Measure.count).toReal = _
  rw [eLpNorm_count_eq_ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]

theorem ModPhase.normedSpaceCore (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedSpace.Core ℂ (ModPhase n p) :=
  { norm_nonneg := fun ς ↦ by rw [modPhaseNorm_eq_ellP]; exact norm_nonneg _
    norm_eq_zero_iff := fun ς ↦ by
      rw [modPhaseNorm_eq_ellP, norm_eq_zero, (modPhaseEllPLinearEquiv n p).map_eq_zero_iff]
    norm_smul := fun c ς ↦ by
      rw [modPhaseNorm_eq_ellP, map_smul, norm_smul, ← modPhaseNorm_eq_ellP]
    norm_triangle := fun ς₁ ς₂ ↦ by
      rw [modPhaseNorm_eq_ellP, modPhaseNorm_eq_ellP, modPhaseNorm_eq_ellP, map_add]
      exact norm_add_le _ _ }

instance instNormedAddCommGroup_modPhase (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedAddCommGroup (ModPhase n p) :=
  NormedAddCommGroup.ofCore (ModPhase.normedSpaceCore n p)

instance instNormedSpace_modPhase (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedSpace ℂ (ModPhase n p) :=
  NormedSpace.ofCore (ModPhase.normedSpaceCore n p)

@[simp]
theorem ModPhase.norm_def {n : ℕ} {p : ℝ≥0∞} (ς : ModPhase n p) :
    ‖ς‖ = modPhaseNorm (stdPhaseWindow n) p ς.toDual := rfl

/-- Canonical linear isometric isomorphism
$M^p(\mathbb{Z}^n \times \mathbb{T}^n) \simeq \ell^p(\mathbb{Z}^n \times \mathbb{Z}^n)$ for
$1 \le p \le \infty$. -/
def ModPhase.toEllP (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ModPhase n p ≃ₗᵢ[ℂ] PhaseEllP n p where
  __ := modPhaseEllPLinearEquiv n p
  norm_map' ς := (modPhaseNorm_eq_ellP ς).symm

@[simp]
theorem ModPhase.toEllP_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p)
    (q : Lat n × Lat n) :
    ModPhase.toEllP n p ς q = ς.toDual (SchwartzPhase.single q.1 q.2) := by
  rw [ModPhase.toEllP]
  rfl

theorem ModPhase.toEllP_symm_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : PhaseEllP n p)
    (q : Lat n × Lat n) :
    ModPhase.toEllP n p ((ModPhase.toEllP n p).symm f) q = f q := by
  simp

@[simp]
theorem ModPhase.toEllP_symm_toDual {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : PhaseEllP n p) :
    ((ModPhase.toEllP n p).symm f).toDual = SchwartzPhaseDual.ofEllP f := by
  rw [ModPhase.toEllP]
  rfl

instance instCompleteSpace_modPhase (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (ModPhase n p) :=
  (ModPhase.toEllP n p).toIsometryEquiv.completeSpace

/-! ### 2. Monotone Embeddings, Duality, and Density -/

private lemma norm_phaseLp_le_of_le {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 ≤ p) (hpq : p ≤ q) (f : PhaseEllP n p) :
    ‖(⟨⇑f, (lp.memℓp f).of_exponent_ge hpq⟩ : PhaseEllP n q)‖ ≤ ‖f‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  rcases eq_or_ne f 0 with rfl | hf_ne
  · have hg0 :
        (⟨⇑(0 : PhaseEllP n p), (lp.memℓp (0 : PhaseEllP n p)).of_exponent_ge hpq⟩ :
          PhaseEllP n q) = 0 := by ext k; rfl
    rw [hg0, norm_zero, norm_zero]
  have hf_pos : 0 < ‖f‖ :=
    lt_of_le_of_ne (norm_nonneg f) (fun h ↦ hf_ne (norm_eq_zero.mp h.symm))
  have hpt : ∀ k : Lat n × Lat n, ‖f k‖ ≤ ‖f‖ := lp.norm_apply_le_norm hp0 f
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [lp.norm_eq_ciSup]; exact ciSup_le fun k ↦ hpt k
  have hp_top : p ≠ ∞ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hq_top)).ne
  have hq1 : 1 ≤ q := hp1.trans hpq
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpqr : p.toReal ≤ q.toReal := (ENNReal.toReal_le_toReal hp_top hq_top).mpr hpq
  rw [lp.norm_eq_tsum_rpow hqr]
  have hsum_q : Summable fun k : Lat n × Lat n ↦ ‖f k‖ ^ q.toReal :=
    ((lp.memℓp f).of_exponent_ge hpq).summable hqr
  have hsum_p : Summable fun k : Lat n × Lat n ↦ ‖f k‖ ^ p.toReal := (lp.memℓp f).summable hpr
  have hle_sum : ∑' k, ‖f k‖ ^ q.toReal ≤ ‖f‖ ^ (q.toReal - p.toReal) * ‖f‖ ^ p.toReal := by
    calc ∑' k, ‖f k‖ ^ q.toReal
        ≤ ∑' k, ‖f‖ ^ (q.toReal - p.toReal) * ‖f k‖ ^ p.toReal := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_q (hsum_p.mul_left _)
          have hdiv : ‖f k‖ / ‖f‖ ≤ 1 := (div_le_one hf_pos).mpr (hpt k)
          have hrpow : (‖f k‖ / ‖f‖) ^ q.toReal ≤ (‖f k‖ / ‖f‖) ^ p.toReal :=
            Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (norm_nonneg _) hf_pos.le) hdiv hpr.le
              hpqr
          rw [Real.div_rpow (norm_nonneg _) hf_pos.le,
            Real.div_rpow (norm_nonneg _) hf_pos.le,
            div_le_div_iff₀ (by positivity) (by positivity)] at hrpow
          have hsub : ‖f‖ ^ q.toReal = ‖f‖ ^ (q.toReal - p.toReal) * ‖f‖ ^ p.toReal := by
            rw [← Real.rpow_add hf_pos, sub_add_cancel]
          rw [hsub, mul_comm (‖f k‖ ^ p.toReal)] at hrpow
          rw [mul_right_comm (‖f‖ ^ (q.toReal - p.toReal)) (‖f‖ ^ p.toReal)] at hrpow
          exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hf_pos p.toReal)).mp hrpow
      _ = ‖f‖ ^ (q.toReal - p.toReal) * ∑' k, ‖f k‖ ^ p.toReal := tsum_mul_left
      _ = ‖f‖ ^ (q.toReal - p.toReal) * ‖f‖ ^ p.toReal := by
          congr 1
          have hp := congrArg (· ^ p.toReal) (lp.norm_eq_tsum_rpow hpr f)
          rw [one_div, Real.rpow_inv_rpow (tsum_nonneg fun _ ↦ by positivity) hpr.ne'] at hp
          exact hp.symm
  have hprod : ‖f‖ ^ (q.toReal - p.toReal) * ‖f‖ ^ p.toReal = ‖f‖ ^ q.toReal := by
    rw [← Real.rpow_add hf_pos, sub_add_cancel]
  rw [hprod] at hle_sum
  calc (∑' k, ‖f k‖ ^ q.toReal) ^ (1 / q.toReal)
      ≤ (‖f‖ ^ q.toReal) ^ (1 / q.toReal) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hle_sum (by positivity)
    _ = ‖f‖ := by rw [← Real.rpow_mul hf_pos.le, mul_one_div_cancel hqr.ne', Real.rpow_one]

/-- Monotone continuous inclusion $M^p(\mathbb{Z}^n \times \mathbb{T}^n) \hookrightarrow
M^q(\mathbb{Z}^n \times \mathbb{T}^n)$ for $1 \le p \le q \le \infty$. -/
def ModPhase.mono {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ModPhase n p →L[ℂ] ModPhase n q :=
  LinearMap.mkContinuous
    { toFun := fun ς ↦ (ModPhase.toEllP n q).symm
        ⟨⇑(ModPhase.toEllP n p ς), (lp.memℓp (ModPhase.toEllP n p ς)).of_exponent_ge hpq⟩
      map_add' := fun _ _ ↦ by
        apply (ModPhase.toEllP n q).injective; ext k; simp [LinearIsometryEquiv.apply_symm_apply]
      map_smul' := fun _ _ ↦ by
        apply (ModPhase.toEllP n q).injective; ext k; simp [LinearIsometryEquiv.apply_symm_apply] }
    1 fun ς ↦ by
      rw [one_mul]
      change ‖(ModPhase.toEllP n q).symm
        ⟨⇑(ModPhase.toEllP n p ς), (lp.memℓp (ModPhase.toEllP n p ς)).of_exponent_ge hpq⟩‖ ≤ ‖ς‖
      rw [(ModPhase.toEllP n q).symm.norm_map, ← (ModPhase.toEllP n p).norm_map ς]
      exact norm_phaseLp_le_of_le Fact.out hpq (ModPhase.toEllP n p ς)

theorem ModPhase.mono_toEllP {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (ς : ModPhase n p) (k : Lat n × Lat n) :
    ModPhase.toEllP n q (ModPhase.mono hpq ς) k = ModPhase.toEllP n p ς k := by
  rw [ModPhase.mono, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem ModPhase.mono_toDual {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (ς : ModPhase n p) : (ModPhase.mono hpq ς).toDual = ς.toDual := by
  have h1 : (ModPhase.mono hpq ς).toDual = SchwartzPhaseDual.ofEllP
      ⟨⇑(ModPhase.toEllP n p ς), (lp.memℓp (ModPhase.toEllP n p ς)).of_exponent_ge hpq⟩ := by
    rw [ModPhase.mono, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact ModPhase.toEllP_symm_toDual _
  have h2 : ς.toDual = SchwartzPhaseDual.ofEllP (ModPhase.toEllP n p ς) :=
    (congrArg ModPhase.toDual ((ModPhase.toEllP n p).symm_apply_apply ς)).symm.trans
      (ModPhase.toEllP_symm_toDual _)
  rw [h1, h2]
  ext G
  rw [SchwartzPhaseDual.ofEllP_apply, SchwartzPhaseDual.ofEllP_apply]

theorem ModPhase.norm_mono_le {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (ς : ModPhase n p) : ‖ModPhase.mono hpq ς‖ ≤ ‖ς‖ := by
  have hop : ‖ModPhase.mono (n := n) hpq‖ ≤ 1 := by
    rw [ModPhase.mono]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖ModPhase.mono hpq ς‖ ≤ ‖ModPhase.mono (n := n) hpq‖ * ‖ς‖ :=
        (ModPhase.mono (n := n) hpq).le_opNorm ς
    _ ≤ 1 * ‖ς‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg ς)
    _ = ‖ς‖ := one_mul _

/-- Canonical linear isometry equivalence $\ell^p(\mathbb{Z}^n \times \mathbb{Z}^n) \simeq
L^p(\mathbb{Z}^n \times \mathbb{Z}^n, \mathrm{count})$. -/
def phaseEllPEquivLpCount (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PhaseEllP n p ≃ₗᵢ[ℂ] Lp ℂ p (Measure.count : Measure (Lat n × Lat n)) where
  toFun f := ((memLp_count_iff_memℓp (⇑f) Fact.out).mpr (lp.memℓp f)).toLp (⇑f)
  invFun u := ⟨⇑u, (memLp_count_iff_memℓp (⇑u) Fact.out).mp (Lp.memLp u)⟩
  map_add' f₁ f₂ := by
    apply Lp.ext
    have ha := ((memLp_count_iff_memℓp (⇑(f₁ + f₂)) Fact.out).mpr (lp.memℓp (f₁ + f₂))).coeFn_toLp
    have h1 := ((memLp_count_iff_memℓp (⇑f₁) Fact.out).mpr (lp.memℓp f₁)).coeFn_toLp
    have h2 := ((memLp_count_iff_memℓp (⇑f₂) Fact.out).mpr (lp.memℓp f₂)).coeFn_toLp
    let u₁ := ((memLp_count_iff_memℓp (⇑f₁) Fact.out).mpr (lp.memℓp f₁)).toLp (⇑f₁)
    let u₂ := ((memLp_count_iff_memℓp (⇑f₂) Fact.out).mpr (lp.memℓp f₂)).toLp (⇑f₂)
    filter_upwards [ha, h1, h2, Lp.coeFn_add u₁ u₂] with k hka hk1 hk2 hkadd
    calc (MemLp.toLp (⇑(f₁ + f₂)) _ : Lat n × Lat n → ℂ) k = (f₁ + f₂) k := hka
      _ = f₁ k + f₂ k := by simp
      _ = (u₁ : Lat n × Lat n → ℂ) k + (u₂ : Lat n × Lat n → ℂ) k := by rw [← hk1, ← hk2]
      _ = ((u₁ + u₂ : Lp ℂ p Measure.count) : Lat n × Lat n → ℂ) k := hkadd.symm
  map_smul' c f := by
    apply Lp.ext
    have hs := ((memLp_count_iff_memℓp (⇑(c • f)) Fact.out).mpr (lp.memℓp (c • f))).coeFn_toLp
    have h1 := ((memLp_count_iff_memℓp (⇑f) Fact.out).mpr (lp.memℓp f)).coeFn_toLp
    let u := ((memLp_count_iff_memℓp (⇑f) Fact.out).mpr (lp.memℓp f)).toLp (⇑f)
    filter_upwards [hs, h1, Lp.coeFn_smul c u] with k hks hk1 hksmul
    calc (MemLp.toLp (⇑(c • f)) _ : Lat n × Lat n → ℂ) k = (c • f) k := hks
      _ = c * f k := by simp
      _ = c * (u : Lat n × Lat n → ℂ) k := by rw [← hk1]
      _ = ((c • u : Lp ℂ p Measure.count) : Lat n × Lat n → ℂ) k := by rw [hksmul]; rfl
  left_inv f := by
    ext k
    exact (Measure.ae_count_iff.mp
      ((memLp_count_iff_memℓp (⇑f) Fact.out).mpr (lp.memℓp f)).coeFn_toLp) k
  right_inv u := by
    apply Lp.ext
    filter_upwards [((memLp_count_iff_memℓp (⇑u) Fact.out).mpr
      ((memLp_count_iff_memℓp (⇑u) Fact.out).mp (Lp.memLp u))).coeFn_toLp] with k hk
    exact hk
  norm_map' f := by
    have hmem := (memLp_count_iff_memℓp (⇑f) Fact.out).mpr (lp.memℓp f)
    change ‖hmem.toLp (⇑f)‖ = ‖f‖
    rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp, eLpNorm_count_eq_ofReal_norm f,
      ENNReal.toReal_ofReal (norm_nonneg f)]

@[simp]
theorem phaseEllPEquivLpCount_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : PhaseEllP n p)
    (k : Lat n × Lat n) :
    (phaseEllPEquivLpCount n p f : Lat n × Lat n → ℂ) k = f k :=
  (Measure.ae_count_iff.mp
    ((memLp_count_iff_memℓp (⇑f) Fact.out).mpr (lp.memℓp f)).coeFn_toLp) k

private def strongDualCongrPhase {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) :
    StrongDual ℂ E ≃ₗᵢ[ℂ] StrongDual ℂ F where
  toFun φ := φ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  invFun ψ := ψ.comp e.toLinearIsometry.toContinuousLinearMap
  map_add' φ₁ φ₂ := by ext x; simp
  map_smul' c φ := by ext x; simp
  left_inv φ := by ext x; simp
  right_inv ψ := by ext y; simp
  norm_map' φ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have h := φ.le_opNorm (e.symm y)
      simpa [e.symm.norm_map y] using h
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have h := (φ.comp e.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm (e x)
      simpa [e.norm_map x] using h

/-- Duality $(M^p(\mathbb{Z}^n \times \mathbb{T}^n))' \simeq
M^{p'}(\mathbb{Z}^n \times \mathbb{T}^n)$ for $1 \le p < \infty$. -/
def ModPhase.toDualEquiv (n : ℕ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp_top : p ≠ ∞) :
    ModPhase n q ≃ₗᵢ[ℂ] StrongDual ℂ (ModPhase n p) :=
  have : q.HolderConjugate p := hpq.symm
  ((ModPhase.toEllP n q).trans (phaseEllPEquivLpCount n q)).trans
    ((MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ
      (Measure.count : Measure (Lat n × Lat n)) q p hp_top).trans
        (strongDualCongrPhase ((ModPhase.toEllP n p).trans (phaseEllPEquivLpCount n p)).symm))

@[simp]
theorem ModPhase.toDualEquiv_apply {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp_top : p ≠ ∞) (η : ModPhase n q) (ς : ModPhase n p) :
    ModPhase.toDualEquiv n hp_top η ς =
      ∑' k : Lat n × Lat n, ModPhase.toEllP n q η k * ModPhase.toEllP n p ς k := by
  have : q.HolderConjugate p := hpq.symm
  rw [ModPhase.toDualEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply]
  change (MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ
      (Measure.count : Measure (Lat n × Lat n)) q p hp_top
      (phaseEllPEquivLpCount n q (ModPhase.toEllP n q η))).comp _ ς = _
  rw [ContinuousLinearMap.comp_apply]
  change MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ
      (Measure.count : Measure (Lat n × Lat n)) q p hp_top
      (phaseEllPEquivLpCount n q (ModPhase.toEllP n q η)) _ = _
  simp only [LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply]
  rw [MeasureTheory.Lp.dualEquivOfHolderConjugate_apply]
  have hint : Integrable (fun k : Lat n × Lat n ↦
      (phaseEllPEquivLpCount n q (ModPhase.toEllP n q η) : Lat n × Lat n → ℂ) k *
        (phaseEllPEquivLpCount n p (ModPhase.toEllP n p ς) : Lat n × Lat n → ℂ) k)
      (Measure.count : Measure (Lat n × Lat n)) :=
    MeasureTheory.MemLp.integrable_mul (Lp.memLp _) (Lp.memLp _)
  rw [integral_countable hint]
  refine tsum_congr fun k ↦ ?_
  rw [MeasureTheory.count_real_singleton k, one_smul, phaseEllPEquivLpCount_apply,
    phaseEllPEquivLpCount_apply]

/-- Canonical sesquilinear $M^p$–$M^{p'}$ duality pairing on
$\mathbb{Z}^n \times \mathbb{T}^n$. -/
def ModPhase.pairing {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (ς : ModPhase n p) (η : ModPhase n q) : ℂ :=
  ∑' k : Lat n × Lat n, ModPhase.toEllP n p ς k * conj (ModPhase.toEllP n q η k)

theorem ModPhase.pairing_def {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (ς : ModPhase n p) (η : ModPhase n q) :
    ModPhase.pairing ς η =
      ∑' k : Lat n × Lat n, ModPhase.toEllP n p ς k * conj (ModPhase.toEllP n q η k) := by
  rw [ModPhase.pairing]

theorem ModPhase.norm_pairing_le {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (ς : ModPhase n p) (η : ModPhase n q) :
    ‖ModPhase.pairing ς η‖ ≤ ‖ς‖ * ‖η‖ := by
  let hConjMem : Memℓp (fun k : Lat n × Lat n ↦ conj (ModPhase.toEllP n q η k)) q := by
    have hmem := lp.memℓp (ModPhase.toEllP n q η)
    obtain rfl | rfl | hq := q.trichotomy
    · exact False.elim (not_lt.mpr (Fact.out : 1 ≤ (0 : ℝ≥0∞)) zero_lt_one)
    · refine memℓp_infty ?_
      obtain ⟨C, hC⟩ := hmem.bddAbove
      exact ⟨C, by rintro _ ⟨k, rfl⟩; simpa using hC ⟨k, rfl⟩⟩
    · refine memℓp_gen ?_
      simpa using hmem.summable hq
  let ηbar : PhaseEllP n q := ⟨fun k ↦ conj (ModPhase.toEllP n q η k), hConjMem⟩
  have hηbar_norm : ‖ηbar‖ = ‖η‖ := by
    rw [← (ModPhase.toEllP n q).norm_map η]
    have h1 : 1 ≤ q := Fact.out
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le h1).ne'
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
      congr 1; ext k; simp [ηbar]
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      rw [lp.norm_eq_tsum_rpow hqr, lp.norm_eq_tsum_rpow hqr]
      rw [show (∑' k : Lat n × Lat n, ‖ηbar k‖ ^ q.toReal) =
        ∑' k : Lat n × Lat n, ‖ModPhase.toEllP n q η k‖ ^ q.toReal from
        tsum_congr fun k ↦ by simp [ηbar]]
  let u := phaseEllPEquivLpCount n p (ModPhase.toEllP n p ς)
  let v := phaseEllPEquivLpCount n q ηbar
  have hint : Integrable (fun k : Lat n × Lat n ↦ (u : Lat n × Lat n → ℂ) k *
      (v : Lat n × Lat n → ℂ) k) (Measure.count : Measure (Lat n × Lat n)) :=
    MeasureTheory.MemLp.integrable_mul (Lp.memLp u) (Lp.memLp v)
  have hpair : ModPhase.pairing ς η = MeasureTheory.Lp.toDual ℂ Measure.count p q u v := by
    rw [MeasureTheory.Lp.toDual_apply, integral_countable hint, ModPhase.pairing_def]
    refine tsum_congr fun k ↦ ?_
    rw [MeasureTheory.count_real_singleton k, one_smul, phaseEllPEquivLpCount_apply,
      phaseEllPEquivLpCount_apply]
  rw [hpair]
  calc ‖MeasureTheory.Lp.toDual ℂ (Measure.count : Measure (Lat n × Lat n)) p q u v‖
      ≤ ‖MeasureTheory.Lp.toDual ℂ (Measure.count : Measure (Lat n × Lat n)) p q u‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖u‖ * ‖v‖ := by rw [(MeasureTheory.Lp.toDual ℂ _ p q).norm_map]
    _ = ‖ς‖ * ‖η‖ := by
        rw [(phaseEllPEquivLpCount n p).norm_map, (ModPhase.toEllP n p).norm_map,
          (phaseEllPEquivLpCount n q).norm_map, hηbar_norm]

/-- Density of finitely supported mode sequences (hence $M^1 \cap M^\infty$) in
$M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ for $1 \le p < \infty$. -/
theorem ModPhase.exists_finset_approx {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (ς : ModPhase n p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (Lat n × Lat n)) (η : ModPhase n 1),
      (∀ q ∉ s, ModPhase.toEllP n 1 η q = 0) ∧
      ‖ς - ModPhase.mono Fact.out η‖ < ε := by
  classical
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let f := ModPhase.toEllP n p ς
  have hs : Summable fun q : Lat n × Lat n ↦ ‖f q‖ ^ p.toReal := (lp.memℓp f).summable hpr
  have htail : Tendsto (fun s : Finset (Lat n × Lat n) ↦
      (∑' q : Lat n × Lat n, ‖f q‖ ^ p.toReal) - ∑ q ∈ s, ‖f q‖ ^ p.toReal) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑' q : Lat n × Lat n, ‖f q‖ ^ p.toReal)).sub hs.hasSum
  obtain ⟨s, hs_lt⟩ := (htail.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε p.toReal))).exists
  let gFun : Lat n × Lat n → ℂ := fun q ↦ if q ∈ s then f q else 0
  have hg_mem : Memℓp gFun 1 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine summable_of_ne_finset_zero (s := s) fun q hq ↦ ?_
    simp [gFun, hq]
  let η : ModPhase n 1 := (ModPhase.toEllP n 1).symm ⟨gFun, hg_mem⟩
  refine ⟨s, η, fun q hq ↦ by simp [η, gFun, hq], ?_⟩
  let d := ModPhase.toEllP n p (ς - ModPhase.mono Fact.out η)
  have hd_norm : ‖ς - ModPhase.mono Fact.out η‖ = ‖d‖ := ((ModPhase.toEllP n p).norm_map _).symm
  have hd_eq : ∀ q : Lat n × Lat n, d q = if q ∈ s then 0 else f q := fun q ↦ by
    have hsub : d q = ModPhase.toEllP n p ς q -
        ModPhase.toEllP n p (ModPhase.mono (Fact.out : (1 : ℝ≥0∞) ≤ p) η) q := by
      dsimp only [d]; rw [map_sub]; rfl
    rw [hsub, ModPhase.mono_toEllP]
    simp only [η, ModPhase.toEllP_symm_apply]
    by_cases hq : q ∈ s <;> simp [f, gFun, hq]
  let a : Lat n × Lat n → ℝ := fun q ↦ if q ∈ s then ‖f q‖ ^ p.toReal else 0
  have ha_sum : Summable a := summable_of_ne_finset_zero (s := s) fun q hq ↦ by simp [a, hq]
  have ha_tsum : ∑' q : Lat n × Lat n, a q = ∑ q ∈ s, ‖f q‖ ^ p.toReal :=
    (tsum_eq_sum fun q hq ↦ by simp [a, hq]).trans
      (Finset.sum_congr rfl fun q hq ↦ by simp [a, hq])
  have hpow_eq : (fun q : Lat n × Lat n ↦ ‖d q‖ ^ p.toReal) =
      fun q ↦ ‖f q‖ ^ p.toReal - a q := by
    funext q
    by_cases hq : q ∈ s <;> simp [hd_eq q, a, hq, hpr.ne']
  have hsum_lt : ∑' q : Lat n × Lat n, ‖d q‖ ^ p.toReal < ε ^ p.toReal := by
    rw [hpow_eq, hs.tsum_sub ha_sum, ha_tsum]
    exact hs_lt
  rw [hd_norm, lp.norm_eq_tsum_rpow hpr]
  calc (∑' q : Lat n × Lat n, ‖d q‖ ^ p.toReal) ^ (1 / p.toReal)
      < (ε ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_lt_rpow (tsum_nonneg fun _ ↦ by positivity) hsum_lt (by positivity)
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hpr.ne', Real.rpow_one]

end Papers.arxiv_2202_10791

end
