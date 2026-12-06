module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Wenmeng
   Zhang, "Smooth linearization of nonautonomous dynamics under polynomial behaviour",
   arXiv:2210.04804, https://arxiv.org/abs/2210.04804. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04804.SemilinearFlow
public import Papers.arxiv_2210_04804.DiscreteLinearization

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Continuous-Time Spectral Bands and Smooth and Differentiable/Hölder Linearization

Corollary 3 Part 2 (`\label{cor: equal spectrum cont}`, `main.tex:1287-1288`), the time-one
perturbation bridge (`main.tex:1332-1464`), Theorem 5
(`\label{theo: linarization continuous time pol}`, `main.tex:1291-1323, 1466-1540`), and Theorem 6
(`\label{theo: diff+holder linearization continuous}`, `main.tex:1572-1635`) of Backes, Dragičević,
and Zhang (`arXiv:2210.04804v1`), stated over any real Hilbert space `X` together with Euclidean
`ℝ^d` specializations. In Theorem 6, `hα₁_le_one : α₁ ≤ 1` repairs `\eqref{alpha1}` (cf.
`PaperLib.Dynamics.not_exists_injective_closedBall_holder_of_one_lt`; see
`README.md#formalization-notes`).
-/

public section
namespace Papers.arxiv_2210_04804
open Asymptotics Dynamics Filter Function Set
open scoped ContDiff Topology

/-! ### 1. Finite-interval decomposition of the continuous polynomial dichotomy spectrum -/

section SpectralIntervals

/-- Bounded polynomial growth on `[1, ∞)` with respect to `S` induces discrete bounded polynomial
growth of `contTimeOneOp A hA` with respect to `n ↦ S (n : ℝ)` (`main.tex:1283-1287`). -/
theorem HasContPolyGrowth.hasPNatPolyGrowth_discrete
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : ℝ → ModuleNorm ℝ X} {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (hbg : HasContPolyGrowth S A) :
    HasPNatPolyGrowth (fun n : ℕ+ ↦ S (n : ℝ)) (contTimeOneOp A hA) := by
  obtain ⟨K, a, hbgw⟩ := hasContPolyGrowth_iff.mp hbg
  obtain ⟨hK, ha, hbounds⟩ := hasContPolyGrowthWith_iff.mp hbgw
  refine hasPNatPolyGrowth_iff.mpr
    ⟨K, a, hasPNatPolyGrowthWith_iff.mpr ⟨hK, ha, fun m n hnm ↦ ?_⟩⟩
  simp only [pnatCocycle_contTimeOneOp]
  exact hbounds (m : ℝ) (n : ℝ) (Nat.one_le_cast.mpr n.pos) (Nat.cast_le.mpr hnm)

/-- Finite-interval decomposition of `contPolyDichotomySpectrum S A`
(Corollary 3, `main.tex:1281-1288`). -/
theorem exists_spectral_intervals_contPolyDichotomySpectrum
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]
    (S : ℝ → ModuleNorm ℝ X) {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (hbg : HasContPolyGrowth S A) :
    ∃ r ∈ Icc 1 (Module.finrank ℝ X), ∃ a b : Fin r → ℝ,
      (∀ i : Fin r, 0 < a i ∧ a i ≤ b i) ∧ (∀ i j : Fin r, i < j → b i < a j) ∧
      contPolyDichotomySpectrum S A =
        ⋃ i : Fin r, Icc (Real.log (a i) / Real.log 2) (Real.log (b i) / Real.log 2) := by
  obtain ⟨r, hr, a, b, hab, hsep, _, hpoly⟩ :=
    exists_spectral_intervals_polyDichotomySpectrum (fun n : ℕ+ ↦ S (n : ℝ))
      (contTimeOneOp A hA) (hbg.hasPNatPolyGrowth_discrete hA)
  exact ⟨r, hr, a, b, hab, hsep,
    (contPolyDichotomySpectrum_eq_polyDichotomySpectrum hA hbg).trans hpoly⟩

/-- Euclidean-space (`ℝ^d`, `1 ≤ d`) form of Corollary 3 (`\label{cor: equal spectrum cont}`,
`main.tex:1281-1288`). -/
theorem exists_spectral_intervals_contPolyDichotomySpectrum_euclidean {d : ℕ} (hd : 1 ≤ d)
    (S : ℝ → ModuleNorm ℝ (EuclideanSpace ℝ (Fin d)))
    {A : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hA : ContinuousOn A (Ici 1)) (hbg : HasContPolyGrowth S A) :
    ∃ r ∈ Icc 1 d, ∃ a b : Fin r → ℝ,
      (∀ i : Fin r, 0 < a i ∧ a i ≤ b i) ∧ (∀ i j : Fin r, i < j → b i < a j) ∧
      contPolyDichotomySpectrum S A =
        ⋃ i : Fin r, Icc (Real.log (a i) / Real.log 2) (Real.log (b i) / Real.log 2) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  simpa [finrank_euclideanSpace_fin] using
    exists_spectral_intervals_contPolyDichotomySpectrum S hA hbg

end SpectralIntervals

/-! ### 2. Time-one perturbation bridge and continuous-time conjugacy interpolation -/

section ConjugacyBridge

/-- Under `HasContNonunifStrongPolyDichotomyWith A P K a lam ε` and `η ≤ 1`, the time-one
perturbation sequence `contTimeOnePerturbation A f` belongs to `IsPolyC11Perturbation`
(`main.tex:1332-1464`). -/
theorem isPolyC11Perturbation_contTimeOnePerturbation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {A P : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {K a lam ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    (hf : IsContPolyC11Perturbation ε η L f) (hη1 : η ≤ 1) :
    IsPolyC11Perturbation ε (contTimeOneDerivConst K a ε * η)
      (contTimeOneLipConst K a ε L) (contTimeOnePerturbation A f) := by
  obtain ⟨hK, _, _, hε, _, _, _, _⟩ := hasContNonunifStrongPolyDichotomyWith_iff.mp hdich
  obtain ⟨hη, hL, _, _, _, _⟩ := isContPolyC11Perturbation_iff.mp hf
  exact isPolyC11Perturbation_iff.mpr
    ⟨mul_pos (contTimeOneDerivConst_pos hK a ε) hη, contTimeOneLipConst_pos hK hL a ε,
      contDiff_contTimeOnePerturbation hA hε hf,
      fun n ↦ ⟨contTimeOnePerturbation_zero hA hε hf n,
        fderiv_contTimeOnePerturbation_zero hA hε hf n⟩,
      norm_fderiv_contTimeOnePerturbation_le hA hdich hf hη1,
      norm_fderiv_contTimeOnePerturbation_sub_le hA hdich hf hη1⟩

private noncomputable def unitFloorPNat {t : ℝ} (ht : 1 ≤ t) : ℕ+ := ⟨⌊t⌋₊, Nat.floor_pos.mpr ht⟩
private lemma unitFloorPNat_mem_Icc {t : ℝ} (ht : 1 ≤ t) :
    t ∈ Icc ((unitFloorPNat ht : ℕ+) : ℝ) (((unitFloorPNat ht : ℕ+) : ℝ) + 1) :=
  ⟨Nat.floor_le (by linarith), (Nat.lt_floor_add_one t).le⟩
private lemma self_mem_unitIcc (n : ℕ+) : (n : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1) :=
  ⟨le_rfl, by linarith⟩
private lemma sq_le_rpow_one_sub_mul_one_add {s δ ϱ : ℝ} (hs : 0 ≤ s) (hle : s ≤ δ)
    (hϱ_pos : 0 < ϱ) (hϱ_lt : ϱ < 1) : s ^ 2 ≤ δ ^ (1 - ϱ) * s ^ (1 + ϱ) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [Real.zero_rpow (by linarith : 1 + ϱ ≠ 0)]
  · rw [show s ^ 2 = s ^ ((1 - ϱ) + (1 + ϱ)) by
        rw [show (1 - ϱ) + (1 + ϱ) = (2 : ℝ) by ring, Real.rpow_two], Real.rpow_add hs_pos]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs hle (by linarith)) (by positivity)
private lemma exists_cont_eta_threshold {K a ε c₀ : ℝ} (hK : 0 < K) (hc₀ : 0 < c₀) :
    ∃ η₀ > 0, ∀ {η : ℝ}, η ≤ η₀ → η ≤ 1 ∧ contTimeOneDerivConst K a ε * η ≤ c₀ := by
  have hCc : 0 < contTimeOneDerivConst K a ε := contTimeOneDerivConst_pos hK a ε
  exact ⟨min 1 (c₀ / contTimeOneDerivConst K a ε), lt_min zero_lt_one (div_pos hc₀ hCc),
    fun {η} hη ↦ ⟨hη.trans (min_le_left _ _),
      (mul_le_mul_of_nonneg_left (hη.trans (min_le_right _ _)) hCc.le).trans_eq
        (mul_div_cancel₀ _ hCc.ne')⟩⟩

section NormedOnly
variable {X : Type*} [NormedAddCommGroup X]
private lemma norm_le_div_unit_of_le_div_t {ε ζ t : ℝ} (hε : 0 ≤ ε) (hζ : 0 ≤ ζ)
    (ht : 1 ≤ t) {x : X} (hx : ‖x‖ ≤ ζ / t ^ (3 * ε)) :
    ‖x‖ ≤ ζ / ((unitFloorPNat ht : ℕ+) : ℝ) ^ (3 * ε) := by
  let n := unitFloorPNat ht; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  exact hx.trans (div_le_div_of_nonneg_left hζ (Real.rpow_pos_of_pos hn_pos _)
    (Real.rpow_le_rpow hn_pos.le (unitFloorPNat_mem_Icc ht).1 (by linarith)))
private lemma mul_rpow_eps_le_div_two_eps {M ρ ε : ℝ} (hM : 0 < M) (n : ℕ+) {z x : X}
    (hz : ‖z‖ ≤ M * (n : ℝ) ^ ε * ‖x‖) (hx : ‖x‖ ≤ (ρ / M) / (n : ℝ) ^ (3 * ε)) :
    ‖z‖ ≤ ρ / (n : ℝ) ^ (2 * ε) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have heq : M * (n : ℝ) ^ ε * ((ρ / M) / (n : ℝ) ^ (3 * ε)) = ρ / (n : ℝ) ^ (2 * ε) := by
    have hpow : (n : ℝ) ^ (3 * ε) = (n : ℝ) ^ ε * (n : ℝ) ^ (2 * ε) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hp1 : (n : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hp2 : (n : ℝ) ^ (2 * ε) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    rw [hpow]; field_simp [hM.ne', hp1, hp2]
  exact (hz.trans (mul_le_mul_of_nonneg_left hx (by positivity))).trans_eq heq
end NormedOnly

section NormedSpaceOnly
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private lemma norm_contLinearEvol_le_unitBound {A P : ℝ → (X →L[ℝ] X)} {K a lam ε η : ℝ}
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε) (hη : 0 ≤ η) (n : ℕ+)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Icc (n : ℝ) ((n : ℝ) + 1))
    (hr₂ : r₂ ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    ‖contLinearEvol A r₁ r₂‖ ≤ contFlowUnitBound K a ε η * (n : ℝ) ^ ε := by
  obtain ⟨hK, hlam, hle, hε, _, _, _, hbg⟩ := hasContNonunifStrongPolyDichotomyWith_iff.mp hdich
  have ha : 0 < a := hlam.trans_le hle; have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hdir (u v : ℝ) (hu : u ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (hv : v ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
      K * (u / v) ^ a * u ^ ε ≤ K * (2 : ℝ) ^ (a + ε) * (n : ℝ) ^ ε := by
    have hv_pos : 0 < v := hn_pos.trans_le hv.1; have hu_nn : 0 ≤ u := hn_pos.le.trans hu.1
    have h1 : (u / v) ^ a ≤ (2 : ℝ) ^ a := Real.rpow_le_rpow (div_nonneg hu_nn hv_pos.le)
      ((div_le_iff₀ hv_pos).mpr (by linarith [hu.2, hv.1, hn1])) ha.le
    have h2 : u ^ ε ≤ (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
      rw [← Real.mul_rpow (by norm_num) hn_pos.le]
      exact Real.rpow_le_rpow hu_nn (by linarith [hu.2, hn1]) hε
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 hK.le) h2 (by positivity)
      (by positivity)).trans_eq (by rw [Real.rpow_add two_pos]; ring)
  have hraw : ‖contLinearEvol A r₁ r₂‖ ≤ K * (2 : ℝ) ^ (a + ε) * (n : ℝ) ^ ε := by
    rcases le_total r₂ r₁ with h21 | h12
    · have hnn : 0 ≤ K * (r₁ / r₂) ^ a := by
        have : 0 ≤ r₁ / r₂ := div_nonneg (hn_pos.le.trans hr₁.1) (hn_pos.le.trans hr₂.1); positivity
      exact ((hbg r₁ r₂ (hn1.trans hr₂.1) h21).1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hn_pos.le.trans hr₂.1) h21 hε) hnn)).trans (hdir r₁ r₂ hr₁ hr₂)
    · exact (hbg r₂ r₁ (hn1.trans hr₁.1) h12).2.trans (hdir r₂ r₁ hr₂ hr₁)
  exact hraw.trans (mul_le_mul_of_nonneg_right (by
    rw [contFlowUnitBound_def]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))) (by positivity))
private lemma norm_contLinearEvol_apply_le_unitBound {A P : ℝ → (X →L[ℝ] X)} {K a lam ε η : ℝ}
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε) (hη : 0 ≤ η) (n : ℕ+)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (hr₂ : r₂ ∈ Icc (n : ℝ) ((n : ℝ) + 1))
    (x : X) : ‖contLinearEvol A r₁ r₂ x‖ ≤ contFlowUnitBound K a ε η * (n : ℝ) ^ ε * ‖x‖ :=
  ((contLinearEvol A r₁ r₂).le_opNorm x).trans (mul_le_mul_of_nonneg_right
    (norm_contLinearEvol_le_unitBound hdich hη n hr₁ hr₂) (norm_nonneg x))
end NormedSpaceOnly

section CompleteBridge
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
private noncomputable def contConjFwd (A : ℝ → (X →L[ℝ] X)) (f : ℝ → X → X)
    (ψ : ℕ+ → (X ≃ₜ X)) (t : ℝ) (x : X) : X :=
  contLinearEvol A t 1 (ψ 1 (semilinearFlow A f 1 t x))
private noncomputable def contConjBwd (A : ℝ → (X →L[ℝ] X)) (f : ℝ → X → X)
    (ψ : ℕ+ → (X ≃ₜ X)) (t : ℝ) (x : X) : X :=
  semilinearFlow A f t 1 ((ψ 1).symm (contLinearEvol A 1 t x))
private lemma contConj_inverses {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    (ψ : ℕ+ → (X ≃ₜ X)) {t : ℝ} (ht : 1 ≤ t) (x : X) :
    contConjFwd A f ψ t (contConjBwd A f ψ t x) = x ∧
      contConjBwd A f ψ t (contConjFwd A f ψ t x) = x :=
  ⟨by dsimp only [contConjFwd, contConjBwd]
      rw [semilinearFlow_comp hA hε hf le_rfl ht le_rfl, semilinearFlow_self hA hε hf le_rfl,
        Homeomorph.apply_symm_apply, contLinearEvol_symm_apply hA t 1],
   by dsimp only [contConjFwd, contConjBwd]
      rw [contLinearEvol_symm_apply hA 1 t, Homeomorph.symm_apply_apply,
        semilinearFlow_comp hA hε hf ht le_rfl ht, semilinearFlow_self hA hε hf ht]⟩
private lemma contConj_zero {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    (ψ : ℕ+ → (X ≃ₜ X)) (hzero : ∀ n : ℕ+, ψ n 0 = 0 ∧ (ψ n).symm 0 = 0) {t : ℝ} (ht : 1 ≤ t) :
    contConjFwd A f ψ t 0 = 0 ∧ contConjBwd A f ψ t 0 = 0 :=
  ⟨by dsimp only [contConjFwd]; rw [semilinearFlow_zero hA hε hf le_rfl ht, (hzero 1).1, map_zero],
   by dsimp only [contConjBwd]; rw [map_zero, (hzero 1).2, semilinearFlow_zero hA hε hf ht le_rfl]⟩
private lemma contConjFwd_sol {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    (ψ : ℕ+ → (X ≃ₜ X)) {x : ℝ → X} (hx : IsSemilinearODESolOnIciOne A f x) :
    IsLinearODESolOnIciOne A (fun t ↦ contConjFwd A f ψ t (x t)) := by
  have hlin := isLinearODESolOnIciOne_contLinearEvol hA 1 (ψ 1 (x 1))
  have heq : EqOn (fun τ ↦ contLinearEvol A τ 1 (ψ 1 (x 1)))
      (fun τ ↦ contConjFwd A f ψ τ (x τ)) (Ici 1) := fun τ hτ ↦ by
    dsimp only [contConjFwd]; rw [← hx.eq_semilinearFlow hA hε hf le_rfl hτ]
  rw [isLinearODESolOnIciOne_iff] at hlin ⊢; intro t ht
  have hpt : contConjFwd A f ψ t (x t) = contLinearEvol A t 1 (ψ 1 (x 1)) := (heq ht).symm
  rw [hpt]; exact (hlin t ht).congr heq.symm hpt
private lemma contConjBwd_sol {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    (ψ : ℕ+ → (X ≃ₜ X)) {x : ℝ → X} (hx : IsLinearODESolOnIciOne A x) :
    IsSemilinearODESolOnIciOne A f (fun t ↦ contConjBwd A f ψ t (x t)) := by
  have hsemi := isSemilinearODESolOnIciOne_semilinearFlow hA hε hf le_rfl ((ψ 1).symm (x 1))
  have heq : EqOn (fun τ ↦ semilinearFlow A f τ 1 ((ψ 1).symm (x 1)))
      (fun τ ↦ contConjBwd A f ψ τ (x τ)) (Ici 1) := fun τ hτ ↦ by
    dsimp only [contConjBwd]; rw [← hx.eq_contLinearEvol hA le_rfl hτ]
  rw [isSemilinearODESolOnIciOne_iff] at hsemi ⊢; intro t ht
  have hpt : contConjBwd A f ψ t (x t) = semilinearFlow A f t 1 ((ψ 1).symm (x 1)) := (heq ht).symm
  rw [hpt]; exact (hsemi t ht).congr heq.symm hpt
private lemma contConjFwd_eq_at_pnat {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    (ψ : ℕ+ → (X ≃ₜ X))
    (hconj : ∀ (n : ℕ+) (z : X),
      ψ (n + 1) (contTimeOneOp A hA n z + contTimeOnePerturbation A f n z) =
        contTimeOneOp A hA n (ψ n z))
    (n : ℕ+) {t : ℝ} (ht : 1 ≤ t) (x : X) :
    contConjFwd A f ψ t x =
      contLinearEvol A t (n : ℝ) (ψ n (semilinearFlow A f (n : ℝ) t x)) := by
  have hstep (m : ℕ+) (z : X) :
      ψ (m + 1) (semilinearFlow A f ((m : ℝ) + 1) (m : ℝ) z) =
        contLinearEvol A ((m : ℝ) + 1) (m : ℝ) (ψ m z) := by
    simpa only [contTimeOneOp_apply, contTimeOnePerturbation_apply, add_sub_cancel] using hconj m z
  suffices ∀ (k : ℕ) (hk : 0 < k), contConjFwd A f ψ t x =
      contLinearEvol A t (k : ℝ) (ψ (⟨k, hk⟩ : ℕ+) (semilinearFlow A f (k : ℝ) t x)) from
    this n n.pos
  intro k hk; induction k with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
    · have h1 : (⟨0 + 1, hk⟩ : ℕ+) = (1 : ℕ+) := Subtype.ext rfl
      rw [h1]; simp [contConjFwd]
    · let m : ℕ+ := ⟨d, hd⟩; have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hd
      have hsucc : (⟨d + 1, hk⟩ : ℕ+) = m + (1 : ℕ+) := Subtype.ext rfl
      have hcoe : ((d + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by simp [m, Nat.cast_add]
      rw [hsucc, hcoe, ← semilinearFlow_comp hA hε hf (by linarith) hm1 ht x, hstep m,
        contLinearEvol_comp_apply hA t ((m : ℝ) + 1) (m : ℝ)]
      exact ih hd
private lemma contConjBwd_eq_at_pnat {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    (ψ : ℕ+ → (X ≃ₜ X))
    (hconj : ∀ (n : ℕ+) (z : X),
      ψ (n + 1) (contTimeOneOp A hA n z + contTimeOnePerturbation A f n z) =
        contTimeOneOp A hA n (ψ n z))
    (n : ℕ+) {t : ℝ} (ht : 1 ≤ t) (x : X) :
    contConjBwd A f ψ t x =
      semilinearFlow A f t (n : ℝ) ((ψ n).symm (contLinearEvol A (n : ℝ) t x)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  set y := semilinearFlow A f t (n : ℝ) ((ψ n).symm (contLinearEvol A (n : ℝ) t x))
  have hHy : contConjFwd A f ψ t y = x := by
    rw [contConjFwd_eq_at_pnat hA hε hf ψ hconj n ht y]; dsimp only [y]
    rw [semilinearFlow_comp hA hε hf hn1 ht hn1, semilinearFlow_self hA hε hf hn1,
      Homeomorph.apply_symm_apply, contLinearEvol_symm_apply hA t (n : ℝ)]
  rw [← hHy, (contConj_inverses hA hε hf ψ ht y).2]
private lemma continuousOn_contConj {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    (ψ : ℕ+ → (X ≃ₜ X)) :
    ContinuousOn (Function.uncurry (contConjFwd A f ψ)) (Ici (1 : ℝ) ×ˢ (univ : Set X)) ∧
      ContinuousOn (Function.uncurry (contConjBwd A f ψ)) (Ici (1 : ℝ) ×ˢ (univ : Set X)) :=
  ⟨(contDiffOn_contLinearEvol_fst hA).continuousOn.comp (continuousOn_fst.prodMk
      ((ψ 1).continuous.comp_continuousOn (contDiffOn_semilinearFlow_snd hA hε hf).continuousOn))
      fun _ hp ↦ ⟨hp.1, trivial⟩,
   (contDiffOn_semilinearFlow_fst hA hε hf).continuousOn.comp (continuousOn_fst.prodMk
      ((ψ 1).symm.continuous.comp_continuousOn (contDiffOn_contLinearEvol_snd hA).continuousOn))
      fun _ hp ↦ ⟨hp.1, trivial⟩⟩
private lemma contDiffOn_contConj {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    (ψ : ℕ+ → ContDiffDiffeomorph ℝ 1 X X) :
    ContDiffOn ℝ 1 (Function.uncurry (contConjFwd A f (fun n ↦ (ψ n).toHomeomorph)))
        (Ici (1 : ℝ) ×ˢ (univ : Set X)) ∧
      ContDiffOn ℝ 1 (Function.uncurry (contConjBwd A f (fun n ↦ (ψ n).toHomeomorph)))
        (Ici (1 : ℝ) ×ˢ (univ : Set X)) :=
  ⟨(contDiffOn_contLinearEvol_fst hA).comp (contDiffOn_fst.prodMk
      ((ψ 1).contDiff.comp_contDiffOn (contDiffOn_semilinearFlow_snd hA hε hf)))
      fun _ hp ↦ ⟨hp.1, trivial⟩,
   (contDiffOn_semilinearFlow_fst hA hε hf).comp (contDiffOn_fst.prodMk
      ((ψ 1).contDiff_symm.comp_contDiffOn (contDiffOn_contLinearEvol_snd hA)))
      fun _ hp ↦ ⟨hp.1, trivial⟩⟩
private lemma discreteLyapBridge {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε) :
    0 < 2 * (K + K ^ 2) ∧
      (∀ (n : ℕ+) (x : X), ‖x‖ ≤ contLyapunovNormFamily hA hdich (n : ℝ) x ∧
        contLyapunovNormFamily hA hdich (n : ℝ) x ≤ 2 * (K + K ^ 2) * (n : ℝ) ^ (2 * ε) * ‖x‖) ∧
      HasStrongPolyDichotomy (fun n : ℕ+ ↦ contLyapunovNormFamily hA hdich (n : ℝ))
        (contTimeOneOp A hA) ∧
      polyDichotomySpectrum (fun n : ℕ+ ↦ contLyapunovNormFamily hA hdich (n : ℝ))
        (contTimeOneOp A hA) =
        contPolyDichotomySpectrum (contLyapunovNormFamily hA hdich) A := by
  have hK : 0 < K := (hasContNonunifStrongPolyDichotomyWith_iff.mp hdich).1
  obtain ⟨hnorm, hdichW⟩ := contLyapunovNormFamily_spec hA hdich
  have hdichS : HasContStrongPolyDichotomy (contLyapunovNormFamily hA hdich) A :=
    hasContStrongPolyDichotomy_iff.mpr ⟨P, 4, a, lam, hdichW⟩
  exact ⟨by positivity, fun n x ↦ hnorm (n : ℝ) (Nat.one_le_cast.mpr n.pos) x,
    (hasContStrongPolyDichotomy_iff_discrete hA hdichS.hasContPolyGrowth).mp hdichS,
    (contPolyDichotomySpectrum_eq_polyDichotomySpectrum hA hdichS.hasContPolyGrowth).symm⟩
end CompleteBridge
end ConjugacyBridge

/-! ### 3. Theorem 5: Continuous-time `C¹` linearization -/

section SmoothLinearization

/-- Continuous-time `C¹` linearization under nonuniform strong polynomial dichotomy on a real
Hilbert space (Theorem 5,
`main.tex:1291-1323, 1466-1540`). -/
theorem exists_cont_poly_c1_linearization
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ} (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    {r k : ℕ} {a_sp b_sp : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a_sp b_sp) (hgap : HasSpectralBandGap r k a_sp b_sp)
    (hnarrow : HasNarrowSpectralBands r k a_sp b_sp)
    (hspec : contPolyDichotomySpectrum (contLyapunovNormFamily hA hdich) A =
      ⋃ i : Fin r, Icc (Real.log (a_sp i) / Real.log 2) (Real.log (b_sp i) / Real.log 2))
    {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {f : ℝ → X → X}, IsContPolyC11Perturbation ε η L f → η ≤ η₀ →
      ∃ (H G : ℝ → X → X) (R ζ : ℝ), 0 < R ∧ 0 < ζ ∧
        ContDiffOn ℝ 1 (Function.uncurry H) (Ici (1 : ℝ) ×ˢ (univ : Set X)) ∧
        ContDiffOn ℝ 1 (Function.uncurry G) (Ici (1 : ℝ) ×ˢ (univ : Set X)) ∧
        (∀ x : ℝ → X, IsSemilinearODESolOnIciOne A f x →
          IsLinearODESolOnIciOne A (fun t ↦ H t (x t))) ∧
        (∀ x : ℝ → X, IsLinearODESolOnIciOne A x →
          IsSemilinearODESolOnIciOne A f (fun t ↦ G t (x t))) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x : X, H t (G t x) = x ∧ G t (H t x) = x) ∧
        (∀ t : ℝ, 1 ≤ t → H t 0 = 0 ∧ G t 0 = 0) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x : X, ‖x‖ ≤ ζ / t ^ (3 * ε) →
          ‖fderiv ℝ (H t) x‖ ≤ R * t ^ (4 * ε) ∧ ‖fderiv ℝ (G t) x‖ ≤ R * t ^ (4 * ε)) := by
  obtain ⟨hK, _, _, hε, _, _, _, _⟩ := hasContNonunifStrongPolyDichotomyWith_iff.mp hdich
  obtain ⟨hC, hS_norm, hdich_disc, hspec_eq⟩ := discreteLyapBridge hA hdich
  obtain ⟨c₀, hc₀, hlin_disc⟩ := exists_poly_c1_linearization_of_normSeq
    (fun n : ℕ+ ↦ contLyapunovNormFamily hA hdich (n : ℝ)) hC hS_norm (contTimeOneOp A hA)
    hdich_disc hband hgap hnarrow (hspec_eq.trans hspec) (contTimeOneLipConst_pos hK hL a ε)
  obtain ⟨η₀, hη₀, hη₀_spec⟩ := exists_cont_eta_threshold (a := a) (ε := ε) hK hc₀
  refine ⟨η₀, hη₀, fun {η f} hf hη_le ↦ ?_⟩
  have hη : 0 < η := (isContPolyC11Perturbation_iff.mp hf).1
  obtain ⟨hη1, hc_le⟩ := hη₀_spec hη_le
  obtain ⟨ψ, M_tilde, ρ_tilde, hM_t, hρ_t, hconj, hzero, hderiv⟩ :=
    hlin_disc (isPolyC11Perturbation_contTimeOnePerturbation hA hdich hf hη1) hc_le
  let ψH : ℕ+ → (X ≃ₜ X) := fun n ↦ (ψ n).toHomeomorph
  let H := contConjFwd A f ψH; let G := contConjBwd A f ψH
  let M_hat := contFlowUnitBound K a ε η; have hM_hat : 0 < M_hat := contFlowUnitBound_pos hK a ε η
  let R := M_hat ^ 2 * M_tilde; let ζ := ρ_tilde / M_hat
  have hc1 := contDiffOn_contConj hA hε hf ψ
  refine ⟨H, G, R, ζ, by positivity, div_pos hρ_t hM_hat, hc1.1, hc1.2,
    fun x hx ↦ contConjFwd_sol hA hε hf ψH hx, fun x hx ↦ contConjBwd_sol hA hε hf ψH hx,
    fun t ht x ↦ contConj_inverses hA hε hf ψH ht x, fun t ht ↦ contConj_zero hA hε hf ψH hzero ht,
    fun t ht x hx ↦ ?_⟩
  let n := unitFloorPNat ht; have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have ht_mem := unitFloorPNat_mem_Icc ht; have hn_mem := self_mem_unitIcc n
  have hx_n := norm_le_div_unit_of_le_div_t hε (div_pos hρ_t hM_hat).le ht hx
  have hpow4 : R * ((n : ℝ) ^ ε * (n : ℝ) ^ (2 * ε) * (n : ℝ) ^ ε) ≤ R * t ^ (4 * ε) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, show ε + 2 * ε + ε = 4 * ε by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn_pos.le ht_mem.1 (by linarith))
      (by positivity)
  refine ⟨?_, ?_⟩
  · have hH_eq : H t = fun y ↦ contLinearEvol A t (n : ℝ) (ψ n (semilinearFlow A f (n : ℝ) t y)) :=
      funext fun y ↦ contConjFwd_eq_at_pnat hA hε hf ψH hconj n ht y
    set u := semilinearFlow A f (n : ℝ) t x
    have hu_bd := mul_rpow_eps_le_div_two_eps hM_hat n
      (norm_semilinearFlow_le_on_unit hA hdich hf n hn_mem ht_mem x) hx_n
    have hfd : HasFDerivAt (H t) (((contLinearEvol A t (n : ℝ)).comp (fderiv ℝ (ψ n) u)).comp
        (semilinearVarOp A f (n : ℝ) t x)) x :=
      hH_eq ▸ (contLinearEvol A t (n : ℝ)).hasFDerivAt.comp x
        ((((ψ n).contDiff.differentiable one_ne_zero u).hasFDerivAt).comp x
          (hasFDerivAt_semilinearFlow hA hε hf hn1 ht x))
    have hΦ_bd : ‖semilinearVarOp A f (n : ℝ) t x‖ ≤ M_hat * (n : ℝ) ^ ε :=
      fderiv_semilinearFlow hA hε hf hn1 ht x ▸
        norm_fderiv_semilinearFlow_le_on_unit hA hdich hf n hn_mem ht_mem x
    rw [hfd.fderiv]
    exact (((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
      ((mul_le_mul (mul_le_mul (norm_contLinearEvol_le_unitBound hdich hη.le n ht_mem hn_mem)
        (hderiv n u hu_bd).1 (norm_nonneg _) (by positivity)) hΦ_bd (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp only [R]; ring))).trans hpow4
  · have hG_eq : G t = fun y ↦
        semilinearFlow A f t (n : ℝ) ((ψ n).symm (contLinearEvol A (n : ℝ) t y)) :=
      funext fun y ↦ contConjBwd_eq_at_pnat hA hε hf ψH hconj n ht y
    set z := contLinearEvol A (n : ℝ) t x
    have hT_bd := norm_contLinearEvol_le_unitBound hdich hη.le n hn_mem ht_mem
    have hz_bd := mul_rpow_eps_le_div_two_eps hM_hat n
      (norm_contLinearEvol_apply_le_unitBound hdich hη.le n hn_mem ht_mem x) hx_n
    have hfd1 : HasFDerivAt (fun y ↦ (ψ n).symm (contLinearEvol A (n : ℝ) t y))
        ((fderiv ℝ (ψ n).symm z).comp (contLinearEvol A (n : ℝ) t)) x :=
      (((ψ n).contDiff_symm.differentiable one_ne_zero z).hasFDerivAt).comp x
        (contLinearEvol A (n : ℝ) t).hasFDerivAt
    have hfd : HasFDerivAt (G t) ((semilinearVarOp A f t (n : ℝ) ((ψ n).symm z)).comp
        ((fderiv ℝ (ψ n).symm z).comp (contLinearEvol A (n : ℝ) t))) x :=
      hG_eq ▸ (hasFDerivAt_semilinearFlow hA hε hf ht hn1 ((ψ n).symm z)).comp x hfd1
    have hΦ_bd : ‖semilinearVarOp A f t (n : ℝ) ((ψ n).symm z)‖ ≤ M_hat * (n : ℝ) ^ ε :=
      fderiv_semilinearFlow hA hε hf ht hn1 ((ψ n).symm z) ▸
        norm_fderiv_semilinearFlow_le_on_unit hA hdich hf n ht_mem hn_mem _
    rw [hfd.fderiv]
    exact (((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
      ((mul_le_mul hΦ_bd (mul_le_mul (hderiv n z hz_bd).2 hT_bd (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)).trans_eq (by dsimp only [R]; ring))).trans hpow4

/-- Euclidean-space (`ℝ^d`) form of Theorem 5 (`\label{theo: linarization continuous time pol}`,
`main.tex:1291-1323`). -/
theorem exists_cont_poly_c1_linearization_euclidean {d : ℕ}
    {A P : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    {r k : ℕ} {a_sp b_sp : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a_sp b_sp) (hgap : HasSpectralBandGap r k a_sp b_sp)
    (hnarrow : HasNarrowSpectralBands r k a_sp b_sp)
    (hspec : contPolyDichotomySpectrum (contLyapunovNormFamily hA hdich) A =
      ⋃ i : Fin r, Icc (Real.log (a_sp i) / Real.log 2) (Real.log (b_sp i) / Real.log 2))
    {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsContPolyC11Perturbation ε η L f → η ≤ η₀ →
      ∃ (H G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R ζ : ℝ),
        0 < R ∧ 0 < ζ ∧
        ContDiffOn ℝ 1 (Function.uncurry H)
          (Ici (1 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) ∧
        ContDiffOn ℝ 1 (Function.uncurry G)
          (Ici (1 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ x : ℝ → EuclideanSpace ℝ (Fin d), IsSemilinearODESolOnIciOne A f x →
          IsLinearODESolOnIciOne A (fun t ↦ H t (x t))) ∧
        (∀ x : ℝ → EuclideanSpace ℝ (Fin d), IsLinearODESolOnIciOne A x →
          IsSemilinearODESolOnIciOne A f (fun t ↦ G t (x t))) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x, H t (G t x) = x ∧ G t (H t x) = x) ∧
        (∀ t : ℝ, 1 ≤ t → H t 0 = 0 ∧ G t 0 = 0) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x, ‖x‖ ≤ ζ / t ^ (3 * ε) →
          ‖fderiv ℝ (H t) x‖ ≤ R * t ^ (4 * ε) ∧ ‖fderiv ℝ (G t) x‖ ≤ R * t ^ (4 * ε)) :=
  exists_cont_poly_c1_linearization hA hdich hband hgap hnarrow hspec hL

end SmoothLinearization

/-! ### 4. Theorem 6: Continuous-time differentiable and Hölder linearization -/

section HolderDiffLinearization

private lemma isLittleO_of_cont_unif_tan {X : Type*} [NormedAddCommGroup X]
    {H G : ℝ → X → X} {ε ϱ : ℝ}
    (hunif : ∀ c_o > 0, ∃ δ_o > 0, ∀ t : ℝ, 1 ≤ t → ∀ x : X, ‖x‖ ≤ δ_o / t ^ (3 * ε) →
      ‖H t x - x‖ ≤ c_o * t ^ (ε * (4 + 3 * ϱ)) * ‖x‖ ^ (1 + ϱ) ∧
      ‖G t x - x‖ ≤ c_o * t ^ (ε * (4 + 3 * ϱ)) * ‖x‖ ^ (1 + ϱ))
    {t : ℝ} (ht : 1 ≤ t) :
    ((fun x : X ↦ H t x - x) =o[𝓝 0] (fun x : X ↦ ‖x‖ ^ (1 + ϱ))) ∧
      ((fun x : X ↦ G t x - x) =o[𝓝 0] (fun x : X ↦ ‖x‖ ^ (1 + ϱ))) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have ht_pow : 0 < t ^ (ε * (4 + 3 * ϱ)) := Real.rpow_pos_of_pos ht_pos _
  have ht_eps : 0 < t ^ (3 * ε) := Real.rpow_pos_of_pos ht_pos _
  refine ⟨IsLittleO.of_bound fun c' hc' ↦ ?_, IsLittleO.of_bound fun c' hc' ↦ ?_⟩ <;>
    obtain ⟨δ_o, hδ_o, hbd⟩ := hunif (c' / t ^ (ε * (4 + 3 * ϱ))) (div_pos hc' ht_pow) <;>
    (filter_upwards [Metric.ball_mem_nhds (0 : X) (div_pos hδ_o ht_eps)] with x hx
     have hx_le : ‖x‖ ≤ δ_o / t ^ (3 * ε) := (by simpa [dist_zero_right] using hx : ‖x‖ < _).le)
  · exact (hbd t ht x hx_le).1.trans_eq (by
      rw [div_mul_cancel₀ _ ht_pow.ne', Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)])
  · exact (hbd t ht x hx_le).2.trans_eq (by
      rw [div_mul_cancel₀ _ ht_pow.ne', Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)])

/-- Continuous-time differentiable-at-`0` and locally `α₁`-Hölder linearization under nonuniform
strong polynomial dichotomy on a real Hilbert space without spectral gap (Theorem 6,
`main.tex:1572-1635`, with `α₁ ≤ 1`). -/
theorem exists_cont_poly_holder_diff_linearization
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ} (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r) {a_sp b_sp : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a_sp b_sp)
    (hnarrow : HasNarrowSpectralBands r k a_sp b_sp)
    (hspec : contPolyDichotomySpectrum (contLyapunovNormFamily hA hdich) A =
      ⋃ i : Fin r, Icc (Real.log (a_sp i) / Real.log 2) (Real.log (b_sp i) / Real.log 2))
    {α₁ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_le_one : α₁ ≤ 1)
    (hα₁_lt : α₁ < spectralHolderBound r k hk_pos hk_lt a_sp b_sp) {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {f : ℝ → X → X}, IsContPolyC11Perturbation ε η L f → η ≤ η₀ →
      ∃ (H G : ℝ → X → X) (R_tilde ϱ ζ_tilde : ℝ),
        0 < R_tilde ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < ζ_tilde ∧
        ContinuousOn (Function.uncurry H) (Ici (1 : ℝ) ×ˢ (univ : Set X)) ∧
        ContinuousOn (Function.uncurry G) (Ici (1 : ℝ) ×ˢ (univ : Set X)) ∧
        (∀ x : ℝ → X, IsSemilinearODESolOnIciOne A f x →
          IsLinearODESolOnIciOne A (fun t ↦ H t (x t))) ∧
        (∀ x : ℝ → X, IsLinearODESolOnIciOne A x →
          IsSemilinearODESolOnIciOne A f (fun t ↦ G t (x t))) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x : X, H t (G t x) = x ∧ G t (H t x) = x) ∧
        (∀ t : ℝ, 1 ≤ t → H t 0 = 0 ∧ G t 0 = 0) ∧
        (∀ t : ℝ, 1 ≤ t →
          ((fun x : X ↦ H t x - x) =o[𝓝 0] (fun x : X ↦ ‖x‖ ^ (1 + ϱ))) ∧
          ((fun x : X ↦ G t x - x) =o[𝓝 0] (fun x : X ↦ ‖x‖ ^ (1 + ϱ)))) ∧
        (∀ c_o > 0, ∃ δ_o > 0, ∀ t : ℝ, 1 ≤ t → ∀ x : X, ‖x‖ ≤ δ_o / t ^ (3 * ε) →
          ‖H t x - x‖ ≤ c_o * t ^ (ε * (4 + 3 * ϱ)) * ‖x‖ ^ (1 + ϱ) ∧
          ‖G t x - x‖ ≤ c_o * t ^ (ε * (4 + 3 * ϱ)) * ‖x‖ ^ (1 + ϱ)) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x y : X,
          ‖x‖ ≤ ζ_tilde / t ^ (3 * ε) → ‖y‖ ≤ ζ_tilde / t ^ (3 * ε) →
          ‖H t x - H t y‖ ≤ R_tilde * t ^ (ε * (1 + 3 * α₁)) * ‖x - y‖ ^ α₁ ∧
          ‖G t x - G t y‖ ≤ R_tilde * t ^ (ε * (1 + 3 * α₁)) * ‖x - y‖ ^ α₁) := by
  obtain ⟨hK, _, _, hε, _, _, _, _⟩ := hasContNonunifStrongPolyDichotomyWith_iff.mp hdich
  obtain ⟨hC, hS_norm, hdich_disc, hspec_eq⟩ := discreteLyapBridge hA hdich
  obtain ⟨c₀, hc₀, hlin_disc⟩ := exists_poly_holder_diff_linearization_of_normSeq
    (fun n : ℕ+ ↦ contLyapunovNormFamily hA hdich (n : ℝ)) hC hS_norm (contTimeOneOp A hA)
    hdich_disc hk_pos hk_lt hband hnarrow (hspec_eq.trans hspec) hα₁_pos hα₁_le_one hα₁_lt
    (contTimeOneLipConst_pos hK hL a ε)
  obtain ⟨η₀, hη₀, hη₀_spec⟩ := exists_cont_eta_threshold (a := a) (ε := ε) hK hc₀
  refine ⟨η₀, hη₀, fun {η f} hf hη_le ↦ ?_⟩
  have hη : 0 < η := (isContPolyC11Perturbation_iff.mp hf).1
  obtain ⟨hη1, hc_le⟩ := hη₀_spec hη_le
  obtain ⟨ψ, L', ϱ, ρ', hL', hϱ_pos, hϱ_lt, hρ', hconj, hzero, _, hunif_ψ, hhol_ψ⟩ :=
    hlin_disc (isPolyC11Perturbation_contTimeOnePerturbation hA hdich hf hη1) hc_le
  let H := contConjFwd A f ψ; let G := contConjBwd A f ψ
  let M := contFlowUnitBound K a ε η; have hM : 0 < M := contFlowUnitBound_pos hK a ε η
  let C_q := K * L * (2 : ℝ) ^ (a + ε) * M ^ 2; have hCq : 0 < C_q := by positivity
  have hcont := continuousOn_contConj hA hε hf ψ
  have hunif : ∀ c_o > 0, ∃ δ_o > 0, ∀ t : ℝ, 1 ≤ t → ∀ x : X, ‖x‖ ≤ δ_o / t ^ (3 * ε) →
      ‖H t x - x‖ ≤ c_o * t ^ (ε * (4 + 3 * ϱ)) * ‖x‖ ^ (1 + ϱ) ∧
      ‖G t x - x‖ ≤ c_o * t ^ (ε * (4 + 3 * ϱ)) * ‖x‖ ^ (1 + ϱ) := by
    intro c_o hc_o
    have hMM : 0 < M * M ^ (1 + ϱ) := by positivity
    let c₁ := (c_o / 2) / (M * M ^ (1 + ϱ))
    obtain ⟨δ₁, hδ₁, hbd₁⟩ := hunif_ψ c₁ (div_pos (half_pos hc_o) hMM)
    let δ_q := ((c_o / 2) / (M * C_q)) ^ ((1 - ϱ)⁻¹)
    have hδ_q_pos : 0 < δ_q := Real.rpow_pos_of_pos (by positivity) _
    have hδ_q_pow : M * C_q * δ_q ^ (1 - ϱ) = c_o / 2 := by
      dsimp only [δ_q]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one]
      field_simp [(by positivity : M * C_q ≠ 0)]
    let δ_o := min (δ₁ / M) δ_q; have hδ_o : 0 < δ_o := lt_min (div_pos hδ₁ hM) hδ_q_pos
    refine ⟨δ_o, hδ_o, fun t ht x hx ↦ ?_⟩
    let n := unitFloorPNat ht; have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
    have ht_mem := unitFloorPNat_mem_Icc ht; have hn_mem := self_mem_unitIcc n
    have hx_n1 := norm_le_div_unit_of_le_div_t hε (div_pos hδ₁ hM).le ht
      (hx.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)))
    have hx_q : ‖x‖ ≤ δ_q := (hx.trans (div_le_self hδ_o.le
      (Real.one_le_rpow ht (by linarith)))).trans (min_le_right _ _)
    set u := semilinearFlow A f (n : ℝ) t x; set y := contLinearEvol A (n : ℝ) t x
    have hu_M := norm_semilinearFlow_le_on_unit hA hdich hf n hn_mem ht_mem x
    have hy_M := norm_contLinearEvol_apply_le_unitBound hdich hη.le n hn_mem ht_mem x
    have htan_term {z w : X} (hz_M : ‖z‖ ≤ M * (n : ℝ) ^ ε * ‖x‖)
        (hwz : ‖w‖ ≤ c₁ * (n : ℝ) ^ (2 * ε * (1 + ϱ)) * ‖z‖ ^ (1 + ϱ)) :
        M * (n : ℝ) ^ ε * ‖w‖ ≤ (c_o / 2) * t ^ (ε * (4 + 3 * ϱ)) * ‖x‖ ^ (1 + ϱ) := by
      have hz_rpow : ‖z‖ ^ (1 + ϱ) ≤ M ^ (1 + ϱ) * (n : ℝ) ^ (ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ) := by
        refine (Real.rpow_le_rpow (norm_nonneg z) hz_M (by linarith)).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (norm_nonneg x),
          Real.mul_rpow hM.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le]
      have hexp_n : (n : ℝ) ^ ε * ((n : ℝ) ^ (2 * ε * (1 + ϱ)) * (n : ℝ) ^ (ε * (1 + ϱ))) ≤
          t ^ (ε * (4 + 3 * ϱ)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
          show ε + (2 * ε * (1 + ϱ) + ε * (1 + ϱ)) = ε * (4 + 3 * ϱ) by ring]
        exact Real.rpow_le_rpow hn_pos.le ht_mem.1 (by nlinarith)
      have hc1_eq : c₁ * (M * M ^ (1 + ϱ)) = c_o / 2 := div_mul_cancel₀ _ hMM.ne'
      calc M * (n : ℝ) ^ ε * ‖w‖
          ≤ M * (n : ℝ) ^ ε * (c₁ * (n : ℝ) ^ (2 * ε * (1 + ϱ)) *
              (M ^ (1 + ϱ) * (n : ℝ) ^ (ε * (1 + ϱ)) * ‖x‖ ^ (1 + ϱ))) :=
            mul_le_mul_of_nonneg_left (hwz.trans (mul_le_mul_of_nonneg_left hz_rpow
              (by positivity))) (by positivity)
        _ = (c_o / 2) * ((n : ℝ) ^ ε * ((n : ℝ) ^ (2 * ε * (1 + ϱ)) *
              (n : ℝ) ^ (ε * (1 + ϱ)))) * ‖x‖ ^ (1 + ϱ) := by rw [← hc1_eq]; ring
        _ ≤ (c_o / 2) * t ^ (ε * (4 + 3 * ϱ)) * ‖x‖ ^ (1 + ϱ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_n (half_pos hc_o).le) (by positivity)
    have hrem_term : M * (n : ℝ) ^ ε * ‖u - y‖ ≤
        (c_o / 2) * t ^ (ε * (4 + 3 * ϱ)) * ‖x‖ ^ (1 + ϱ) := by
      have hquad := norm_semilinearFlow_sub_contLinearEvol_le_sq hA hdich hf n hn_mem ht_mem x
      have hsq := sq_le_rpow_one_sub_mul_one_add (norm_nonneg x) hx_q hϱ_pos hϱ_lt
      have hpow_t : (n : ℝ) ^ ε ≤ t ^ (ε * (4 + 3 * ϱ)) :=
        (Real.rpow_le_rpow hn_pos.le ht_mem.1 hε).trans
          (Real.rpow_le_rpow_of_exponent_le ht (by nlinarith))
      calc M * (n : ℝ) ^ ε * ‖u - y‖
          ≤ M * (n : ℝ) ^ ε * (C_q * (δ_q ^ (1 - ϱ) * ‖x‖ ^ (1 + ϱ))) :=
            mul_le_mul_of_nonneg_left (hquad.trans
              (mul_le_mul_of_nonneg_left hsq hCq.le)) (by positivity)
        _ = (c_o / 2) * (n : ℝ) ^ ε * ‖x‖ ^ (1 + ϱ) := by rw [← hδ_q_pow]; ring
        _ ≤ (c_o / 2) * t ^ (ε * (4 + 3 * ϱ)) * ‖x‖ ^ (1 + ϱ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_t (half_pos hc_o).le) (by positivity)
    refine ⟨?_, ?_⟩
    · have hH_sub : H t x - x = contLinearEvol A t (n : ℝ) ((ψ n u - u) + (u - y)) := by
        have h1 : H t x = contLinearEvol A t (n : ℝ) (ψ n u) :=
          contConjFwd_eq_at_pnat hA hε hf ψ hconj n ht x
        have h2 : x = contLinearEvol A t (n : ℝ) y :=
          (contLinearEvol_symm_apply hA t (n : ℝ) x).symm
        conv_lhs => rw [h1]; rhs; rw [h2]
        rw [← map_sub]; congr 1; abel
      have htri : ‖H t x - x‖ ≤ M * (n : ℝ) ^ ε * ‖ψ n u - u‖ + M * (n : ℝ) ^ ε * ‖u - y‖ := by
        rw [hH_sub]
        exact ((norm_contLinearEvol_apply_le_unitBound hdich hη.le n ht_mem hn_mem _).trans
          (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))).trans_eq (mul_add _ _ _)
      exact (htri.trans (add_le_add (htan_term hu_M
        (hbd₁ n u (mul_rpow_eps_le_div_two_eps hM n hu_M hx_n1)).1) hrem_term)).trans_eq (by ring)
    · have hG_eq : G t x = semilinearFlow A f t (n : ℝ) ((ψ n).symm y) :=
        contConjBwd_eq_at_pnat hA hε hf ψ hconj n ht x
      have hx_eq : x = semilinearFlow A f t (n : ℝ) u := by
        dsimp only [u]
        rw [semilinearFlow_comp hA hε hf ht hn1 ht x, semilinearFlow_self hA hε hf ht]
      have htri : ‖G t x - x‖ ≤
          M * (n : ℝ) ^ ε * ‖(ψ n).symm y - y‖ + M * (n : ℝ) ^ ε * ‖u - y‖ := by
        rw [hG_eq, hx_eq]
        refine ((norm_semilinearFlow_sub_le_on_unit hA hdich hf n ht_mem hn_mem _ _).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq (mul_add _ _ _)
        rw [show (ψ n).symm y - u = ((ψ n).symm y - y) - (u - y) by abel]
        exact norm_sub_le _ _
      exact (htri.trans (add_le_add (htan_term hy_M
        (hbd₁ n y (mul_rpow_eps_le_div_two_eps hM n hy_M hx_n1)).2) hrem_term)).trans_eq (by ring)
  let R_tilde := M * L' * M ^ α₁; let ζ_tilde := ρ' / M
  refine ⟨H, G, R_tilde, ϱ, ζ_tilde, by positivity, hϱ_pos, hϱ_lt, div_pos hρ' hM,
    hcont.1, hcont.2, fun x hx ↦ contConjFwd_sol hA hε hf ψ hx,
    fun x hx ↦ contConjBwd_sol hA hε hf ψ hx,
    fun t ht x ↦ contConj_inverses hA hε hf ψ ht x,
    fun t ht ↦ contConj_zero hA hε hf ψ hzero ht,
    fun t ht ↦ isLittleO_of_cont_unif_tan hunif ht, hunif, fun t ht x y hx hy ↦ ?_⟩
  let n := unitFloorPNat ht; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have ht_mem := unitFloorPNat_mem_Icc ht; have hn_mem := self_mem_unitIcc n
  have hx_n := norm_le_div_unit_of_le_div_t hε (div_pos hρ' hM).le ht hx
  have hy_n := norm_le_div_unit_of_le_div_t hε (div_pos hρ' hM).le ht hy
  have hhol_combine {u v : X} (hu_sub : ‖u - v‖ ≤ M * (n : ℝ) ^ ε * ‖x - y‖)
      (hw_sub : ℝ) (hw_le : hw_sub ≤ L' * (n : ℝ) ^ (2 * ε * α₁) * ‖u - v‖ ^ α₁) :
      M * (n : ℝ) ^ ε * hw_sub ≤ R_tilde * t ^ (ε * (1 + 3 * α₁)) * ‖x - y‖ ^ α₁ := by
    have hpow_uv : ‖u - v‖ ^ α₁ ≤ M ^ α₁ * (n : ℝ) ^ (ε * α₁) * ‖x - y‖ ^ α₁ := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hu_sub hα₁_pos.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow hM.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le]
    have hexp_n : (n : ℝ) ^ ε * ((n : ℝ) ^ (2 * ε * α₁) * (n : ℝ) ^ (ε * α₁)) ≤
        t ^ (ε * (1 + 3 * α₁)) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
        show ε + (2 * ε * α₁ + ε * α₁) = ε * (1 + 3 * α₁) by ring]
      exact Real.rpow_le_rpow hn_pos.le ht_mem.1 (by positivity)
    calc M * (n : ℝ) ^ ε * hw_sub
        ≤ M * (n : ℝ) ^ ε * (L' * (n : ℝ) ^ (2 * ε * α₁) *
            (M ^ α₁ * (n : ℝ) ^ (ε * α₁) * ‖x - y‖ ^ α₁)) :=
          mul_le_mul_of_nonneg_left (hw_le.trans
            (mul_le_mul_of_nonneg_left hpow_uv (by positivity))) (by positivity)
      _ = R_tilde * ((n : ℝ) ^ ε * ((n : ℝ) ^ (2 * ε * α₁) * (n : ℝ) ^ (ε * α₁))) *
            ‖x - y‖ ^ α₁ := by dsimp only [R_tilde]; ring
      _ ≤ R_tilde * t ^ (ε * (1 + 3 * α₁)) * ‖x - y‖ ^ α₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_n (by positivity)) (by positivity)
  refine ⟨?_, ?_⟩
  · set u := semilinearFlow A f (n : ℝ) t x; set v := semilinearFlow A f (n : ℝ) t y
    have hu_bd := mul_rpow_eps_le_div_two_eps hM n
      (norm_semilinearFlow_le_on_unit hA hdich hf n hn_mem ht_mem x) hx_n
    have hv_bd := mul_rpow_eps_le_div_two_eps hM n
      (norm_semilinearFlow_le_on_unit hA hdich hf n hn_mem ht_mem y) hy_n
    have hH_sub : H t x - H t y = contLinearEvol A t (n : ℝ) (ψ n u - ψ n v) := by
      dsimp only [H, u, v]
      rw [contConjFwd_eq_at_pnat hA hε hf ψ hconj n ht x,
        contConjFwd_eq_at_pnat hA hε hf ψ hconj n ht y, ← map_sub]
    rw [hH_sub]
    exact (norm_contLinearEvol_apply_le_unitBound hdich hη.le n ht_mem hn_mem _).trans
      (hhol_combine (norm_semilinearFlow_sub_le_on_unit hA hdich hf n hn_mem ht_mem x y) _
        (hhol_ψ n u v hu_bd hv_bd).1)
  · set u := contLinearEvol A (n : ℝ) t x; set v := contLinearEvol A (n : ℝ) t y
    have hu_bd := mul_rpow_eps_le_div_two_eps hM n
      (norm_contLinearEvol_apply_le_unitBound hdich hη.le n hn_mem ht_mem x) hx_n
    have hv_bd := mul_rpow_eps_le_div_two_eps hM n
      (norm_contLinearEvol_apply_le_unitBound hdich hη.le n hn_mem ht_mem y) hy_n
    have huv_sub : ‖u - v‖ ≤ M * (n : ℝ) ^ ε * ‖x - y‖ := by
      dsimp only [u, v]; rw [← map_sub]
      exact norm_contLinearEvol_apply_le_unitBound hdich hη.le n hn_mem ht_mem (x - y)
    dsimp only [G]
    rw [contConjBwd_eq_at_pnat hA hε hf ψ hconj n ht x,
      contConjBwd_eq_at_pnat hA hε hf ψ hconj n ht y]
    exact (norm_semilinearFlow_sub_le_on_unit hA hdich hf n ht_mem hn_mem _ _).trans
      (hhol_combine huv_sub _ (hhol_ψ n u v hu_bd hv_bd).2)

/-- Euclidean-space (`ℝ^d`) form of Theorem 6
(`\label{theo: diff+holder linearization continuous}`, `main.tex:1572-1635`, with `α₁ ≤ 1`). -/
theorem exists_cont_poly_holder_diff_linearization_euclidean {d : ℕ}
    {A P : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r) {a_sp b_sp : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a_sp b_sp)
    (hnarrow : HasNarrowSpectralBands r k a_sp b_sp)
    (hspec : contPolyDichotomySpectrum (contLyapunovNormFamily hA hdich) A =
      ⋃ i : Fin r, Icc (Real.log (a_sp i) / Real.log 2) (Real.log (b_sp i) / Real.log 2))
    {α₁ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_le_one : α₁ ≤ 1)
    (hα₁_lt : α₁ < spectralHolderBound r k hk_pos hk_lt a_sp b_sp) {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsContPolyC11Perturbation ε η L f → η ≤ η₀ →
      ∃ (H G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R_tilde ϱ ζ_tilde : ℝ),
        0 < R_tilde ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < ζ_tilde ∧
        ContinuousOn (Function.uncurry H)
          (Ici (1 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) ∧
        ContinuousOn (Function.uncurry G)
          (Ici (1 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ x : ℝ → EuclideanSpace ℝ (Fin d), IsSemilinearODESolOnIciOne A f x →
          IsLinearODESolOnIciOne A (fun t ↦ H t (x t))) ∧
        (∀ x : ℝ → EuclideanSpace ℝ (Fin d), IsLinearODESolOnIciOne A x →
          IsSemilinearODESolOnIciOne A f (fun t ↦ G t (x t))) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x, H t (G t x) = x ∧ G t (H t x) = x) ∧
        (∀ t : ℝ, 1 ≤ t → H t 0 = 0 ∧ G t 0 = 0) ∧
        (∀ t : ℝ, 1 ≤ t →
          ((fun x ↦ H t x - x) =o[𝓝 0] (fun x ↦ ‖x‖ ^ (1 + ϱ))) ∧
          ((fun x ↦ G t x - x) =o[𝓝 0] (fun x ↦ ‖x‖ ^ (1 + ϱ)))) ∧
        (∀ c_o > 0, ∃ δ_o > 0, ∀ t : ℝ, 1 ≤ t → ∀ x, ‖x‖ ≤ δ_o / t ^ (3 * ε) →
          ‖H t x - x‖ ≤ c_o * t ^ (ε * (4 + 3 * ϱ)) * ‖x‖ ^ (1 + ϱ) ∧
          ‖G t x - x‖ ≤ c_o * t ^ (ε * (4 + 3 * ϱ)) * ‖x‖ ^ (1 + ϱ)) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x y,
          ‖x‖ ≤ ζ_tilde / t ^ (3 * ε) → ‖y‖ ≤ ζ_tilde / t ^ (3 * ε) →
          ‖H t x - H t y‖ ≤ R_tilde * t ^ (ε * (1 + 3 * α₁)) * ‖x - y‖ ^ α₁ ∧
          ‖G t x - G t y‖ ≤ R_tilde * t ^ (ε * (1 + 3 * α₁)) * ‖x - y‖ ^ α₁) :=
  exists_cont_poly_holder_diff_linearization hA hdich hk_pos hk_lt hband hnarrow hspec
    hα₁_pos hα₁_le_one hα₁_lt hL

end HolderDiffLinearization
end Papers.arxiv_2210_04804
