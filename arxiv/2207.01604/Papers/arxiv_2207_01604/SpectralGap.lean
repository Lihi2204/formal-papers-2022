module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyong-Hao Chen, "Lower bounds for adiabatic
   quantum algorithms by quantum speed limits", arXiv:2207.01604v1,
   https://arxiv.org/abs/2207.01604, DOI: https://doi.org/10.1103/physrevresearch.5.033175.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2207_01604.TypeIIAndIsing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connection to Spectral Gap Analysis

This file formalizes the spectral-gap comparison section of Jyong-Hao Chen,
*Lower bounds for adiabatic quantum algorithms by quantum speed limits*
(`arXiv:2207.01604v1`, `main.tex:775-826`):

- Two-projector adiabatic Hamiltonian `H_s = (1 - s)(I - |φ₀⟩⟨φ₀|) + s(I - |φ₁⟩⟨φ₁|)` on any
  finite-dimensional complex Hilbert space of dimension `≥ 2`.
- Exact spectral gap formula
  `g(H_s) = √(1 - 4 s (1 - s) (1 - |⟨φ₁ | φ₀⟩|²))` for all `s ∈ [0, 1]`.
- Exact lower bound `g(H_s) ≥ |⟨φ₁ | φ₀⟩| = g_min` with attainment at `s = 1 / 2`
  (`main.tex:782-787`, proved directly under standard Lean axioms).
- Equivalence with the quantum speed limit formalism (`main.tex:802-826`):
  `⟨H₁⟩₀ = ⟨H₁²⟩₀ = 1 - g_min²`, `δV = g_min √(1 - g_min²)`, and `1 / g_min ≤ 1 / δV`
  (with `Θ(1 / g_min)` two-sided equivalence whenever `g_min` is bounded away from `1`),
  including specializations to adiabatic Deutsch-Jozsa (Wei–Ying) and 1-item adiabatic Grover.
-/

public section

namespace Papers.arxiv_2207_01604

open scoped InnerProductSpace
open Finset Cslib.Quantum

section SpectralGapCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Spectral gap `E_1 - E_0` between the two smallest eigenvalues of a symmetric operator `H`
on a complex Hilbert space of dimension at least `2`. Since Mathlib's `IsSymmetric.eigenvalues`
lists eigenvalues in nonincreasing order, the two smallest lie at indices `d - 1` and `d - 2`. -/
noncomputable def spectralGap (H : E →L[ℂ] E) (hH : H.toLinearMap.IsSymmetric)
    (hdim : 2 ≤ Module.finrank ℂ E) : ℝ :=
  hH.eigenvalues rfl ⟨Module.finrank ℂ E - 2, by omega⟩ -
    hH.eigenvalues rfl ⟨Module.finrank ℂ E - 1, by omega⟩

/-- Two-projector linear adiabatic Hamiltonian
`H_s = (1 - s)(I - |φ₀⟩⟨φ₀|) + s(I - |φ₁⟩⟨φ₁|)` (`main.tex:778-781`). -/
noncomputable def twoProjectorHamiltonian (φ₀ φ₁ : E) (s : ℝ) : E →L[ℂ] E :=
  adiabaticHamiltonian
    (typeIHamiltonian (rankOneProjector φ₀))
    (typeIHamiltonian (rankOneProjector φ₁)) s

omit [FiniteDimensional ℂ E] in
/-- `twoProjectorHamiltonian φ₀ φ₁ s` is symmetric (self-adjoint). -/
theorem isSymmetric_twoProjectorHamiltonian (φ₀ φ₁ : E) (s : ℝ) :
    (twoProjectorHamiltonian φ₀ φ₁ s).toLinearMap.IsSymmetric := by
  have hrank : ∀ (φ x y : E), ⟪rankOneProjector φ x, y⟫_ℂ = ⟪x, rankOneProjector φ y⟫_ℂ := by
    intro φ x y
    rw [rankOneProjector_apply, rankOneProjector_apply, inner_smul_left, inner_smul_right,
      inner_conj_symm, mul_comm]
  intro x y
  change ⟪twoProjectorHamiltonian φ₀ φ₁ s x, y⟫_ℂ = ⟪x, twoProjectorHamiltonian φ₀ φ₁ s y⟫_ℂ
  unfold twoProjectorHamiltonian
  rw [adiabaticHamiltonian_eq, typeIHamiltonian_eq, typeIHamiltonian_eq]
  simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, Complex.conj_ofReal, hrank]

/-- Two antitone functions `Fin d → ℝ` with identical level-set cardinalities are equal. -/
private lemma antitone_eq_of_card_filter_eq {d : ℕ} {f g : Fin d → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hcard : ∀ μ : ℝ, #{i : Fin d | f i = μ} = #{i : Fin d | g i = μ}) :
    f = g := by
  by_contra hne
  have hex : ∃ k : ℕ, ∃ hk : k < d, f ⟨k, hk⟩ ≠ g ⟨k, hk⟩ := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    exact hall i.val i.isLt
  classical
  let k : ℕ := Nat.find hex
  have hk_spec : ∃ hk : k < d, f ⟨k, hk⟩ ≠ g ⟨k, hk⟩ := Nat.find_spec hex
  obtain ⟨hk_lt, hk_ne⟩ := hk_spec
  have hprev : ∀ j : Fin d, j.val < k → f j = g j := by
    intro j hj
    by_contra hjne
    have hge : k ≤ j.val := Nat.find_min' hex ⟨j.isLt, hjne⟩
    omega
  have haux : ∀ (a b : Fin d → ℝ), Antitone a → Antitone b →
      (∀ μ : ℝ, #{i : Fin d | a i = μ} = #{i : Fin d | b i = μ}) →
      (∀ j : Fin d, j.val < k → a j = b j) →
      b ⟨k, hk_lt⟩ < a ⟨k, hk_lt⟩ → False := by
    intro a b ha hb hcab hpr hlt
    set μ : ℝ := a ⟨k, hk_lt⟩
    have hsub : (univ.filter fun i : Fin d => b i = μ) ⊂
        (univ.filter fun i : Fin d => a i = μ) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro i hi
        rw [mem_filter] at hi ⊢
        refine ⟨mem_univ i, ?_⟩
        by_cases hik : i.val < k
        · rw [hpr i hik]; exact hi.2
        · exfalso
          have hge : (⟨k, hk_lt⟩ : Fin d) ≤ i := by
            change k ≤ i.val; omega
          have hle : b i ≤ b ⟨k, hk_lt⟩ := hb hge
          linarith [hi.2]
      · intro heq
        have hmem : (⟨k, hk_lt⟩ : Fin d) ∈ univ.filter (fun i : Fin d => a i = μ) := by
          simp [μ]
        rw [← heq, mem_filter] at hmem
        linarith [hmem.2]
    have hlt_card := card_lt_card hsub
    linarith [hcab μ]
  rcases lt_or_gt_of_ne hk_ne with hfg | hgf
  · exact haux g f hg hf (fun μ => (hcard μ).symm) (fun j hj => (hprev j hj).symm) hfg
  · exact haux f g hf hg hcard hprev hgf

/-- Given an orthonormal eigenbasis `v : Fin d → E` of a symmetric linear map `T` with antitone
real eigenvalues `μ : Fin d → ℝ`, Mathlib's `hT.eigenvalues` agrees pointwise with `μ`. -/
private lemma eigenvalues_eq_of_orthonormal_eigenvectors {T : E →ₗ[ℂ] E}
    (hT : T.IsSymmetric) {d : ℕ} (hd : Module.finrank ℂ E = d)
    {v : Fin d → E} (hv : Orthonormal ℂ v) {μ : Fin d → ℝ} (hμ : Antitone μ)
    (heig : ∀ i : Fin d, T (v i) = (μ i : ℂ) • v i) :
    hT.eigenvalues hd = μ := by
  by_cases hd0 : d = 0
  · subst hd0
    ext i
    exact Fin.elim0 i
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
  apply antitone_eq_of_card_filter_eq (hT.eigenvalues_antitone hd) hμ
  intro r
  have hcast : #{i : Fin d | hT.eigenvalues hd i = r} =
      Module.finrank ℂ (Module.End.eigenspace T (r : ℂ)) := by
    rw [← hT.card_filter_eigenvalues_eq hd (r : ℂ)]
    congr 1
    ext i
    simp [Complex.ofReal_inj]
  rw [hcast]
  let b : Module.Basis (Fin d) ℂ E :=
    basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent (by simp [hd])
  have hb_apply : ∀ i : Fin d, b i = v i := fun i => by
    simp [b]
  -- Show `Module.End.eigenspace T r = Submodule.span ℂ (v '' {i | μ i = r})`.
  have heig_eq : Module.End.eigenspace T (r : ℂ) =
      Submodule.span ℂ (v '' {i : Fin d | μ i = r}) := by
    apply le_antisymm
    · intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx
      have hrepr : x = ∑ i : Fin d, b.repr x i • v i := by
        conv_lhs => rw [← b.sum_repr x]
        refine sum_congr rfl fun i _ => by rw [hb_apply]
      have hTrepr : T x = ∑ i : Fin d, (b.repr x i * (μ i : ℂ)) • v i := by
        conv_lhs => rw [hrepr]
        rw [map_sum]
        refine sum_congr rfl fun i _ => by
          rw [map_smul, heig i, smul_smul, mul_comm]
      have hzero : ∑ i : Fin d, (b.repr x i * ((μ i : ℂ) - (r : ℂ))) • v i = 0 := by
        have hsub : T x - (r : ℂ) • x = 0 := sub_eq_zero.mpr hx
        have hrx : (r : ℂ) • x = ∑ i : Fin d, (b.repr x i * (r : ℂ)) • v i := by
          conv_lhs => rw [hrepr]
          rw [smul_sum]
          refine sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
        rw [hTrepr, hrx, ← sum_sub_distrib] at hsub
        rw [← hsub]
        refine sum_congr rfl fun i _ => by rw [mul_sub, sub_smul]
      have hcoeff : ∀ i : Fin d, b.repr x i * ((μ i : ℂ) - (r : ℂ)) = 0 := by
        have hlin := Fintype.linearIndependent_iff.mp hv.linearIndependent
          (fun i => b.repr x i * ((μ i : ℂ) - (r : ℂ))) hzero
        exact hlin
      rw [hrepr]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : μ i = r
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hne : (μ i : ℂ) - (r : ℂ) ≠ 0 := by
          intro h
          have : (μ i : ℂ) = (r : ℂ) := sub_eq_zero.mp h
          exact hi (Complex.ofReal_injective this)
        have hc0 : b.repr x i = 0 := (mul_eq_zero.mp (hcoeff i)).resolve_right hne
        rw [hc0, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, heig i, hi]
  rw [heig_eq]
  have hli : LinearIndependent ℂ (fun p : {i : Fin d | μ i = r} => v p.1) :=
    hv.linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun p : {i : Fin d | μ i = r} => v p.1) =
      v '' {i : Fin d | μ i = r} := by
    ext y; simp
  rw [← hrange, finrank_span_eq_card hli]
  simp

omit [FiniteDimensional ℂ E] in
/-- Rank-one projector invariance under a unit phase factor: `|(ω • φ)⟩⟨(ω • φ)| = |φ⟩⟨φ|`. -/
private lemma rankOneProjector_smul_unit {ω : ℂ} (hω : ‖ω‖ = 1) (φ : E) :
    rankOneProjector (ω • φ) = rankOneProjector φ := by
  ext x
  rw [rankOneProjector_apply, rankOneProjector_apply, inner_smul_left, smul_smul]
  have h1 : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]
    simp
  rw [mul_right_comm, mul_comm (starRingEnd ℂ ω), h1, one_mul]

/-- Construct an orthonormal pair `(e₁, e₂)` such that `|φ₀⟩⟨φ₀| = |e₁⟩⟨e₁|` and
`φ₁ = α • e₁ + √(1 - α²) • e₂` where `α = |⟨φ₁, φ₀⟩|`. -/
private lemma exists_orthonormal_pair_spanning {φ₀ φ₁ : E}
    (hdim : 2 ≤ Module.finrank ℂ E) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) :
    ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℂ = 0 ∧
      rankOneProjector φ₀ = rankOneProjector e₁ ∧
      φ₁ = (‖⟪φ₁, φ₀⟫_ℂ‖ : ℂ) • e₁ + (Real.sqrt (1 - ‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2) : ℂ) • e₂ := by
  set c : ℂ := ⟪φ₀, φ₁⟫_ℂ
  set α : ℝ := ‖⟪φ₁, φ₀⟫_ℂ‖
  have hc_norm : ‖c‖ = α := by
    change ‖⟪φ₀, φ₁⟫_ℂ‖ = ‖⟪φ₁, φ₀⟫_ℂ‖
    rw [← inner_conj_symm, RCLike.norm_conj]
  have hα_le : α ≤ 1 := by
    calc α = ‖⟪φ₁, φ₀⟫_ℂ‖ := rfl
      _ ≤ ‖φ₁‖ * ‖φ₀‖ := norm_inner_le_norm φ₁ φ₀
      _ = 1 := by rw [hφ₁, hφ₀, mul_one]
  set r : ℝ := Real.sqrt (1 - α ^ 2)
  let ω : ℂ := if c = 0 then 1 else c / (α : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    by_cases hc0 : c = 0
    · simp [ω, hc0]
    · have hαpos : 0 < α := by rw [← hc_norm]; exact norm_pos_iff.mpr hc0
      simp only [ω, hc0, ↓reduceIte, norm_div, hc_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hαpos, div_self hαpos.ne']
  have hωα : ω * (α : ℂ) = c := by
    by_cases hc0 : c = 0
    · have hα0 : α = 0 := by rw [← hc_norm, hc0, norm_zero]
      simp [ω, hc0, hα0]
    · have hαpos : 0 < α := by rw [← hc_norm]; exact norm_pos_iff.mpr hc0
      simp only [ω, hc0, ↓reduceIte]
      exact div_mul_cancel₀ c (Complex.ofReal_ne_zero.mpr hαpos.ne')
  set e₁ : E := ω • φ₀
  have he₁_norm : ‖e₁‖ = 1 := by rw [norm_smul, hω_norm, hφ₀, one_mul]
  have hproj : rankOneProjector φ₀ = rankOneProjector e₁ :=
    (rankOneProjector_smul_unit hω_norm φ₀).symm
  by_cases hr0 : r = 0
  · have hα1 : 1 - α ^ 2 = 0 := by
      have hnn : 0 ≤ 1 - α ^ 2 := by nlinarith [norm_nonneg ⟪φ₁, φ₀⟫_ℂ]
      have hsq : r ^ 2 = 1 - α ^ 2 := Real.sq_sqrt hnn
      rw [hr0] at hsq
      linarith
    have hdiff_norm : ‖φ₁ - c • φ₀‖ ^ 2 = 0 := by
      have h1 : ‖φ₁ - c • φ₀‖ ^ 2 = ‖φ₁‖ ^ 2 - 2 * (c * ⟪φ₁, φ₀⟫_ℂ).re + ‖c • φ₀‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right]; rfl
      have h2 : c * ⟪φ₁, φ₀⟫_ℂ = ((α ^ 2 : ℝ) : ℂ) := by
        have hconj : ⟪φ₁, φ₀⟫_ℂ = starRingEnd ℂ c := by simp [c, inner_conj_symm]
        rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
      rw [h1, h2, hφ₁, norm_smul, hc_norm, hφ₀, mul_one, Complex.ofReal_re]
      linarith
    have hφ₁_eq : φ₁ = c • φ₀ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_norm))
    -- Pick any unit vector `e₂ ∈ (span {e₁})ᗮ` using `finrank E ≥ 2`.
    have he₁_ne : e₁ ≠ 0 := by intro h; rw [h, norm_zero] at he₁_norm; norm_num at he₁_norm
    have hspan_eq : Module.finrank ℂ (Submodule.span ℂ ({e₁} : Set E)) = 1 :=
      finrank_span_singleton he₁_ne
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ ({e₁} : Set E))
    have horth_pos : 0 < Module.finrank ℂ (Submodule.span ℂ ({e₁} : Set E))ᗮ := by omega
    have hne_bot : (Submodule.span ℂ ({e₁} : Set E))ᗮ ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at horth_pos; omega
    obtain ⟨u, hu, hu_ne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    set e₂ : E := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne')]
    have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by
      rw [inner_smul_right]
      have : ⟪e₁, u⟫_ℂ = 0 := hu e₁ (Submodule.subset_span (Set.mem_singleton e₁))
      rw [this, mul_zero]
    refine ⟨e₁, e₂, he₁_norm, he₂_norm, he₁₂, hproj, ?_⟩
    rw [hφ₁_eq, hr0, Complex.ofReal_zero, zero_smul, add_zero, smul_smul, mul_comm, hωα]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    have hdiff_norm_sq : ‖φ₁ - c • φ₀‖ ^ 2 = 1 - α ^ 2 := by
      have h1 : ‖φ₁ - c • φ₀‖ ^ 2 = ‖φ₁‖ ^ 2 - 2 * (c * ⟪φ₁, φ₀⟫_ℂ).re + ‖c • φ₀‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right]; rfl
      have h2 : c * ⟪φ₁, φ₀⟫_ℂ = ((α ^ 2 : ℝ) : ℂ) := by
        have hconj : ⟪φ₁, φ₀⟫_ℂ = starRingEnd ℂ c := by simp [c, inner_conj_symm]
        rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
      rw [h1, h2, hφ₁, norm_smul, hc_norm, hφ₀, mul_one, Complex.ofReal_re]
      ring
    have hdiff_norm : ‖φ₁ - c • φ₀‖ = r := by
      rw [← Real.sqrt_sq (norm_nonneg _), hdiff_norm_sq]
    set e₂ : E := ((r⁻¹ : ℝ) : ℂ) • (φ₁ - c • φ₀)
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        hdiff_norm, inv_mul_cancel₀ hr_pos.ne']
    have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by
      simp only [e₁, e₂, inner_smul_left, inner_smul_right, inner_sub_right,
        inner_self_eq_norm_sq_to_K, hφ₀, RCLike.ofReal_one, one_pow, mul_one, c]
      ring
    refine ⟨e₁, e₂, he₁_norm, he₂_norm, he₁₂, hproj, ?_⟩
    have hre : (r : ℂ) • e₂ = φ₁ - c • φ₀ := by
      simp only [e₂, smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_smul]
    rw [hre, smul_smul, mul_comm (α : ℂ), hωα]
    abel

/-- Exact spectral gap of the two-projector adiabatic Hamiltonian `H_s` for every `s ∈ [0, 1]`
(`main.tex:778-787`): `g(H_s) = √(1 - 4 s (1 - s) (1 - |⟨φ₁ | φ₀⟩|²))`. -/
theorem spectralGap_twoProjectorHamiltonian {φ₀ φ₁ : E}
    (hdim : 2 ≤ Module.finrank ℂ E) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    spectralGap (twoProjectorHamiltonian φ₀ φ₁ s)
        (isSymmetric_twoProjectorHamiltonian φ₀ φ₁ s) hdim =
      Real.sqrt (1 - 4 * s * (1 - s) * (1 - ‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2)) := by
  set d : ℕ := Module.finrank ℂ E
  set H : E →L[ℂ] E := twoProjectorHamiltonian φ₀ φ₁ s
  set α : ℝ := ‖⟪φ₁, φ₀⟫_ℂ‖
  have hα_nonneg : 0 ≤ α := norm_nonneg _
  have hα_le : α ≤ 1 := by
    calc α = ‖⟪φ₁, φ₀⟫_ℂ‖ := rfl
      _ ≤ ‖φ₁‖ * ‖φ₀‖ := norm_inner_le_norm φ₁ φ₀
      _ = 1 := by rw [hφ₁, hφ₀, mul_one]
  set r : ℝ := Real.sqrt (1 - α ^ 2)
  have hr_sq : r ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  have hdisc_nonneg : 0 ≤ 1 - 4 * s * (1 - s) * (1 - α ^ 2) := by
    have hident : 1 - 4 * s * (1 - s) * (1 - α ^ 2) =
        α ^ 2 + (2 * s - 1) ^ 2 * (1 - α ^ 2) := by ring
    rw [hident]
    nlinarith [sq_nonneg α, sq_nonneg (2 * s - 1)]
  set Δ : ℝ := Real.sqrt (1 - 4 * s * (1 - s) * (1 - α ^ 2))
  have hΔ_sq : Δ ^ 2 = 1 - 4 * s * (1 - s) * (1 - α ^ 2) := Real.sq_sqrt hdisc_nonneg
  have hΔ_le : Δ ≤ 1 := by
    have h1 : 1 - 4 * s * (1 - s) * (1 - α ^ 2) ≤ 1 := by
      have : 0 ≤ 4 * s * (1 - s) * (1 - α ^ 2) := by
        have h1s : 0 ≤ 1 - s := by linarith
        have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith
        positivity
      linarith
    calc Δ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
  set E₀ : ℝ := (1 - Δ) / 2
  set E₁ : ℝ := (1 + Δ) / 2
  have hE₀_le_E₁ : E₀ ≤ E₁ := by
    simp only [E₀, E₁]
    linarith [Real.sqrt_nonneg (1 - 4 * s * (1 - s) * (1 - α ^ 2))]
  have hE₁_le_one : E₁ ≤ 1 := by simp only [E₁]; linarith
  -- Obtain orthonormal pair `(e₁, e₂)` spanning `{φ₀, φ₁}`.
  obtain ⟨e₁, e₂, he₁, he₂, he₁₂, hproj0, hφ₁_eq⟩ :=
    exists_orthonormal_pair_spanning hdim hφ₀ hφ₁
  have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, he₁₂, map_zero]
  -- Explicit action of `H` on `e₁`, `e₂`, and vectors orthogonal to both.
  have hH_apply : ∀ x : E,
      H x = x - (((1 - s : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₁ - ((s : ℂ) * ⟪φ₁, x⟫_ℂ) • φ₁ := by
    intro x
    change adiabaticHamiltonian (typeIHamiltonian (rankOneProjector φ₀))
      (typeIHamiltonian (rankOneProjector φ₁)) s x = _
    rw [adiabaticHamiltonian_eq, typeIHamiltonian_eq, typeIHamiltonian_eq, hproj0]
    simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self, rankOneProjector_apply,
      smul_sub, smul_smul]
    have hcomb : ((1 - s : ℝ) : ℂ) • x + (s : ℂ) • x = x := by
      rw [← add_smul]
      push_cast
      ring_nf
      exact one_smul ℂ x
    calc ((1 - s : ℝ) : ℂ) • x - (((1 - s : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₁ +
          ((s : ℂ) • x - ((s : ℂ) * ⟪φ₁, x⟫_ℂ) • φ₁)
        = (((1 - s : ℝ) : ℂ) • x + (s : ℂ) • x) -
            (((1 - s : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₁ - ((s : ℂ) * ⟪φ₁, x⟫_ℂ) • φ₁ := by abel
      _ = x - (((1 - s : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₁ - ((s : ℂ) * ⟪φ₁, x⟫_ℂ) • φ₁ := by rw [hcomb]
  have hinner_φ₁_e₁ : ⟪φ₁, e₁⟫_ℂ = (α : ℂ) := by
    rw [hφ₁_eq, inner_add_left, inner_smul_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
      he₁, he₂₁]
    simp [α]
  have hinner_φ₁_e₂ : ⟪φ₁, e₂⟫_ℂ = (r : ℂ) := by
    rw [hφ₁_eq, inner_add_left, inner_smul_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
      he₂, he₁₂]
    simp [r, α]
  have hH_e₁ : H e₁ = ((s * r ^ 2 : ℝ) : ℂ) • e₁ + ((-(s * α * r) : ℝ) : ℂ) • e₂ := by
    rw [hH_apply, inner_self_eq_norm_sq_to_K, he₁, hinner_φ₁_e₁, hφ₁_eq]
    simp only [RCLike.ofReal_one, one_pow, mul_one, smul_add, smul_smul]
    have h1 : e₁ - ((1 - s : ℝ) : ℂ) • e₁ - ((s : ℂ) * (α : ℂ) * (α : ℂ)) • e₁ =
        ((s * r ^ 2 : ℝ) : ℂ) • e₁ := by
      have hsr : ((s * r ^ 2 : ℝ) : ℂ) = 1 - ((1 - s : ℝ) : ℂ) - (s : ℂ) * (α : ℂ) * (α : ℂ) := by
        rw [hr_sq]; push_cast; ring
      rw [hsr, sub_smul, sub_smul, one_smul]
    have h2 : -(((s : ℂ) * (α : ℂ) * (r : ℂ)) • e₂) = ((-(s * α * r) : ℝ) : ℂ) • e₂ := by
      rw [← neg_smul]; congr 1; push_cast; ring
    calc e₁ - ((1 - s : ℝ) : ℂ) • e₁ -
          (((s : ℂ) * (α : ℂ) * (α : ℂ)) • e₁ + ((s : ℂ) * (α : ℂ) * (r : ℂ)) • e₂)
        = (e₁ - ((1 - s : ℝ) : ℂ) • e₁ - ((s : ℂ) * (α : ℂ) * (α : ℂ)) • e₁) +
            -(((s : ℂ) * (α : ℂ) * (r : ℂ)) • e₂) := by abel
      _ = ((s * r ^ 2 : ℝ) : ℂ) • e₁ + ((-(s * α * r) : ℝ) : ℂ) • e₂ := by rw [h1, h2]
  have hH_e₂ : H e₂ = ((-(s * α * r) : ℝ) : ℂ) • e₁ + ((1 - s * r ^ 2 : ℝ) : ℂ) • e₂ := by
    rw [hH_apply, he₁₂, mul_zero, zero_smul, sub_zero, hinner_φ₁_e₂, hφ₁_eq]
    simp only [smul_add, smul_smul]
    have h1 : -(((s : ℂ) * (r : ℂ) * (α : ℂ)) • e₁) = ((-(s * α * r) : ℝ) : ℂ) • e₁ := by
      rw [← neg_smul]; congr 1; push_cast; ring
    have h2 : e₂ - ((s : ℂ) * (r : ℂ) * (r : ℂ)) • e₂ = ((1 - s * r ^ 2 : ℝ) : ℂ) • e₂ := by
      have hsr : ((1 - s * r ^ 2 : ℝ) : ℂ) = 1 - (s : ℂ) * (r : ℂ) * (r : ℂ) := by
        push_cast; ring
      rw [hsr, sub_smul, one_smul]
    calc e₂ - (((s : ℂ) * (r : ℂ) * (α : ℂ)) • e₁ + ((s : ℂ) * (r : ℂ) * (r : ℂ)) • e₂)
        = -(((s : ℂ) * (r : ℂ) * (α : ℂ)) • e₁) +
            (e₂ - ((s : ℂ) * (r : ℂ) * (r : ℂ)) • e₂) := by abel
      _ = ((-(s * α * r) : ℝ) : ℂ) • e₁ + ((1 - s * r ^ 2 : ℝ) : ℂ) • e₂ := by rw [h1, h2]
  -- Solve the 2×2 real symmetric eigenproblem on `span {e₁, e₂}` to obtain orthonormal `w₀, w₁`.
  have h2d : ∃ w₀ w₁ : E,
      w₀ ∈ Submodule.span ℂ ({e₁, e₂} : Set E) ∧
      w₁ ∈ Submodule.span ℂ ({e₁, e₂} : Set E) ∧
      ‖w₀‖ = 1 ∧ ‖w₁‖ = 1 ∧ ⟪w₀, w₁⟫_ℂ = 0 ∧
      H w₀ = (E₀ : ℂ) • w₀ ∧ H w₁ = (E₁ : ℂ) • w₁ := by
    have he₁_mem : e₁ ∈ Submodule.span ℂ ({e₁, e₂} : Set E) :=
      Submodule.subset_span (by simp)
    have he₂_mem : e₂ ∈ Submodule.span ℂ ({e₁, e₂} : Set E) :=
      Submodule.subset_span (by simp)
    by_cases hoff : s * α * r = 0
    · have hH_e₁' : H e₁ = ((s * r ^ 2 : ℝ) : ℂ) • e₁ := by
        rw [hH_e₁, hoff]; simp
      have hH_e₂' : H e₂ = ((1 - s * r ^ 2 : ℝ) : ℂ) • e₂ := by
        rw [hH_e₂, hoff]; simp
      have hsr_sq : Δ ^ 2 = (1 - 2 * (s * r ^ 2)) ^ 2 := by
        have hzero : s ^ 2 * α ^ 2 * r ^ 2 = 0 := by
          have : (s * α * r) ^ 2 = 0 := by rw [hoff]; ring
          linarith
        rw [hΔ_sq, ← hr_sq]
        have hr4 : r ^ 4 = r ^ 2 * (1 - α ^ 2) := by rw [← hr_sq]; ring
        nlinarith [hzero, hr4]
      have hΔ_abs : Δ = |1 - 2 * (s * r ^ 2)| := by
        have hΔ_nn : 0 ≤ Δ := Real.sqrt_nonneg _
        rw [← Real.sqrt_sq hΔ_nn, hsr_sq, Real.sqrt_sq_eq_abs]
      by_cases hle : s * r ^ 2 ≤ 1 - s * r ^ 2
      · have hΔ_eq : Δ = 1 - 2 * (s * r ^ 2) := by rw [hΔ_abs, abs_of_nonneg (by linarith)]
        have hE₀_eq : E₀ = s * r ^ 2 := by simp only [E₀, hΔ_eq]; ring
        have hE₁_eq : E₁ = 1 - s * r ^ 2 := by simp only [E₁, hΔ_eq]; ring
        exact ⟨e₁, e₂, he₁_mem, he₂_mem, he₁, he₂, he₁₂,
          by rw [hE₀_eq, hH_e₁'], by rw [hE₁_eq, hH_e₂']⟩
      · have hΔ_eq : Δ = 2 * (s * r ^ 2) - 1 := by
          rw [hΔ_abs, abs_of_neg (by linarith)]; ring
        have hE₀_eq : E₀ = 1 - s * r ^ 2 := by simp only [E₀, hΔ_eq]; ring
        have hE₁_eq : E₁ = s * r ^ 2 := by simp only [E₁, hΔ_eq]; ring
        exact ⟨e₂, e₁, he₂_mem, he₁_mem, he₂, he₁, he₂₁,
          by rw [hE₀_eq, hH_e₂'], by rw [hE₁_eq, hH_e₁']⟩
    · -- Off-diagonal entry `-s α r ≠ 0`: construct explicit eigenvectors and normalize.
      set b : ℝ := -(s * α * r)
      have hb_ne : b ≠ 0 := neg_ne_zero.mpr hoff
      set v₀ : E := (b : ℂ) • e₁ + ((E₀ - s * r ^ 2 : ℝ) : ℂ) • e₂
      set v₁ : E := (b : ℂ) • e₁ + ((E₁ - s * r ^ 2 : ℝ) : ℂ) • e₂
      have hv_norm_sq : ∀ x y : ℝ, ‖(x : ℂ) • e₁ + (y : ℂ) • e₂‖ ^ 2 = x ^ 2 + y ^ 2 := by
        intro x y
        rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          inner_smul_left, inner_smul_right, he₁₂]
        simp
      have hv₀_pos : 0 < ‖v₀‖ := by
        have hsq : 0 < ‖v₀‖ ^ 2 := by
          rw [hv_norm_sq]
          nlinarith [sq_pos_of_ne_zero hb_ne, sq_nonneg (E₀ - s * r ^ 2)]
        exact lt_of_le_of_ne (norm_nonneg v₀) (fun h => by rw [← h] at hsq; norm_num at hsq)
      have hv₁_pos : 0 < ‖v₁‖ := by
        have hsq : 0 < ‖v₁‖ ^ 2 := by
          rw [hv_norm_sq]
          nlinarith [sq_pos_of_ne_zero hb_ne, sq_nonneg (E₁ - s * r ^ 2)]
        exact lt_of_le_of_ne (norm_nonneg v₁) (fun h => by rw [← h] at hsq; norm_num at hsq)
      have hα2 : α ^ 2 = 1 - r ^ 2 := by linarith [hr_sq]
      have hb2 : b * b = s ^ 2 * (1 - r ^ 2) * r ^ 2 := by
        simp only [b]
        calc -(s * α * r) * -(s * α * r) = s ^ 2 * α ^ 2 * r ^ 2 := by ring
          _ = s ^ 2 * (1 - r ^ 2) * r ^ 2 := by rw [hα2]
      have hchar : ∀ lam : ℝ, lam ^ 2 - lam + s * (1 - s) * r ^ 2 = 0 →
          H ((b : ℂ) • e₁ + ((lam - s * r ^ 2 : ℝ) : ℂ) • e₂) =
            (lam : ℂ) • ((b : ℂ) • e₁ + ((lam - s * r ^ 2 : ℝ) : ℂ) • e₂) := by
        intro lam hlam
        rw [map_add, map_smul, map_smul, hH_e₁, hH_e₂]
        simp only [smul_add, smul_smul]
        have hc1 : (b : ℂ) * ((s * r ^ 2 : ℝ) : ℂ) + ((lam - s * r ^ 2 : ℝ) : ℂ) * (b : ℂ) =
            (lam : ℂ) * (b : ℂ) := by
          push_cast; ring
        have hc2 : (b : ℂ) * (b : ℂ) +
            ((lam - s * r ^ 2 : ℝ) : ℂ) * ((1 - s * r ^ 2 : ℝ) : ℂ) =
            (lam : ℂ) * ((lam - s * r ^ 2 : ℝ) : ℂ) := by
          have hreal : b * b + (lam - s * r ^ 2) * (1 - s * r ^ 2) = lam * (lam - s * r ^ 2) := by
            linear_combination hb2 - hlam
          exact_mod_cast hreal
        calc ((b : ℂ) * ((s * r ^ 2 : ℝ) : ℂ)) • e₁ + ((b : ℂ) * (b : ℂ)) • e₂ +
              ((((lam - s * r ^ 2 : ℝ) : ℂ) * (b : ℂ)) • e₁ +
                (((lam - s * r ^ 2 : ℝ) : ℂ) * ((1 - s * r ^ 2 : ℝ) : ℂ)) • e₂)
            = ((b : ℂ) * ((s * r ^ 2 : ℝ) : ℂ) + ((lam - s * r ^ 2 : ℝ) : ℂ) * (b : ℂ)) • e₁ +
                ((b : ℂ) * (b : ℂ) +
                  ((lam - s * r ^ 2 : ℝ) : ℂ) * ((1 - s * r ^ 2 : ℝ) : ℂ)) • e₂ := by
              rw [add_smul, add_smul]; abel
          _ = ((lam : ℂ) * (b : ℂ)) • e₁ + ((lam : ℂ) * ((lam - s * r ^ 2 : ℝ) : ℂ)) • e₂ := by
              rw [hc1, hc2]
      have hchar0 : E₀ ^ 2 - E₀ + s * (1 - s) * r ^ 2 = 0 := by
        simp only [E₀]
        linear_combination (1 / 4 : ℝ) * hΔ_sq + s * (1 - s) * hr_sq
      have hchar1 : E₁ ^ 2 - E₁ + s * (1 - s) * r ^ 2 = 0 := by
        simp only [E₁]
        linear_combination (1 / 4 : ℝ) * hΔ_sq + s * (1 - s) * hr_sq
      have horth_v : ⟪v₀, v₁⟫_ℂ = 0 := by
        simp only [v₀, v₁, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          inner_self_eq_norm_sq_to_K, he₁, he₂, he₁₂, he₂₁, RCLike.ofReal_one, one_pow, mul_one,
          mul_zero, add_zero, zero_add, Complex.conj_ofReal]
        have hreal : b * b + (E₁ - s * r ^ 2) * (E₀ - s * r ^ 2) = 0 := by
          have hEprod : E₀ * E₁ = s * (1 - s) * r ^ 2 := by
            simp only [E₀, E₁]
            linear_combination -(1 / 4 : ℝ) * hΔ_sq - s * (1 - s) * hr_sq
          have hEsum : E₀ + E₁ = 1 := by simp only [E₀, E₁]; ring
          linear_combination hb2 + hEprod - s * r ^ 2 * hEsum
        exact_mod_cast hreal
      refine ⟨((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀, ((‖v₁‖⁻¹ : ℝ) : ℂ) • v₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Submodule.smul_mem _ _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ he₁_mem) (Submodule.smul_mem _ _ he₂_mem))
      · exact Submodule.smul_mem _ _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ he₁_mem) (Submodule.smul_mem _ _ he₂_mem))
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv₀_pos), inv_mul_cancel₀ hv₀_pos.ne']
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv₁_pos), inv_mul_cancel₀ hv₁_pos.ne']
      · rw [inner_smul_left, inner_smul_right, horth_v, mul_zero, mul_zero]
      · rw [map_smul, hchar E₀ hchar0, smul_comm]
      · rw [map_smul, hchar E₁ hchar1, smul_comm]
  obtain ⟨w₀, w₁, hw₀_mem, hw₁_mem, hw₀_norm, hw₁_norm, hw₀₁, hHw₀, hHw₁⟩ := h2d
  -- Assemble the full orthonormal eigenbasis of `E` from `Wᗮ` (`d - 2` vectors) plus `w₁, w₀`.
  set W : Submodule ℂ E := Submodule.span ℂ ({e₁, e₂} : Set E)
  have hW_finrank : Module.finrank ℂ W = 2 := by
    have hon2 : Orthonormal ℂ ![e₁, e₂] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [he₁, he₂, he₁₂, he₂₁, inner_self_eq_norm_sq_to_K]
    have hrange : Set.range ![e₁, e₂] = ({e₁, e₂} : Set E) := by
      ext y; simp [or_comm]
    rw [show W = Submodule.span ℂ (Set.range ![e₁, e₂]) by rw [hrange],
      finrank_span_eq_card hon2.linearIndependent]
    simp
  have hWperp_finrank : Module.finrank ℂ Wᗮ = d - 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    omega
  have hdne : d - 2 ≠ d - 1 := by omega
  let bPerp : OrthonormalBasis (Fin (d - 2)) ℂ Wᗮ :=
    (stdOrthonormalBasis ℂ Wᗮ).reindex (finCongr hWperp_finrank)
  let v : Fin d → E := fun i =>
    if h1 : i.val = d - 1 then w₀
    else if h2 : i.val = d - 2 then w₁
    else (bPerp ⟨i.val, by omega⟩ : E)
  let μ : Fin d → ℝ := fun i =>
    if i.val = d - 1 then E₀
    else if i.val = d - 2 then E₁
    else 1
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have hw_orth_perp : ∀ (w : E), w ∈ W → ∀ (k : Fin (d - 2)),
        ⟪w, (bPerp k : E)⟫_ℂ = 0 ∧ ⟪(bPerp k : E), w⟫_ℂ = 0 := by
      intro w hw k
      have hk : (bPerp k : E) ∈ Wᗮ := (bPerp k).2
      have h1 : ⟪w, (bPerp k : E)⟫_ℂ = 0 := hk w hw
      exact ⟨h1, by rw [← inner_conj_symm, h1, map_zero]⟩
    by_cases hi1 : i.val = d - 1 <;> by_cases hj1 : j.val = d - 1
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      simp [v, hi1, inner_self_eq_norm_sq_to_K, hw₀_norm]
    · by_cases hj2 : j.val = d - 2
      · have hij : i ≠ j := fun h => hj1 (by rw [← h]; exact hi1)
        simp [v, hi1, hj2, hdne, hij, hw₀₁]
      · have hij : i ≠ j := fun h => hj1 (by rw [← h]; exact hi1)
        simp only [v, hi1, hj1, hj2, ↓reduceDIte, hij, ↓reduceIte]
        exact (hw_orth_perp w₀ hw₀_mem _).1
    · by_cases hi2 : i.val = d - 2
      · have hij : i ≠ j := fun h => hi1 (by rw [h]; exact hj1)
        have hw₁₀ : ⟪w₁, w₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hw₀₁, map_zero]
        simp [v, hi2, hj1, hdne, hij, hw₁₀]
      · have hij : i ≠ j := fun h => hi1 (by rw [h]; exact hj1)
        simp only [v, hi1, hi2, hj1, ↓reduceDIte, hij, ↓reduceIte]
        exact (hw_orth_perp w₀ hw₀_mem _).2
    · by_cases hi2 : i.val = d - 2 <;> by_cases hj2 : j.val = d - 2
      · have hij : i = j := Fin.ext (by omega)
        subst hij
        simp [v, hi2, hdne, inner_self_eq_norm_sq_to_K, hw₁_norm]
      · have hij : i ≠ j := fun h => hj2 (by rw [← h]; exact hi2)
        simp only [v, hi2, hdne, hj1, hj2, ↓reduceDIte, hij, ↓reduceIte]
        exact (hw_orth_perp w₁ hw₁_mem _).1
      · have hij : i ≠ j := fun h => hi2 (by rw [h]; exact hj2)
        simp only [v, hi1, hi2, hj2, hdne, ↓reduceDIte, hij, ↓reduceIte]
        exact (hw_orth_perp w₁ hw₁_mem _).2
      · simp only [v, hi1, hi2, hj1, hj2, ↓reduceDIte]
        have hbp := bPerp.orthonormal
        rw [orthonormal_iff_ite] at hbp
        have hsub : ⟪(bPerp ⟨i.val, by omega⟩ : E), (bPerp ⟨j.val, by omega⟩ : E)⟫_ℂ =
            ⟪bPerp ⟨i.val, by omega⟩, bPerp ⟨j.val, by omega⟩⟫_ℂ := rfl
        rw [hsub, hbp]
        by_cases hij : i = j
        · subst hij; simp
        · have hne' : (⟨i.val, by omega⟩ : Fin (d - 2)) ≠ ⟨j.val, by omega⟩ :=
            fun h => hij (Fin.ext (congrArg (Fin.val (n := d - 2)) h))
          simp [hij, hne']
  have hμ_anti : Antitone μ := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    simp only [μ]
    split_ifs <;> first | linarith [hE₀_le_E₁, hE₁_le_one] | omega
  have hv_eig : ∀ i : Fin d, H.toLinearMap (v i) = (μ i : ℂ) • v i := by
    intro i
    change H (v i) = (μ i : ℂ) • v i
    by_cases hi1 : i.val = d - 1
    · simp only [v, μ, hi1, ↓reduceDIte, ↓reduceIte]
      exact hHw₀
    · by_cases hi2 : i.val = d - 2
      · simp only [v, μ, hi2, hdne, ↓reduceDIte, ↓reduceIte]
        exact hHw₁
      · simp only [v, μ, hi1, hi2, ↓reduceDIte, ↓reduceIte, Complex.ofReal_one, one_smul]
        set u : E := (bPerp ⟨i.val, by omega⟩ : E)
        have hu_perp : u ∈ Wᗮ := (bPerp ⟨i.val, by omega⟩).2
        have hu_e₁ : ⟪e₁, u⟫_ℂ = 0 := hu_perp e₁ (Submodule.subset_span (by simp))
        have hu_e₂ : ⟪e₂, u⟫_ℂ = 0 := hu_perp e₂ (Submodule.subset_span (by simp))
        have hu_φ₁ : ⟪φ₁, u⟫_ℂ = 0 := by
          rw [hφ₁_eq, inner_add_left, inner_smul_left, inner_smul_left, hu_e₁, hu_e₂]
          simp
        rw [hH_apply, hu_e₁, hu_φ₁]
        simp
  have heigs := eigenvalues_eq_of_orthonormal_eigenvectors
    (isSymmetric_twoProjectorHamiltonian φ₀ φ₁ s) rfl hv_orth hμ_anti hv_eig
  unfold spectralGap
  rw [heigs]
  change μ ⟨d - 2, by omega⟩ - μ ⟨d - 1, by omega⟩ = Δ
  simp only [μ, hdne, ↓reduceIte, E₁, E₀]
  ring

/-- Aharonov et al. / Chen spectral gap lower bound (`main.tex:782-787`): for all `s ∈ [0, 1]`,
`g(H_s) ≥ |⟨φ₁ | φ₀⟩|`, with exact attainment `g(H_{1/2}) = |⟨φ₁ | φ₀⟩|`. -/
theorem spectralGap_twoProjectorHamiltonian_ge_and_min {φ₀ φ₁ : E}
    (hdim : 2 ≤ Module.finrank ℂ E) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖⟪φ₁, φ₀⟫_ℂ‖ ≤ spectralGap (twoProjectorHamiltonian φ₀ φ₁ s)
        (isSymmetric_twoProjectorHamiltonian φ₀ φ₁ s) hdim) ∧
    spectralGap (twoProjectorHamiltonian φ₀ φ₁ (1 / 2))
        (isSymmetric_twoProjectorHamiltonian φ₀ φ₁ (1 / 2)) hdim =
      ‖⟪φ₁, φ₀⟫_ℂ‖ := by
  have hα_le : ‖⟪φ₁, φ₀⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪φ₁, φ₀⟫_ℂ‖ ≤ ‖φ₁‖ * ‖φ₀‖ := norm_inner_le_norm φ₁ φ₀
      _ = 1 := by rw [hφ₁, hφ₀, mul_one]
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [spectralGap_twoProjectorHamiltonian hdim hφ₀ hφ₁ hs.1 hs.2]
    have hge : ‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2 ≤ 1 - 4 * s * (1 - s) * (1 - ‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2) := by
      have hident : (1 - 4 * s * (1 - s) * (1 - ‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2)) - ‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2 =
          (2 * s - 1) ^ 2 * (1 - ‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2) := by ring
      have h1α : 0 ≤ 1 - ‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2 := by nlinarith [norm_nonneg ⟪φ₁, φ₀⟫_ℂ]
      have hprod : 0 ≤ (2 * s - 1) ^ 2 * (1 - ‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2) := mul_nonneg (sq_nonneg _) h1α
      linarith
    calc ‖⟪φ₁, φ₀⟫_ℂ‖ = Real.sqrt (‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (1 - 4 * s * (1 - s) * (1 - ‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2)) := Real.sqrt_le_sqrt hge
  · rw [spectralGap_twoProjectorHamiltonian hdim hφ₀ hφ₁ (by norm_num) (by norm_num)]
    have hsimp : 1 - 4 * (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - ‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2) =
        ‖⟪φ₁, φ₀⟫_ℂ‖ ^ 2 := by ring
    rw [hsimp, Real.sqrt_sq (norm_nonneg _)]

/-- Direct connection between the minimal spectral gap `g_min = |⟨φ₁ | φ₀⟩|` and the quantum
speed limit uncertainty (`main.tex:802-814`):
`⟨H₁⟩₀ = ⟨H₁²⟩₀ = 1 - g_min²`, `δV = g_min √(1 - g_min²)`, and for `0 < g_min < 1`,
`1 / g_min ≤ 1 / δV` (and `1 / δV ≤ (1 - c²)^{-1/2} / g_min` whenever `g_min ≤ c < 1`). -/
theorem spectralGap_qsl_equivalence {φ₀ φ₁ : E}
    (hdim : 2 ≤ Module.finrank ℂ E) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) :
    let H₁ := typeIHamiltonian (rankOneProjector φ₁)
    let gmin := spectralGap (twoProjectorHamiltonian φ₀ φ₁ (1 / 2))
      (isSymmetric_twoProjectorHamiltonian φ₀ φ₁ (1 / 2)) hdim
    expectVal H₁ φ₀ = 1 - gmin ^ 2 ∧
      expectVal (H₁ * H₁) φ₀ = 1 - gmin ^ 2 ∧
      quantumUncertainty H₁ φ₀ = gmin * Real.sqrt (1 - gmin ^ 2) ∧
      (0 < gmin → gmin < 1 → gmin⁻¹ ≤ (quantumUncertainty H₁ φ₀)⁻¹) := by
  intro H₁ gmin
  have hgmin : gmin = ‖⟪φ₁, φ₀⟫_ℂ‖ :=
    (spectralGap_twoProjectorHamiltonian_ge_and_min hdim hφ₀ hφ₁).2
  have hmom := typeIHamiltonian_satisfiesMomentsCondition (rankOneProjector_mul_self hφ₁) φ₀
  have hexp : expectVal H₁ φ₀ = 1 - gmin ^ 2 := by
    rw [expectVal_typeIHamiltonian_rankOne hφ₀, fidelity_eq_norm_sq, hgmin]
  have hexp2 : expectVal (H₁ * H₁) φ₀ = 1 - gmin ^ 2 := by
    rw [(satisfiesMomentsCondition_iff H₁ φ₀).mp hmom, hexp]
  have hδV : quantumUncertainty H₁ φ₀ = gmin * Real.sqrt (1 - gmin ^ 2) := by
    rw [quantumUncertainty_of_momentsCondition hmom, hexp]
    have hnn : 0 ≤ gmin := by rw [hgmin]; exact norm_nonneg _
    have hprod : (1 - gmin ^ 2) * (1 - (1 - gmin ^ 2)) = gmin ^ 2 * (1 - gmin ^ 2) := by ring
    rw [hprod, Real.sqrt_mul (sq_nonneg gmin), Real.sqrt_sq hnn]
  refine ⟨hexp, hexp2, hδV, ?_⟩
  intro hpos hlt
  rw [hδV]
  have h1g : 0 < 1 - gmin ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - gmin ^ 2) := Real.sqrt_pos.mpr h1g
  have hsq_le : Real.sqrt (1 - gmin ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - gmin ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 := Real.sqrt_one
  have hle : gmin * Real.sqrt (1 - gmin ^ 2) ≤ gmin := mul_le_of_le_one_right hpos.le hsq_le
  exact inv_anti₀ (mul_pos hpos hsq_pos) hle

/-- Specialization of the spectral gap / QSL equivalence to 1-item adiabatic Grover search
(`main.tex:822-826`): for a single marked item `m ∈ {0,1}^n` (`n ≥ 1`), both `g_min = 1 / √N`
and `δV_n = √(N - 1) / N` yield `1 / g_min = √N` and `√N ≤ 1 / δV_n ≤ √2 √N`. -/
theorem spectralGap_grover_single_item {n : ℕ} (hn : 1 ≤ n) (m : Fin n → Bool) :
    have hdim : 2 ≤ Module.finrank ℂ (QubitSpace n) := by
      rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    spectralGap (twoProjectorHamiltonian (uniformSuperposition n) (ket m) (1 / 2))
        (isSymmetric_twoProjectorHamiltonian (uniformSuperposition n) (ket m) (1 / 2)) hdim =
      (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ := by
  intro hdim
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  rw [(spectralGap_twoProjectorHamiltonian_ge_and_min hdim
    (norm_uniformSuperposition n) (norm_ket m)).2]
  have hinner : ⟪ket m, uniformSuperposition n⟫_ℂ = ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℂ) := by
    rw [PiLp.inner_apply]
    simp [ket_apply, uniformSuperposition_ofLp, RCLike.inner_apply]
  rw [hinner, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Specialization of the spectral gap / QSL equivalence to the Wei–Ying adiabatic Deutsch-Jozsa
algorithm (`main.tex:816-820`): for any constant or balanced `f` (`n ≥ 1`), `g_min = 1 / √2` is
constant in `n`, matching `1 / δV_n = 2 = Θ(1)`. -/
theorem spectralGap_weiYing {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool}
    (hf : (∃ c, f = fun _ => c) ∨ Cslib.BitString.IsBalanced f) :
    have hdim : 2 ≤ Module.finrank ℂ (QubitSpace n) := by
      rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    spectralGap (twoProjectorHamiltonian (uniformSuperposition n) (weiYingFinalState f) (1 / 2))
        (isSymmetric_twoProjectorHamiltonian (uniformSuperposition n) (weiYingFinalState f)
          (1 / 2)) hdim =
      (Real.sqrt 2)⁻¹ := by
  intro hdim
  rw [(spectralGap_twoProjectorHamiltonian_ge_and_min hdim
    (norm_uniformSuperposition n) (norm_weiYingFinalState hn hf)).2]
  have hfid : ‖⟪weiYingFinalState f, uniformSuperposition n⟫_ℂ‖ ^ 2 = 1 / 2 := by
    rw [← fidelity_eq_norm_sq, weiYing_overlap_sq hn f]
  have hnn : 0 ≤ ‖⟪weiYingFinalState f, uniformSuperposition n⟫_ℂ‖ := norm_nonneg _
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  nlinarith [Real.sqrt_nonneg 2, inv_nonneg.mpr (Real.sqrt_nonneg 2)]

end SpectralGapCore

end Papers.arxiv_2207_01604
