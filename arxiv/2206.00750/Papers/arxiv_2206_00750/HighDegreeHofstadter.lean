module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2206_00750.Defs
public import Papers.arxiv_2206_00750.GaloisRecurrence
public import Papers.arxiv_2206_00750.TrinomialGalois

import PaperLib.Algebra.LinearRecurrence.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.Perm.Sign
import Papers.arxiv_2206_00750.HofstadterNarayana
import Papers.arxiv_2206_00750.ReplacementWeyl
import Papers.arxiv_2206_00750.TrinomialRoots

/-!
# High-Degree Generalized Hofstadter Sequences ($d \ge 6$)

This module formalizes Section 8 (`\label{htype}`, lines 1128–1209) and the high-degree
($d \ge 6$) portion of Theorem 1.2 (lines 256–262) of Rodrigo Angelo's
*"A hidden signal in Hofstadter's $H$ sequence"* (`arXiv:2206.00750v1`):

## Main declarations

- `Papers.arxiv_2206_00750.closure_isBigGaloisAut_eq_top`: when a monic integer polynomial $f$
  has full symmetric Galois group over $\mathbb{Q}$ and at least two distinct roots of complex
  modulus at least $1$, the big Galois automorphisms generate the full Galois group of its
  splitting field.
- `Papers.arxiv_2206_00750.exists_ratCast_of_tendsto_distToInt_of_two_outsideRoots`: Galois
  fixed-field collapse showing $\alpha \in \mathbb{Q}$ whenever $\|\alpha b_k\| \to 0$ for a
  nonzero solution $b$ of such a polynomial's monic recurrence.
- `Papers.arxiv_2206_00750.int_of_rat_of_tendsto_distToInt_genNarayana`: backward divisibility
  descent proving that any $q \in \mathbb{Q}$ with $\|q a_{d, k}\| \to 0$ ($d \ge 2$) is an
  integer.
- `Papers.arxiv_2206_00750.closure_isBigGaloisAut_narayanaTrinomial_eq_top` and
  `Papers.arxiv_2206_00750.closure_isBigGaloisAut_narayanaFactor_eq_top`: generation of the
  full Galois group by big automorphisms for $d \ge 6$ in both congruence regimes
  ($d \not\equiv 5 \pmod 6$ and $d \equiv 5 \pmod 6$).
- `Papers.arxiv_2206_00750.tendsto_distToInt_genNarayana_iff_mem_range_intCast`: Proposition 8.4,
  characterizing $\|\alpha\,\mathrm{genNarayana}\,d\,k\| \to 0$ for $d \ge 6$ as $\alpha \in
  \mathbb{Z}$.
- `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_hofstadterSeq_haar_of_ge_six`:
  Theorem 8.5 (and the $d \ge 6$ case of Theorem 1.2), proving Haar equidistribution on
  `UnitAddCircle` of $\beta H_d(n) \bmod 1$ for every $d \ge 6$ and every irrational $\beta$.

## Source correspondence

Corresponds to `hofstadter_h.ver4.tex`:
Section 8 (`\label{htype}`, lines 1128–1209) and Theorem 1.2 for $d \ge 6$ (lines 256–262).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set Topology

namespace Papers.arxiv_2206_00750

/-! ### Big Galois Automorphisms Generate the Full Symmetric Group -/

private lemma exists_root_of_isSplittingField_of_aeval_zero
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra K ℂ] [IsScalarTower ℚ K ℂ]
    {f : ℤ[X]} (hf_monic : f.Monic)
    [hSplit : IsSplittingField ℚ K (f.map (algebraMap ℤ ℚ))]
    {z : ℂ} (hz : aeval z f = 0) :
    ∃ r : K, (f.map (algebraMap ℤ K)).IsRoot r ∧ algebraMap K ℂ r = z := by
  set fq : ℚ[X] := f.map (algebraMap ℤ ℚ)
  have hfq_ne : fq ≠ 0 := (hf_monic.map (algebraMap ℤ ℚ)).ne_zero
  have hsplits : (fq.map (algebraMap ℚ K)).Splits := hSplit.splits
  have hz_mem : z ∈ fq.rootSet ℂ := mem_rootSet.mpr ⟨hfq_ne, by
    rwa [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ, ← aeval_def]⟩
  rw [← hsplits.image_rootSet (IsScalarTower.toAlgHom ℚ K ℂ)] at hz_mem
  obtain ⟨r, hr, hr_eq⟩ := hz_mem
  refine ⟨r, ?_, hr_eq⟩
  have hr_aeval : aeval r fq = 0 := aeval_eq_zero_of_mem_rootSet hr
  rwa [IsRoot.def, IsScalarTower.algebraMap_eq ℤ ℚ K, ← Polynomial.map_map, eval_map,
    ← aeval_def]

/-- If `K` is a splitting field of `f.map (algebraMap ℤ ℚ)` embedded in `ℂ`, `f` is monic with
full symmetric Galois group over `ℚ`, and `f.map (algebraMap ℤ K)` has two distinct roots
`r₁ ≠ r₂` in `K` with `1 ≤ ‖algebraMap K ℂ r₁‖` and `1 ≤ ‖algebraMap K ℂ r₂‖`, then the big
Galois automorphisms generate the full Galois group `K ≃ₐ[ℚ] K`. -/
theorem closure_isBigGaloisAut_eq_top
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra K ℂ]
    {f : ℤ[X]} (hf_monic : f.Monic)
    (hf_gal : (f.map (algebraMap ℤ ℚ)).HasFullSymmetricGaloisGroup)
    [hSplit : IsSplittingField ℚ K (f.map (algebraMap ℤ ℚ))]
    {r₁ r₂ : K} (h12 : r₁ ≠ r₂)
    (hr₁ : (f.map (algebraMap ℤ K)).IsRoot r₁) (hr₂ : (f.map (algebraMap ℤ K)).IsRoot r₂)
    (hn₁ : 1 ≤ ‖algebraMap K ℂ r₁‖) (hn₂ : 1 ≤ ‖algebraMap K ℂ r₂‖) :
    Subgroup.closure {σ : K ≃ₐ[ℚ] K | IsBigGaloisAut f σ} = ⊤ := by
  classical
  set fq : ℚ[X] := f.map (algebraMap ℤ ℚ)
  have : Fact ((fq.map (algebraMap ℚ K)).Splits) := ⟨hSplit.splits⟩
  have : Normal ℚ K := Normal.of_isSplittingField fq
  have hsurj_gal : Function.Surjective (Gal.galActionHom fq K) :=
    ((hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom K).mp hf_gal).2
  have hsurj_res : Function.Surjective (Gal.restrict fq K) := Gal.restrict_surjective fq K
  let φ : (K ≃ₐ[ℚ] K) →* Equiv.Perm (fq.rootSet K) :=
    (Gal.galActionHom fq K).comp (Gal.restrict fq K)
  have hφ_surj : Function.Surjective φ := hsurj_gal.comp hsurj_res
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun ψ hψ ↦ by
    have hfix : ∀ x ∈ fq.rootSet K, ψ x = x := fun x hx ↦ by
      have h1 := Equiv.Perm.ext_iff.mp hψ ⟨x, hx⟩
      have h2 := Gal.galActionHom_restrict fq K ψ ⟨x, hx⟩
      exact h2.symm.trans (congrArg Subtype.val h1)
    refine AlgEquiv.ext fun x ↦
      (AlgHom.mem_equalizer ψ.toAlgHom (AlgHom.id ℚ K) x).mp ?_
    have hle : (⊤ : Subalgebra ℚ K) ≤ AlgHom.equalizer ψ.toAlgHom (AlgHom.id ℚ K) := by
      rw [← hSplit.adjoin_rootSet, Algebra.adjoin_le_iff]
      exact hfix
    exact hle Algebra.mem_top
  have hfq_ne : fq ≠ 0 := (hf_monic.map (algebraMap ℤ ℚ)).ne_zero
  have hr_rootSet : ∀ {r : K}, (f.map (algebraMap ℤ K)).IsRoot r → r ∈ fq.rootSet K :=
    fun {r} hr ↦ mem_rootSet.mpr ⟨hfq_ne, by
      rwa [IsRoot.def, IsScalarTower.algebraMap_eq ℤ ℚ K, ← Polynomial.map_map, eval_map,
        ← aeval_def] at hr⟩
  let x₁ : fq.rootSet K := ⟨r₁, hr_rootSet hr₁⟩
  let x₂ : fq.rootSet K := ⟨r₂, hr_rootSet hr₂⟩
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ h12 (congrArg Subtype.val h)
  let G : Subgroup (K ≃ₐ[ℚ] K) := Subgroup.closure {σ : K ≃ₐ[ℚ] K | IsBigGaloisAut f σ}
  have : Finite (fq.rootSet K) := Set.Finite.to_subtype (Finset.finite_toSet _)
  have hG_map : G.map φ = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro _ ⟨x, y, hxy, rfl⟩
    obtain ⟨σ, hσ⟩ := hφ_surj (Equiv.swap x y)
    refine ⟨σ, Subgroup.subset_closure ?_, hσ⟩
    have hσ_eval : ∀ w : fq.rootSet K, σ (w : K) = ((Equiv.swap x y w : fq.rootSet K) : K) :=
      fun w ↦ by rw [← hσ]; exact (Gal.galActionHom_restrict fq K σ w).symm
    by_cases h₁ : x ≠ x₁ ∧ y ≠ x₁
    · exact ⟨r₁, r₁, hr₁, hr₁, hn₁, hn₁,
        (hσ_eval x₁).trans (by rw [Equiv.swap_apply_of_ne_of_ne h₁.1.symm h₁.2.symm])⟩
    · by_cases h₂ : x ≠ x₂ ∧ y ≠ x₂
      · exact ⟨r₂, r₂, hr₂, hr₂, hn₂, hn₂,
          (hσ_eval x₂).trans (by rw [Equiv.swap_apply_of_ne_of_ne h₂.1.symm h₂.2.symm])⟩
      · have hswap : Equiv.swap x y x₁ = x₂ := by
          push Not at h₁ h₂
          by_cases hx1 : x = x₁
          · have hy2 : y = x₂ := h₂ fun h ↦ hx₁₂ (hx1.symm.trans h)
            rw [hx1, hy2, Equiv.swap_apply_left]
          · have hy1 : y = x₁ := h₁ hx1
            have hx2 : x = x₂ := by
              by_contra hne; exact hx₁₂ (hy1.symm.trans (h₂ hne))
            rw [hx2, hy1, Equiv.swap_apply_right]
        exact ⟨r₁, r₂, hr₁, hr₂, hn₁, hn₂, (hσ_eval x₁).trans (congrArg Subtype.val hswap)⟩
  rw [eq_top_iff]
  intro σ _
  have hmem : φ σ ∈ G.map φ := hG_map ▸ Subgroup.mem_top _
  obtain ⟨τ, hτ, hτ_eq⟩ := hmem
  exact hφ_inj hτ_eq ▸ hτ

/-- **Galois fixed-field collapse**: if `f : ℤ[X]` is monic with `f.coeff 0 ≠ 0`, `ℚ`-irreducible,
has full symmetric Galois group over `ℚ`, and admits two distinct complex roots of modulus at
least `1`, then any real number `α` with `Real.distInt (α * b k) → 0` for a nonzero sequence `b`
satisfying `SatisfiesMonicRecurrence f b` is rational. -/
theorem exists_ratCast_of_tendsto_distToInt_of_two_outsideRoots
    {f : ℤ[X]} (hf_monic : f.Monic) (hf0 : f.coeff 0 ≠ 0)
    (hf_irr : Irreducible (f.map (algebraMap ℤ ℚ)))
    (hf_gal : (f.map (algebraMap ℤ ℚ)).HasFullSymmetricGaloisGroup)
    (hz : ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ aeval z₁ f = 0 ∧ aeval z₂ f = 0 ∧ 1 ≤ ‖z₁‖ ∧ 1 ≤ ‖z₂‖)
    {b : ℕ → ℤ} (hb_rec : SatisfiesMonicRecurrence f b) (hb_nz : ∃ n, b n ≠ 0)
    {α : ℝ} (hα : Tendsto (fun k ↦ Real.distInt (α * (b k : ℝ))) atTop (𝓝 0)) :
    ∃ q : ℚ, α = (q : ℝ) := by
  set fq : ℚ[X] := f.map (algebraMap ℤ ℚ)
  let K := IntermediateField.adjoin ℚ (fq.rootSet ℂ)
  have hSplit : IsSplittingField ℚ K fq :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfd : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K fq
  have hgal : IsGalois ℚ K := IsGalois.of_separable_splitting_field hf_gal.separable
  obtain ⟨αK, hαK_map, hαK_fix⟩ := mem_splittingField_and_fixed_of_tendsto_distToInt
    (K := K) hf_monic hf_irr hf0 hb_rec hb_nz hα
  obtain ⟨z₁, z₂, hz12, hz₁, hz₂, hn₁, hn₂⟩ := hz
  obtain ⟨r₁, hr₁, hr₁_map⟩ := exists_root_of_isSplittingField_of_aeval_zero (K := K) hf_monic hz₁
  obtain ⟨r₂, hr₂, hr₂_map⟩ := exists_root_of_isSplittingField_of_aeval_zero (K := K) hf_monic hz₂
  have hr12 : r₁ ≠ r₂ := fun h ↦ hz12 (hr₁_map ▸ hr₂_map ▸ congrArg (algebraMap K ℂ) h)
  have hclos : Subgroup.closure {σ : K ≃ₐ[ℚ] K | IsBigGaloisAut f σ} = ⊤ :=
    closure_isBigGaloisAut_eq_top hf_monic hf_gal hr12 hr₁ hr₂
      (by rwa [hr₁_map]) (by rwa [hr₂_map])
  let H : Subgroup (K ≃ₐ[ℚ] K) :=
    { carrier := {σ | σ αK = αK}
      one_mem' := rfl
      mul_mem' := fun {σ τ} hσ hτ ↦ by
        change (σ * τ) αK = αK
        rw [AlgEquiv.mul_apply, show τ αK = αK from hτ, show σ αK = αK from hσ]
      inv_mem' := fun {σ} hσ ↦ by
        change σ⁻¹ αK = αK
        exact σ.symm_apply_eq.mpr (show αK = σ αK from hσ.symm) }
  have hle : Subgroup.closure {σ : K ≃ₐ[ℚ] K | IsBigGaloisAut f σ} ≤ H := by
    rw [Subgroup.closure_le]
    exact hαK_fix
  have hfix : ∀ σ : K ≃ₐ[ℚ] K, σ αK = αK := fun σ ↦ hle (hclos ▸ Subgroup.mem_top σ)
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed αK).mpr hfix
  refine ⟨q, Complex.ofReal_injective ?_⟩
  rw [← hαK_map, ← hq, ← IsScalarTower.algebraMap_apply ℚ K ℂ]
  simp

/-! ### Rational-to-Integer Descent for Generalized Narayana Sequences -/

private lemma int_eq_zero_of_abs_cast_lt_half {z : ℤ} (hz : |(z : ℝ)| < 1 / 2) : z = 0 := by
  rw [abs_lt] at hz
  have : (-1 : ℤ) < z ∧ z < 1 :=
    ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < z),
      by exact_mod_cast (by linarith : (z : ℝ) < 1)⟩
  omega

/-- For $d \ge 2$, any rational number $q$ satisfying $\|q\,\mathrm{genNarayana}\,d\,k\| \to 0$
must be an integer. -/
theorem int_of_rat_of_tendsto_distToInt_genNarayana {d : ℕ} (hd : 2 ≤ d) {q : ℚ}
    (hq : Tendsto (fun k ↦ Real.distInt ((q : ℝ) * (genNarayana d k : ℝ))) atTop (𝓝 0)) :
    ∃ z : ℤ, (q : ℝ) = (z : ℝ) := by
  set m : ℕ := q.den
  have hm_pos : 0 < m := q.pos
  have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hq) (1 / (2 * (m : ℝ))) (by positivity)
  have hdvd_ev : ∀ k, N ≤ k → (m : ℤ) ∣ q.num * (genNarayana d k : ℤ) := fun k hk ↦ by
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.distInt_nonneg _), Real.distInt_def] at h1
    refine ⟨round ((q : ℝ) * (genNarayana d k : ℝ)),
      sub_eq_zero.mp (int_eq_zero_of_abs_cast_lt_half ?_)⟩
    have hqm : (q : ℝ) * (m : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
    have hcast : ((q.num * (genNarayana d k : ℤ) -
        (m : ℤ) * round ((q : ℝ) * (genNarayana d k : ℝ)) : ℤ) : ℝ) =
        (m : ℝ) * ((q : ℝ) * (genNarayana d k : ℝ) -
          (round ((q : ℝ) * (genNarayana d k : ℝ)) : ℝ)) := by
      push_cast; rw [← hqm]; ring
    rw [hcast, abs_mul, abs_of_pos hm_posR, ← lt_div_iff₀' hm_posR]
    convert h1 using 1; ring
  have hdvd_nat_ev : ∀ k, N ≤ k → m ∣ genNarayana d k := fun k hk ↦ by
    have h1 : m ∣ (q.num * (genNarayana d k : ℤ)).natAbs := Int.natCast_dvd.mp (hdvd_ev k hk)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact q.reduced.symm.dvd_of_dvd_mul_left h1
  have hdvd_all : ∀ k : ℕ, m ∣ genNarayana d k := fun k ↦ by
    induction hd_k : N - k using Nat.strong_induction_on generalizing k with
    | ind r ih =>
      by_cases hk : N ≤ k
      · exact hdvd_nat_ev k hk
      · have hrec := genNarayana_add_self (by omega : 1 ≤ d) k
        rw [show genNarayana d k = genNarayana d (k + d) - genNarayana d (k + d - 1) by omega]
        exact Nat.dvd_sub (ih (N - (k + d)) (by omega) (k + d) rfl)
          (ih (N - (k + d - 1)) (by omega) (k + d - 1) rfl)
  have hm_one : m = 1 := Nat.eq_one_of_dvd_one (by simpa [genNarayana_zero] using hdvd_all 0)
  refine ⟨q.num, ?_⟩
  have hq_eq : q = (q.num : ℚ) := by
    calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ = (q.num : ℚ) / (m : ℚ) := rfl
      _ = (q.num : ℚ) := by rw [hm_one]; simp
  exact congrArg (Rat.cast : ℚ → ℝ) hq_eq

/-! ### Recurrence, Root, and Galois Setup for $d \ge 6$ -/

private lemma satisfiesMonicRecurrence_genNarayana {d : ℕ} (hd : 2 ≤ d) :
    SatisfiesMonicRecurrence (narayanaTrinomial d) (fun k ↦ (genNarayana d k : ℤ)) := by
  refine (LinearRecurrence.isSolution_ofMonic_iff (narayanaTrinomial_monic hd)).mpr ?_
  ext k
  simp only [narayanaTrinomial_def, map_sub, map_pow, map_one, aeval_X, LinearMap.sub_apply,
    Pi.sub_apply, one_apply_eq_self, LinearRecurrence.funLeft_succ_pow_apply, Pi.zero_apply]
  have hrec : (genNarayana d (k + d) : ℤ) =
      (genNarayana d (k + (d - 1)) : ℤ) + (genNarayana d k : ℤ) := by
    have h := genNarayana_add_self (by omega : 1 ≤ d) k
    rw [show k + d - 1 = k + (d - 1) by omega] at h
    exact_mod_cast h
  linarith

private lemma satisfiesMonicRecurrence_narayanaFactor_sum {d : ℕ} (hd : 6 ≤ d)
    (hd6 : d % 6 = 5) :
    SatisfiesMonicRecurrence (narayanaFactor d)
      (fun k ↦ (genNarayana d k : ℤ) + (genNarayana d (k + 3) : ℤ)) := by
  refine (LinearRecurrence.isSolution_ofMonic_iff (narayanaFactor_monic hd6)).mpr ?_
  let S : Module.End ℤ (ℕ → ℤ) := LinearMap.funLeft ℤ ℤ Nat.succ
  let a : ℕ → ℤ := fun k ↦ (genNarayana d k : ℤ)
  have ha_ann : aeval S (narayanaTrinomial d) a = 0 :=
    (LinearRecurrence.isSolution_ofMonic_iff (narayanaTrinomial_monic (by omega))).mp
      (satisfiesMonicRecurrence_genNarayana (by omega))
  have hb_eq : (fun k ↦ a k + a (k + 3)) = aeval S (X ^ 3 + 1 : ℤ[X]) a := by
    ext k
    simp only [map_add, map_pow, map_one, aeval_X, LinearMap.add_apply, Pi.add_apply,
      one_apply_eq_self, S, LinearRecurrence.funLeft_succ_pow_apply]
    ring
  have hpoly : narayanaFactor d * (X ^ 3 + 1) = (X + 1) * narayanaTrinomial d := by
    calc narayanaFactor d * (X ^ 3 + 1)
      _ = (X + 1) * ((X ^ 2 - X + 1) * narayanaFactor d) := by ring
      _ = (X + 1) * narayanaTrinomial d := by rw [mul_narayanaFactor_eq_narayanaTrinomial hd6]
  rw [hb_eq, ← mul_apply_eq_comp, ← map_mul, hpoly, map_mul, mul_apply_eq_comp, ha_ann,
    map_zero]

private lemma narayanaTrinomial_coeff_zero {d : ℕ} (hd : 2 ≤ d) :
    (narayanaTrinomial d).coeff 0 = -1 := by
  rw [coeff_zero_eq_eval_zero, narayanaTrinomial_def]
  simp [zero_pow (by omega : d ≠ 0), zero_pow (by omega : d - 1 ≠ 0)]

private lemma narayanaFactor_coeff_zero {d : ℕ} (hd : 6 ≤ d) (hd6 : d % 6 = 5) :
    (narayanaFactor d).coeff 0 = -1 := by
  have h := congrArg (Polynomial.eval 0) (mul_narayanaFactor_eq_narayanaTrinomial hd6)
  rw [eval_mul, show (X ^ 2 - X + 1 : ℤ[X]).eval 0 = 1 by simp, one_mul,
    ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
    narayanaTrinomial_coeff_zero (by omega)] at h
  exact h

private lemma exists_two_outsideRoots_narayanaTrinomial {d : ℕ} (hd : 6 ≤ d) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ aeval z₁ (narayanaTrinomial d) = 0 ∧
      aeval z₂ (narayanaTrinomial d) = 0 ∧ 1 < ‖z₁‖ ∧ 1 < ‖z₂‖ := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ :=
    Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) (two_le_card_outsideUnitRoots hd))
  rw [mem_outsideUnitRoots, narayanaCharPoly_def] at hz₁ hz₂
  exact ⟨z₁, z₂, hz12, by rw [narayanaTrinomial_def]; exact hz₁.1,
    by rw [narayanaTrinomial_def]; exact hz₂.1, hz₁.2, hz₂.2⟩

private lemma exists_two_outsideRoots_narayanaFactor {d : ℕ} (hd : 6 ≤ d) (hd6 : d % 6 = 5) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ aeval z₁ (narayanaFactor d) = 0 ∧
      aeval z₂ (narayanaFactor d) = 0 ∧ 1 < ‖z₁‖ ∧ 1 < ‖z₂‖ := by
  obtain ⟨z₁, z₂, hz12, hz₁, hz₂, hn₁, hn₂⟩ := exists_two_outsideRoots_narayanaTrinomial hd
  have hfactor : ∀ {z : ℂ}, aeval z (narayanaTrinomial d) = 0 → 1 < ‖z‖ →
      aeval z (narayanaFactor d) = 0 := fun {z} hzg hz_norm ↦ by
    have hprod := congrArg (aeval z) (mul_narayanaFactor_eq_narayanaTrinomial hd6)
    rw [map_mul, hzg] at hprod
    refine (mul_eq_zero.mp hprod).resolve_left fun hquad ↦ ?_
    have hz3 : z ^ 3 = -1 := by
      have hq : z ^ 2 - z + 1 = 0 := by simpa using hquad
      linear_combination (z + 1) * hq
    have hnorm3 : ‖z‖ ^ 3 = 1 := by rw [← norm_pow, hz3, norm_neg, norm_one]
    have hlt : 1 < ‖z‖ ^ 3 := one_lt_pow₀ hz_norm (by norm_num)
    linarith
  exact ⟨z₁, z₂, hz12, hfactor hz₁ hn₁, hfactor hz₂ hn₂, hn₁, hn₂⟩

/-- For $d \ge 6$ with $d \not\equiv 5 \pmod 6$, the big Galois automorphisms of any splitting
field of $X^d - X^{d-1} - 1$ embedded in $\mathbb{C}$ generate its full Galois group. -/
theorem closure_isBigGaloisAut_narayanaTrinomial_eq_top
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra K ℂ] [IsScalarTower ℚ K ℂ]
    {d : ℕ} (hd : 6 ≤ d) (hd6 : d % 6 ≠ 5)
    [IsSplittingField ℚ K ((narayanaTrinomial d).map (algebraMap ℤ ℚ))] :
    Subgroup.closure {σ : K ≃ₐ[ℚ] K | IsBigGaloisAut (narayanaTrinomial d) σ} = ⊤ := by
  obtain ⟨z₁, z₂, hz12, hz₁, hz₂, hn₁, hn₂⟩ := exists_two_outsideRoots_narayanaTrinomial hd
  have hm := narayanaTrinomial_monic (by omega : 2 ≤ d)
  obtain ⟨r₁, hr₁, hr₁_map⟩ := exists_root_of_isSplittingField_of_aeval_zero (K := K) hm hz₁
  obtain ⟨r₂, hr₂, hr₂_map⟩ := exists_root_of_isSplittingField_of_aeval_zero (K := K) hm hz₂
  have hr12 : r₁ ≠ r₂ := fun h ↦ hz12 (hr₁_map ▸ hr₂_map ▸ congrArg (algebraMap K ℂ) h)
  exact closure_isBigGaloisAut_eq_top hm (hasFullSymmetricGaloisGroup_narayanaTrinomial
    (by omega) hd6) hr12 hr₁ hr₂ (by rw [hr₁_map]; exact hn₁.le) (by rw [hr₂_map]; exact hn₂.le)

/-- For $d \ge 6$ with $d \equiv 5 \pmod 6$, the big Galois automorphisms of any splitting field
of the irreducible factor `narayanaFactor d` embedded in $\mathbb{C}$ generate its full Galois
group. -/
theorem closure_isBigGaloisAut_narayanaFactor_eq_top
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra K ℂ] [IsScalarTower ℚ K ℂ]
    {d : ℕ} (hd : 6 ≤ d) (hd6 : d % 6 = 5)
    [IsSplittingField ℚ K ((narayanaFactor d).map (algebraMap ℤ ℚ))] :
    Subgroup.closure {σ : K ≃ₐ[ℚ] K | IsBigGaloisAut (narayanaFactor d) σ} = ⊤ := by
  obtain ⟨z₁, z₂, hz12, hz₁, hz₂, hn₁, hn₂⟩ := exists_two_outsideRoots_narayanaFactor hd hd6
  have hm := narayanaFactor_monic hd6
  obtain ⟨r₁, hr₁, hr₁_map⟩ := exists_root_of_isSplittingField_of_aeval_zero (K := K) hm hz₁
  obtain ⟨r₂, hr₂, hr₂_map⟩ := exists_root_of_isSplittingField_of_aeval_zero (K := K) hm hz₂
  have hr12 : r₁ ≠ r₂ := fun h ↦ hz12 (hr₁_map ▸ hr₂_map ▸ congrArg (algebraMap K ℂ) h)
  exact closure_isBigGaloisAut_eq_top hm (hasFullSymmetricGaloisGroup_narayanaFactor hd6)
    hr12 hr₁ hr₂ (by rw [hr₁_map]; exact hn₁.le) (by rw [hr₂_map]; exact hn₂.le)

/-! ### Proposition 8.4 and Theorem 8.5 ($d \ge 6$) -/

/-- **Proposition 8.4 (`arXiv:2206.00750v1`)**: for every $d \ge 6$ and $\alpha \in \mathbb{R}$,
$\|\alpha\,\mathrm{genNarayana}\,d\,k\| \to 0$ as $k \to \infty$ if and only if
$\alpha \in \mathbb{Z}$. -/
theorem tendsto_distToInt_genNarayana_iff_mem_range_intCast {d : ℕ} (hd : 6 ≤ d) (α : ℝ) :
    Tendsto (fun k ↦ Real.distInt (α * (genNarayana d k : ℝ))) atTop (𝓝 0) ↔
      ∃ z : ℤ, α = (z : ℝ) := by
  refine ⟨fun hα ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · have hq : ∃ q : ℚ, α = (q : ℝ) := by
      by_cases hd6 : d % 6 = 5
      · obtain ⟨z₁, z₂, hz12, hz₁, hz₂, hn₁, hn₂⟩ :=
          exists_two_outsideRoots_narayanaFactor hd hd6
        let b : ℕ → ℤ := fun k ↦ (genNarayana d k : ℤ) + (genNarayana d (k + 3) : ℤ)
        have hb_lim : Tendsto (fun k ↦ Real.distInt (α * (b k : ℝ))) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ ↦ Real.distInt_nonneg _) (fun k ↦ ?_)
            (by simpa using hα.add ((tendsto_add_atTop_iff_nat 3).mpr hα))
          dsimp [b]
          push_cast
          rw [mul_add]
          exact Real.distInt_add_le _ _
        have hb_nz : ∃ n, b n ≠ 0 := ⟨0, by
          have h0 := genNarayana_pos d 0
          have h3 := genNarayana_pos d 3
          dsimp [b]
          omega⟩
        exact exists_ratCast_of_tendsto_distToInt_of_two_outsideRoots
          (narayanaFactor_monic hd6)
          (by rw [narayanaFactor_coeff_zero hd hd6]; norm_num)
          (irreducible_map_narayanaFactor hd6)
          (hasFullSymmetricGaloisGroup_narayanaFactor hd6)
          ⟨z₁, z₂, hz12, hz₁, hz₂, hn₁.le, hn₂.le⟩
          (satisfiesMonicRecurrence_narayanaFactor_sum hd hd6) hb_nz hb_lim
      · obtain ⟨z₁, z₂, hz12, hz₁, hz₂, hn₁, hn₂⟩ :=
          exists_two_outsideRoots_narayanaTrinomial hd
        exact exists_ratCast_of_tendsto_distToInt_of_two_outsideRoots
          (narayanaTrinomial_monic (by omega))
          (by rw [narayanaTrinomial_coeff_zero (by omega)]; norm_num)
          (irreducible_map_narayanaTrinomial_of_mod_six_ne_five (by omega) hd6)
          (hasFullSymmetricGaloisGroup_narayanaTrinomial (by omega) hd6)
          ⟨z₁, z₂, hz12, hz₁, hz₂, hn₁.le, hn₂.le⟩
          (satisfiesMonicRecurrence_genNarayana (by omega))
          ⟨0, by have := genNarayana_pos d 0; omega⟩ hα
    obtain ⟨q, rfl⟩ := hq
    exact int_of_rat_of_tendsto_distToInt_genNarayana (by omega) hα
  · subst hz
    simp_rw [show ∀ k : ℕ, (z : ℝ) * (genNarayana d k : ℝ) =
        ((z * (genNarayana d k : ℤ) : ℤ) : ℝ) from fun k ↦ by push_cast; rfl,
      Real.distInt_intCast]
    exact tendsto_const_nhds

/-- **Theorem 8.5 & Theorem 1.2 ($d \ge 6$, `arXiv:2206.00750v1`)**: for every $d \ge 6$ and every
irrational number $\beta \in \mathbb{R}$, the empirical circle measures of $\beta H_d(n) \bmod 1$
converge weakly to Haar measure on `UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterSeq_haar_of_ge_six
    {d : ℕ} (hd : 6 ≤ d) {β : ℝ} (hβ : Irrational β) :
    Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq d n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) := by
  refine tendsto_haarAddCircle_of_forall_fourier_tendsto_zero _ fun m hm ↦ ?_
  have hnot : ¬ Tendsto (fun i ↦ Real.distInt (((m : ℝ) * β) * ((genNarayanaShift d i : ℤ) : ℝ)))
      atTop (𝓝 0) := by
    intro hlim
    have hlim' : Tendsto (fun k ↦ Real.distInt (((m : ℝ) * β) * (genNarayana d k : ℝ)))
        atTop (𝓝 0) := by
      simpa [genNarayanaShift_succ] using (tendsto_add_atTop_iff_nat 1).mpr hlim
    obtain ⟨z, hz⟩ := (tendsto_distToInt_genNarayana_iff_mem_range_intCast hd _).mp hlim'
    refine hβ ⟨(z : ℚ) / (m : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff (Int.cast_ne_zero.mpr hm), mul_comm]
    exact hz.symm
  have hweyl := tendsto_weylSum_replacementSeq_zero_of_not_tendsto
    (isMildSignature_genNarayana (d := d) (by omega))
    (fun k ↦ (genNarayanaShift d k : ℤ)) ((m : ℝ) * β) hnot
  refine hweyl.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [integral_fourier_empiricalCircleMeasure _ m hn]
  congr 1; ext j
  rw [hofstadterSeq_eq_replacementSeq (by omega : 1 ≤ d), realCast_replacementSeqNat, mul_assoc]

end Papers.arxiv_2206_00750
