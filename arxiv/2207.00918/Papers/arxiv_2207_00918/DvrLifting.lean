module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear families of smooth hypersurfaces over finitely generated fields",
   arXiv:2207.00918, https://arxiv.org/abs/2207.00918. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Papers.arxiv_2207_00918.SmoothLinearSystem

import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Lifting Smooth Linear Systems from Residue Fields of DVRs

This module formalizes Lemma 5 from Section 4 of Asgarli, Ghioca, and Reichstein,
*Linear families of smooth hypersurfaces over finitely generated fields* (`arXiv:2207.00918`):

- `isKSmoothHypersurface_map_algebraMap_of_isLocalRing`: if a homogeneous polynomial `G` over a
  local ring `R` has `ResidueField R`-smooth reduction, then its image in any field `K` receiving
  a ring homomorphism `R →+* K` is `K`-smooth.
- `isKSmoothLinearSystem_map_algebraMap_of_dvr`: if `R` is a discrete valuation ring with fraction
  field `K` and `G_0, …, G_r ∈ R[x_0, …, x_n]_d` reduce to an `L`-smooth linear system over the
  residue field `L`, then `G_0, …, G_r` generate a `K`-smooth linear system over `K`.
- `exists_lift_isKSmoothLinearSystem_of_dvr`: every `L`-smooth linear system over `L` lifts to a
  homogeneous degree-`d` family over `R` generating a `K`-smooth linear system over `K`.

## Source correspondence

- `main.tex`, Section 4, Lemma 5, lines 277–283.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2207_00918

section DvrLifting

private lemma isHomogeneous_pderiv_local {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (i : σ) :
    (pderiv i p).IsHomogeneous (d - 1) := by
  intro t ht
  rw [coeff_pderiv] at ht
  have hp' : p.coeff (t + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul ht
  have hw := hp hp'
  rw [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at hw
  omega

private lemma eval_smul_of_isHomogeneous {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (c : R) (v : σ → R) :
    eval (c • v) p = c ^ d * eval v p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_deg : Finsupp.weight (fun _ ↦ 1) m = d := hp (mem_support_iff.mp hm)
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul]
  have hprod : (m.prod fun i e ↦ (c * v i) ^ e) =
      c ^ (m.sum fun _ e ↦ e) * (m.prod fun i e ↦ v i ^ e) := by
    rw [Finsupp.prod]
    trans (∏ i ∈ m.support, (c ^ m i * v i ^ m i))
    · refine Finset.prod_congr rfl fun i _ ↦ mul_pow c (v i) (m i)
    · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
  have hsum : (m.sum fun _ e ↦ e) = d := by
    simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hm_deg
  rw [hprod, hsum]
  ring

private lemma ringHom_eval_eq {σ R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : MvPolynomial σ R) (x : σ → R) :
    φ (eval x p) = eval (φ ∘ x) (p.map φ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i h => simp [h]

private lemma isLocalHom_of_ker_eq_maximalIdeal
    {R L : Type*} [CommRing R] [IsLocalRing R] [Field L]
    (π : R →+* L) (hker : RingHom.ker π = IsLocalRing.maximalIdeal R) : IsLocalHom π := by
  refine ⟨fun a ha ↦ by_contra fun hnot ↦ ?_⟩
  have hmem : a ∈ RingHom.ker π := hker.symm ▸ (IsLocalRing.mem_maximalIdeal a).mpr hnot
  rw [RingHom.mem_ker] at hmem
  exact ha.ne_zero hmem

/-- If a homogeneous polynomial `G` over a local ring `R` reduces to a `ResidueField R`-smooth
hypersurface, then its image under any ring homomorphism `R →+* K` into a field `K` is
`K`-smooth. -/
theorem isKSmoothHypersurface_map_algebraMap_of_isLocalRing
    {R K : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    {n d : ℕ} {G : MvPolynomial (Fin (n + 1)) R} (hG : G.IsHomogeneous d)
    (hsm : IsKSmoothHypersurface d (G.map (IsLocalRing.residue R))) :
    IsKSmoothHypersurface d (G.map (algebraMap R K)) := by
  let Kbar := AlgebraicClosure K
  let f : R →+* Kbar := (algebraMap K Kbar).comp (algebraMap R K)
  obtain ⟨A, hA, hg_local⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : R →+* A := f.codRestrict A.toSubring hA
  have : IsLocalHom g := hg_local
  let L := IsLocalRing.ResidueField R
  let LA := IsLocalRing.ResidueField A
  let φ : L →+* LA := IsLocalRing.ResidueField.map g
  let : Algebra L LA := φ.toAlgebra
  have hφ_comp : φ.comp (IsLocalRing.residue R) = (IsLocalRing.residue A).comp g :=
    IsLocalRing.ResidueField.map_comp_residue g
  have hsm_LA : IsKSmoothHypersurface d ((G.map g).map (IsLocalRing.residue A)) := by
    have hmap : ((G.map (IsLocalRing.residue R)).map (algebraMap L LA)) =
        (G.map g).map (IsLocalRing.residue A) := by
      rw [map_map, map_map]
      change G.map (φ.comp (IsLocalRing.residue R)) = G.map ((IsLocalRing.residue A).comp g)
      rw [hφ_comp]
    rw [← hmap]
    exact (isKSmoothHypersurface_map_iff (hG.map (IsLocalRing.residue R))).mpr hsm
  by_contra hnot
  have hnot' : ¬ IsSmoothHypersurfaceForm d (G.map f) := by
    rw [isKSmoothHypersurface_def, map_map] at hnot
    exact hnot
  rw [isSmoothHypersurfaceForm_iff] at hnot'
  push Not at hnot'
  obtain ⟨v, hv0, hvG, hvderiv⟩ := hnot' (hG.map f)
  let val : Fin (n + 1) → A.ValueGroup := fun j ↦ A.valuation (v j)
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_max_image val Finset.univ_nonempty
  have hvi₀ : v i₀ ≠ 0 := by
    intro h0
    apply hv0
    ext j
    have hj : A.valuation (v j) ≤ A.valuation (v i₀) := hi₀ j (Finset.mem_univ j)
    rw [h0, A.valuation.map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at hj
    exact hj
  let w : Fin (n + 1) → Kbar := fun j ↦ (v i₀)⁻¹ * v j
  have hwA : ∀ j : Fin (n + 1), w j ∈ A := fun j ↦ by
    rw [← A.valuation_le_one_iff]
    have hj : A.valuation (v j) ≤ A.valuation (v i₀) := hi₀ j (Finset.mem_univ j)
    dsimp only [w]
    rw [map_mul, map_inv₀, ← div_eq_inv_mul]
    exact div_le_one_of_le₀ hj zero_le
  let wA : Fin (n + 1) → A := fun j ↦ ⟨w j, hwA j⟩
  have hwA_i₀ : wA i₀ = 1 := Subtype.ext (inv_mul_cancel₀ hvi₀)
  have hG_f : G.map f = (G.map g).map A.subtype := by
    rw [map_map]
    congr 1
  have hG_w : eval w (G.map f) = 0 := by
    have heq : w = (v i₀)⁻¹ • v := funext fun _ ↦ rfl
    rw [heq, eval_smul_of_isHomogeneous (hG.map f), hvG, mul_zero]
  have hderiv_w : ∀ j : Fin (n + 1), eval w (pderiv j (G.map f)) = 0 := fun j ↦ by
    have heq : w = (v i₀)⁻¹ • v := funext fun _ ↦ rfl
    rw [heq, eval_smul_of_isHomogeneous (isHomogeneous_pderiv_local (hG.map f) j), hvderiv j,
      mul_zero]
  have hG_wA : eval wA (G.map g) = 0 := A.subtype_injective <| by
    have hcomp : A.subtype ∘ wA = w := rfl
    rw [map_zero, ringHom_eval_eq, hcomp, ← hG_f]
    exact hG_w
  have hderiv_wA : ∀ j : Fin (n + 1), eval wA (pderiv j (G.map g)) = 0 := fun j ↦
    A.subtype_injective <| by
      have hcomp : A.subtype ∘ wA = w := rfl
      rw [map_zero, ringHom_eval_eq, hcomp, ← pderiv_map, ← hG_f]
      exact hderiv_w j
  let wBar : Fin (n + 1) → LA := fun j ↦ IsLocalRing.residue A (wA j)
  let LAbar := AlgebraicClosure LA
  let wBar' : Fin (n + 1) → LAbar := fun j ↦ algebraMap LA LAbar (wBar j)
  have hwBar'_ne : wBar' ≠ 0 := fun h0 ↦ by
    have hi := congrFun h0 i₀
    simp only [wBar', wBar, hwA_i₀, map_one, Pi.zero_apply] at hi
    exact one_ne_zero hi
  let G_LAbar : MvPolynomial (Fin (n + 1)) LAbar :=
    ((G.map g).map (IsLocalRing.residue A)).map (algebraMap LA LAbar)
  have hG_wBar' : eval wBar' G_LAbar = 0 := by
    have h1 : eval wBar ((G.map g).map (IsLocalRing.residue A)) = 0 := by
      have hcomp : IsLocalRing.residue A ∘ wA = wBar := rfl
      rw [← hcomp, ← ringHom_eval_eq, hG_wA, map_zero]
    have hcomp2 : algebraMap LA LAbar ∘ wBar = wBar' := rfl
    dsimp only [G_LAbar]
    rw [← hcomp2, ← ringHom_eval_eq, h1, map_zero]
  obtain ⟨j, hj⟩ := hsm_LA.exists_pderiv_ne_zero hwBar'_ne hG_wBar'
  apply hj
  have hmap_deriv : pderiv j G_LAbar =
      ((pderiv j (G.map g)).map (IsLocalRing.residue A)).map (algebraMap LA LAbar) := by
    simp only [G_LAbar, pderiv_map]
  rw [hmap_deriv]
  have h1 : eval wBar ((pderiv j (G.map g)).map (IsLocalRing.residue A)) = 0 := by
    have hcomp : IsLocalRing.residue A ∘ wA = wBar := rfl
    rw [← hcomp, ← ringHom_eval_eq, hderiv_wA j, map_zero]
  have hcomp2 : algebraMap LA LAbar ∘ wBar = wBar' := rfl
  rw [← hcomp2, ← ringHom_eval_eq, h1, map_zero]

private lemma exists_scale_dvr_unit
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {r : ℕ} {a : Fin (r + 1) → K} (ha : a ≠ 0) :
    ∃ (c : K) (b : Fin (r + 1) → R) (i₀ : Fin (r + 1)),
      c ≠ 0 ∧ b i₀ = 1 ∧ ∀ i, algebraMap R K (b i) = c * a i := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_max_image (fun i ↦ v (a i)) Finset.univ_nonempty
  have hai₀ : a i₀ ≠ 0 := by
    intro h0
    apply ha
    ext j
    have hj := hi₀ j (Finset.mem_univ j)
    rw [h0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at hj
    exact hj
  have hle : ∀ i, v ((a i₀)⁻¹ * a i) ≤ 1 := fun i ↦ by
    rw [map_mul, map_inv₀, ← div_eq_inv_mul]
    exact div_le_one_of_le₀ (hi₀ i (Finset.mem_univ i)) zero_le
  choose b hb using fun i ↦ IsDiscreteValuationRing.exists_lift_of_le_one (hle i)
  refine ⟨(a i₀)⁻¹, b, i₀, inv_ne_zero hai₀, ?_, hb⟩
  exact IsFractionRing.injective R K (by rw [hb i₀, map_one, inv_mul_cancel₀ hai₀])

/-- Lifting lemma (`lem:lifting` of `arXiv:2207.00918`, Section 4): if `R` is a discrete valuation
ring with fraction field `K` and residue field `L = IsLocalRing.ResidueField R`, and
`G_0, …, G_r ∈ R[x_0, …, x_n]_d` reduce modulo the maximal ideal to an `L`-smooth linear system,
then `G_0, …, G_r` generate a `K`-smooth linear system over `K`. -/
theorem isKSmoothLinearSystem_map_algebraMap_of_dvr
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {n r d : ℕ} (G : Fin (r + 1) → MvPolynomial (Fin (n + 1)) R)
    (hG : ∀ i, (G i).IsHomogeneous d)
    (hsm : IsKSmoothLinearSystem d (fun i ↦ (G i).map (IsLocalRing.residue R))) :
    IsKSmoothLinearSystem d (fun i ↦ (G i).map (algebraMap R K)) := by
  rcases hsm with ⟨_, hli_L, hsm_L⟩
  refine ⟨fun i ↦ (hG i).map (algebraMap R K), ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra ha0
    have ha_ne : a ≠ 0 := fun h ↦ ha0 (congrFun h)
    obtain ⟨c, b, i₀, -, hbi₀, hb⟩ := exists_scale_dvr_unit (R := R) (K := K) ha_ne
    have hsum_R : ∑ i : Fin (r + 1), b i • G i = 0 := by
      refine MvPolynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K) ?_
      rw [map_zero, map_sum]
      have hscaled : c • (∑ i : Fin (r + 1), a i • (G i).map (algebraMap R K)) = 0 := by
        rw [ha, smul_zero]
      rw [Finset.smul_sum] at hscaled
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hscaled
      rw [smul_eq_C_mul, map_mul, map_C, hb i, smul_smul, ← smul_eq_C_mul]
    have hsum_L : ∑ i : Fin (r + 1),
        IsLocalRing.residue R (b i) • (G i).map (IsLocalRing.residue R) = 0 := by
      have hmap := congrArg (MvPolynomial.map (IsLocalRing.residue R)) hsum_R
      rw [map_sum, map_zero] at hmap
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hmap
      simp only [smul_eq_C_mul, map_mul, map_C]
    have hzero := (Fintype.linearIndependent_iff.mp hli_L) _ hsum_L i₀
    rw [hbi₀, map_one] at hzero
    exact one_ne_zero hzero
  · intro a ha0
    obtain ⟨c, b, i₀, hc0, hbi₀, hb⟩ := exists_scale_dvr_unit (R := R) (K := K) ha0
    let H : MvPolynomial (Fin (n + 1)) R := ∑ i : Fin (r + 1), b i • G i
    have hH_hom : H.IsHomogeneous d := IsHomogeneous.sum _ _ _ fun i _ ↦ by
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C (Fin (n + 1)) (b i)).mul (hG i)
    have hHb_ne : (fun i ↦ IsLocalRing.residue R (b i)) ≠ 0 := fun h0 ↦ by
      have hi := congrFun h0 i₀
      rw [Pi.zero_apply, hbi₀, map_one] at hi
      exact one_ne_zero hi
    have hH_red : H.map (IsLocalRing.residue R) =
        ∑ i : Fin (r + 1), IsLocalRing.residue R (b i) • (G i).map (IsLocalRing.residue R) := by
      simp only [H, map_sum, smul_eq_C_mul, map_mul, map_C]
    have hH_smL : IsKSmoothHypersurface d (H.map (IsLocalRing.residue R)) := by
      rw [hH_red]
      exact hsm_L _ hHb_ne
    have hH_smK : IsKSmoothHypersurface d (H.map (algebraMap R K)) :=
      isKSmoothHypersurface_map_algebraMap_of_isLocalRing hH_hom hH_smL
    have hH_K : H.map (algebraMap R K) =
        ∑ i : Fin (r + 1), (c * a i) • (G i).map (algebraMap R K) := by
      simp only [H, map_sum, smul_eq_C_mul, map_mul, map_C, hb]
    have hsum_eq : (∑ i : Fin (r + 1), a i • (G i).map (algebraMap R K)) =
        c⁻¹ • (H.map (algebraMap R K)) := by
      rw [hH_K, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    rw [hsum_eq]
    exact hH_smK.smul (inv_ne_zero hc0)

/-- General residue-field form of `isKSmoothLinearSystem_map_algebraMap_of_dvr` for any field `L`
equipped with a ring homomorphism `π : R →+* L` with kernel `IsLocalRing.maximalIdeal R`. -/
theorem isKSmoothLinearSystem_map_algebraMap_of_dvr_of_ker_eq
    {R K L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
    (π : R →+* L) (hker : RingHom.ker π = IsLocalRing.maximalIdeal R)
    {n r d : ℕ} (G : Fin (r + 1) → MvPolynomial (Fin (n + 1)) R)
    (hG : ∀ i, (G i).IsHomogeneous d)
    (hsm : IsKSmoothLinearSystem d (fun i ↦ (G i).map π)) :
    IsKSmoothLinearSystem d (fun i ↦ (G i).map (algebraMap R K)) := by
  have : IsLocalHom π := isLocalHom_of_ker_eq_maximalIdeal π hker
  let φ : IsLocalRing.ResidueField R →+* L := IsLocalRing.ResidueField.lift π
  have hφ_comp : φ.comp (IsLocalRing.residue R) = π :=
    IsLocalRing.ResidueField.lift_comp_residue π
  refine isKSmoothLinearSystem_map_algebraMap_of_dvr G hG ⟨fun i ↦ (hG i).map _, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra ha0
    let b : Fin (r + 1) → L := fun i ↦ φ (a i)
    have hsum_L : ∑ i : Fin (r + 1), b i • (G i).map π = 0 := by
      have hmap := congrArg (MvPolynomial.map φ) ha
      rw [map_sum, map_zero] at hmap
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hmap
      simp only [b, smul_eq_C_mul, map_mul, map_C, map_map]
      exact congrArg (fun f ↦ C (φ (a i)) * (G i).map f) hφ_comp.symm
    have hb0 : ∀ i, b i = 0 := (Fintype.linearIndependent_iff.mp hsm.2.1) b hsum_L
    exact ha0 fun i ↦ (map_eq_zero φ).mp (hb0 i)
  · intro a ha
    let : Algebra (IsLocalRing.ResidueField R) L := φ.toAlgebra
    let F_comb : MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField R) :=
      ∑ i : Fin (r + 1), a i • (G i).map (IsLocalRing.residue R)
    have hF_hom : F_comb.IsHomogeneous d := IsHomogeneous.sum _ _ _ fun i _ ↦ by
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C (Fin (n + 1)) (a i)).mul ((hG i).map _)
    rw [← isKSmoothHypersurface_map_iff (E := L) hF_hom]
    have hmap : F_comb.map (algebraMap (IsLocalRing.ResidueField R) L) =
        ∑ i : Fin (r + 1), φ (a i) • (G i).map π := by
      simp only [F_comb, map_sum, smul_eq_C_mul, map_mul, map_C, map_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change C (φ (a i)) * (G i).map (φ.comp (IsLocalRing.residue R)) = C (φ (a i)) * (G i).map π
      rw [hφ_comp]
    rw [hmap]
    refine hsm.2.2 (fun i ↦ φ (a i))
      (fun h0 ↦ ha (funext fun i ↦ (map_eq_zero φ).mp (congrFun h0 i)))

private noncomputable def liftHomogeneousForm
    {R L : Type*} [CommRing R] [Field L]
    (π : R →+* L) (hπ : Function.Surjective π) {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) L) : MvPolynomial (Fin (n + 1)) R :=
  ∑ m ∈ p.support, monomial m (Classical.choose (hπ (p.coeff m)))

private lemma liftHomogeneousForm_isHomogeneous
    {R L : Type*} [CommRing R] [Field L]
    (π : R →+* L) (hπ : Function.Surjective π) {n d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) L} (hp : p.IsHomogeneous d) :
    (liftHomogeneousForm π hπ p).IsHomogeneous d := by
  intro s hs
  classical
  have hs' : ∑ m ∈ p.support,
      (monomial m (Classical.choose (hπ (p.coeff m)))).coeff s ≠ 0 := by
    simpa only [liftHomogeneousForm, coeff_sum] using hs
  obtain ⟨m, hm, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs'
  rw [coeff_monomial] at hm_ne
  split_ifs at hm_ne with hms
  · subst hms
    exact hp (mem_support_iff.mp hm)
  · exact absurd rfl hm_ne

private lemma map_liftHomogeneousForm
    {R L : Type*} [CommRing R] [Field L]
    (π : R →+* L) (hπ : Function.Surjective π) {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) L) :
    (liftHomogeneousForm π hπ p).map π = p := by
  unfold liftHomogeneousForm
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_monomial, Classical.choose_spec (hπ (p.coeff m))]

/-- Existence form of `lem:lifting`: if `R` is a DVR with fraction field `K` and residue field `L`,
and there exists an `L`-smooth linear system of dimension `r` and degree `d` in `ℙ^n`, then there
exists a `K`-smooth linear system of dimension `r` and degree `d` in `ℙ^n` (obtained by lifting the
generators to `R`). -/
theorem exists_lift_isKSmoothLinearSystem_of_dvr
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {n r d : ℕ}
    (hex : ∃ F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField R),
      IsKSmoothLinearSystem d F) :
    ∃ G : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d G := by
  obtain ⟨F, hF⟩ := hex
  let G_R : Fin (r + 1) → MvPolynomial (Fin (n + 1)) R :=
    fun i ↦ liftHomogeneousForm (IsLocalRing.residue R) IsLocalRing.residue_surjective (F i)
  refine ⟨fun i ↦ (G_R i).map (algebraMap R K),
    isKSmoothLinearSystem_map_algebraMap_of_dvr G_R
      (fun i ↦ liftHomogeneousForm_isHomogeneous _ _ (hF.1 i)) ?_⟩
  have heq : (fun i ↦ (G_R i).map (IsLocalRing.residue R)) = F :=
    funext fun i ↦ map_liftHomogeneousForm _ _ (F i)
  rwa [heq]

/-- General residue-field existence form of `lem:lifting` for any field `L` equipped with a
surjective ring homomorphism `π : R →+* L` with kernel `IsLocalRing.maximalIdeal R`. -/
theorem exists_lift_isKSmoothLinearSystem_of_dvr_of_ker_eq
    {R K L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
    (π : R →+* L) (hπ : Function.Surjective π) (hker : RingHom.ker π = IsLocalRing.maximalIdeal R)
    {n r d : ℕ}
    (hex : ∃ F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) L, IsKSmoothLinearSystem d F) :
    ∃ G : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d G := by
  obtain ⟨F, hF⟩ := hex
  let G_R : Fin (r + 1) → MvPolynomial (Fin (n + 1)) R :=
    fun i ↦ liftHomogeneousForm π hπ (F i)
  refine ⟨fun i ↦ (G_R i).map (algebraMap R K),
    isKSmoothLinearSystem_map_algebraMap_of_dvr_of_ker_eq π hker G_R
      (fun i ↦ liftHomogeneousForm_isHomogeneous _ _ (hF.1 i)) ?_⟩
  have heq : (fun i ↦ (G_R i).map π) = F := funext fun i ↦ map_liftHomogeneousForm _ _ (F i)
  rwa [heq]

end DvrLifting

end Papers.arxiv_2207_00918
