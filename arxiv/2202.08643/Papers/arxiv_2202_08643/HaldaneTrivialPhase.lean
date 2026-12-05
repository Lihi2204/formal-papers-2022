module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_08643.Defs
public import Papers.arxiv_2202_08643.OneModeAndHaldane
public import Papers.arxiv_2202_08643.HaldaneBerryCurvature
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Haldane Lower-Hemisphere Trivial Phase and Torus Vanishing

Formalization of the lower-hemisphere North-pole gauge construction, Berry connection curl
identity, torus vanishing of the Chern integral, and trivial insulator proof ($M > 6|\beta|$) from
Section VI (, lines 703–706) of S. A. R. Horsley, *Tutorial:
Topology, waves, and the refractive index* (`arXiv:2202.08643v1`), under standard Lean axioms.

## Main declarations

* `haldaneLowerStateNP`, `haldaneNorthPoleConnection`, `haldaneLowerStateNP_eigensystem`,
  `abelianBerryConnection_haldaneLowerStateNP`, `haldaneNorthPoleConnection_curl_eq`,
  `haldaneLowerBandCurvature_eq_northPole_curl`, `haldaneNorthPoleConnection_contDiff_of_pos`,
  `haldaneTorusCurvature_eq_zero_of_pos`, `haldaneTrivialInsulator_chern_eq_zero`.

## Source correspondence

`topology-book.tex` Section VI (lines 703–706):
trivial Chern phase when the normalized Bloch vector stays in one hemisphere ($f > 0$).
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix MeasureTheory Filter Electromagnetism
open scoped Matrix Topology

/-- North-pole stereographic lower-band eigenstate `ψ_NP(n)` smooth away from `(0, 0, 1)`. -/
noncomputable def haldaneLowerStateNP (n : Electromagnetism.Vec3R) : Vec2C :=
  (((Real.sqrt (2 * (1 - n 2)))⁻¹ : ℝ) : ℂ) •
    ![(1 - n 2 : ℂ), -((n 0 : ℂ) + Complex.I * (n 1 : ℂ))]

lemma haldaneLowerStateNP_def (n : Electromagnetism.Vec3R) : haldaneLowerStateNP n =
    (((Real.sqrt (2 * (1 - n 2)))⁻¹ : ℝ) : ℂ) •
      ![(1 - n 2 : ℂ), -((n 0 : ℂ) + Complex.I * (n 1 : ℂ))] := by rfl

@[simp, grind =] lemma haldaneLowerStateNP_apply (n : Electromagnetism.Vec3R) (k : Fin 2) :
    haldaneLowerStateNP n k = (((Real.sqrt (2 * (1 - n 2)))⁻¹ : ℝ) : ℂ) *
      ![(1 - n 2 : ℂ), -((n 0 : ℂ) + Complex.I * (n 1 : ℂ))] k := by rfl

/-- North-pole gauge Berry connection `A_j^(N) = (n₀ ∂_j n₁ - n₁ ∂_j n₀) / (2(1 - n₂))`. -/
noncomputable def haldaneNorthPoleConnection (f : Vec2R → ℝ) (g : Vec2R → ℂ) (j : Fin 2)
    (K : Vec2R) : ℝ := let n := fun q ↦ haldaneSphereVector (f q) (g q)
  (n K 0 * coordDeriv j (fun q ↦ n q 1) K - n K 1 * coordDeriv j (fun q ↦ n q 0) K) /
    (2 * (1 - n K 2))

lemma haldaneNorthPoleConnection_def (f : Vec2R → ℝ) (g : Vec2R → ℂ) (j : Fin 2) :
    haldaneNorthPoleConnection f g j = fun K ↦ let n := fun q ↦ haldaneSphereVector (f q) (g q)
      (n K 0 * coordDeriv j (fun q ↦ n q 1) K - n K 1 * coordDeriv j (fun q ↦ n q 0) K) /
        (2 * (1 - n K 2)) := by rfl

@[simp, grind =] lemma haldaneNorthPoleConnection_apply (f : Vec2R → ℝ) (g : Vec2R → ℂ)
    (j : Fin 2) (K : Vec2R) : haldaneNorthPoleConnection f g j K =
      let n := fun q ↦ haldaneSphereVector (f q) (g q)
      (n K 0 * coordDeriv j (fun q ↦ n q 1) K - n K 1 * coordDeriv j (fun q ↦ n q 0) K) /
        (2 * (1 - n K 2)) := by rfl

/-- Normalization and lower-band eigenvalue equation for `haldaneLowerStateNP`. -/
theorem haldaneLowerStateNP_eigensystem {f : ℝ} {g : ℂ} (hne : f ^ 2 + g.re ^ 2 + g.im ^ 2 ≠ 0)
    (hn2 : haldaneSphereVector f g 2 < 1) :
    let n := haldaneSphereVector f g; let ψ := haldaneLowerStateNP n
    let R := Real.sqrt (f ^ 2 + g.re ^ 2 + g.im ^ 2)
    hermitianInner ψ ψ = 1 ∧ haldaneHamiltonian f g *ᵥ ψ = ((-R : ℝ) : ℂ) • ψ := by
  intro n ψ R; have hR : 0 < R := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hne.symm)
  have hd : 0 < 2 * (1 - n 2) := by linarith
  have hnormC : ((n 0 : ℝ) : ℂ) ^ 2 + ((n 1 : ℝ) : ℂ) ^ 2 + ((n 2 : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by simpa [n, Electromagnetism.normSqR_eq_sum_sq, sq] using
      haldaneSphereVector_normSq hne : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
  have hI2 : Complex.I ^ 2 + 1 = 0 := by rw [I_sq]; ring
  set s : ℂ := (((Real.sqrt (2 * (1 - n 2)))⁻¹ : ℝ) : ℂ)
  have hf' : (f : ℂ) = -(R : ℂ) * (n 2 : ℂ) := by exact_mod_cast (show f = -R * n 2 by
    simp [n, haldaneSphereVector_def, R]; field_simp [hR.ne'])
  have hg' : g = (R : ℂ) * (-(n 0 : ℂ) + Complex.I * (n 1 : ℂ)) := Complex.ext
    (by simp [n, haldaneSphereVector_def, R]; field_simp [hR.ne'])
    (by simp [n, haldaneSphereVector_def, R]; field_simp [hR.ne'])
  have hgc' : starRingEnd ℂ g = (R : ℂ) * (-(n 0 : ℂ) - Complex.I * (n 1 : ℂ)) := by
    rw [hg']; simp only [map_mul, map_add, map_neg, conj_ofReal, conj_I]; ring
  refine ⟨?_, ?_⟩
  · rw [hermitianInner_apply, Fin.sum_univ_two]; simp only [ψ, haldaneLowerStateNP_apply,
      cons_val_zero, cons_val_one, map_mul, conj_ofReal, map_sub, map_one, map_neg, map_add, conj_I]
    change (s * (1 - (n 2 : ℂ))) * (s * (1 - (n 2 : ℂ))) +
      (s * -((n 0 : ℂ) + -Complex.I * (n 1 : ℂ))) *
        (s * -((n 0 : ℂ) + Complex.I * (n 1 : ℂ))) = 1
    rw [show (s * (1 - (n 2 : ℂ))) * (s * (1 - (n 2 : ℂ))) +
        (s * -((n 0 : ℂ) + -Complex.I * (n 1 : ℂ))) *
          (s * -((n 0 : ℂ) + Complex.I * (n 1 : ℂ))) = s ^ 2 * ((2 * (1 - n 2) : ℝ) : ℂ) by
        push_cast; linear_combination s ^ 2 * hnormC - s ^ 2 * (n 1 : ℂ) ^ 2 * hI2,
      show s ^ 2 = ((2 * (1 - n 2) : ℝ) : ℂ)⁻¹ by
        dsimp [s]; exact_mod_cast (by rw [inv_pow, Real.sq_sqrt hd.le]),
      inv_mul_cancel₀ (ofReal_ne_zero.mpr hd.ne')]
  · rw [haldaneHamiltonian_eq_matrix, hgc', hf', hg']
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [ψ, haldaneLowerStateNP_apply, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        cons_val_zero, cons_val_one, Pi.smul_apply, smul_eq_mul, ofReal_neg]
      linear_combination -(R : ℂ) * s * hnormC + (R : ℂ) * s * (n 1 : ℂ) ^ 2 * hI2
    · simp only [ψ, haldaneLowerStateNP_apply, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        cons_val_zero, cons_val_one, Pi.smul_apply, smul_eq_mul, ofReal_neg]
      ring

/-- Berry connection of `haldaneLowerStateNP` equals `haldaneNorthPoleConnection` (`f > 0`). -/
theorem abelianBerryConnection_haldaneLowerStateNP {f : Vec2R → ℝ} {g : Vec2R → ℂ} {K : Vec2R}
    (hf : DifferentiableAt ℝ f K) (hg : DifferentiableAt ℝ g K) (hfpos : 0 < f K) (j : Fin 2) :
    abelianBerryConnection (fun q ↦ haldaneLowerStateNP (haldaneSphereVector (f q) (g q))) j K =
      (haldaneNorthPoleConnection f g j K : ℂ) := by
  let n := fun q ↦ haldaneSphereVector (f q) (g q)
  let r := fun q ↦ (Real.sqrt (2 * (1 - n q 2)))⁻¹; let ψ := fun q ↦ haldaneLowerStateNP (n q)
  have hne : ∀ q, 0 < f q → f q ^ 2 + (g q).re ^ 2 + (g q).im ^ 2 ≠ 0 := fun q _ ↦ by positivity
  have hd : 0 < 2 * (1 - n K 2) := by linarith [(haldaneSphereVector_two_neg_of_pos hfpos (g K)).1]
  have hn : ∀ k : Fin 3, DifferentiableAt ℝ (fun q ↦ n q k) K :=
    fun k ↦ differentiableAt_pi.mp (differentiableAt_haldaneSphereVector hf hg (hne K hfpos)) k
  have hr : DifferentiableAt ℝ r K := (((differentiableAt_const (1 : ℝ)).fun_sub
    (hn 2)).const_mul 2).sqrt hd.ne' |>.inv (Real.sqrt_pos.mpr hd).ne'
  let dr := fun k : Fin 3 ↦ hr.fun_mul (hn k)
  let cr : ∀ k : Fin 3, DifferentiableAt ℝ (fun i ↦ ((r i * n i k : ℝ) : ℂ)) K := fun k ↦ by
    simpa only [Function.comp_def, ofRealCLM_apply] using
      ofRealCLM.differentiableAt.comp K (dr k)
  have hψ0 : (fun q ↦ ψ q 0) = fun q ↦ ((r q * (1 - n q 2) : ℝ) : ℂ) :=
    funext fun q ↦ by simp [ψ, haldaneLowerStateNP_apply, r]
  have hψ1 : (fun q ↦ ψ q 1) = fun q ↦
      -((r q * n q 0 : ℝ) : ℂ) - Complex.I * ((r q * n q 1 : ℝ) : ℂ) :=
    funext fun q ↦ by simp [ψ, haldaneLowerStateNP_apply, r]; ring
  have hψd : ∀ k : Fin 2, DifferentiableAt ℝ (fun q ↦ ψ q k) K :=
    Fin.forall_fin_two.mpr
      ⟨(by
          rw [hψ0]
          simpa only [Function.comp_def, ofRealCLM_apply] using
            ofRealCLM.differentiableAt.comp K
              (hr.fun_mul ((differentiableAt_const (1 : ℝ)).fun_sub (hn 2)))),
        (by
          rw [hψ1]
          exact (cr 0).fun_neg.fun_sub ((cr 1).const_mul Complex.I))⟩
  have hψD : DifferentiableAt ℝ ψ K := differentiableAt_pi.mpr hψd
  let cψ : ∀ k : Fin 2, DifferentiableAt ℝ (fun q ↦ starRingEnd ℂ (ψ q k)) K := fun k ↦ by
    simpa only [Function.comp_def, conjCLE_apply] using conjCLE.differentiableAt.comp K (hψd k)
  have hre0 : (hermitianInner (ψ K) (coordDeriv j ψ K)).re = 0 := by
    have hconst : (fun q ↦ hermitianInner (ψ q) (ψ q)) =ᶠ[𝓝 K] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hfpos)] with q hq
      exact (haldaneLowerStateNP_eigensystem (hne q hq)
        (by linarith [(haldaneSphereVector_two_neg_of_pos hq (g q)).1])).1
    have hsum : coordDeriv j (fun q ↦ hermitianInner (ψ q) (ψ q)) K = starRingEnd ℂ
        (hermitianInner (ψ K) (coordDeriv j ψ K)) + hermitianInner (ψ K) (coordDeriv j ψ K) := by
      rw [show (fun q ↦ hermitianInner (ψ q) (ψ q)) = fun q ↦ starRingEnd ℂ (ψ q 0) * ψ q 0 +
          starRingEnd ℂ (ψ q 1) * ψ q 1 from funext fun q ↦ by simp [hermitianInner_apply,
          Fin.sum_univ_two], coordDeriv_add j ((cψ 0).fun_mul (hψd 0)) ((cψ 1).fun_mul (hψd 1)),
        coordDeriv_mul_complex j (cψ 0) (hψd 0), coordDeriv_mul_complex j (cψ 1) (hψd 1),
        coordDeriv_star, coordDeriv_star, coordDeriv_pi_apply j hψD 0, coordDeriv_pi_apply j hψD 1,
        hermitianInner_apply, Fin.sum_univ_two]
      simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    have hre := congrArg Complex.re hsum
    rw [coordDeriv_congr_nhds j hconst, coordDeriv_const] at hre
    simp only [zero_re, add_re, conj_re] at hre; linarith
  have hd0 : (coordDeriv j (fun q ↦ ψ q 0) K).im = 0 := by
    rw [hψ0, coordDeriv_ofReal j (hr.fun_mul ((differentiableAt_const _).fun_sub (hn 2)))]; simp
  have hd1 : coordDeriv j (fun q ↦ ψ q 1) K = -((coordDeriv j (fun q ↦ r q * n q 0) K : ℝ) : ℂ) -
      Complex.I * ((coordDeriv j (fun q ↦ r q * n q 1) K : ℝ) : ℂ) := by
    rw [hψ1, coordDeriv_sub j (cr 0).fun_neg ((cr 1).const_mul Complex.I),
      coordDeriv_neg j (fun q ↦ ((r q * n q 0 : ℝ) : ℂ)) K,
      coordDeriv_const_mul j Complex.I (cr 1), coordDeriv_ofReal j (dr 0),
      coordDeriv_ofReal j (dr 1)]
  have him : (hermitianInner (ψ K) (coordDeriv j ψ K)).im = haldaneNorthPoleConnection f g j K := by
    rw [hermitianInner_apply, Fin.sum_univ_two, ← coordDeriv_pi_apply j hψD 0,
      ← coordDeriv_pi_apply j hψD 1, add_im, mul_im, mul_im, hd0, hd1,
      show (starRingEnd ℂ (ψ K 0)).im = 0 by simp [ψ, haldaneLowerStateNP_apply, conj_ofReal]]
    simp only [mul_zero, zero_mul, add_zero, zero_add, add_re, add_im, sub_re, neg_re, ofReal_re,
      mul_re, mul_im, I_re, I_im, ofReal_im, sub_im, neg_im, ψ, haldaneLowerStateNP_apply,
      cons_val_zero, cons_val_one, map_mul, conj_ofReal, map_neg, map_add, conj_I]
    rw [coordDeriv_mul_real j hr (hn 0), coordDeriv_mul_real j hr (hn 1)]
    have hsq : r K * r K = (2 * (1 - n K 2))⁻¹ := by
      dsimp [r]; rw [← mul_inv, Real.mul_self_sqrt hd.le]
    dsimp [r]; rw [haldaneNorthPoleConnection_apply]
    linear_combination (n K 0 * coordDeriv j (fun q ↦ n q 1) K -
      n K 1 * coordDeriv j (fun q ↦ n q 0) K) * hsq
  change abelianBerryConnection ψ j K = (haldaneNorthPoleConnection f g j K : ℂ)
  rw [abelianBerryConnection_apply]; apply Complex.ext <;>
    simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, him, hre0] <;>
    ring

/-- Curl identity `∂₀ A₁^(N) - ∂₁ A₀^(N) = haldaneLowerBandCurvature f g K` (`C²`, `f > 0`). -/
theorem haldaneNorthPoleConnection_curl_eq {f : Vec2R → ℝ} {g : Vec2R → ℂ} {K : Vec2R}
    (hf : ContDiffAt ℝ 2 f K) (hg : ContDiffAt ℝ 2 g K) (hfpos : 0 < f K) :
    coordDeriv 0 (haldaneNorthPoleConnection f g 1) K -
        coordDeriv 1 (haldaneNorthPoleConnection f g 0) K = haldaneLowerBandCurvature f g K := by
  let n := fun q ↦ haldaneSphereVector (f q) (g q)
  let nk : Fin 3 → Vec2R → ℝ := fun k q ↦ n q k; let dn := fun j k ↦ coordDeriv j (nk k)
  have hne : ∀ q, 0 < f q → f q ^ 2 + (g q).re ^ 2 + (g q).im ^ 2 ≠ 0 := fun q _ ↦ by positivity
  have hn2 : ContDiffAt ℝ 2 n K := haldaneSphereVector_contDiffAt hf hg (hne K hfpos)
  have hkc : ∀ k : Fin 3, ContDiffAt ℝ 2 (nk k) K := fun k ↦ contDiffAt_pi.mp hn2 k
  have hkd : ∀ k, DifferentiableAt ℝ (nk k) K := fun k ↦ (hkc k).differentiableAt (by norm_num)
  have hdd : ∀ j k, DifferentiableAt ℝ (dn j k) K :=
    fun j k ↦ differentiableAt_coordDeriv_of_contDiffAt j (hkc k)
  let N : Fin 2 → Vec2R → ℝ := fun j q ↦ nk 0 q * dn j 1 q - nk 1 q * dn j 0 q
  let D : Vec2R → ℝ := fun q ↦ 2 * (1 - nk 2 q)
  have hD_ne : D K ≠ 0 := by linarith [(haldaneSphereVector_two_neg_of_pos hfpos (g K)).1]
  have hev : (fun q ↦ nk 0 q ^ 2 + nk 1 q ^ 2 + nk 2 q ^ 2) =ᶠ[𝓝 K] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(hf.differentiableAt (by norm_num)).continuousAt.eventually
      (lt_mem_nhds hfpos)] with q hq
    simpa [nk, n, Electromagnetism.normSqR_eq_sum_sq,
      sq] using haldaneSphereVector_normSq (hne q hq)
  have hnd : ∀ j : Fin 2, nk 0 K * dn j 0 K + nk 1 K * dn j 1 K + nk 2 K * dn j 2 K = 0 :=
    fun j ↦ by
    have hd0 : coordDeriv j (fun q ↦ (nk 0 q ^ 2 + nk 1 q ^ 2) + nk 2 q ^ 2) K = 0 := by
      rw [coordDeriv_congr_nhds j hev, coordDeriv_const]
    have hp2 : ∀ k, DifferentiableAt ℝ (fun q ↦ nk k q ^ 2) K := fun k ↦ by
      simpa only [sq] using (hkd k).fun_mul (hkd k)
    have hsq : ∀ k, coordDeriv j (fun q ↦ nk k q ^ 2) K = 2 * nk k K * dn j k K := fun k ↦ by
      rw [show (fun q ↦ nk k q ^ 2) = fun q ↦ nk k q * nk k q by ext q; ring,
        coordDeriv_mul_real j (hkd k) (hkd k)]; ring
    rw [coordDeriv_add j ((hp2 0).fun_add (hp2 1)) (hp2 2),
      coordDeriv_add j (hp2 0) (hp2 1), hsq 0, hsq 1, hsq 2] at hd0; linarith
  have hN : ∀ i j, coordDeriv i (N j) K = dn i 0 K * dn j 1 K + nk 0 K * coordDeriv i (dn j 1) K -
      (dn i 1 K * dn j 0 K + nk 1 K * coordDeriv i (dn j 0) K) := fun i j ↦ by
    dsimp [N]; rw [coordDeriv_sub i ((hkd 0).fun_mul (hdd j 1)) ((hkd 1).fun_mul (hdd j 0)),
      coordDeriv_mul_real i (hkd 0) (hdd j 1), coordDeriv_mul_real i (hkd 1) (hdd j 0)]
  have hD : ∀ i, coordDeriv i D K = -2 * dn i 2 K := fun i ↦ by
    dsimp [D]; rw [coordDeriv_const_mul i 2 ((differentiableAt_const _).fun_sub (hkd 2)),
      coordDeriv_sub i (differentiableAt_const _) (hkd 2), coordDeriv_const]; ring
  have hNd : ∀ j, DifferentiableAt ℝ (N j) K :=
    fun j ↦ ((hkd 0).fun_mul (hdd j 1)).fun_sub ((hkd 1).fun_mul (hdd j 0))
  have hDd : DifferentiableAt ℝ D K :=
    ((differentiableAt_const (1 : ℝ)).fun_sub (hkd 2)).const_mul 2
  have hcomm : ∀ k, coordDeriv 0 (dn 1 k) K = coordDeriv 1 (dn 0 k) K :=
    fun k ↦ coordDeriv_comm 0 1 (hkc k)
  rw [show haldaneNorthPoleConnection f g 1 = fun q ↦ N 1 q / D q from rfl,
    show haldaneNorthPoleConnection f g 0 = fun q ↦ N 0 q / D q from rfl,
    coordDeriv_div_real 0 (hNd 1) hDd hD_ne, coordDeriv_div_real 1 (hNd 0) hDd hD_ne,
    hN 0 1, hN 1 0, hD 0, hD 1, hcomm 0, hcomm 1, haldaneLowerBandCurvature_apply,
    solidAngleDensity_apply]
  change _ = -(1 / 2 : ℝ) * (n K ⬝ᵥ (coordDeriv 0 n K ⨯₃ coordDeriv 1 n K))
  have hdn : ∀ j k, coordDeriv j n K k = dn j k K :=
    fun j k ↦ (coordDeriv_pi_apply j (hn2.differentiableAt (by norm_num)) k).symm
  simp only [dotProduct, Fin.sum_univ_three, cross_apply]; dsimp; simp_rw [hdn]; dsimp [N, D]
  field_simp [(by linarith [(haldaneSphereVector_two_neg_of_pos hfpos (g K)).1] : 1 - nk 2 K ≠ 0)]
  have hnorm1 : nk 0 K ^ 2 + nk 1 K ^ 2 + nk 2 K ^ 2 = 1 := hev.self_of_nhds
  have hn0 : nk 0 K * dn 0 0 K + nk 1 K * dn 0 1 K + nk 2 K * dn 0 2 K = 0 := hnd 0
  have hn1 : nk 0 K * dn 1 0 K + nk 1 K * dn 1 1 K + nk 2 K * dn 1 2 K = 0 := hnd 1
  linear_combination -(2 - nk 2 K) * (dn 0 0 K * dn 1 1 K - dn 0 1 K * dn 1 0 K) * hnorm1 +
    (2 - nk 2 K) * (nk 0 K * dn 1 1 K - nk 1 K * dn 1 0 K) * hn0 +
    (2 - nk 2 K) * (nk 1 K * dn 0 0 K - nk 0 K * dn 0 1 K) * hn1

/-- `haldaneLowerBandCurvature` equals the curl of `abelianBerryConnection` of `ψ_NP`. -/
theorem haldaneLowerBandCurvature_eq_northPole_curl {f : Vec2R → ℝ} {g : Vec2R → ℂ} {K : Vec2R}
    (hf : ContDiffAt ℝ 2 f K) (hg : ContDiffAt ℝ 2 g K) (hfpos : 0 < f K) :
    ((haldaneLowerBandCurvature f g K : ℝ) : ℂ) =
      abelianBerryCurvature (fun q ↦ haldaneLowerStateNP (haldaneSphereVector (f q) (g q))) K := by
  have hev : ∀ j : Fin 2, abelianBerryConnection (fun q ↦ haldaneLowerStateNP
      (haldaneSphereVector (f q) (g q))) j =ᶠ[𝓝 K]
      fun q ↦ (haldaneNorthPoleConnection f g j q : ℂ) := fun j ↦ by
    filter_upwards [(hf.differentiableAt (by norm_num)).continuousAt.eventually (lt_mem_nhds hfpos),
      (hf.eventually (by norm_num)).mono fun q hq ↦ hq.differentiableAt (by norm_num),
      (hg.eventually (by norm_num)).mono fun q hq ↦ hq.differentiableAt (by norm_num)]
      with q hqp hqf hqg; exact abelianBerryConnection_haldaneLowerStateNP hqf hqg hqp j
  have hk : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun q ↦ haldaneSphereVector (f q) (g q) k) K :=
    fun k ↦ contDiffAt_pi.mp (haldaneSphereVector_contDiffAt hf hg (by positivity)) k
  have hDne : 2 * (1 - haldaneSphereVector (f K) (g K) 2) ≠ 0 := by
    linarith [(haldaneSphereVector_two_neg_of_pos hfpos (g K)).1]
  have hA : ∀ j : Fin 2, DifferentiableAt ℝ (haldaneNorthPoleConnection f g j) K := fun j ↦ by
    have hnum : DifferentiableAt ℝ (fun q ↦
        haldaneSphereVector (f q) (g q) 0 *
            coordDeriv j (fun y ↦ haldaneSphereVector (f y) (g y) 1) q -
          haldaneSphereVector (f q) (g q) 1 *
            coordDeriv j (fun y ↦ haldaneSphereVector (f y) (g y) 0) q) K :=
      (((hk 0).differentiableAt (by norm_num)).fun_mul
        (differentiableAt_coordDeriv_of_contDiffAt j (hk 1))).fun_sub
        (((hk 1).differentiableAt (by norm_num)).fun_mul
        (differentiableAt_coordDeriv_of_contDiffAt j (hk 0)))
    have hden : DifferentiableAt ℝ (fun q ↦ 2 * (1 - haldaneSphereVector (f q) (g q) 2)) K :=
      ((differentiableAt_const (1 : ℝ)).fun_sub ((hk 2).differentiableAt (by norm_num))).const_mul 2
    change DifferentiableAt ℝ (fun q ↦
      (haldaneSphereVector (f q) (g q) 0 *
          coordDeriv j (fun y ↦ haldaneSphereVector (f y) (g y) 1) q -
        haldaneSphereVector (f q) (g q) 1 *
          coordDeriv j (fun y ↦ haldaneSphereVector (f y) (g y) 0) q) /
        (2 * (1 - haldaneSphereVector (f q) (g q) 2))) K
    exact by simpa only [div_eq_mul_inv, Pi.inv_apply] using hnum.fun_mul (hden.inv hDne)
  rw [abelianBerryCurvature_apply, coordDeriv_congr_nhds 0 (hev 1), coordDeriv_congr_nhds 1 (hev 0),
    coordDeriv_ofReal 0 (hA 1), coordDeriv_ofReal 1 (hA 0), ← ofReal_sub,
    haldaneNorthPoleConnection_curl_eq hf hg hfpos]

/-- Global `C¹` regularity of `haldaneNorthPoleConnection` when `f, g` are `C²` and `f > 0`. -/
theorem haldaneNorthPoleConnection_contDiff_of_pos {f : Vec2R → ℝ} {g : Vec2R → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfpos : ∀ K : Vec2R, 0 < f K) (j : Fin 2) :
    ContDiff ℝ 1 (haldaneNorthPoleConnection f g j) := by
  have hk : ∀ k : Fin 3, ContDiff ℝ 2 (fun q ↦ haldaneSphereVector (f q) (g q) k) :=
    fun k ↦ contDiff_pi.mp (contDiff_iff_contDiffAt.mpr fun q ↦
      have _ := hfpos q
      haldaneSphereVector_contDiffAt hf.contDiffAt hg.contDiffAt (by positivity)) k
  exact (((((hk 0).of_le (by norm_num)).mul (contDiff_coordDeriv (by norm_num) j (hk 1))).sub
    (((hk 1).of_le (by norm_num)).mul (contDiff_coordDeriv (by norm_num) j (hk 0)))).div
    (contDiff_const.mul (contDiff_const.sub ((hk 2).of_le (by norm_num))))
    (fun q ↦ by linarith [(haldaneSphereVector_two_neg_of_pos (hfpos q) (g q)).1]))

private lemma intervalIntegral_coordDeriv_line {φ : Vec2R → ℝ} (j : Fin 2) (K₀ : Vec2R) (T : ℝ)
    (hd : ∀ t : ℝ, DifferentiableAt ℝ φ (K₀ + t • (stdBasis j : Vec2R)))
    (hi : IntervalIntegrable (fun t ↦ coordDeriv j φ (K₀ + t • (stdBasis j : Vec2R))) volume 0 T)
    (hp : φ (K₀ + T • (stdBasis j : Vec2R)) = φ K₀) :
    (∫ t in (0 : ℝ)..T, coordDeriv j φ (K₀ + t • (stdBasis j : Vec2R))) = 0 := by
  have h : ∀ t, HasDerivAt (fun s ↦ φ (K₀ + s • (stdBasis j : Vec2R)))
      (coordDeriv j φ (K₀ + t • (stdBasis j : Vec2R))) t := fun t ↦
    ((hd t).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t K₀).add
      ((hasDerivAt_id t).smul_const (stdBasis j)))).congr_deriv
      (by rw [coordDeriv_apply, zero_add, one_smul])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h t) hi, hp, zero_smul, add_zero,
    sub_self]

/-- Torus vanishing (`topology-book.tex:703`): `C²` periodic `f > 0, g` give zero Chern integral. -/
theorem haldaneTorusCurvature_eq_zero_of_pos {f : Vec2R → ℝ} {g : Vec2R → ℂ} {T₀ T₁ : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfpos : ∀ K : Vec2R, 0 < f K)
    (hf0 : ∀ K : Vec2R, f (K + ![T₀, 0]) = f K) (hf1 : ∀ K : Vec2R, f (K + ![0, T₁]) = f K)
    (hg0 : ∀ K : Vec2R, g (K + ![T₀, 0]) = g K) (hg1 : ∀ K : Vec2R, g (K + ![0, T₁]) = g K) :
    (∫ x in (0 : ℝ)..T₀, ∫ y in (0 : ℝ)..T₁,
        (coordDeriv 0 (haldaneNorthPoleConnection f g 1) ![x, y] -
          coordDeriv 1 (haldaneNorthPoleConnection f g 0) ![x, y])) = 0 ∧
      (∫ x in (0 : ℝ)..T₀, ∫ y in (0 : ℝ)..T₁, haldaneLowerBandCurvature f g ![x, y]) = 0 := by
  set A := haldaneNorthPoleConnection f g; have hAc :=
    haldaneNorthPoleConnection_contDiff_of_pos hf hg hfpos
  have hAd : ∀ j K, DifferentiableAt ℝ (A j) K := fun j ↦ (hAc j).differentiable (by norm_num)
  have hAp : ∀ (j : Fin 2) (p : Vec2R), (∀ K, f (K + p) = f K) → (∀ K, g (K + p) = g K) →
      ∀ K, A j (K + p) = A j K := fun j p hfp hgp K ↦ by
    have hnp : (fun q ↦ haldaneSphereVector (f (q + p)) (g (q + p))) =
        fun q ↦ haldaneSphereVector (f q) (g q) := funext fun q ↦ by rw [hfp q, hgp q]
    have hdp : ∀ k : Fin 3, coordDeriv j (fun q ↦ haldaneSphereVector (f q) (g q) k) (K + p) =
        coordDeriv j (fun q ↦ haldaneSphereVector (f q) (g q) k) K := fun k ↦ by
      rw [coordDeriv_apply, coordDeriv_apply, ← fderiv_comp_add_right p]; congr 2
      exact congrArg (fun φ q ↦ φ q k) hnp
    dsimp [A, haldaneNorthPoleConnection]; rw [congrFun (congrFun hnp K) 0,
      congrFun (congrFun hnp K) 1, congrFun (congrFun hnp K) 2, hdp 0, hdp 1]
  have hcp : ∀ i j : Fin 2, Continuous (fun p : ℝ × ℝ ↦ coordDeriv i (A j) ![p.1, p.2]) :=
    fun i j ↦ (contDiff_coordDeriv (m := 0) (by norm_num) i (hAc j)).continuous.comp
      (Continuous.matrixVecCons continuous_fst
        (Continuous.matrixVecCons continuous_snd continuous_const))
  have hc01 := hcp 0 1; have hc10 := hcp 1 0
  have hj01 : ∀ x, IntervalIntegrable (fun y ↦ coordDeriv 0 (A 1) ![x, y]) volume 0 T₁ := fun x ↦
    (hc01.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable 0 T₁
  have hj10 : ∀ x, IntervalIntegrable (fun y ↦ coordDeriv 1 (A 0) ![x, y]) volume 0 T₁ := fun x ↦
    (hc10.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable 0 T₁
  have hI0 : (∫ x in (0 : ℝ)..T₀, ∫ y in (0 : ℝ)..T₁, coordDeriv 0 (A 1) ![x, y]) = 0 := by
    have hint : IntegrableOn (Function.uncurry fun x y ↦ coordDeriv 0 (A 1) ![x, y])
        (Set.uIoc 0 T₀ ×ˢ Set.uIoc 0 T₁) volume :=
      (hc01.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    rw [intervalIntegral_intervalIntegral_swap hint]
    have hin : ∀ y, (∫ x in (0 : ℝ)..T₀, coordDeriv 0 (A 1) ![x, y]) = 0 := fun y ↦ by
      have h0 : ∀ s : ℝ, ![0, y] + s • (stdBasis 0 : Vec2R) = ![s, y] :=
        fun s ↦ funext fun i ↦ by fin_cases i <;> simp
      have hper : ![T₀, y] = ![0, y] + ![T₀, 0] :=
        funext fun i ↦ by fin_cases i <;> simp
      have hj01y : IntervalIntegrable (fun t ↦ coordDeriv 0 (A 1) ![t, y]) volume 0 T₀ :=
        (hc01.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 T₀
      simpa [h0] using intervalIntegral_coordDeriv_line (φ := A 1) 0 ![0, y] T₀ (fun t ↦ hAd 1 _)
        (by simpa [h0] using hj01y) (by rw [h0, hper, hAp 1 ![T₀, 0] hf0 hg0 _])
    simp_rw [hin]; simp
  have hI1 : (∫ x in (0 : ℝ)..T₀, ∫ y in (0 : ℝ)..T₁, coordDeriv 1 (A 0) ![x, y]) = 0 := by
    have hin : ∀ x, (∫ y in (0 : ℝ)..T₁, coordDeriv 1 (A 0) ![x, y]) = 0 := fun x ↦ by
      have h1 : ∀ s : ℝ, ![x, 0] + s • (stdBasis 1 : Vec2R) = ![x, s] :=
        fun s ↦ funext fun i ↦ by fin_cases i <;> simp
      have hper : ![x, T₁] = ![x, 0] + ![0, T₁] :=
        funext fun i ↦ by fin_cases i <;> simp
      simpa [h1] using intervalIntegral_coordDeriv_line (φ := A 0) 1 ![x, 0] T₁ (fun t ↦ hAd 0 _)
        (by simpa [h1] using hj10 x) (by rw [h1, hper, hAp 0 ![0, T₁] hf1 hg1 _])
    simp_rw [hin]; simp
  have hsub : (∫ x in (0 : ℝ)..T₀, ∫ y in (0 : ℝ)..T₁,
      (coordDeriv 0 (A 1) ![x, y] - coordDeriv 1 (A 0) ![x, y])) = 0 := by
    simp_rw [fun x ↦ intervalIntegral.integral_sub (hj01 x) (hj10 x)]
    rw [intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc01 0 T₁).intervalIntegrable 0 T₀)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc10 0 T₁).intervalIntegrable 0 T₀), hI0, hI1, sub_zero]
  refine ⟨hsub, ?_⟩
  simp_rw [fun K ↦ (haldaneNorthPoleConnection_curl_eq hf.contDiffAt hg.contDiffAt (hfpos K)).symm]
  exact hsub

/-- Lower-hemisphere triviality (`topology-book.tex:703`): `M > 6|β|` gives Chern number `0`. -/
theorem haldaneTrivialInsulator_chern_eq_zero {α β d M : ℝ} (hd : d ≠ 0) (hM : 6 * |β| < M) :
    let f : Vec2R → ℝ := fun K ↦ M + haldaneCouplingF β d K; let g := haldaneCouplingG α d
    (∀ K : Vec2R, haldaneSphereVector (f K) (g K) 2 < 0 ∧
        haldaneSphereVector (f K) (g K) ≠ ![0, 0, 1]) ∧
      (∀ j : Fin 2, ContDiff ℝ 1 (haldaneNorthPoleConnection f g j)) ∧
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(4 * Real.pi / d),
        ∫ y in (0 : ℝ)..(4 * Real.sqrt 3 * Real.pi / d), haldaneLowerBandCurvature f g ![x, y] =
        0 := by
  intro f g
  have hfpos : ∀ K : Vec2R, 0 < f K := fun K ↦ by
    have h1 := abs_sub (Real.sin (K 0 * d)) (Real.sin ((K 0 + Real.sqrt 3 * K 1) * d / 2))
    have h2 := abs_sub (Real.sin (K 0 * d) - Real.sin ((K 0 + Real.sqrt 3 * K 1) * d / 2))
      (Real.sin ((K 0 - Real.sqrt 3 * K 1) * d / 2))
    have hbd : |haldaneCouplingF β d K| ≤ 6 * |β| := by
      rw [haldaneCouplingF_apply, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg β, Real.abs_sin_le_one (K 0 * d),
        Real.abs_sin_le_one ((K 0 + Real.sqrt 3 * K 1) * d / 2),
        Real.abs_sin_le_one ((K 0 - Real.sqrt 3 * K 1) * d / 2)]
    linarith [(abs_le.mp hbd).1]
  have hf2 : ContDiff ℝ 2 f :=
    contDiff_const.add ((haldaneCouplingF_contDiff β d).of_le (by norm_num))
  have hg2 : ContDiff ℝ 2 g := (haldaneCouplingG_contDiff α d).of_le (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hs4 : ∀ x, Real.sin (x + 4 * Real.pi) = Real.sin x := fun x ↦ by
    rw [show x + 4 * Real.pi = x + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hs6 : ∀ x, Real.sin (x + 6 * Real.pi) = Real.sin x := fun x ↦ by
    rw [show x + 6 * Real.pi = x + 4 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, hs4]
  have hf0 : ∀ K, f (K + ![4 * Real.pi / d, 0]) = f K := fun K ↦ by
    simp only [f, haldaneCouplingF_apply, Pi.add_apply, cons_val_zero, cons_val_one, add_zero]
    rw [show (K 0 + 4 * Real.pi / d) * d = K 0 * d + 4 * Real.pi by field_simp [hd],
      show (K 0 + 4 * Real.pi / d + Real.sqrt 3 * K 1) * d / 2 = (K 0 + Real.sqrt 3 * K 1) * d / 2
        + 2 * Real.pi by field_simp [hd]; ring, show (K 0 + 4 * Real.pi / d - Real.sqrt 3 * K 1) *
        d / 2 = (K 0 - Real.sqrt 3 * K 1) * d / 2 + 2 * Real.pi by field_simp [hd]; ring,
      hs4, Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hf1 : ∀ K, f (K + ![0, 4 * Real.sqrt 3 * Real.pi / d]) = f K := fun K ↦ by
    simp only [f, haldaneCouplingF_apply, Pi.add_apply, cons_val_zero, cons_val_one, add_zero]
    rw [show (K 0 + Real.sqrt 3 * (K 1 + 4 * Real.sqrt 3 * Real.pi / d)) * d / 2 =
        (K 0 + Real.sqrt 3 * K 1) * d / 2 + 6 * Real.pi by
          field_simp [hd]; linear_combination 4 * Real.pi * hsq3,
      show (K 0 - Real.sqrt 3 * (K 1 + 4 * Real.sqrt 3 * Real.pi / d)) * d / 2 =
        (K 0 - Real.sqrt 3 * K 1) * d / 2 - 6 * Real.pi by
          field_simp [hd]; linear_combination -4 * Real.pi * hsq3,
      hs6, ← hs6 (_ - 6 * Real.pi), sub_add_cancel]
  have hg0 : ∀ K, g (K + ![4 * Real.pi / d, 0]) = g K := fun K ↦ by
    simp only [g, haldaneCouplingG_eq_cos_exp, Pi.add_apply, cons_val_zero, cons_val_one, add_zero]
    rw [show (K 0 + 4 * Real.pi / d) * d / 2 = K 0 * d / 2 + 2 * Real.pi by field_simp [hd]; ring,
      Real.cos_add_two_pi]
  have hg1 : ∀ K, g (K + ![0, 4 * Real.sqrt 3 * Real.pi / d]) = g K := fun K ↦ by
    simp only [g, haldaneCouplingG_eq_cos_exp, Pi.add_apply, cons_val_zero, cons_val_one, add_zero]
    have he4 : Complex.exp (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((4 * Real.pi : ℝ) : ℂ) = 2 * ↑Real.pi * Complex.I +
        2 * ↑Real.pi * Complex.I by push_cast; ring, Complex.exp_add, exp_two_pi_mul_I, one_mul]
    have he6 : Complex.exp (Complex.I * ((6 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((6 * Real.pi : ℝ) : ℂ) = Complex.I * ((4 * Real.pi : ℝ) : ℂ) +
        2 * ↑Real.pi * Complex.I by push_cast; ring, Complex.exp_add, he4, exp_two_pi_mul_I,
          mul_one]
    have harg1 : (K 1 + 4 * Real.sqrt 3 * Real.pi / d) * d / Real.sqrt 3 =
        K 1 * d / Real.sqrt 3 + 4 * Real.pi := by field_simp [hd, hs3]
    have harg2 : Real.sqrt 3 * d * (K 1 + 4 * Real.sqrt 3 * Real.pi / d) / 2 =
        Real.sqrt 3 * d * K 1 / 2 + 6 * Real.pi := by
      field_simp [hd]; linear_combination 4 * Real.pi * hsq3
    rw [harg1, harg2, ofReal_add, ofReal_add, mul_add (-Complex.I), Complex.exp_add,
      show -Complex.I * ((4 * Real.pi : ℝ) : ℂ) = -(Complex.I * ((4 * Real.pi : ℝ) : ℂ)) by ring,
      Complex.exp_neg, he4, inv_one, mul_one, mul_add Complex.I, Complex.exp_add, he6, mul_one]
  exact ⟨fun K ↦ haldaneSphereVector_two_neg_of_pos (hfpos K) (g K), fun j ↦
    haldaneNorthPoleConnection_contDiff_of_pos hf2 hg2 hfpos j, by
    rw [(haldaneTorusCurvature_eq_zero_of_pos hf2 hg2 hfpos hf0 hf1 hg0 hg1).2, mul_zero]⟩

end Papers.arxiv_2202_08643
