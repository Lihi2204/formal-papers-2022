module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v2),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05625.CompositionalFlow
public import Papers.arxiv_2207_05625.EigenpairLifting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Linear Degeneracy at Boundary Chemical Eigenvalues and Section 3 Witnesses

Formalization of linear degeneracy for the boundary chemical eigenvalues `Λ = 0` and `Λ = 1`
(Corollary 2) together with intended-domain eigenpair witnesses and
statement-discrepancy counterexamples from Section 3 of A. C. Alvarez,
J. Bruining, and D. Marchesin, *Nonlinear wave interactions in geochemical modeling*
(`arXiv:2207.05625v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_05625.linearlyDegenerate_zero_eigenvalue_of_conserved_water`,
  `Papers.arxiv_2207_05625.linearlyDegenerate_one_eigenvalue_of_conserved_oil`: exact linear
  degeneracy `D λ_c(s, y, u)(r) = 0` along any eigenvector `r` of `pencilMatrix` at `c = 0`
  (respectively `c = 1`) when a species present in water (respectively oil) vanishes to first order
  in the complementary fluid phase and has stationary rock adsorption.
- `Papers.arxiv_2207_05625.exists_nontrivial_chemical_eigenpair`: smooth `m = 1` geochemical
  witness exhibiting a nontrivial reduced and lifted eigenpair at `Λ = 0` with linear degeneracy
  and non-vanishing at `Λ = 1`.
- `Papers.arxiv_2207_05625.exists_not_linearlyDegenerate_zero_without_tracer`: intended-domain
  counterexample (`0 < φ < 1`, `s ∈ (0, 1)`, `0 < u`, compositional S-shaped flow, stationary rock
  adsorption, `chemMatB ≠ 0`) showing that `D λ_0(s, y, u)(r) ≠ 0` when all species partition into
  both fluid phases.
- `Papers.arxiv_2207_05625.exists_paper_eigenvector_lift_mismatch`: intended-domain
  counterexample refuting both the unpulled left eigenvector formula `(0, l, 0)` and the
  unpivoted/swapped right-eigenvector lift formula.

## Source correspondence

- Corollary 2 (`Surfacecomplexx1.tex`, lines 577–581):
  `linearlyDegenerate_zero_eigenvalue_of_conserved_water`,
  `linearlyDegenerate_one_eigenvalue_of_conserved_oil`,
  `exists_nontrivial_chemical_eigenpair`,
  `exists_not_linearlyDegenerate_zero_without_tracer`.
- Proposition 1 eigenvector formulas Eq. (21) and
  Eqs. (42)–(47) (`Surfacecomplexx1.tex`, lines 318–323, 532–559):
  `exists_paper_eigenvector_lift_mismatch`.

## Formalization Notes

- Corollary 2 (`Surfacecomplexx1.tex`, lines 577–581) omits the conserved
  phase-tracer and stationary rock-adsorption hypotheses needed for `Λ = 0` or `Λ = 1` to force
  linear degeneracy (`exists_not_linearlyDegenerate_zero_without_tracer`);
  `linearlyDegenerate_zero_eigenvalue_of_conserved_water` and
  `linearlyDegenerate_one_eigenvalue_of_conserved_oil` establish the sharp repaired statements.
- Proposition 1 (Eq. (21), Eqs. (42)–(47)) omits
  the row-elimination pullback on left eigenvectors and swaps/unpivots the right-lift coordinates;
  `exists_paper_eigenvector_lift_mismatch` refutes both literal expressions on `StateSpace 1`.
-/

public noncomputable section

namespace Papers.arxiv_2207_05625

open Matrix

private lemma forall_fin_add_two {m : ℕ} {P : Fin (m + 2) → Prop} :
    (∀ j : Fin (m + 2), P j) ↔ P 0 ∧ (∀ k : Fin m, P k.succ.castSucc) ∧ P (Fin.last (m + 1)) := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ']; simp_rw [Fin.succ_castSucc, Fin.succ_last]

private lemma sum_fin_add_two {m : ℕ} (g : Fin (m + 2) → ℝ) :
    ∑ j : Fin (m + 2), g j = g 0 + (∑ k : Fin m, g k.succ.castSucc) + g (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp_rw [Fin.succ_castSucc, Fin.succ_last, add_assoc]

private lemma clm_apply_euclideanSpace {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    L w = ∑ k : Fin m, L (EuclideanSpace.single k 1) * w.ofLp k := by
  have hw : w = ∑ k : Fin m, w k • EuclideanSpace.single k (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]

private lemma fderiv_real_apply (g : ℝ → ℝ) (t r₁ : ℝ) :
    fderiv ℝ g t r₁ = r₁ * deriv g t := by
  conv_lhs => rw [← mul_one r₁, ← smul_eq_mul]
  rw [map_smul, smul_eq_mul, deriv]

private def stateSyCLM (m : ℕ) : StateSpace m →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)))

private lemma hasFDerivAt_state_f {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin m)} {u : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y)) :
    HasFDerivAt (fun p : StateSpace m ↦ f p.1 p.2.1)
      ((fderiv ℝ (Function.uncurry f) (s, y)).comp (stateSyCLM m)) (s, y, u) :=
  show HasFDerivAt (Function.uncurry f ∘ fun p : StateSpace m ↦ (p.1, p.2.1)) _ (s, y, u) from
    hf.hasFDerivAt.comp (s, y, u)
      (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp (s, y, u) hasFDerivAt_snd))

private lemma fderiv_state_f_apply {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y)) (p : StateSpace m) :
    ((fderiv ℝ (Function.uncurry f) (s, y)).comp (stateSyCLM m)) p =
      p.1 * deriv (fun t ↦ f t y) s + fderiv ℝ (f s) y p.2.1 := by
  have hsplit := TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hf (p.1, p.2.1)
  simp only [Function.uncurry_apply_pair] at hsplit
  simp only [stateSyCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hsplit,
    fderiv_real_apply (fun x ↦ f x y) s p.1]

private lemma hasFDerivAt_state_u {m : ℕ} (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    HasFDerivAt (fun p : StateSpace m ↦ p.2.2)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ))) (s, y, u) :=
  hasFDerivAt_snd.comp (s, y, u) hasFDerivAt_snd

private lemma fderiv_div_real_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → ℝ} {dg dh : E →L[ℝ] ℝ} {p r : E}
    (hg : HasFDerivAt g dg p) (hh : HasFDerivAt h dh p) (hp : h p ≠ 0) :
    fderiv ℝ (fun x ↦ g x / h x) p r = (dg r * h p - g p * dh r) / h p ^ 2 := by
  have hmul := hg.mul ((hasFDerivAt_inv hp).comp p hh)
  rw [show (fun x ↦ g x / h x) = g * ((fun x ↦ x⁻¹) ∘ h) from funext fun _ ↦ div_eq_mul_inv _ _,
    hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul]
  field_simp; ring

/-! ### Repaired Linear Degeneracy at `Λ = 0` and `Λ = 1` -/

section LinearDegeneracy

variable {m : ℕ} {φ : ℝ} {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {s : ℝ} {y : EuclideanSpace ℝ (Fin m)} {u : ℝ}

private lemma fderiv_chemicalSpeed_const_eq_zero {c : ℝ} {r : StateSpace m}
    (hφ : φ ≠ 0) (hsc : s ≠ c) (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y))
    (hlin : u * (r.1 * deriv (fun t ↦ f t y) s + fderiv ℝ (f s) y r.2.1) +
      (f s y - c) * r.2.2 = φ * chemicalSpeed φ f s y u c * r.1) :
    fderiv ℝ (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 c) (s, y, u) r = 0 := by
  have hnum : HasFDerivAt (fun p : StateSpace m ↦ p.2.2 * (f p.1 p.2.1 - c)) _ (s, y, u) :=
    (hasFDerivAt_state_u s y u).mul
      ((hasFDerivAt_state_f (u := u) hf).sub (hasFDerivAt_const c (s, y, u)))
  have hden : HasFDerivAt (fun p : StateSpace m ↦ φ * (p.1 - c)) _ (s, y, u) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin m) × ℝ)
      (p := (s, y, u))).sub (hasFDerivAt_const c (s, y, u))).const_mul φ
  have hfun_eq : (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 c) =
      fun p : StateSpace m ↦ (p.2.2 * (f p.1 p.2.1 - c)) / (φ * (p.1 - c)) := by
    ext p; simp only [chemicalSpeed_def, div_mul_div_comm]
  rw [hfun_eq, fderiv_div_real_apply hnum hden (mul_ne_zero hφ (sub_ne_zero.mpr hsc))]
  simp only [add_apply, sub_apply, zero_apply, smul_apply, fderiv_state_f_apply hf r,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  have huf : u * (f s y - c) = φ * chemicalSpeed φ f s y u c * (s - c) := by
    have hsub : s - c ≠ 0 := sub_ne_zero.mpr hsc
    simp only [chemicalSpeed_def]; field_simp
  have hlin' : u * (r.1 * deriv (fun t ↦ f t y) s + (fderiv ℝ (f s) y) r.2.1 - 0) +
      (f s y - c) * r.2.2 = φ * chemicalSpeed φ f s y u c * (r.1 - 0) := by linarith [hlin]
  rw [show (u * (r.1 * deriv (fun t ↦ f t y) s + (fderiv ℝ (f s) y) r.2.1 - 0) +
      (f s y - c) * r.2.2) * (φ * (s - c)) - u * (f s y - c) * (φ * (r.1 - 0)) = 0 by
    rw [hlin', huf]; ring, zero_div]

private lemma sum_mul_fderiv_euclideanSpace (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    ∑ k : Fin m, (c * L (EuclideanSpace.single k 1)) * w.ofLp k = c * L w := by
  rw [clm_apply_euclideanSpace L w, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Repaired linear degeneracy at `Λ = 0`: if species `j` vanishes to first order in the oil phase
at `y` (`ro y j = 0`, `fderiv ℝ (fun z ↦ ro z j) y = 0`), is present in water (`rw y j ≠ 0`), and
has stationary rock adsorption (`fderiv ℝ (fun z ↦ rr z j) y = 0`), then every eigenvector `r` of
`pencilMatrix` at `chemicalSpeed φ f s y u 0` annihilates `fderiv (chemicalSpeed · · · 0)`. -/
theorem linearlyDegenerate_zero_eigenvalue_of_conserved_water {j : Fin (m + 2)} {r : StateSpace m}
    (hro : ro y j = 0) (hdro : fderiv ℝ (fun z ↦ ro z j) y = 0) (hrw : rw y j ≠ 0)
    (hdrr : fderiv ℝ (fun z ↦ rr z j) y = 0) (hφ : φ ≠ 0) (hs : s ≠ 0)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y))
    (hr : pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u 0) *ᵥ
      stateVec r.1 r.2.1 r.2.2 = 0) :
    fderiv ℝ (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 0) (s, y, u) r = 0 := by
  have hξ₂ : xi2 φ f s y u (chemicalSpeed φ f s y u 0) = 0 := by
    rw [xi2_chemicalSpeed f y u hφ hs]; ring
  have hrj := congrFun hr j; rw [mulVec, dotProduct, sum_fin_add_two] at hrj
  simp only [pencilMatrix_zero, pencilMatrix_middle, pencilMatrix_last, stateVec_zero,
    stateVec_middle, stateVec_last, Pi.zero_apply, rhoJump_def, fluxBaseMap_def, hro, sub_zero,
    zero_mul, add_zero, hξ₂, mul_zero, hdro, hdrr, zero_apply, zero_add] at hrj
  rw [sum_mul_fderiv_euclideanSpace (fderiv ℝ (f s) y) r.2.1 (u * rw y j)] at hrj
  have hlin := (mul_eq_zero.mp (show rw y j * (xi1 φ f s y u (chemicalSpeed φ f s y u 0) * r.1 +
    u * fderiv ℝ (f s) y r.2.1 + f s y * r.2.2) = 0 by linarith [hrj])).resolve_left hrw
  rw [xi1_def] at hlin; exact fderiv_chemicalSpeed_const_eq_zero hφ hs hf (by linarith)

/-- Dual repaired linear degeneracy at `Λ = 1`: if species `j` vanishes to first order in the water
phase at `y` (`rw y j = 0`, `fderiv ℝ (fun z ↦ rw z j) y = 0`), is present in oil (`ro y j ≠ 0`),
and has stationary rock adsorption (`fderiv ℝ (fun z ↦ rr z j) y = 0`), then every eigenvector `r`
of `pencilMatrix` at `chemicalSpeed φ f s y u 1` annihilates `fderiv (chemicalSpeed · · · 1)`. -/
theorem linearlyDegenerate_one_eigenvalue_of_conserved_oil {j : Fin (m + 2)} {r : StateSpace m}
    (hrw : rw y j = 0) (hdrw : fderiv ℝ (fun z ↦ rw z j) y = 0) (hro : ro y j ≠ 0)
    (hdrr : fderiv ℝ (fun z ↦ rr z j) y = 0) (hφ : φ ≠ 0) (hs : s ≠ 1)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y))
    (hr : pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u 1) *ᵥ
      stateVec r.1 r.2.1 r.2.2 = 0) :
    fderiv ℝ (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 1) (s, y, u) r = 0 := by
  have hξ₃ : xi3 φ f s y u (chemicalSpeed φ f s y u 1) = 0 := by
    rw [xi3_chemicalSpeed f y u hφ hs]; ring
  have hrj := congrFun hr j; rw [mulVec, dotProduct, sum_fin_add_two] at hrj
  simp only [pencilMatrix_zero, pencilMatrix_middle, pencilMatrix_last, stateVec_zero,
    stateVec_middle, stateVec_last, Pi.zero_apply, rhoJump_def, fluxBaseMap_def, hrw, zero_sub,
    zero_mul, zero_add, hξ₃, mul_zero, hdrw, hdrr, zero_apply, sub_zero] at hrj
  rw [sum_mul_fderiv_euclideanSpace (fderiv ℝ (f s) y) r.2.1 (u * -ro y j)] at hrj
  have hlin := (mul_eq_zero.mp (show ro y j * (-xi1 φ f s y u (chemicalSpeed φ f s y u 1) * r.1 -
    u * fderiv ℝ (f s) y r.2.1 + (1 - f s y) * r.2.2) = 0 by linarith [hrj])).resolve_left hro
  rw [xi1_def] at hlin; exact fderiv_chemicalSpeed_const_eq_zero hφ hs hf (by linarith)

end LinearDegeneracy

/-! ### Intended-Domain Witnesses and Statement Counterexamples -/

section Witnesses

private lemma fderiv_one_add_coord_zero :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 + z.ofLp 0) 0
      (EuclideanSpace.single 0 1) = 1 := by
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have h : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 + z.ofLp 0) proj₀ 0 :=
    (proj₀.hasFDerivAt (x := 0)).const_add (1 : ℝ)
  rw [h.fderiv]; simp [proj₀]

private def ceRw : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ :=
  fun z ↦ stateVec 2 (fun _ ↦ 1 + z.ofLp 0) 1

private def ceRo : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ :=
  fun z ↦ stateVec (1 + z.ofLp 0) (fun _ ↦ 2) 2

private def ceFlow : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun t _ ↦ ConservationLaw.cubicBuckleyLeverett t

private def ceSStar : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1 / 2

private lemma ceFlow_quarter : ConservationLaw.cubicBuckleyLeverett (1 / 4) = 5 / 32 := by
  norm_num [ConservationLaw.cubicBuckleyLeverett_def]

private lemma deriv_ceFlow_quarter :
    deriv ConservationLaw.cubicBuckleyLeverett (1 / 4) = 9 / 8 := by
  norm_num [ConservationLaw.deriv_cubicBuckleyLeverett]

private lemma fderiv_ceFlow_y (t : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (ceFlow t) z = 0 := fderiv_const_apply _

private lemma ce_elimVarsigma_zero : elimVarsigma ceRw ceRo 0 1 0 = 0 := by
  simp only [elimVarsigma_def, elimVarrho_def, elimNu_def, rhoJump_def, ceRw, ceRo, stateVec_zero,
    stateVec_last, show (1 : Fin 3) = (0 : Fin 1).castSucc.succ from rfl, stateVec_castSucc_succ,
    fderiv_const_apply, zero_apply]
  rw [fderiv_one_add_coord_zero]; norm_num

private lemma ce_elimVartheta_zero : elimVartheta ceRw ceRo 0 1 0 = 3 := by
  simp only [elimVartheta_def, elimGamma_def, elimNu_def, rhoJump_def, ceRw, ceRo, stateVec_zero,
    stateVec_last, show (1 : Fin 3) = (0 : Fin 1).castSucc.succ from rfl, stateVec_castSucc_succ,
    fderiv_const_apply, zero_apply]
  rw [fderiv_one_add_coord_zero]; norm_num

private lemma ce_chemMatB_ne_zero : chemMatB (1 / 2) ceRw ceRo 0 ≠ 0 := by
  intro h; have h0 := congrFun (congrFun h 0) 0
  rw [chemMatB_apply, show (0 : Fin 1).succ.castSucc = (1 : Fin 3) from rfl, ce_elimVarsigma_zero,
    ce_elimVartheta_zero] at h0; norm_num at h0

private lemma ce_reducedBlock_zero :
    reducedBlockMatrix (1 / 2) ceRw ceRo 0 ceFlow (1 / 4) 0 1
      (chemicalSpeed (1 / 2) ceFlow (1 / 4) 0 1 0) = 0 := by
  ext l r; rw [Subsingleton.elim l 0, Subsingleton.elim r 0]
  have hξ₂ : xi2 (1 / 2) ceFlow (1 / 4) 0 1
      (chemicalSpeed (1 / 2) ceFlow (1 / 4) 0 1 0) = 0 := by
    rw [xi2_chemicalSpeed ceFlow 0 1 (by norm_num) (by norm_num)]; ring
  simp only [reducedBlockMatrix_apply, show (0 : Fin 1).succ.castSucc = (1 : Fin 3) from rfl,
    ce_elimVartheta_zero, ce_elimVarsigma_zero, elimTau_def, elimPi_def, Pi.zero_apply,
    fderiv_const_apply, zero_apply, hξ₂]; norm_num

/-- Concrete `m = 1` (`Fin 3`) smooth geochemical witness exhibiting a nontrivial reduced
eigenvector `v ≠ 0` (`v 0 = 1`) with `reducedBlockMatrix *ᵥ v = 0` and
`pencilMatrix *ᵥ (rightLiftMatrix *ᵥ v) = 0` at `Λ = 0`, linear degeneracy of
`chemicalSpeed · · · 0` along the lifted eigenvector, and `reducedBlockMatrix *ᵥ v ≠ 0` at
`Λ = 1`, under full smoothness and nondegenerate pivot hypotheses. -/
theorem exists_nontrivial_chemical_eigenpair :
    ∃ (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (u : ℝ) (v : Fin 1 → ℝ),
      0 < s ∧ s < 1 ∧ 0 < u ∧
      Differentiable ℝ (Function.uncurry f) ∧
      (∀ j, Differentiable ℝ (fun z ↦ rw z j) ∧ Differentiable ℝ (fun z ↦ ro z j) ∧
        Differentiable ℝ (fun z ↦ rr z j)) ∧
      rhoJump rw ro y 0 ≠ 0 ∧ elimNu rw ro y (Fin.last 2) ≠ 0 ∧
      xi1 1 f s y u (chemicalSpeed 1 f s y u 0) ≠ 0 ∧
      chemMatB 1 rw ro y ≠ 0 ∧
      DifferentiableAt ℝ
        (fun p : StateSpace 1 ↦ chemicalSpeed 1 f p.1 p.2.1 p.2.2 0) (s, y, u) ∧
      v 0 = 1 ∧ v ≠ 0 ∧
      (chemMatA 1 rw ro y - (0 : ℝ) • chemMatB 1 rw ro y) *ᵥ v = 0 ∧
      reducedBlockMatrix 1 rw ro rr f s y u (chemicalSpeed 1 f s y u 0) *ᵥ v = 0 ∧
      pencilMatrix 1 rw ro rr f s y u (chemicalSpeed 1 f s y u 0) *ᵥ
        (rightLiftMatrix 1 rw ro rr f s y u (chemicalSpeed 1 f s y u 0) *ᵥ v) = 0 ∧
      reducedBlockMatrix 1 rw ro rr f s y u (chemicalSpeed 1 f s y u 1) *ᵥ v ≠ 0 ∧
      (let rVec := rightLiftMatrix 1 rw ro rr f s y u (chemicalSpeed 1 f s y u 0) *ᵥ v
       fderiv ℝ (fun p : StateSpace 1 ↦ chemicalSpeed 1 f p.1 p.2.1 p.2.2 0) (s, y, u)
        (rVec 0, WithLp.toLp 2 v, rVec (Fin.last 2)) = 0) := by
  let rw : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun z ↦ stateVec 1 (fun k ↦ 1 + z.ofLp k) 0
  let ro : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun _ ↦ stateVec 0 0 1
  let rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := 0
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ t ^ 2
  let s : ℝ := 1 / 2; let y : EuclideanSpace ℝ (Fin 1) := 0; let u : ℝ := 1
  let v : Fin 1 → ℝ := fun _ ↦ 1
  have hf_diff : Differentiable ℝ (Function.uncurry f) := by
    change Differentiable ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.1 ^ 2)
    exact differentiable_fst.pow 2
  have hdens_diff : ∀ j, Differentiable ℝ (fun z ↦ rw z j) ∧
      Differentiable ℝ (fun z ↦ ro z j) ∧ Differentiable ℝ (fun z ↦ rr z j) := by
    intro j
    let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    have hadd : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 + z.ofLp 0) :=
      (differentiable_const (1 : ℝ)).fun_add proj₀.differentiable
    refine ⟨?_, differentiable_const _, differentiable_const _⟩
    revert j; rw [forall_fin_add_two]
    refine ⟨by simp [rw], fun k ↦ ?_,
      by simp only [rw, stateVec_last]; exact differentiable_const _⟩
    rw [Subsingleton.elim k 0]
    have h1 : (fun z ↦ rw z (0 : Fin 1).succ.castSucc) = fun z ↦ 1 + z.ofLp 0 := by
      ext z; exact stateVec_middle 1 (fun k ↦ 1 + z.ofLp k) 0 0
    rw [h1]; exact hadd
  have hρ : rhoJump rw ro y 0 ≠ 0 := by norm_num [rhoJump_def, rw, ro, y]
  have hν : elimNu rw ro y (Fin.last 2) ≠ 0 := by
    simp only [elimNu_def, rw, ro, y, stateVec_zero, stateVec_last]; norm_num
  have hξ : xi1 1 f s y u (chemicalSpeed 1 f s y u 0) ≠ 0 := by
    have hd : deriv (fun t : ℝ ↦ t ^ 2) s = 1 := by
      rw [(hasDerivAt_pow 2 s).deriv]; norm_num [s]
    simp only [xi1_def, chemicalSpeed_def, f]; rw [hd]; norm_num [s, u]
  have hB_ne : chemMatB 1 rw ro y ≠ 0 := by
    intro hB
    have h0 := congrFun (congrFun hB 0) 0
    have hrw1 : (fun z ↦ rw z (0 : Fin 1).succ.castSucc) = fun z ↦ 1 + z.ofLp 0 := by
      ext z; exact stateVec_middle 1 (fun k ↦ 1 + z.ofLp k) 0 0
    simp only [chemMatB_apply, elimVarsigma_def, elimVartheta_def, elimGamma_def, elimVarrho_def,
      elimNu_def, rhoJump_def, hrw1] at h0
    simp only [rw, ro, y, stateVec_zero, stateVec_last, stateVec_middle, fderiv_const_apply,
      zero_apply] at h0
    rw [fderiv_one_add_coord_zero] at h0
    norm_num at h0
  have hcs_diff : DifferentiableAt ℝ
      (fun p : StateSpace 1 ↦ chemicalSpeed 1 f p.1 p.2.1 p.2.2 0) (s, y, u) := by
    have heq : (fun p : StateSpace 1 ↦ chemicalSpeed 1 f p.1 p.2.1 p.2.2 0) =
        fun p : StateSpace 1 ↦ p.2.2 * p.1 := by
      ext p
      simp only [chemicalSpeed_def, f, sub_zero, div_one]
      by_cases hp : p.1 = 0
      · simp [hp]
      · field_simp [hp]
    rw [heq]
    exact (hasFDerivAt_state_u s y u).differentiableAt.mul differentiableAt_fst
  have hchem0 : (chemMatA 1 rw ro y - (0 : ℝ) • chemMatB 1 rw ro y) *ᵥ v = 0 := by
    ext l; fin_cases l
    simp [mulVec, dotProduct, chemMatA_apply, elimVarsigma_def, elimVarrho_def, ro]
  have hred0 : reducedBlockMatrix 1 rw ro rr f s y u (chemicalSpeed 1 f s y u 0) *ᵥ v = 0 := by
    ext l; fin_cases l
    simp [mulVec, dotProduct, reducedBlockMatrix_apply, elimVartheta_def, elimVarsigma_def,
      elimTau_def, elimGamma_def, elimVarrho_def, elimPi_def, elimNu_def, xi2_def, xi3_def,
      chemicalSpeed_def, rw, ro, rr, f, s, y, u, v]
  refine ⟨rw, ro, rr, f, s, y, u, v, by norm_num [s], by norm_num [s], one_pos,
    hf_diff, hdens_diff, hρ, hν, hξ, hB_ne, hcs_diff,
    rfl, fun hv ↦ by simpa [v] using congrFun hv 0,
    hchem0, hred0, pencilMatrix_mulVec_rightLiftMatrix_eq_zero hρ hν hξ hred0, ?_, ?_⟩
  · intro hred1; have h0 := congrFun hred1 0; rw [mulVec, dotProduct, Fin.sum_univ_one] at h0
    simp only [reducedBlockMatrix_apply, elimVartheta_def, elimVarsigma_def, elimTau_def,
      elimGamma_def, elimVarrho_def, elimPi_def, elimNu_def, rhoJump_def, xi2_def, xi3_def,
      chemicalSpeed_def, rw, ro, rr, f, s, y, u, v, Pi.zero_apply, stateVec_zero, stateVec_middle,
      stateVec_last] at h0
    rw [fderiv_one_add_coord_zero] at h0; norm_num at h0
  · intro rVec
    have hrVec_eq : stateVec (rVec 0) (WithLp.toLp 2 v) (rVec (Fin.last 2)) = rVec := by
      conv_rhs => rw [eq_stateVec rVec]
      congr 1; ext k; dsimp only [rVec]; rw [rightLiftMatrix_mulVec, stateVec_middle]
    have hpencil' : pencilMatrix 1 rw ro rr f s y u (chemicalSpeed 1 f s y u 0) *ᵥ
        stateVec (rVec 0) (WithLp.toLp 2 v) (rVec (Fin.last 2)) = 0 := by
      rw [hrVec_eq]; exact pencilMatrix_mulVec_rightLiftMatrix_eq_zero hρ hν hξ hred0
    exact linearlyDegenerate_zero_eigenvalue_of_conserved_water (j := 0) (by simp [ro])
      (by simp [ro]) (by norm_num [rw]) (by simp [rr]) one_ne_zero (by norm_num [s])
      ((differentiableAt_fst :
        DifferentiableAt ℝ (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) (s, y)).pow 2) hpencil'

private def ldRw (z : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  stateVec 2 (fun k ↦ (3 / 2 : ℝ) * Real.exp (z.ofLp k)) (Real.exp (2 * z.ofLp 0))

private def ldRo (z : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  stateVec 1 (fun k ↦ Real.exp (z.ofLp k)) (Real.exp (2 * z.ofLp 0))

private def ldFlow (t : ℝ) (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ConservationLaw.quadraticBrooksCoreyFlow 1 (Real.exp (z.ofLp 0)) t

private lemma fderiv_mul_exp_ld (a c : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ a * Real.exp (c * w.ofLp 0)) z
        (EuclideanSpace.single 0 1) = a * c * Real.exp (c * z.ofLp 0) := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hp : ∀ w : EuclideanSpace ℝ (Fin 1), (EuclideanSpace.proj (0 : Fin 1)) w = w.ofLp 0 :=
    fun _ ↦ rfl
  have hd : HasFDerivAt (fun w ↦ a * Real.exp (c * p₀ w))
      ((a * c * Real.exp (c * z.ofLp 0)) • p₀) z :=
    (((p₀.hasFDerivAt (x := z)).const_mul c).exp.const_mul a).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [smul_apply, smul_eq_mul, p₀, hp]; ring)
  change fderiv ℝ (fun w ↦ a * Real.exp (c * p₀ w)) z (EuclideanSpace.single 0 1) = _
  rw [hd.fderiv]; simp [p₀]

private lemma ldRw_1_eq :
    (fun w ↦ ldRw w (0 : Fin 1).succ.castSucc) =
      fun w ↦ (3 / 2 : ℝ) * Real.exp (1 * w.ofLp 0) := by
  ext w; rw [ldRw, stateVec_middle]; simp

private lemma ldRw_2_eq :
    (fun w ↦ ldRw w (Fin.last 2)) = fun w ↦ (1 : ℝ) * Real.exp (2 * w.ofLp 0) := by
  ext w; rw [ldRw, show Fin.last 2 = Fin.last (1 + 1) from rfl, stateVec_last]; simp

private lemma ldRo_1_eq :
    (fun w ↦ ldRo w (0 : Fin 1).succ.castSucc) =
      fun w ↦ (1 : ℝ) * Real.exp (1 * w.ofLp 0) := by
  ext w; rw [ldRo, stateVec_middle]; simp

private lemma ldRo_2_eq :
    (fun w ↦ ldRo w (Fin.last 2)) = fun w ↦ (1 : ℝ) * Real.exp (2 * w.ofLp 0) := by
  ext w; rw [ldRo, show Fin.last 2 = Fin.last (1 + 1) from rfl, stateVec_last]; simp

private lemma ld_chemMatA_eq_zero (z : EuclideanSpace ℝ (Fin 1)) :
    chemMatA (1 / 2) ldRw ldRo z = 0 := by
  ext l r
  rw [Subsingleton.elim l 0, Subsingleton.elim r 0]
  have hro0 : (fun w ↦ ldRo w 0) = fun _ ↦ (1 : ℝ) := by ext w; simp [ldRo]
  simp only [chemMatA_apply, elimVarsigma_def, elimVarrho_def, elimNu_def, rhoJump_def,
    show Fin.last (1 + 1) = Fin.last 2 from rfl, hro0, ldRo_1_eq, ldRo_2_eq,
    fderiv_const_apply, zero_apply, fderiv_mul_exp_ld, Matrix.zero_apply]
  simp only [ldRw, ldRo, stateVec_zero, stateVec_middle,
    show Fin.last 2 = Fin.last (1 + 1) from rfl, stateVec_last, one_mul]
  ring

private lemma ld_chemMatB_zero_zero (z : EuclideanSpace ℝ (Fin 1)) :
    chemMatB (1 / 2) ldRw ldRo z 0 0 =
      -(1 / 4 : ℝ) * Real.exp (1 * z.ofLp 0) * Real.exp (2 * z.ofLp 0) := by
  have hrw0 : (fun w ↦ ldRw w 0) = fun _ ↦ (2 : ℝ) := by ext w; simp [ldRw]
  have hA := congrFun (congrFun (ld_chemMatA_eq_zero z) 0) 0
  rw [Matrix.zero_apply] at hA
  rw [chemMatB_apply, mul_sub, ← chemMatA_apply, hA, zero_sub]
  simp only [elimVartheta_def, elimGamma_def, elimNu_def, rhoJump_def,
    show Fin.last (1 + 1) = Fin.last 2 from rfl, hrw0, ldRw_1_eq, ldRw_2_eq,
    fderiv_const_apply, zero_apply, fderiv_mul_exp_ld]
  simp only [ldRw, ldRo, stateVec_zero, stateVec_middle,
    show Fin.last 2 = Fin.last (1 + 1) from rfl, stateVec_last, one_mul]
  ring

private lemma ld_chemMatB_ne_zero (z : EuclideanSpace ℝ (Fin 1)) :
    chemMatB (1 / 2) ldRw ldRo z ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  rw [ld_chemMatB_zero_zero] at h0
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_pos _).ne') (Real.exp_pos _).ne' h0

private lemma ldFlow_differentiable : Differentiable ℝ (Function.uncurry ldFlow) := by
  let ps : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let py : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have heq : Function.uncurry ldFlow = fun q ↦
      ps q ^ 2 * (ps q ^ 2 + (1 - ps q) ^ 2 * (Real.exp (py q))⁻¹)⁻¹ := by
    ext ⟨t, z⟩
    simp [ldFlow, ConservationLaw.quadraticBrooksCoreyFlow_def, div_eq_mul_inv, ps, py]
  have hden : ∀ q, ps q ^ 2 + (1 - ps q) ^ 2 * (Real.exp (py q))⁻¹ ≠ 0 := fun q ↦ by
    by_cases hq : ps q = 0
    · simp [hq]
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (by positivity)
        (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (Real.exp_pos _).le)))
  rw [heq]
  exact (ps.differentiable.pow 2).mul (((ps.differentiable.pow 2).add
    ((((differentiable_const 1).sub ps.differentiable).pow 2).mul
      (py.differentiable.exp.fun_inv fun _ ↦ (Real.exp_pos _).ne'))).fun_inv hden)

private lemma ldFlow_deriv_s_quarter :
    deriv (fun t ↦ ldFlow t 0) (1 / 4) = 24 / 25 := by
  have h0 : (fun t ↦ ldFlow t 0) = fun t ↦ t ^ 2 / (t ^ 2 + (1 - t) ^ 2) := by
    ext t; simp [ldFlow, ConservationLaw.quadraticBrooksCoreyFlow_def]
  have hden : ∀ t : ℝ, t ^ 2 + (1 - t) ^ 2 ≠ 0 := fun t ↦ by
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (t ^ 2 + (1 - t) ^ 2)) (24 / 25) (1 / 4) := by
    have hnum := hasDerivAt_pow 2 (1 / 4 : ℝ)
    have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) (1 / 4) := by
      simpa using (hasDerivAt_const (1 / 4 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (1 / 4 : ℝ))
    have hden_d : HasDerivAt (fun t : ℝ ↦ t ^ 2 + (1 - t) ^ 2)
        (2 * (1 / 4) + 2 * (1 - 1 / 4) * (-1)) (1 / 4) :=
      (hnum.fun_add (hd_sub.fun_pow 2)).congr_deriv (by ring)
    convert hnum.fun_div hden_d (hden (1 / 4)) using 1
    norm_num
  rw [h0, hd.deriv]

private lemma ldFlow_fderiv_y_quarter :
    fderiv ℝ (ldFlow (1 / 4)) 0 (EuclideanSpace.single 0 1) = 9 / 100 := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hd1 := (((Real.hasDerivAt_exp (0 : ℝ)).fun_inv (Real.exp_pos 0).ne').const_mul
    ((1 - (1 / 4 : ℝ)) ^ 2)).const_add ((1 / 4 : ℝ) ^ 2)
  have hd2 := (hd1.fun_inv (by norm_num)).const_mul ((1 / 4 : ℝ) ^ 2)
  have hf := hd2.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1)) (p₀.hasFDerivAt (x := 0))
  have heq : (fun y ↦ (1 / 4 : ℝ) ^ 2 *
      ((1 / 4 : ℝ) ^ 2 + (1 - (1 / 4 : ℝ)) ^ 2 * (Real.exp y)⁻¹)⁻¹) ∘ p₀ = ldFlow (1 / 4) := by
    ext z; simp [ldFlow, ConservationLaw.quadraticBrooksCoreyFlow_def, div_eq_mul_inv, p₀]
  rw [← heq, hf.fderiv]
  simp [p₀]
  norm_num

/-- Counterexample showing that the conserved-tracer hypothesis for linear degeneracy at `Λ = 0` is
essential: with `0 < φ < 1`, interior saturation `s ∈ Set.Ioo 0 1`, positive Darcy velocity
`0 < u`, compositional S-shaped fractional flow `IsParamSShapedFlow f sStar`, smooth densities,
stationary rock adsorption, all species strictly positive in both water and oil everywhere, and a
globally nondegenerate reduced chemical pencil (`∀ z, chemMatB ≠ 0`) with global unique generalized
eigenvalue `Λ = 0` everywhere in composition space, the lifted eigenvector `r` of `pencilMatrix`
still yields `fderiv (chemicalSpeed · · · 0) (s, y, u) r ≠ 0`. -/
theorem exists_not_linearlyDegenerate_zero_without_tracer :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (sStar : EuclideanSpace ℝ (Fin 1) → ℝ)
      (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (u : ℝ) (v : Fin 1 → ℝ) (r : StateSpace 1),
      0 < φ ∧ φ < 1 ∧ s ∈ Set.Ioo 0 1 ∧ 0 < u ∧ IsParamSShapedFlow f sStar ∧
      Differentiable ℝ (Function.uncurry f) ∧
      (∀ j, Differentiable ℝ (fun z ↦ rw z j) ∧ Differentiable ℝ (fun z ↦ ro z j) ∧
        Differentiable ℝ (fun z ↦ rr z j)) ∧
      (∀ z j, 0 < rw z j ∧ 0 < ro z j ∧ rr z j = 0 ∧ fderiv ℝ (fun w ↦ rr w j) z = 0) ∧
      (∀ z, chemMatB φ rw ro z ≠ 0) ∧ v ≠ 0 ∧
      (∀ z, (chemMatA φ rw ro z - (0 : ℝ) • chemMatB φ rw ro z) *ᵥ v = 0) ∧
      (∀ z (Λ : ℝ), Λ ≠ 0 → (chemMatA φ rw ro z - Λ • chemMatB φ rw ro z) *ᵥ v ≠ 0) ∧
      r.2.1 = WithLp.toLp 2 v ∧ stateVec r.1 r.2.1 r.2.2 ≠ 0 ∧
      pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u 0) *ᵥ
        stateVec r.1 r.2.1 r.2.2 = 0 ∧
      fderiv ℝ (fun p : StateSpace 1 ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 0) (s, y, u) r ≠ 0 := by
  obtain ⟨sStar, hsStar, _⟩ :=
    existsUnique_isParamSShapedFlow_quadraticBrooksCoreyFlow
      (m := 1) (μw := fun _ ↦ (1 : ℝ)) (μo := fun z ↦ Real.exp (z.ofLp 0))
      (fun _ ↦ zero_lt_one) (fun z ↦ Real.exp_pos (z.ofLp 0))
  let v : Fin 1 → ℝ := fun _ ↦ 1
  let rVec := rightLiftMatrix (1 / 2) ldRw ldRo 0 ldFlow (1 / 4) 0 1
    (chemicalSpeed (1 / 2) ldFlow (1 / 4) 0 1 0) *ᵥ v
  let r : StateSpace 1 := (rVec 0, WithLp.toLp 2 v, rVec (Fin.last 2))
  have hrVec_eq : stateVec r.1 r.2.1 r.2.2 = rVec := by
    conv_rhs => rw [eq_stateVec rVec]
    congr 1; ext k; dsimp only [r, rVec]; rw [rightLiftMatrix_mulVec, stateVec_middle]
  have hv_ne : v ≠ 0 := fun hv ↦ by simpa [v] using congrFun hv 0
  have hflow_q : ldFlow (1 / 4) 0 = 1 / 10 := by
    simp [ldFlow, ConservationLaw.quadraticBrooksCoreyFlow_def]; norm_num
  have hred0 : reducedBlockMatrix (1 / 2) ldRw ldRo 0 ldFlow (1 / 4) 0 1
      (chemicalSpeed (1 / 2) ldFlow (1 / 4) 0 1 0) *ᵥ v = 0 := by
    rw [reducedBlockMatrix_chemicalSpeed_mulVec_eq_zero_iff_of_fderiv_eq_zero
      ldRw ldRo ldFlow (by norm_num) one_ne_zero (by norm_num) (by rw [hflow_q]; norm_num)
      (fun _ ↦ by simp) v]
    rw [ld_chemMatA_eq_zero, zero_smul, sub_zero, zero_mulVec]
  refine ⟨1 / 2, ldRw, ldRo, 0, ldFlow, sStar, 1 / 4, 0, 1, v, r,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, one_pos, hsStar,
    ldFlow_differentiable, ?_, ?_, ld_chemMatB_ne_zero, hv_ne,
    fun z ↦ by rw [ld_chemMatA_eq_zero, zero_smul, sub_zero, zero_mulVec],
    ?_, rfl,
    hrVec_eq ▸ rightLiftMatrix_mulVec_ne_zero (1 / 2) ldRw ldRo 0 ldFlow (1 / 4) 0 1 _ hv_ne,
    hrVec_eq ▸ pencilMatrix_mulVec_rightLiftMatrix_eq_zero (by norm_num [rhoJump_def, ldRw, ldRo])
      (by simp only [elimNu_def, ldRw, ldRo, stateVec_zero, stateVec_last]; norm_num)
      (by simp only [xi1_def, chemicalSpeed_def, hflow_q, ldFlow_deriv_s_quarter]
          norm_num)
      hred0,
    ?_⟩
  · intro j
    let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    have hexp1 : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (z.ofLp 0)) :=
      proj₀.differentiable.exp
    have hexp2 :
        Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (2 * z.ofLp 0)) :=
      (proj₀.differentiable.const_mul 2).exp
    refine ⟨?_, ?_, differentiable_const _⟩
    · revert j; rw [forall_fin_add_two]
      refine ⟨by simp [ldRw], fun k ↦ ?_, by rw [ldRw_2_eq]; simpa using hexp2⟩
      rw [Subsingleton.elim k 0, ldRw_1_eq]
      simpa using hexp1.const_mul (3 / 2 : ℝ)
    · revert j; rw [forall_fin_add_two]
      refine ⟨by simp [ldRo], fun k ↦ ?_, by rw [ldRo_2_eq]; simpa using hexp2⟩
      rw [Subsingleton.elim k 0, ldRo_1_eq]
      simpa using hexp1
  · intro z j; revert j; rw [forall_fin_add_two]
    simp only [ldRw, ldRo, stateVec_zero, stateVec_middle, stateVec_last]
    exact ⟨⟨by norm_num, by norm_num, rfl, by simp⟩,
      fun _ ↦ ⟨mul_pos (by norm_num) (Real.exp_pos _), Real.exp_pos _, rfl, by simp⟩,
      ⟨Real.exp_pos _, Real.exp_pos _, rfl, by simp⟩⟩
  · intro z Λ hΛ hzero
    have h0 := congrFun hzero 0
    rw [mulVec, dotProduct, Fin.sum_univ_one] at h0
    simp only [Matrix.sub_apply, Matrix.smul_apply, ld_chemMatA_eq_zero, Matrix.zero_apply,
      zero_sub, smul_eq_mul, ld_chemMatB_zero_zero, v, Pi.zero_apply] at h0
    have hne : -(Λ * (-(1 / 4 : ℝ) * Real.exp (1 * z.ofLp 0) * Real.exp (2 * z.ofLp 0))) * 1 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hΛ (mul_ne_zero
        (mul_ne_zero (by norm_num) (Real.exp_pos _).ne') (Real.exp_pos _).ne'))) one_ne_zero
    exact hne h0
  · have hrw0 : (fun w ↦ ldRw w 0) = fun _ ↦ (2 : ℝ) := by ext w; simp [ldRw]
    have hro0 : (fun w ↦ ldRo w 0) = fun _ ↦ (1 : ℝ) := by ext w; simp [ldRo]
    have hξ₂ : xi2 (1 / 2) ldFlow (1 / 4) 0 1
        (chemicalSpeed (1 / 2) ldFlow (1 / 4) 0 1 0) = 0 := by
      rw [xi2_chemicalSpeed ldFlow 0 1 (by norm_num) (by norm_num)]; ring
    have hξ₃ : xi3 (1 / 2) ldFlow (1 / 4) 0 1
        (chemicalSpeed (1 / 2) ldFlow (1 / 4) 0 1 0) = 3 / 5 := by
      rw [xi3_chemicalSpeed ldFlow 0 1 (by norm_num) (by norm_num), hflow_q]; norm_num
    have hru : r.2.2 = -6 / 5 := by
      dsimp only [r, rVec]; rw [rightLiftMatrix_mulVec, stateVec_last, Fin.sum_univ_one]
      simp only [rightLiftCoeffA_def, elimGamma_def, elimVarrho_def, elimPi_def, elimNu_def,
        rhoJump_def, show Fin.last (1 + 1) = Fin.last 2 from rfl, hrw0, hro0, ldRw_2_eq, ldRo_2_eq,
        fderiv_const_apply, zero_apply, fderiv_mul_exp_ld, hξ₂, hξ₃, v, Pi.zero_apply]
      simp only [ldRw, ldRo, stateVec_zero, show Fin.last 2 = Fin.last (1 + 1) from rfl,
        stateVec_last]
      norm_num
    have hr0 : r.1 = 123 / 56 := by
      dsimp only [r, rVec]; rw [rightLiftMatrix_mulVec, stateVec_zero, Fin.sum_univ_one]
      rw [rightLiftCoeffB_def]
      have hA : rightLiftCoeffA (1 / 2) ldRw ldRo 0 ldFlow (1 / 4) 0 1
          (chemicalSpeed (1 / 2) ldFlow (1 / 4) 0 1 0) 0 = -6 / 5 := by
        have := hru
        dsimp only [r, rVec] at this
        rwa [rightLiftMatrix_mulVec, stateVec_last, Fin.sum_univ_one, mul_one] at this
      rw [hA, pencilMatrix_middle, hξ₂, hξ₃, fluxBaseMap_def, rhoJump_def, xi1_def,
        chemicalSpeed_def, hflow_q, ldFlow_deriv_s_quarter, ldFlow_fderiv_y_quarter, hrw0, hro0]
      simp only [ldRw, ldRo, stateVec_zero, fderiv_const_apply, zero_apply, Pi.zero_apply]
      norm_num
    have hs_fst : HasFDerivAt (fun p : StateSpace 1 ↦ p.1)
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1) × ℝ))
        (1 / 4, (0 : EuclideanSpace ℝ (Fin 1)), 1) := hasFDerivAt_fst
    have hflow_at : HasFDerivAt (fun p : StateSpace 1 ↦ ldFlow p.1 p.2.1)
        ((fderiv ℝ (Function.uncurry ldFlow) (1 / 4, 0)).comp (stateSyCLM 1))
        (1 / 4, (0 : EuclideanSpace ℝ (Fin 1)), 1) :=
      hasFDerivAt_state_f (ldFlow_differentiable (1 / 4, 0))
    have hnum : HasFDerivAt (fun p : StateSpace 1 ↦ p.2.2 * ldFlow p.1 p.2.1) _
        (1 / 4, (0 : EuclideanSpace ℝ (Fin 1)), 1) :=
      (hasFDerivAt_state_u (1 / 4) 0 1).mul hflow_at
    have hspeed_eq : (fun p : StateSpace 1 ↦ chemicalSpeed (1 / 2) ldFlow p.1 p.2.1 p.2.2 0) =
        fun p : StateSpace 1 ↦ (p.2.2 * ldFlow p.1 p.2.1) / ((1 / 2 : ℝ) * p.1) := by
      ext p; simp only [chemicalSpeed_def, sub_zero, div_mul_div_comm]
    rw [hspeed_eq, fderiv_div_real_apply hnum (hs_fst.const_mul (1 / 2 : ℝ)) (by norm_num)]
    have hfy_apply :
        ((fderiv ℝ (Function.uncurry ldFlow) (1 / 4, 0)).comp (stateSyCLM 1)) r =
          r.1 * (24 / 25 : ℝ) + (9 / 100 : ℝ) := by
      rw [fderiv_state_f_apply (ldFlow_differentiable (1 / 4, 0)) r, ldFlow_deriv_s_quarter]
      have hrv : r.2.1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext k; fin_cases k; simp [r, v]
      rw [hrv, ldFlow_fderiv_y_quarter]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      hflow_q, hfy_apply, hr0, hru]
    norm_num

/-- Counterexample refuting both the unpulled left eigenvector formula and the swapped, unpivoted
right eigenvector lift formula: on `StateSpace 1` under all intended-domain nondegeneracy hypotheses
(`0 < φ < 1`, `s ∈ Set.Ioo 0 1`, `0 < u`, compositional S-shaped flow, nonzero pivots `[ρ_0]`,
`ν_{last}`, `ξ₁`, and nondegenerate reduced chemical pencil `chemMatB ≠ 0`), a reduced left/right
eigenpair `(l, v)` lifts cleanly via `leftLiftRow` and `rightLiftMatrix`, whereas the unpulled left
vector `stateVec 0 (WithLp.toLp 2 l) 0` fails left annihilation and the swapped/unpivoted
right-lift vector fails right annihilation of `pencilMatrix`. -/
theorem exists_paper_eigenvector_lift_mismatch :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (sStar : EuclideanSpace ℝ (Fin 1) → ℝ)
      (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (u Λ : ℝ) (v l : Fin 1 → ℝ),
      0 < φ ∧ φ < 1 ∧ s ∈ Set.Ioo 0 1 ∧ 0 < u ∧ IsParamSShapedFlow f sStar ∧
      rhoJump rw ro y 0 ≠ 0 ∧ elimNu rw ro y (Fin.last 2) ≠ 0 ∧
      xi1 φ f s y u (chemicalSpeed φ f s y u Λ) ≠ 0 ∧
      chemMatB φ rw ro y ≠ 0 ∧ v ≠ 0 ∧ l ≠ 0 ∧
      reducedBlockMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) *ᵥ v = 0 ∧
      l ᵥ* reducedBlockMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) = 0 ∧
      stateVec 0 (WithLp.toLp 2 l) 0 ᵥ*
        pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) ≠ 0 ∧
      pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) *ᵥ
        stateVec
          (∑ k : Fin 1, (-((elimGamma rw ro y (Fin.last 2) k *
                xi2 φ f s y u (chemicalSpeed φ f s y u Λ) +
              elimVarrho rw ro y (Fin.last 2) k * xi3 φ f s y u (chemicalSpeed φ f s y u Λ) -
              elimPi φ rw ro rr y (Fin.last 2) k * chemicalSpeed φ f s y u Λ) /
            pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ)
              (Fin.last 2) (Fin.last 2))) * v k)
          (WithLp.toLp 2 v)
          (∑ k : Fin 1, (pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ)
              0 (Fin.last 2) *
            (elimGamma rw ro y (Fin.last 2) k * xi2 φ f s y u (chemicalSpeed φ f s y u Λ) +
              elimVarrho rw ro y (Fin.last 2) k * xi3 φ f s y u (chemicalSpeed φ f s y u Λ) -
              elimPi φ rw ro rr y (Fin.last 2) k * chemicalSpeed φ f s y u Λ) /
            (pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) (Fin.last 2) (Fin.last 2) *
              pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) 0 0) -
            pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) 0 k.castSucc.succ /
              pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) 0 0) * v k) ≠ 0 := by
  let v : Fin 1 → ℝ := fun _ ↦ 1; let l : Fin 1 → ℝ := fun _ ↦ 1
  have hv_ne : v ≠ 0 := fun hv ↦ by simpa [v] using congrFun hv 0
  refine ⟨1 / 2, ceRw, ceRo, 0, ceFlow, ceSStar, 1 / 4, 0, 1, 0, v, l,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, one_pos,
    (isParamSShapedFlow_iff ceFlow ceSStar).mpr fun _ ↦
      ConservationLaw.isSShapedFlow_cubicBuckleyLeverett,
    by norm_num [rhoJump_def, ceRw, ceRo],
    by simp only [elimNu_def, ceRw, ceRo, stateVec_zero, stateVec_last]; norm_num,
    by simp only [xi1_def, chemicalSpeed_def, ceFlow, ceFlow_quarter, deriv_ceFlow_quarter]
       norm_num,
    ce_chemMatB_ne_zero, hv_ne, hv_ne,
    by rw [ce_reducedBlock_zero, zero_mulVec], by rw [ce_reducedBlock_zero, vecMul_zero], ?_, ?_⟩
  · intro hleft; have h0 := congrFun hleft 0; rw [vecMul, dotProduct, sum_fin_add_two] at h0
    simp only [stateVec_zero, stateVec_middle, stateVec_last, Fin.sum_univ_one, pencilMatrix_zero,
      rhoJump_def, xi1_def, chemicalSpeed_def, ceRw, ceRo, ceFlow, l, Pi.zero_apply, ceFlow_quarter,
      deriv_ceFlow_quarter] at h0; norm_num at h0
  · intro hright; have h1 := congrFun hright (0 : Fin 1).castSucc.succ
    rw [mulVec, dotProduct, sum_fin_add_two] at h1
    simp only [stateVec_zero, stateVec_middle, stateVec_last] at h1
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one] at h1
    simp only [pencilMatrix_zero, pencilMatrix_castSucc_succ, pencilMatrix_middle,
      pencilMatrix_last, fluxBaseMap_def, rhoJump_def, xi1_def, xi2_def, xi3_def, elimGamma_def,
      elimVarrho_def, elimPi_def, chemicalSpeed_def, ceRw, ceRo, ceFlow, v, stateVec_zero,
      stateVec_castSucc_succ, stateVec_last, ceFlow_quarter, deriv_ceFlow_quarter, fderiv_ceFlow_y,
      Pi.zero_apply, fderiv_const_apply, zero_apply] at h1
    rw [fderiv_one_add_coord_zero] at h1; norm_num at h1

end Witnesses

end Papers.arxiv_2207_05625
