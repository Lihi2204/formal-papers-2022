module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v1),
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
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Linear Degeneracy at Boundary Chemical Eigenvalues and Section 3 Witnesses

Formalization of linear degeneracy for the boundary chemical eigenvalues `Λ = 0` and `Λ = 1`
(Corollary ) together with intended-domain eigenpair witnesses and
statement-discrepancy counterexamples from Section 3 of A. C. Alvarez,
J. Bruining, and D. Marchesin, *Nonlinear wave interactions in geochemical modeling*
(`arXiv:2207.05625v1`), proved under standard Lean axioms.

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

- Corollary  (`Surfacecomplexx1.tex`, lines 577–581):
  `linearlyDegenerate_zero_eigenvalue_of_conserved_water`,
  `linearlyDegenerate_one_eigenvalue_of_conserved_oil`,
  `exists_nontrivial_chemical_eigenpair`,
  `exists_not_linearlyDegenerate_zero_without_tracer`.
- Proposition  eigenvector formulas `\eqref{eigeqs2a}` and
  `\eqref{eiget1a}`–`\eqref{eiget1a2}` (`Surfacecomplexx1.tex`, lines 318–323, 532–559):
  `exists_paper_eigenvector_lift_mismatch`.

## Formalization Notes

- Corollary  (`Surfacecomplexx1.tex`, lines 577–581) omits the conserved
  phase-tracer and stationary rock-adsorption hypotheses needed for `Λ = 0` or `Λ = 1` to force
  linear degeneracy (`exists_not_linearlyDegenerate_zero_without_tracer`);
  `linearlyDegenerate_zero_eigenvalue_of_conserved_water` and
  `linearlyDegenerate_one_eigenvalue_of_conserved_oil` establish the sharp repaired statements.
- Proposition  (`\eqref{eigeqs2a}`, `\eqref{eiget1a}`–`\eqref{eiget1a2}`) omits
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
`Λ = 1`. -/
theorem exists_nontrivial_chemical_eigenpair :
    ∃ (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (u : ℝ) (v : Fin 1 → ℝ),
      v 0 = 1 ∧ v ≠ 0 ∧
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
  have hρ : rhoJump rw ro y 0 ≠ 0 := by norm_num [rhoJump_def, rw, ro, y]
  have hν : elimNu rw ro y (Fin.last 2) ≠ 0 := by
    simp only [elimNu_def, rw, ro, y, stateVec_zero, stateVec_last]; norm_num
  have hξ : xi1 1 f s y u (chemicalSpeed 1 f s y u 0) ≠ 0 := by
    have hd : deriv (fun t : ℝ ↦ t ^ 2) s = 1 := by
      rw [(hasDerivAt_pow 2 s).deriv]; norm_num [s]
    simp only [xi1_def, chemicalSpeed_def, f]; rw [hd]; norm_num [s, u]
  have hred0 : reducedBlockMatrix 1 rw ro rr f s y u (chemicalSpeed 1 f s y u 0) *ᵥ v = 0 := by
    ext l; fin_cases l
    simp [mulVec, dotProduct, reducedBlockMatrix_apply, elimVartheta_def, elimVarsigma_def,
      elimTau_def, elimGamma_def, elimVarrho_def, elimPi_def, elimNu_def, xi2_def, xi3_def,
      chemicalSpeed_def, rw, ro, rr, f, s, y, u, v]
  refine ⟨rw, ro, rr, f, s, y, u, v, rfl, fun hv ↦ by simpa [v] using congrFun hv 0,
    hred0, pencilMatrix_mulVec_rightLiftMatrix_eq_zero hρ hν hξ hred0, ?_, ?_⟩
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

/-- Counterexample showing that the conserved-tracer hypothesis for linear degeneracy at `Λ = 0` is
essential: with `0 < φ < 1`, interior saturation `s ∈ Set.Ioo 0 1`, positive Darcy velocity
`0 < u`, compositional S-shaped fractional flow `IsParamSShapedFlow f sStar`, smooth densities,
stationary rock adsorption, all species present in both water and oil, and a nondegenerate reduced
chemical pencil (`chemMatB ≠ 0`) with isolated generalized eigenvalue `Λ = 0`, the lifted
eigenvector `r` of `pencilMatrix` still yields `fderiv (chemicalSpeed · · · 0) (s, y, u) r ≠ 0`. -/
theorem exists_not_linearlyDegenerate_zero_without_tracer :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (sStar : EuclideanSpace ℝ (Fin 1) → ℝ)
      (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (u : ℝ) (v : Fin 1 → ℝ) (r : StateSpace 1),
      0 < φ ∧ φ < 1 ∧ s ∈ Set.Ioo 0 1 ∧ 0 < u ∧ IsParamSShapedFlow f sStar ∧
      Differentiable ℝ (Function.uncurry f) ∧
      (∀ j, Differentiable ℝ (fun z ↦ rw z j) ∧ Differentiable ℝ (fun z ↦ ro z j) ∧
        Differentiable ℝ (fun z ↦ rr z j)) ∧
      (∀ j, rw y j ≠ 0 ∧ ro y j ≠ 0 ∧ rr y j = 0 ∧ fderiv ℝ (fun z ↦ rr z j) y = 0) ∧
      chemMatB φ rw ro y ≠ 0 ∧ v ≠ 0 ∧
      (chemMatA φ rw ro y - (0 : ℝ) • chemMatB φ rw ro y) *ᵥ v = 0 ∧
      (∀ Λ : ℝ, Λ ≠ 0 → (chemMatA φ rw ro y - Λ • chemMatB φ rw ro y) *ᵥ v ≠ 0) ∧
      r.2.1 = WithLp.toLp 2 v ∧ stateVec r.1 r.2.1 r.2.2 ≠ 0 ∧
      pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u 0) *ᵥ
        stateVec r.1 r.2.1 r.2.2 = 0 ∧
      fderiv ℝ (fun p : StateSpace 1 ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 0) (s, y, u) r ≠ 0 := by
  let v : Fin 1 → ℝ := fun _ ↦ 1
  let rVec := rightLiftMatrix (1 / 2) ceRw ceRo 0 ceFlow (1 / 4) 0 1
    (chemicalSpeed (1 / 2) ceFlow (1 / 4) 0 1 0) *ᵥ v
  let r : StateSpace 1 := (rVec 0, WithLp.toLp 2 v, rVec (Fin.last 2))
  have hrVec_eq : stateVec r.1 r.2.1 r.2.2 = rVec := by
    conv_rhs => rw [eq_stateVec rVec]
    congr 1; ext k; dsimp only [r, rVec]; rw [rightLiftMatrix_mulVec, stateVec_middle]
  have hv_ne : v ≠ 0 := fun hv ↦ by simpa [v] using congrFun hv 0
  have hchem0 :
      (chemMatA (1 / 2) ceRw ceRo 0 - (0 : ℝ) • chemMatB (1 / 2) ceRw ceRo 0) *ᵥ v = 0 := by
    ext l; rw [Subsingleton.elim l 0]
    simp [mulVec, dotProduct, chemMatA_apply, ce_elimVarsigma_zero]
  have hred0 : reducedBlockMatrix (1 / 2) ceRw ceRo 0 ceFlow (1 / 4) 0 1
      (chemicalSpeed (1 / 2) ceFlow (1 / 4) 0 1 0) *ᵥ v = 0 := by
    rw [ce_reducedBlock_zero, zero_mulVec]
  refine ⟨1 / 2, ceRw, ceRo, 0, ceFlow, ceSStar, 1 / 4, 0, 1, v, r,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, one_pos,
    (isParamSShapedFlow_iff ceFlow ceSStar).mpr fun _ ↦
      ConservationLaw.isSShapedFlow_cubicBuckleyLeverett, ?_, ?_, ?_, ce_chemMatB_ne_zero, hv_ne,
    hchem0, ?_, rfl,
    hrVec_eq ▸ rightLiftMatrix_mulVec_ne_zero (1 / 2) ceRw ceRo 0 ceFlow (1 / 4) 0 1 _ hv_ne,
    hrVec_eq ▸ pencilMatrix_mulVec_rightLiftMatrix_eq_zero (by norm_num [rhoJump_def, ceRw, ceRo])
      (by simp only [elimNu_def, ceRw, ceRo, stateVec_zero, stateVec_last]; norm_num)
      (by simp only [xi1_def, chemicalSpeed_def, ceFlow, ceFlow_quarter, deriv_ceFlow_quarter]
          norm_num)
      hred0,
    ?_⟩
  · have hx : ConservationLaw.cubicBuckleyLeverett = fun t ↦ 3 * t ^ 2 - 2 * t ^ 3 :=
      funext ConservationLaw.cubicBuckleyLeverett_def
    change Differentiable ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      ConservationLaw.cubicBuckleyLeverett q.1)
    rw [hx]
    exact ((differentiable_fst.pow 2).const_mul 3).sub ((differentiable_fst.pow 3).const_mul 2)
  · intro j
    let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    have hadd : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 + z.ofLp 0) :=
      (differentiable_const (1 : ℝ)).fun_add proj₀.differentiable
    refine ⟨?_, ?_, differentiable_const _⟩
    · revert j; rw [forall_fin_add_two]
      exact ⟨differentiable_const _, fun _ ↦ by simpa [ceRw] using hadd, differentiable_const _⟩
    · revert j; rw [forall_fin_add_two]
      exact ⟨by simpa [ceRo] using hadd, fun _ ↦ differentiable_const _, differentiable_const _⟩
  · intro j; revert j; rw [forall_fin_add_two]
    simp only [ceRw, ceRo, stateVec_zero, stateVec_middle, stateVec_last]; simp
  · intro Λ hΛ hzero; have h0 := congrFun hzero 0; rw [mulVec, dotProduct, Fin.sum_univ_one] at h0
    simp only [Matrix.sub_apply, Matrix.smul_apply, chemMatA_apply, chemMatB_apply,
      show (0 : Fin 1).succ.castSucc = (1 : Fin 3) from rfl, ce_elimVarsigma_zero,
      ce_elimVartheta_zero, smul_eq_mul, v, Pi.zero_apply] at h0
    exact hΛ (by linarith)
  · have hr0 : r.1 = -59 / 128 := by
      dsimp only [r, rVec]; rw [rightLiftMatrix_mulVec, stateVec_zero, Fin.sum_univ_one]
      simp only [rightLiftCoeffB_def, rightLiftCoeffA_def, pencilMatrix_middle, fluxBaseMap_def,
        rhoJump_def, xi1_def, xi2_def, xi3_def, elimGamma_def, elimVarrho_def, elimPi_def,
        elimNu_def, chemicalSpeed_def, ceRw, ceRo, ceFlow, v, stateVec_zero, stateVec_last,
        ceFlow_quarter, deriv_ceFlow_quarter, fderiv_ceFlow_y, Pi.zero_apply, fderiv_const_apply,
        zero_apply]
      rw [fderiv_one_add_coord_zero]; norm_num
    have hru : r.2.2 = -1 / 8 := by
      dsimp only [r, rVec]; rw [rightLiftMatrix_mulVec, stateVec_last, Fin.sum_univ_one]
      simp only [rightLiftCoeffA_def, elimGamma_def, elimVarrho_def, elimPi_def, elimNu_def,
        rhoJump_def, xi2_def, xi3_def, chemicalSpeed_def, ceRw, ceRo, ceFlow, v, stateVec_zero,
        stateVec_last, ceFlow_quarter, Pi.zero_apply, fderiv_const_apply, zero_apply]
      rw [fderiv_one_add_coord_zero]; norm_num
    have hspeed_eq : (fun p : StateSpace 1 ↦ chemicalSpeed (1 / 2) ceFlow p.1 p.2.1 p.2.2 0) =
        fun p : StateSpace 1 ↦ (p.2.2 * (3 * p.1 ^ 2 - 2 * p.1 ^ 3)) / ((1 / 2) * p.1) := by
      ext p; simp only [chemicalSpeed_def, ceFlow, ConservationLaw.cubicBuckleyLeverett_def,
        sub_zero, div_mul_div_comm]
    have hs_fst : HasFDerivAt (fun p : StateSpace 1 ↦ p.1)
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1) × ℝ))
        (1 / 4, (0 : EuclideanSpace ℝ (Fin 1)), 1) := hasFDerivAt_fst
    have hnum : HasFDerivAt (fun p : StateSpace 1 ↦ p.2.2 * (3 * p.1 ^ 2 - 2 * p.1 ^ 3)) _
        (1 / 4, (0 : EuclideanSpace ℝ (Fin 1)), 1) :=
      (hasFDerivAt_state_u (1 / 4) 0 1).fun_mul
        (((hs_fst.pow 2).const_mul 3).fun_sub ((hs_fst.pow 3).const_mul 2))
    rw [hspeed_eq, fderiv_div_real_apply hnum (hs_fst.const_mul (1 / 2 : ℝ)) (by norm_num)]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, hr0, hru]; norm_num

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
