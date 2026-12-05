module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Hilbert-Space Vertex and Eigenlevel Kets and Appendix A Special-Function Bridges

Canonical real and complex `ℓ²(V)` vertex kets `|x⟩`, complexification of real `HilbertBasis`
eigensystems into complex eigenlevel kets `‖n⟫ ∈ ℓ²(V, ℂ)`, and Appendix A shifted-factorial,
`q`-shifted-factorial, generalized hypergeometric `${}_r F_s`, and basic hypergeometric
`${}_r \phi_s` bridges for `arXiv:2212.10710` (`arXiv:2212.10710v1`), verified under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10710.realVertexKet`, `Papers.arxiv_2212_10710.vertexKet`,
  `Papers.arxiv_2212_10710.complexifyLp`, `Papers.arxiv_2212_10710.eigenKet`,
  `Papers.arxiv_2212_10710.complexifyHilbertBasis`: canonical `ℓ²(V)` vertex kets `|x⟩` and
  eigenlevel kets `‖n⟫` together with unitary `HilbertBasis` complexification.
* `Papers.arxiv_2212_10710.shiftedFactorial_eq_ascPochhammer`,
  `Papers.arxiv_2212_10710.shiftedFactorial_eq_gamma_div`,
  `Papers.arxiv_2212_10710.qShiftedFactorial_eq_qPochhammer`,
  `Papers.arxiv_2212_10710.hypergeom_series_eq_generalized`,
  `Papers.arxiv_2212_10710.qHypergeom_series_eq_basicHypergeom`: Appendix A bridges to canonical
  `ascPochhammer`, `TauCeti.qPochhammer`, `QAnalogue.qPochhammer`, `Hypergeometric.generalized`,
  and `QCalculus.basicHypergeom`.

## Source correspondence

* `main.tex` (`arXiv:2212.10710`):
  - Section 4: `\eqref{xcomp}`, `\eqref{ncomp}`.
  - Appendix A: `\eqref{defPoch}`, `\eqref{defqPoch}`, `\eqref{defhypergeom}`,
    `\eqref{defqhypergeom}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Finset Complex
open scoped ENNReal BigOperators

/-! ### Section 1: Hilbert-Space Vertex Kets `|x⟩` and Eigenlevel Kets `‖n⟫` -/

/-- Canonical real coordinate basis vector `|x⟩ ∈ ℓ²(V, ℝ)`. -/
def realVertexKet {V : Type*} (x : V) : lp (fun _ : V ↦ ℝ) 2 := by
  classical
  exact lp.single 2 x (1 : ℝ)

@[simp]
theorem realVertexKet_apply_self {V : Type*} (x : V) :
    realVertexKet x x = 1 := by
  classical
  simp [realVertexKet]

theorem realVertexKet_apply_of_ne {V : Type*} {x y : V} (h : y ≠ x) :
    realVertexKet x y = 0 := by
  classical
  simp [realVertexKet, h]

/-- Canonical complex coordinate basis vector `|x⟩ ∈ ℓ²(V, ℂ)`. -/
def vertexKet {V : Type*} (x : V) : lp (fun _ : V ↦ ℂ) 2 := by
  classical
  exact lp.single 2 x (1 : ℂ)

@[simp]
theorem vertexKet_apply_self {V : Type*} (x : V) :
    vertexKet x x = 1 := by
  classical
  simp [vertexKet]

theorem vertexKet_apply_of_ne {V : Type*} {x y : V} (h : y ≠ x) :
    vertexKet x y = 0 := by
  classical
  simp [vertexKet, h]

private lemma memℓp_complex_ofReal {V : Type*} (f : lp (fun _ : V ↦ ℝ) 2) :
    Memℓp (fun x : V ↦ ((f x : ℝ) : ℂ)) 2 := by
  have hf : Memℓp (fun x : V ↦ f x) 2 := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hf ⊢
  simpa [Complex.norm_real] using hf

private lemma memℓp_re {V : Type*} (g : lp (fun _ : V ↦ ℂ) 2) :
    Memℓp (fun x : V ↦ (g x).re) 2 := by
  have hg : Memℓp (fun x : V ↦ g x) 2 := lp.memℓp g
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hg ⊢
  refine hg.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun x ↦ ?_
  gcongr
  rw [Real.norm_eq_abs]
  exact Complex.abs_re_le_norm (g x)

private lemma memℓp_im {V : Type*} (g : lp (fun _ : V ↦ ℂ) 2) :
    Memℓp (fun x : V ↦ (g x).im) 2 := by
  have hg : Memℓp (fun x : V ↦ g x) 2 := lp.memℓp g
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hg ⊢
  refine hg.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun x ↦ ?_
  gcongr
  rw [Real.norm_eq_abs]
  exact Complex.abs_im_le_norm (g x)

private lemma lp_ext {V 𝕜 : Type*} [RCLike 𝕜] {f g : lp (fun _ : V ↦ 𝕜) 2}
    (h : ∀ x : V, f x = g x) : f = g :=
  lp.ext (funext h)

private lemma lp_add_apply {V 𝕜 : Type*} [RCLike 𝕜] (u v : lp (fun _ : V ↦ 𝕜) 2) (x : V) :
    (u + v) x = u x + v x := rfl

private lemma lp_sub_apply {V 𝕜 : Type*} [RCLike 𝕜] (u v : lp (fun _ : V ↦ 𝕜) 2) (x : V) :
    (u - v) x = u x - v x := rfl

private lemma lp_smul_apply {V 𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (u : lp (fun _ : V ↦ 𝕜) 2)
    (x : V) :
    (c • u) x = c * u x := rfl

/-- Canonical isometric embedding `ℓ²(V, ℝ) →ₗᵢ[ℝ] ℓ²(V, ℂ)` induced by `ℝ → ℂ`. -/
def complexifyLp {V : Type*} : lp (fun _ : V ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : V ↦ ℂ) 2 where
  toFun f := ⟨fun x ↦ (f x : ℂ), memℓp_complex_ofReal f⟩
  map_add' f g := lp_ext fun x ↦ Complex.ofReal_add (f x) (g x)
  map_smul' c f := lp_ext fun x ↦ Complex.ofReal_mul c (f x)
  norm_map' f := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    apply Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _)
    let fc : lp (fun _ : V ↦ ℂ) 2 := ⟨fun x ↦ (f x : ℂ), memℓp_complex_ofReal f⟩
    change ‖fc‖ ^ (2 : ℝ≥0∞).toReal = ‖f‖ ^ (2 : ℝ≥0∞).toReal
    rw [lp.norm_rpow_eq_tsum hpos, lp.norm_rpow_eq_tsum hpos]
    congr 1
    funext x
    change ‖((f x : ℝ) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal = ‖f x‖ ^ (2 : ℝ≥0∞).toReal
    rw [Complex.norm_real]

@[simp]
theorem complexifyLp_apply {V : Type*} (f : lp (fun _ : V ↦ ℝ) 2) (x : V) :
    complexifyLp f x = (f x : ℂ) := by
  rfl

/-- Complex eigenlevel ket `‖n⟫ = ∑_{x ∈ V} φ̂_n(x) |x⟩ ∈ ℓ²(V, ℂ)` built from a real Hilbert
basis `phiHat` of `ℓ²(V, ℝ)`. -/
def eigenKet {V : Type*} (phiHat : HilbertBasis V ℝ (lp (fun _ : V ↦ ℝ) 2)) (n : V) :
    lp (fun _ : V ↦ ℂ) 2 :=
  complexifyLp (phiHat n)

theorem eigenKet_def {V : Type*} (phiHat : HilbertBasis V ℝ (lp (fun _ : V ↦ ℝ) 2)) :
    eigenKet phiHat = fun n ↦ complexifyLp (phiHat n) := by
  rfl

@[simp]
theorem eigenKet_apply {V : Type*} (phiHat : HilbertBasis V ℝ (lp (fun _ : V ↦ ℝ) 2))
    (n x : V) :
    eigenKet phiHat n x = (phiHat n x : ℂ) := by
  simp [eigenKet]

private def lpRe {V : Type*} (g : lp (fun _ : V ↦ ℂ) 2) : lp (fun _ : V ↦ ℝ) 2 :=
  ⟨fun x ↦ (g x).re, memℓp_re g⟩

@[simp]
private lemma lpRe_apply {V : Type*} (g : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    lpRe g x = (g x).re := rfl

private def lpIm {V : Type*} (g : lp (fun _ : V ↦ ℂ) 2) : lp (fun _ : V ↦ ℝ) 2 :=
  ⟨fun x ↦ (g x).im, memℓp_im g⟩

@[simp]
private lemma lpIm_apply {V : Type*} (g : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    lpIm g x = (g x).im := rfl

private lemma norm_sq_lp2 {V 𝕜 : Type*} [RCLike 𝕜] (w : lp (fun _ : V ↦ 𝕜) 2) :
    ‖w‖ ^ 2 = ∑' x : V, ‖w x‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hlhs : ‖w‖ ^ 2 = ‖w‖ ^ (2 : ℝ≥0∞).toReal := by rw [h2, Real.rpow_two]
  rw [hlhs, lp.norm_rpow_eq_tsum hpos]
  congr 1
  funext x
  rw [h2, Real.rpow_two]

private lemma norm_sq_complexifyLp_add_I {V : Type*} (u v : lp (fun _ : V ↦ ℝ) 2) :
    ‖complexifyLp u + Complex.I • complexifyLp v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hu : Summable fun x : V ↦ ‖u x‖ ^ 2 := by
    simpa [h2, Real.rpow_two] using (lp.memℓp u).summable hpos
  have hv : Summable fun x : V ↦ ‖v x‖ ^ 2 := by
    simpa [h2, Real.rpow_two] using (lp.memℓp v).summable hpos
  rw [norm_sq_lp2, norm_sq_lp2, norm_sq_lp2, ← Summable.tsum_add hu hv]
  congr 1
  funext x
  have hre : ((complexifyLp u + Complex.I • complexifyLp v) x).re = u x := by
    rw [lp_add_apply, lp_smul_apply]; simp
  have him : ((complexifyLp u + Complex.I • complexifyLp v) x).im = v x := by
    rw [lp_add_apply, lp_smul_apply]; simp
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  ring

private lemma norm_sq_eq_lpRe_add_lpIm {V : Type*} (g : lp (fun _ : V ↦ ℂ) 2) :
    ‖g‖ ^ 2 = ‖lpRe g‖ ^ 2 + ‖lpIm g‖ ^ 2 := by
  have hg : g = complexifyLp (lpRe g) + Complex.I • complexifyLp (lpIm g) := by
    refine lp_ext fun x ↦ ?_
    rw [lp_add_apply, lp_smul_apply]
    apply Complex.ext <;> simp
  conv_lhs => rw [hg]
  exact norm_sq_complexifyLp_add_I (lpRe g) (lpIm g)

private def complexifyIsometryEquiv {V : Type*}
    (U : lp (fun _ : V ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : V ↦ ℝ) 2) :
    lp (fun _ : V ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : V ↦ ℂ) 2 where
  toFun g := complexifyLp (U (lpRe g)) + Complex.I • complexifyLp (U (lpIm g))
  map_add' g₁ g₂ := by
    have hre : lpRe (g₁ + g₂) = lpRe g₁ + lpRe g₂ :=
      lp_ext fun x ↦ by simp [lp_add_apply]
    have him : lpIm (g₁ + g₂) = lpIm g₁ + lpIm g₂ :=
      lp_ext fun x ↦ by simp [lp_add_apply]
    rw [hre, him, map_add, map_add, map_add, map_add, smul_add]
    abel
  map_smul' c g := by
    have hre : lpRe (c • g) = c.re • lpRe g - c.im • lpIm g :=
      lp_ext fun x ↦ by simp [lp_smul_apply, lp_sub_apply, Complex.mul_re]
    have him : lpIm (c • g) = c.im • lpRe g + c.re • lpIm g :=
      lp_ext fun x ↦ by simp [lp_smul_apply, lp_add_apply, Complex.mul_im]; ring
    refine lp_ext fun x ↦ ?_
    rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
      map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [lp_add_apply, lp_sub_apply, lp_smul_apply, complexifyLp_apply, RingHom.id_apply]
    apply Complex.ext
    · simp [Complex.mul_re]
    · simp [Complex.mul_im]; ring
  invFun g := complexifyLp (U.symm (lpRe g)) + Complex.I • complexifyLp (U.symm (lpIm g))
  left_inv g := by
    dsimp only
    have hre : lpRe (complexifyLp (U (lpRe g)) + Complex.I • complexifyLp (U (lpIm g))) =
        U (lpRe g) := lp_ext fun x ↦ by simp [lp_add_apply, lp_smul_apply]
    have him : lpIm (complexifyLp (U (lpRe g)) + Complex.I • complexifyLp (U (lpIm g))) =
        U (lpIm g) := lp_ext fun x ↦ by simp [lp_add_apply, lp_smul_apply]
    rw [hre, him, U.symm_apply_apply, U.symm_apply_apply]
    refine lp_ext fun x ↦ ?_
    rw [lp_add_apply, lp_smul_apply]
    apply Complex.ext <;> simp
  right_inv g := by
    dsimp only
    have hre : lpRe (complexifyLp (U.symm (lpRe g)) + Complex.I • complexifyLp (U.symm (lpIm g))) =
        U.symm (lpRe g) := lp_ext fun x ↦ by simp [lp_add_apply, lp_smul_apply]
    have him : lpIm (complexifyLp (U.symm (lpRe g)) + Complex.I • complexifyLp (U.symm (lpIm g))) =
        U.symm (lpIm g) := lp_ext fun x ↦ by simp [lp_add_apply, lp_smul_apply]
    rw [hre, him, U.apply_symm_apply, U.apply_symm_apply]
    refine lp_ext fun x ↦ ?_
    rw [lp_add_apply, lp_smul_apply]
    apply Complex.ext <;> simp
  norm_map' g := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    change ‖complexifyLp (U (lpRe g)) + Complex.I • complexifyLp (U (lpIm g))‖ ^ 2 = ‖g‖ ^ 2
    rw [norm_sq_complexifyLp_add_I, U.norm_map, U.norm_map, norm_sq_eq_lpRe_add_lpIm]

/-- Complex `HilbertBasis V ℂ (lp (fun _ : V ↦ ℂ) 2)` induced by a real `HilbertBasis` `phiHat`
of `lp (fun _ : V ↦ ℝ) 2`. -/
def complexifyHilbertBasis {V : Type*} (phiHat : HilbertBasis V ℝ (lp (fun _ : V ↦ ℝ) 2)) :
    HilbertBasis V ℂ (lp (fun _ : V ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (complexifyIsometryEquiv phiHat.repr)

@[simp]
theorem complexifyHilbertBasis_apply {V : Type*}
    (phiHat : HilbertBasis V ℝ (lp (fun _ : V ↦ ℝ) 2)) (n : V) :
    complexifyHilbertBasis phiHat n = eigenKet phiHat n := by
  classical
  rw [complexifyHilbertBasis, ← HilbertBasis.repr_symm_single]
  change (complexifyIsometryEquiv phiHat.repr).symm (lp.single 2 n (1 : ℂ)) = eigenKet phiHat n
  have hre : lpRe (lp.single 2 n (1 : ℂ)) = lp.single 2 n (1 : ℝ) :=
    lp_ext fun x ↦ by by_cases h : x = n <;> simp [h]
  have him : lpIm (lp.single 2 n (1 : ℂ)) = 0 :=
    lp_ext fun x ↦ by by_cases h : x = n <;> simp [h]
  change complexifyLp (phiHat.repr.symm (lpRe (lp.single 2 n (1 : ℂ)))) +
      Complex.I • complexifyLp (phiHat.repr.symm (lpIm (lp.single 2 n (1 : ℂ)))) =
    eigenKet phiHat n
  rw [hre, him, map_zero, map_zero, smul_zero, add_zero, HilbertBasis.repr_symm_single, eigenKet]

/-! ### Section 2: Appendix A Bridges to Canonical Special-Function Carriers -/

/-- Appendix A `\eqref{defPoch}`: the shifted factorial `∏_{k=1}^n (a + k - 1)` coincides with
`(ascPochhammer R n).eval a` over any commutative ring `R`. -/
theorem shiftedFactorial_eq_ascPochhammer {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, (a + (k : R) - 1)) = (ascPochhammer R n).eval a := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), ih, ascPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast
    ring

/-- Appendix A `\eqref{defPoch}` Gamma-quotient identity `(a)_n = Γ(a + n) / Γ(a)` for `0 < a`. -/
theorem shiftedFactorial_eq_gamma_div {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, (a + (k : ℝ) - 1)) = Real.Gamma (a + n) / Real.Gamma a := by
  rw [shiftedFactorial_eq_ascPochhammer, Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div ha]

/-- Appendix A `\eqref{defqPoch}`: the `q`-shifted factorial `∏_{k=1}^n (1 - a q^{k - 1})`
coincides with both `TauCeti.qPochhammer a q n` and `QAnalogue.qPochhammer a q n`. -/
theorem qShiftedFactorial_eq_qPochhammer {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, (1 - a * q ^ (k - 1))) = TauCeti.qPochhammer a q n ∧
      TauCeti.qPochhammer a q n = QAnalogue.qPochhammer a q n := by
  induction n with
  | zero => simp [QAnalogue.qPochhammer_def]
  | succ m ih =>
    rcases ih with ⟨ih1, ih2⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), Nat.add_sub_cancel, ih1,
        TauCeti.qPochhammer_succ]
    · rw [TauCeti.qPochhammer_succ, ih2, QAnalogue.qPochhammer_def, QAnalogue.qPochhammer_def,
        Finset.prod_range_succ]

/-- Appendix A `\eqref{defhypergeom}`: the generalized hypergeometric series `${}_r F_s` coincides
with `Hypergeometric.generalized a b z`. -/
theorem hypergeom_series_eq_generalized {K : Type*} [Field K] [TopologicalSpace K]
    {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (z : K) :
    (∑' n : ℕ,
      ((∏ j : Fin r, (ascPochhammer K n).eval (a j)) /
        (∏ j : Fin s, (ascPochhammer K n).eval (b j))) *
        (z ^ n / (Nat.factorial n : K))) =
      Hypergeometric.generalized a b z := by
  rw [Hypergeometric.generalized_def]
  refine tsum_congr fun n ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def]
  ring

/-- Appendix A `\eqref{defqhypergeom}`: the basic hypergeometric series `${}_r \phi_s` coincides
with `QCalculus.basicHypergeom a b q z`. -/
theorem qHypergeom_series_eq_basicHypergeom {𝕜 : Type*} [NormedField 𝕜]
    {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q z : 𝕜) :
    (∑' n : ℕ,
      ((∏ j : Fin r, TauCeti.qPochhammer (a j) q n) /
        (∏ j : Fin s, TauCeti.qPochhammer (b j) q n)) *
        ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) ^ ((1 : ℤ) + s - r) *
        (z ^ n / TauCeti.qPochhammer q q n)) =
      QCalculus.basicHypergeom a b q z := by
  rw [QCalculus.basicHypergeom_def]
  refine tsum_congr fun n ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def]
  ring

end Papers.arxiv_2212_10710
