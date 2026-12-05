module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Sahiner, Tolga Ergen, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Unraveling Attention via Convex Duality: Analysis
   and Interpretations of Vision Transformers", arXiv:2205.08078 (v1),
   https://arxiv.org/abs/2205.08078. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2205_08078.Defs

/-!
# Appendix B: Burer–Monteiro Factorization and Stationarity Qualification

Formalizes Appendix B (`icml2022.tex:1163–1176`) of *Unraveling Attention via Convex Duality:
Analysis and Interpretations of Vision Transformers* (`arXiv:2205.08078v1`).

## Main declarations

- `matrixGrad`, `fderiv_eq_trace_transpose_matrixGrad`: canonical coordinate-basis matrix gradient
  `∇_Z g(Z) ∈ ℝ^{a × c}` representing `fderiv ℝ g Z` under the Frobenius trace pairing.
- `bmOrigObj`, `bmNcvxObj`, `bmOrig_le_bmNcvx`, `bmOrig_eq_bmNcvx_of_rank_le`: convex nuclear-norm
  and factored Burer–Monteiro objectives, variational bound, and exact rank equivalence.
- `bm_globalMin_of_stationary_and_opNorm_grad_le`: stationarity qualification theorem certifying
  simultaneous global optimality of `(U₀, V₀)` and `Z₀ = U₀ * V₀ᵀ`.

## Source correspondence

- `eq:bm_orig`, `eq:bm_ncvx`, and qualification bound (`icml2022.tex:1163–1176`).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2205_08078
open scoped Matrix BigOperators Matrix.Norms.Elementwise

/-! ### 1. Canonical Matrix Fréchet Gradient under Trace Pairing -/
section MatrixGrad

/-- Matrix gradient `∇_Z g(Z) ∈ ℝ^{a × c}` of `g : Matrix a c ℝ → ℝ`, whose `(p, q)` entry is the
Fréchet derivative `fderiv ℝ g Z` evaluated on the elementary matrix `Matrix.single p q 1`. -/
noncomputable def matrixGrad {a c : Type*} [DecidableEq a] [DecidableEq c]
    (g : Matrix a c ℝ → ℝ) (Z : Matrix a c ℝ) : Matrix a c ℝ :=
  Matrix.of fun p q ↦ fderiv ℝ g Z (Matrix.single p q 1)

theorem matrixGrad_def {a c : Type*} [DecidableEq a] [DecidableEq c]
    (g : Matrix a c ℝ → ℝ) (Z : Matrix a c ℝ) :
    matrixGrad g Z = Matrix.of fun p q ↦ fderiv ℝ g Z (Matrix.single p q 1) := rfl

@[simp] theorem matrixGrad_apply {a c : Type*} [DecidableEq a] [DecidableEq c]
    (g : Matrix a c ℝ → ℝ) (Z : Matrix a c ℝ) (p : a) (q : c) :
    matrixGrad g Z p q = fderiv ℝ g Z (Matrix.single p q 1) := rfl

private lemma matrix_eq_sum_single_basis {a c : Type*} [Fintype a] [Fintype c]
    [DecidableEq a] [DecidableEq c] (W : Matrix a c ℝ) :
    W = ∑ p : a, ∑ q : c, W p q • Matrix.single p q (1 : ℝ) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

/-- Riesz/Frobenius trace representation of `fderiv ℝ g Z`:
`fderiv ℝ g Z W = ((matrixGrad g Z)ᵀ * W).trace` for every `W : Matrix a c ℝ`. -/
theorem fderiv_eq_trace_transpose_matrixGrad {a c : Type*} [Fintype a] [Fintype c]
    [DecidableEq a] [DecidableEq c] (g : Matrix a c ℝ → ℝ) (Z W : Matrix a c ℝ) :
    fderiv ℝ g Z W = ((matrixGrad g Z)ᵀ * W).trace := by
  conv_lhs => rw [matrix_eq_sum_single_basis W]
  rw [map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, matrixGrad_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

end MatrixGrad

/-! ### 2. Burer–Monteiro Objectives, Variational Bound, and Rank Equivalence -/
section BurerMonteiroObjectives

/-- Convex nuclear-norm objective `∑ i, L(f_i(Z), Y_i) + β ‖Z‖_*`. -/
noncomputable def bmOrigObj {ι a c r d_out : Type*} [Fintype ι] [Fintype a] [Fintype c]
    [DecidableEq c] (f : ι → Matrix a c ℝ →ₗ[ℝ] Matrix r d_out ℝ)
    (Y : ι → Matrix r d_out ℝ) (L : Matrix r d_out ℝ → Matrix r d_out ℝ → ℝ) (β : ℝ)
    (Z : Matrix a c ℝ) : ℝ :=
  ∑ i : ι, L (f i Z) (Y i) + β * Z.nuclearNorm

/-- Factored Burer–Monteiro non-convex objective
`∑ i, L(f_i(U Vᵀ), Y_i) + (β/2)(‖U‖_F^2 + ‖V‖_F^2)`. -/
noncomputable def bmNcvxObj {ι a b c r d_out : Type*} [Fintype ι] [Fintype a] [Fintype b]
    [Fintype c] (f : ι → Matrix a c ℝ →ₗ[ℝ] Matrix r d_out ℝ)
    (Y : ι → Matrix r d_out ℝ) (L : Matrix r d_out ℝ → Matrix r d_out ℝ → ℝ) (β : ℝ)
    (U : Matrix a b ℝ) (V : Matrix c b ℝ) : ℝ :=
  ∑ i : ι, L (f i (U * Vᵀ)) (Y i) + (β / 2) * (frobNorm U ^ 2 + frobNorm V ^ 2)

theorem bmOrigObj_def {ι a c r d_out : Type*} [Fintype ι] [Fintype a] [Fintype c] [DecidableEq c]
    (f : ι → Matrix a c ℝ →ₗ[ℝ] Matrix r d_out ℝ) (Y : ι → Matrix r d_out ℝ)
    (L : Matrix r d_out ℝ → Matrix r d_out ℝ → ℝ) (β : ℝ) (Z : Matrix a c ℝ) :
    bmOrigObj f Y L β Z = ∑ i : ι, L (f i Z) (Y i) + β * Z.nuclearNorm := rfl

theorem bmNcvxObj_def {ι a b c r d_out : Type*} [Fintype ι] [Fintype a] [Fintype b] [Fintype c]
    (f : ι → Matrix a c ℝ →ₗ[ℝ] Matrix r d_out ℝ) (Y : ι → Matrix r d_out ℝ)
    (L : Matrix r d_out ℝ → Matrix r d_out ℝ → ℝ) (β : ℝ)
    (U : Matrix a b ℝ) (V : Matrix c b ℝ) :
    bmNcvxObj f Y L β U V =
      ∑ i : ι, L (f i (U * Vᵀ)) (Y i) + (β / 2) * (frobNorm U ^ 2 + frobNorm V ^ 2) := rfl

/-- **Burer–Monteiro Variational Upper Bound**: `bmOrigObj (U * Vᵀ) ≤ bmNcvxObj U V` for `0 ≤ β`.
-/
theorem bmOrig_le_bmNcvx {ι a b c r d_out : Type*} [Fintype ι] [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq c] (f : ι → Matrix a c ℝ →ₗ[ℝ] Matrix r d_out ℝ) (Y : ι → Matrix r d_out ℝ)
    (L : Matrix r d_out ℝ → Matrix r d_out ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (U : Matrix a b ℝ) (V : Matrix c b ℝ) :
    bmOrigObj f Y L β (U * Vᵀ) ≤ bmNcvxObj f Y L β U V := by
  classical
  open scoped Matrix.Norms.Frobenius in
  have hnn : (U * Vᵀ).nuclearNorm ≤ (frobNorm U ^ 2 + frobNorm V ^ 2) / 2 := by
    rw [frobNorm_def, frobNorm_def]
    exact Matrix.nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose (r := b) rfl
  rw [bmOrigObj_def, bmNcvxObj_def]; nlinarith

/-- **Burer–Monteiro Exact Equivalence under Rank Bound**: if `Z_opt` globally minimizes
`bmOrigObj` with `Z_opt.rank ≤ Fintype.card b` (in particular whenever `Z_opt.rank < card b`) and
`0 ≤ β`, there exist `(U_opt, V_opt)` with `U_opt * V_optᵀ = Z_opt` globally minimizing
`bmNcvxObj` with identical objective value. -/
theorem bmOrig_eq_bmNcvx_of_rank_le {ι a b c r d_out : Type*} [Fintype ι] [Fintype a] [Fintype b]
    [Fintype c] [DecidableEq c] (f : ι → Matrix a c ℝ →ₗ[ℝ] Matrix r d_out ℝ)
    (Y : ι → Matrix r d_out ℝ) (L : Matrix r d_out ℝ → Matrix r d_out ℝ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {Z_opt : Matrix a c ℝ}
    (hZ_min : ∀ Z : Matrix a c ℝ, bmOrigObj f Y L β Z_opt ≤ bmOrigObj f Y L β Z)
    (hrank : Z_opt.rank ≤ Fintype.card b) :
    ∃ (U_opt : Matrix a b ℝ) (V_opt : Matrix c b ℝ),
      U_opt * V_optᵀ = Z_opt ∧
      bmNcvxObj f Y L β U_opt V_opt = bmOrigObj f Y L β Z_opt ∧
      ∀ (U : Matrix a b ℝ) (V : Matrix c b ℝ),
        bmNcvxObj f Y L β U_opt V_opt ≤ bmNcvxObj f Y L β U V := by
  classical
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨U₀, V₀, hUV₀, hnorm₀⟩ :=
    Matrix.exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm Z_opt le_rfl
  let emb : Fin Z_opt.rank ↪ b :=
    (Fin.castLEEmb hrank).trans (Fintype.equivFin b).symm.toEmbedding
  let U_opt : Matrix a b ℝ := Matrix.of fun i k ↦
    if hk : k ∈ Finset.univ.image emb then U₀ i (Finset.mem_image.mp hk).choose else 0
  let V_opt : Matrix c b ℝ := Matrix.of fun j k ↦
    if hk : k ∈ Finset.univ.image emb then V₀ j (Finset.mem_image.mp hk).choose else 0
  have hU_emb (i : a) (x : Fin Z_opt.rank) : U_opt i (emb x) = U₀ i x := by
    have hk : emb x ∈ Finset.univ.image emb := Finset.mem_image_of_mem emb (Finset.mem_univ x)
    simp only [U_opt, Matrix.of_apply, hk, ↓reduceDIte]
    rw [emb.injective (Finset.mem_image.mp hk).choose_spec.2]
  have hV_emb (j : c) (x : Fin Z_opt.rank) : V_opt j (emb x) = V₀ j x := by
    have hk : emb x ∈ Finset.univ.image emb := Finset.mem_image_of_mem emb (Finset.mem_univ x)
    simp only [V_opt, Matrix.of_apply, hk, ↓reduceDIte]
    rw [emb.injective (Finset.mem_image.mp hk).choose_spec.2]
  have hprod : U_opt * V_optᵀ = Z_opt := by
    rw [← hUV₀]; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hsub : ∑ k : b, U_opt i k * V_opt j k =
        ∑ k ∈ Finset.univ.image emb, U_opt i k * V_opt j k := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      have hu0 : U_opt i k = 0 := by simp only [U_opt, Matrix.of_apply, hk, ↓reduceDIte]
      rw [hu0, zero_mul]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hU_emb, hV_emb]
  have hfU : frobNorm U_opt ^ 2 = ‖U₀‖ ^ 2 := by
    rw [frobNorm_sq, ← frobNorm_def, frobNorm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : ∑ k : b, U_opt i k ^ 2 = ∑ k ∈ Finset.univ.image emb, U_opt i k ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      have hu0 : U_opt i k = 0 := by simp only [U_opt, Matrix.of_apply, hk, ↓reduceDIte]
      simp [hu0]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hU_emb]
  have hfV : frobNorm V_opt ^ 2 = ‖V₀‖ ^ 2 := by
    rw [frobNorm_sq, ← frobNorm_def, frobNorm_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : ∑ k : b, V_opt j k ^ 2 = ∑ k ∈ Finset.univ.image emb, V_opt j k ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      have hv0 : V_opt j k = 0 := by simp only [V_opt, Matrix.of_apply, hk, ↓reduceDIte]
      simp [hv0]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hV_emb]
  have hval : bmNcvxObj f Y L β U_opt V_opt = bmOrigObj f Y L β Z_opt := by
    rw [bmNcvxObj_def, bmOrigObj_def, hprod, hfU, hfV,
      show (β / 2) * (‖U₀‖ ^ 2 + ‖V₀‖ ^ 2) = β * ((‖U₀‖ ^ 2 + ‖V₀‖ ^ 2) / 2) by ring, hnorm₀]
  refine ⟨U_opt, V_opt, hprod, hval, fun U V ↦ ?_⟩
  rw [hval]; exact (hZ_min (U * Vᵀ)).trans (bmOrig_le_bmNcvx f Y L hβ U V)

/-! ### 3. Stationarity Qualification Theorem -/

/-- **Burer–Monteiro Stationarity Qualification Theorem**: if `(U₀, V₀)` is a stationary point of
`bmNcvxObj` and the operator norm of the data-loss gradient `∑ i, ∇_Z L(f_i(U₀ V₀ᵀ), Y_i)` is at
most `β` (`0 ≤ β`), then `Z₀ = U₀ * V₀ᵀ` globally minimizes `bmOrigObj`, `(U₀, V₀)` globally
minimizes `bmNcvxObj`, and their objective values coincide. -/
theorem bm_globalMin_of_stationary_and_opNorm_grad_le {ι a b c r d_out : Type*} [Fintype ι]
    [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq c]
    (f : ι → Matrix a c ℝ →ₗ[ℝ] Matrix r d_out ℝ) (Y : ι → Matrix r d_out ℝ)
    (L : Matrix r d_out ℝ → Matrix r d_out ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    {U₀ : Matrix a b ℝ} {V₀ : Matrix c b ℝ}
    (hconv : ∀ i : ι, ConvexOn ℝ Set.univ (fun Z : Matrix a c ℝ ↦ L (f i Z) (Y i)))
    (hdiff : ∀ i : ι, DifferentiableAt ℝ (fun Z : Matrix a c ℝ ↦ L (f i Z) (Y i)) (U₀ * V₀ᵀ))
    (hstat : HasFDerivAt (fun P : Matrix a b ℝ × Matrix c b ℝ ↦ bmNcvxObj f Y L β P.1 P.2)
      (0 : (Matrix a b ℝ × Matrix c b ℝ) →L[ℝ] ℝ) (U₀, V₀))
    (hqual :
      l2OpNorm (∑ i : ι, matrixGrad (fun Z : Matrix a c ℝ ↦ L (f i Z) (Y i)) (U₀ * V₀ᵀ)) ≤ β) :
    (∀ Z : Matrix a c ℝ, bmOrigObj f Y L β (U₀ * V₀ᵀ) ≤ bmOrigObj f Y L β Z) ∧
      bmOrigObj f Y L β (U₀ * V₀ᵀ) = bmNcvxObj f Y L β U₀ V₀ ∧
      (∀ (U : Matrix a b ℝ) (V : Matrix c b ℝ),
        bmNcvxObj f Y L β U₀ V₀ ≤ bmNcvxObj f Y L β U V) := by
  set Z₀ : Matrix a c ℝ := U₀ * V₀ᵀ
  let gLoss (i : ι) : Matrix a c ℝ → ℝ := fun Z ↦ L (f i Z) (Y i)
  let F : Matrix a c ℝ → ℝ := fun Z ↦ ∑ i : ι, gLoss i Z
  set G : Matrix a c ℝ := ∑ i : ι, matrixGrad (gLoss i) Z₀
  have hF_ray (W : Matrix a c ℝ) : HasDerivAt (fun t : ℝ ↦ F (Z₀ + t • W)) ((Gᵀ * W).trace) 0 := by
    have hγ : HasFDerivAt (fun t : ℝ ↦ Z₀ + t • W)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) W) 0 :=
      (hasFDerivAt_const_add_iff Z₀).mpr
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) W).hasFDerivAt
    have hγ0 : Z₀ + (0 : ℝ) • W = Z₀ := by simp
    have hi (i : ι) : HasDerivAt (fun t : ℝ ↦ gLoss i (Z₀ + t • W))
        (((matrixGrad (gLoss i) Z₀)ᵀ * W).trace) 0 := by
      have hfderiv : HasFDerivAt (gLoss i) (fderiv ℝ (gLoss i) Z₀) (Z₀ + (0 : ℝ) • W) := by
        rw [hγ0]; exact (hdiff i).hasFDerivAt
      have hc := (hfderiv.comp (0 : ℝ) hγ).hasDerivAt
      have hd_eq : ((fderiv ℝ (gLoss i) Z₀).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) W)) 1 =
          ((matrixGrad (gLoss i) Z₀)ᵀ * W).trace := by
        simp [fderiv_eq_trace_transpose_matrixGrad]
      exact hd_eq ▸ hc
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
    have htr : (∑ i : ι, ((matrixGrad (gLoss i) Z₀)ᵀ * W).trace) = (Gᵀ * W).trace := by
      simp [G, Matrix.transpose_sum, Matrix.sum_mul]
    rw [htr] at hsum; exact hsum
  have hF_subgrad (Z : Matrix a c ℝ) : F Z₀ + (Gᵀ * (Z - Z₀)).trace ≤ F Z := by
    let ψ : ℝ → ℝ := fun t ↦ F (Z₀ + t • (Z - Z₀))
    have hψ_conv : ConvexOn ℝ Set.univ ψ := by
      refine ⟨convex_univ, fun t₁ _ t₂ _ a₁ a₂ ha₁ ha₂ ha12 ↦ ?_⟩
      dsimp only [ψ, F]; simp only [smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have haff : Z₀ + (a₁ * t₁ + a₂ * t₂) • (Z - Z₀) =
          a₁ • (Z₀ + t₁ • (Z - Z₀)) + a₂ • (Z₀ + t₂ • (Z - Z₀)) := by
        calc Z₀ + (a₁ * t₁ + a₂ * t₂) • (Z - Z₀)
            = (a₁ + a₂) • Z₀ + (a₁ * t₁ + a₂ * t₂) • (Z - Z₀) := by rw [ha12, one_smul]
          _ = a₁ • (Z₀ + t₁ • (Z - Z₀)) + a₂ • (Z₀ + t₂ • (Z - Z₀)) := by module
      simpa only [smul_eq_mul, haff] using (hconv i).2 trivial trivial ha₁ ha₂ ha12
    have hsl := hψ_conv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
      (hF_ray (Z - Z₀))
    rw [slope_def_field] at hsl
    dsimp only [ψ] at hsl
    rw [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one] at hsl
    linarith
  have hquad_deriv (A B : ℝ) : HasDerivAt
      (fun t : ℝ ↦ (β / 2) * ((1 + t) ^ 2 * A + B)) (β * A) 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 :=
      (hasDerivAt_const_add_iff (1 : ℝ)).mpr (hasDerivAt_id (0 : ℝ))
    have hsq : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) 2 0 := by
      have hm := hp.mul hp
      rw [show (1 : ℝ) * (1 + 0) + (1 + 0) * 1 = 2 by ring] at hm
      exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [sq])
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2 * A + B) (2 * A) 0 :=
      (hasDerivAt_add_const_iff B).mpr (hsq.mul_const A)
    have hcm := hlin.const_mul (β / 2)
    rw [show (β / 2) * (2 * A) = β * A by ring] at hcm
    exact hcm
  have hU_euler : (Gᵀ * Z₀).trace + β * frobNorm U₀ ^ 2 = 0 := by
    let α₁ : ℝ → Matrix a b ℝ × Matrix c b ℝ := fun t ↦ (U₀ + t • U₀, V₀)
    have hcV : HasFDerivAt (fun _ : ℝ ↦ V₀) (0 : ℝ →L[ℝ] Matrix c b ℝ) 0 :=
      hasFDerivAt_const V₀ (0 : ℝ)
    have hrayU : HasFDerivAt (fun t : ℝ ↦ U₀ + t • U₀)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) U₀) 0 :=
      (hasFDerivAt_const_add_iff U₀).mpr
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) U₀).hasFDerivAt
    have hα₁ := HasFDerivAt.prodMk hrayU hcV
    have hstat₁ : HasFDerivAt (fun P : Matrix a b ℝ × Matrix c b ℝ ↦ bmNcvxObj f Y L β P.1 P.2)
        (0 : (Matrix a b ℝ × Matrix c b ℝ) →L[ℝ] ℝ) (α₁ 0) := by
      have hα₁0 : α₁ 0 = (U₀, V₀) := by simp [α₁]
      rw [hα₁0]; exact hstat
    have hd0 : HasDerivAt (fun t : ℝ ↦ bmNcvxObj f Y L β (U₀ + t • U₀) V₀) 0 0 := by
      have hc := (hstat₁.comp (0 : ℝ) hα₁).hasDerivAt
      have hz : ((0 : (Matrix a b ℝ × Matrix c b ℝ) →L[ℝ] ℝ).comp
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) U₀).prod 0)) 1 = 0 := by simp
      exact hz ▸ hc
    have hd1 : HasDerivAt (fun t : ℝ ↦ bmNcvxObj f Y L β (U₀ + t • U₀) V₀)
        ((Gᵀ * Z₀).trace + β * frobNorm U₀ ^ 2) 0 := by
      refine ((hF_ray Z₀).add
        (hquad_deriv (frobNorm U₀ ^ 2) (frobNorm V₀ ^ 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [Pi.add_apply]; rw [bmNcvxObj_def]
      have hm1 : (U₀ + t • U₀) * V₀ᵀ = Z₀ + t • Z₀ := by rw [Matrix.add_mul, Matrix.smul_mul]
      have hm2 : U₀ + t • U₀ = (1 + t) • U₀ := by module
      have hn : frobNorm (U₀ + t • U₀) ^ 2 = (1 + t) ^ 2 * frobNorm U₀ ^ 2 := by
        rw [hm2, frobNorm_smul, mul_pow, sq_abs]
      rw [hm1, hn]
    exact hd1.unique hd0
  have hV_euler : (Gᵀ * Z₀).trace + β * frobNorm V₀ ^ 2 = 0 := by
    let α₂ : ℝ → Matrix a b ℝ × Matrix c b ℝ := fun t ↦ (U₀, V₀ + t • V₀)
    have hcU : HasFDerivAt (fun _ : ℝ ↦ U₀) (0 : ℝ →L[ℝ] Matrix a b ℝ) 0 :=
      hasFDerivAt_const U₀ (0 : ℝ)
    have hrayV : HasFDerivAt (fun t : ℝ ↦ V₀ + t • V₀)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) V₀) 0 :=
      (hasFDerivAt_const_add_iff V₀).mpr
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) V₀).hasFDerivAt
    have hα₂ := HasFDerivAt.prodMk hcU hrayV
    have hstat₂ : HasFDerivAt (fun P : Matrix a b ℝ × Matrix c b ℝ ↦ bmNcvxObj f Y L β P.1 P.2)
        (0 : (Matrix a b ℝ × Matrix c b ℝ) →L[ℝ] ℝ) (α₂ 0) := by
      have hα₂0 : α₂ 0 = (U₀, V₀) := by simp [α₂]
      rw [hα₂0]; exact hstat
    have hd0 : HasDerivAt (fun t : ℝ ↦ bmNcvxObj f Y L β U₀ (V₀ + t • V₀)) 0 0 := by
      have hc := (hstat₂.comp (0 : ℝ) hα₂).hasDerivAt
      have hz : ((0 : (Matrix a b ℝ × Matrix c b ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.prod 0 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) V₀))) 1 =
          0 := by simp
      exact hz ▸ hc
    have hd1 : HasDerivAt (fun t : ℝ ↦ bmNcvxObj f Y L β U₀ (V₀ + t • V₀))
        ((Gᵀ * Z₀).trace + β * frobNorm V₀ ^ 2) 0 := by
      refine ((hF_ray Z₀).add
        (hquad_deriv (frobNorm V₀ ^ 2) (frobNorm U₀ ^ 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [Pi.add_apply]; rw [bmNcvxObj_def]
      have hm1 : U₀ * (V₀ + t • V₀)ᵀ = Z₀ + t • Z₀ := by
        rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.mul_smul]
      have hm2 : V₀ + t • V₀ = (1 + t) • V₀ := by module
      have hn : frobNorm (V₀ + t • V₀) ^ 2 = (1 + t) ^ 2 * frobNorm V₀ ^ 2 := by
        rw [hm2, frobNorm_smul, mul_pow, sq_abs]
      rw [hm1, hn]; ring
    exact hd1.unique hd0
  have hGZ_hat : (Gᵀ * Z₀).trace = -((β / 2) * (frobNorm U₀ ^ 2 + frobNorm V₀ ^ 2)) := by linarith
  have hncvx_le_orig (Z : Matrix a c ℝ) : bmNcvxObj f Y L β U₀ V₀ ≤ bmOrigObj f Y L β Z := by
    have hGZ_lb : -(β * Z.nuclearNorm) ≤ (Gᵀ * Z).trace := by
      have habs : |(Gᵀ * Z).trace| ≤ β * Z.nuclearNorm :=
        (abs_trace_transpose_mul_le_l2OpNorm_mul_nuclearNorm G Z).trans
          (mul_le_mul_of_nonneg_right hqual Z.nuclearNorm_nonneg)
      linarith [neg_le_of_abs_le habs]
    have hsub := hF_subgrad Z
    rw [Matrix.mul_sub, Matrix.trace_sub, hGZ_hat] at hsub
    rw [bmNcvxObj_def, bmOrigObj_def]
    change F Z₀ + (β / 2) * (frobNorm U₀ ^ 2 + frobNorm V₀ ^ 2) ≤ F Z + β * Z.nuclearNorm
    linarith
  have horig_le_ncvx : bmOrigObj f Y L β Z₀ ≤ bmNcvxObj f Y L β U₀ V₀ :=
    bmOrig_le_bmNcvx f Y L hβ U₀ V₀
  have heq_val : bmOrigObj f Y L β Z₀ = bmNcvxObj f Y L β U₀ V₀ :=
    le_antisymm horig_le_ncvx (hncvx_le_orig Z₀)
  exact ⟨fun Z ↦ by rw [heq_val]; exact hncvx_le_orig Z, heq_val,
    fun U V ↦ (hncvx_le_orig (U * Vᵀ)).trans (bmOrig_le_bmNcvx f Y L hβ U V)⟩

end BurerMonteiroObjectives

end Papers.arxiv_2205_08078
