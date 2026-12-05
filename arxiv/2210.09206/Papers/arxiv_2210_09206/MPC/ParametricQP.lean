module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import TauCeti.Topology.PL.Map

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Parametric Strictly Convex Quadratic Programs and Piecewise-Affine Critical Regions

Minimal-support KKT active-set extraction (via Carathéodory linear-dependence elimination) and
explicit block-KKT solution parameterization for parametric strictly convex quadratic programs:
$$\min_{p \in \mathbb{R}^\iota} \; g(x)^\top p + \tfrac{1}{2} p^\top H p
\qquad \text{s.t.} \qquad C p \le b(x),$$
where $H \succ 0$ and $g, b$ are continuous affine functions of the parameter $x$. Every
primal-optimal solution selector is piecewise affine (`TauCeti.IsPiecewiseAffineOn`) on its
feasible domain, covered by finitely many convex polyhedral critical regions indexed by linearly
independent active constraint sets.

## Main declarations

- `Papers.arxiv_2210_09206.exists_linearIndependent_kkt`: existence of a KKT multiplier pair
  supported on a subset `I : Finset κ` whose constraint rows are linearly independent.
- `Papers.arxiv_2210_09206.activeRows`, `Papers.arxiv_2210_09206.kktMatrix`,
  `Papers.arxiv_2210_09206.injective_mulVec_kktMatrix`: block KKT matrix and invertibility under
  `H.PosDef` and row linear independence.
- `Papers.arxiv_2210_09206.kktSolAff`, `Papers.arxiv_2210_09206.kktPrimalAff`,
  `Papers.arxiv_2210_09206.kktDualAff`, `Papers.arxiv_2210_09206.kktCriticalRegion`,
  `Papers.arxiv_2210_09206.isConvexPolyhedron_kktCriticalRegion`: explicit continuous affine
  primal/dual pieces and their polyhedral critical regions.
- `Papers.arxiv_2210_09206.parametricQP_eq_kktPrimalAff_on_criticalRegion`,
  `Papers.arxiv_2210_09206.mem_iUnion_kktCriticalRegion`,
  `Papers.arxiv_2210_09206.isPiecewiseAffineOn_parametricQP`: polyhedral covering and piecewise
  affineness of parametric strictly convex QP optimizers.

## Source correspondence

Supports the explicit MPC piecewise-affineness step in Section 3 (`main.tex:210`), Section 4
(`main.tex:265`), and Appendix C.4 (, `main.tex:795`) of
`main.tex` (`arXiv:2210.09206v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Matrix Set
open scoped BigOperators

section ActiveSetReduction

/-- Predicate expressing that `I` supports a valid KKT multiplier `ν` for `(H, g, C, b, p)`. -/
private def IsSupportedKKT {ι κ : Type*} [Fintype ι] [Fintype κ] (H : Matrix ι ι ℝ)
    (g : ι → ℝ) (C : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ) (I : Finset κ) (ν : κ → ℝ) : Prop :=
  (∀ i, 0 ≤ ν i) ∧ (∀ i ∉ I, ν i = 0) ∧ (∀ i ∈ I, (C *ᵥ p) i = b i) ∧
    g + H *ᵥ p + Cᵀ *ᵥ ν = 0

private lemma transpose_mulVec_eq_sum {ι κ : Type*} [Fintype κ] {I : Finset κ}
    (C : Matrix κ ι ℝ) (ν : κ → ℝ) (hν : ∀ i ∉ I, ν i = 0) :
    Cᵀ *ᵥ ν = ∑ i : I, ν i.1 • C i.1 := by
  ext j
  calc (Cᵀ *ᵥ ν) j = ∑ i : κ, C i j * ν i := rfl
    _ = ∑ i ∈ I, C i j * ν i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
        rw [hν i hi, mul_zero]
    _ = ∑ i : I, ν i.1 * C i.1 j := by
        rw [← Finset.sum_coe_sort I fun i ↦ C i j * ν i]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = (∑ i : I, ν i.1 • C i.1) j := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Any primal optimal point of a strictly convex QP (`H.PosDef`) admits a KKT multiplier vector
supported on a subset `I : Finset κ` whose active constraint rows `(fun i : I ↦ C i.1)` are
linearly independent over `ℝ`. -/
theorem exists_linearIndependent_kkt {ι κ : Type*} [Fintype ι] [Finite κ]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (g : ι → ℝ) (C : Matrix κ ι ℝ) (b : κ → ℝ)
    {p : ι → ℝ} (hp : Optimization.IsQPPrimalOpt H g C b p) :
    ∃ (I : Finset κ) (ν : I → ℝ),
      LinearIndependent ℝ (fun i : I ↦ C i.1) ∧
      (∀ i : I, (C *ᵥ p) i.1 = b i.1) ∧
      (∀ i : I, 0 ≤ ν i) ∧
      g + H *ᵥ p + ∑ i : I, ν i • C i.1 = 0 := by
  have := Fintype.ofFinite κ; classical
  obtain ⟨lam, hlam⟩ := Optimization.exists_isQPKKT_of_isQPPrimalOpt hH.isHermitian.isSymm hp
  let Pcard : ℕ → Prop := fun k ↦
    ∃ (I : Finset κ) (ν : κ → ℝ), I.card = k ∧ IsSupportedKKT H g C b p I ν
  have hex_k : ∃ k, Pcard k := by
    let I₀ : Finset κ := Finset.univ.filter fun i ↦ 0 < lam i
    refine ⟨I₀.card, I₀, lam, rfl, hlam.lam_nonneg, fun i hi ↦ ?_, fun i hi ↦ ?_,
        hlam.stationarity⟩
    · simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hlam.lam_nonneg i)
    · simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hlam.comp_slack i)).resolve_left hi.ne')
  let kMin := Nat.find hex_k
  obtain ⟨I, ν, hkMin, hν_nn, hν_supp, hI_act, hstat⟩ := Nat.find_spec hex_k
  refine ⟨I, fun i ↦ ν i.1, ?_, fun i ↦ hI_act i.1 i.2, fun i ↦ hν_nn i.1, ?_⟩
  · by_contra hnot
    obtain ⟨c0, hsum0, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
    let sgn : ℝ := if 0 < c0 i₀ then 1 else -1
    let c : I → ℝ := fun i ↦ sgn * c0 i
    have hsum_c : ∑ i : I, c i • C i.1 = 0 := by
      simp only [c, mul_smul, ← Finset.smul_sum, hsum0, smul_zero]
    have hc_pos₀ : 0 < c i₀ := by
      dsimp only [c, sgn]
      split_ifs with hpos
      · simpa using hpos
      · have hlt : c0 i₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hi₀
        linarith
    let cExt : κ → ℝ := fun i ↦ if hi : i ∈ I then c ⟨i, hi⟩ else 0
    have hcExt_supp : ∀ i ∉ I, cExt i = 0 := fun i hi ↦ by simp [cExt, hi]
    have hCT_c : Cᵀ *ᵥ cExt = 0 := by
      rw [transpose_mulVec_eq_sum C cExt hcExt_supp]
      simpa [cExt] using hsum_c
    let S : Finset κ := I.filter fun i ↦ 0 < cExt i
    have hS_ne : S.Nonempty := ⟨i₀.1, Finset.mem_filter.mpr ⟨i₀.2, by simpa [cExt] using hc_pos₀⟩⟩
    obtain ⟨iStar, hiStar_mem, hiStar_min⟩ :=
      Finset.exists_mem_eq_inf' hS_ne fun i ↦ ν i / cExt i
    have hiStar_I : iStar ∈ I := (Finset.mem_filter.mp hiStar_mem).1
    have hcStar_pos : 0 < cExt iStar := (Finset.mem_filter.mp hiStar_mem).2
    let t : ℝ := Finset.inf' S hS_ne fun i ↦ ν i / cExt i
    have ht_eq : t = ν iStar / cExt iStar := hiStar_min
    have ht_nn : 0 ≤ t := by rw [ht_eq]; exact div_nonneg (hν_nn iStar) hcStar_pos.le
    let ν' : κ → ℝ := fun i ↦ ν i - t * cExt i
    let I' : Finset κ := I.erase iStar
    have hcard_lt : I'.card < kMin := by
      change I'.card < Nat.find hex_k; rw [← hkMin]; exact Finset.card_erase_lt_of_mem hiStar_I
    have hmem_P' : Pcard I'.card := by
      refine ⟨I', ν', rfl, fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦
          hI_act i (Finset.erase_subset iStar I hi), ?_⟩
      · by_cases hiI : i ∈ I
        · by_cases hci : 0 < cExt i
          · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hiI, hci⟩
            have hle : t ≤ ν i / cExt i := Finset.inf'_le (fun j ↦ ν j / cExt j) hiS
            have hmul := mul_le_mul_of_nonneg_right hle hci.le
            rw [div_mul_cancel₀ _ hci.ne'] at hmul
            exact sub_nonneg.mpr hmul
          · push Not at hci
            have hmul_le : t * cExt i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nn hci
            dsimp only [ν']; linarith [hν_nn i]
        · dsimp only [ν']; rw [hν_supp i hiI, hcExt_supp i hiI, mul_zero, sub_zero]
      · by_cases hiStar : i = iStar
        · subst hiStar; dsimp only [ν']
          rw [ht_eq, div_mul_cancel₀ _ hcStar_pos.ne', sub_self]
        · have hiI : i ∉ I := fun h ↦ hi (Finset.mem_erase.mpr ⟨hiStar, h⟩)
          dsimp only [ν']; rw [hν_supp i hiI, hcExt_supp i hiI, mul_zero, sub_zero]
      · have hvec : Cᵀ *ᵥ ν' = Cᵀ *ᵥ ν := by
          have hlin : ν' = ν - t • cExt := by ext i; simp [ν', smul_eq_mul]
          rw [hlin, mulVec_sub, mulVec_smul, hCT_c, smul_zero, sub_zero]
        rw [hvec]; exact hstat
    exact Nat.find_min hex_k hcard_lt hmem_P'
  · rwa [← transpose_mulVec_eq_sum C ν hν_supp]

end ActiveSetReduction

section KKTBlockMatrix

/-- Active constraint row submatrix `C_I : Matrix I ι ℝ` for `I : Finset κ`. -/
def activeRows {ι κ : Type*} (C : Matrix κ ι ℝ) (I : Finset κ) : Matrix I ι ℝ :=
  fun i j ↦ C i.1 j

/-- Definitional unfolding of `activeRows`. -/
theorem activeRows_def {ι κ : Type*} (C : Matrix κ ι ℝ) (I : Finset κ) (i : I) (j : ι) :
    activeRows C I i j = C i.1 j := rfl

/-- Symmetric block KKT matrix `[H, C_Iᵀ; C_I, 0]` on `ι ⊕ I`. -/
def kktMatrix {ι κ : Type*} (H : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (I : Finset κ) :
    Matrix (ι ⊕ I) (ι ⊕ I) ℝ :=
  Matrix.fromBlocks H (activeRows C I)ᵀ (activeRows C I) 0

/-- Definitional unfolding of `kktMatrix`. -/
theorem kktMatrix_def {ι κ : Type*} (H : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (I : Finset κ) :
    kktMatrix H C I = Matrix.fromBlocks H (activeRows C I)ᵀ (activeRows C I) 0 := rfl

lemma kktMatrix_mulVec_elim {ι κ : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (I : Finset κ) (p : ι → ℝ) (ν : I → ℝ) :
    kktMatrix H C I *ᵥ Sum.elim p ν =
      Sum.elim (H *ᵥ p + (activeRows C I)ᵀ *ᵥ ν) (activeRows C I *ᵥ p) := by
  rw [kktMatrix_def, Matrix.fromBlocks_mulVec, zero_mulVec, add_zero]
  ext s; cases s <;> simp

/-- When `H.PosDef` and the active rows `C_I` are linearly independent, `z ↦ kktMatrix H C I *ᵥ z`
is injective (hence `kktMatrix H C I` is invertible). -/
theorem injective_mulVec_kktMatrix {ι κ : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {C : Matrix κ ι ℝ} {I : Finset κ} (hLI : LinearIndependent ℝ (fun i : I ↦ C i.1)) :
    Function.Injective (kktMatrix H C I).mulVec := by
  classical
  intro z₁ z₂ hz
  have hdiff : kktMatrix H C I *ᵥ (z₁ - z₂) = 0 := by
    rw [mulVec_sub]; exact sub_eq_zero.mpr hz
  let p : ι → ℝ := fun j ↦ (z₁ - z₂) (Sum.inl j)
  let ν : I → ℝ := fun i ↦ (z₁ - z₂) (Sum.inr i)
  have hzelim : z₁ - z₂ = Sum.elim p ν := by
    ext s; cases s <;> rfl
  rw [hzelim, kktMatrix_mulVec_elim] at hdiff
  have htop : H *ᵥ p + (activeRows C I)ᵀ *ᵥ ν = 0 :=
    funext fun j ↦ congr_fun hdiff (Sum.inl j)
  have hbot : activeRows C I *ᵥ p = 0 :=
    funext fun i ↦ congr_fun hdiff (Sum.inr i)
  have hdot : p ⬝ᵥ (H *ᵥ p) = 0 := by
    have h0 : p ⬝ᵥ (H *ᵥ p + (activeRows C I)ᵀ *ᵥ ν) = 0 := by rw [htop, dotProduct_zero]
    rw [dotProduct_add] at h0
    have hcross : p ⬝ᵥ ((activeRows C I)ᵀ *ᵥ ν) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hbot, zero_dotProduct]
    linarith
  have hp0 : p = 0 := by
    by_contra hpne
    have hpos : 0 < p ⬝ᵥ (H *ᵥ p) := by simpa using hH.dotProduct_mulVec_pos hpne
    linarith
  have hCTν : (activeRows C I)ᵀ *ᵥ ν = 0 := by
    rw [hp0, mulVec_zero, zero_add] at htop; exact htop
  have hsum_ν : ∑ i : I, ν i • C i.1 = 0 := by
    ext j
    have hj := congr_fun hCTν j
    simpa [mulVec, dotProduct, activeRows, mul_comm] using hj
  have hν0 : ν = 0 := funext (Fintype.linearIndependent_iff.mp hLI ν hsum_ν)
  have hz0 : z₁ - z₂ = 0 := by rw [hzelim, hp0, hν0]; ext s; cases s <;> rfl
  exact sub_eq_zero.mp hz0

private lemma isUnit_det_kktMatrix_aux {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) {C : Matrix κ ι ℝ} {I : Finset κ}
    (hLI : LinearIndependent ℝ (fun i : I ↦ C i.1)) : IsUnit (kktMatrix H C I).det :=
  (Matrix.isUnit_iff_isUnit_det (kktMatrix H C I)).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (injective_mulVec_kktMatrix hH hLI))

end KKTBlockMatrix

section ParametricQPAffine

/-- Continuous linear map `(β → ℝ) →L[ℝ] (α → ℝ)` induced by `M *ᵥ ·`. -/
noncomputable def continuousLinearOfMatrix {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) : (β → ℝ) →L[ℝ] (α → ℝ) :=
  { toLinearMap := M.mulVecLin
    cont := continuous_pi_iff.mpr fun i ↦ by
      change Continuous (fun v : β → ℝ ↦ ∑ j : β, M i j * v j)
      fun_prop }

lemma continuousLinearOfMatrix_apply {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) (v : β → ℝ) : continuousLinearOfMatrix M v = M *ᵥ v := rfl

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- Continuous affine solution map `x ↦ (kktMatrix H C I)⁻¹ *ᵥ (-gAff x, bAff x |_I)` for active
set `I`. -/
noncomputable def kktSolAff (H : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (gAff : E →ᴬ[ℝ] (ι → ℝ)) (bAff : E →ᴬ[ℝ] (κ → ℝ)) (I : Finset κ) :
    E →ᴬ[ℝ] (ι ⊕ I → ℝ) :=
  let rhsAff : E →ᴬ[ℝ] (ι ⊕ I → ℝ) :=
    { toFun := fun x ↦ Sum.elim (-gAff x) (fun i : I ↦ bAff x i.1)
      linear :=
        { toFun := fun v ↦ Sum.elim (-gAff.contLinear v) (fun i : I ↦ bAff.contLinear v i.1)
          map_add' := fun u v ↦ by
            ext s; cases s with
            | inl j => simp [map_add, add_comm]
            | inr i => simp [map_add]
          map_smul' := fun c v ↦ by
            ext s; cases s with
            | inl j => simp [map_smul]
            | inr i => simp [map_smul] }
      map_vadd' := fun x v ↦ by
        ext s; cases s with
        | inl j =>
          change -gAff (v +ᵥ x) j = -(gAff.contLinear v) j + (-gAff x j)
          rw [ContinuousAffineMap.map_vadd, vadd_eq_add]
          simp only [Pi.add_apply, ContinuousAffineMap.coe_contLinear]; ring
        | inr i =>
          change bAff (v +ᵥ x) i.1 = bAff.contLinear v i.1 + bAff x i.1
          rw [ContinuousAffineMap.map_vadd, vadd_eq_add]
          simp only [Pi.add_apply, ContinuousAffineMap.coe_contLinear]
      cont := by
        rw [continuous_pi_iff]
        rintro (j | i)
        · exact ((continuous_apply j).comp gAff.continuous).neg
        · exact (continuous_apply i.1).comp bAff.continuous }
  (continuousLinearOfMatrix (kktMatrix H C I)⁻¹).toContinuousAffineMap.comp rhsAff

lemma kktSolAff_apply (H : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (gAff : E →ᴬ[ℝ] (ι → ℝ)) (bAff : E →ᴬ[ℝ] (κ → ℝ)) (I : Finset κ) (x : E) :
    kktSolAff H C gAff bAff I x =
      (kktMatrix H C I)⁻¹ *ᵥ Sum.elim (-gAff x) (fun i : I ↦ bAff x i.1) := rfl

/-- Explicit continuous affine primal solution map `x ↦ p_I(x)` associated with active set `I`. -/
noncomputable def kktPrimalAff (H : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (gAff : E →ᴬ[ℝ] (ι → ℝ)) (bAff : E →ᴬ[ℝ] (κ → ℝ)) (I : Finset κ) : E →ᴬ[ℝ] (ι → ℝ) :=
  let projL : (ι ⊕ I → ℝ) →L[ℝ] (ι → ℝ) :=
    { toLinearMap :=
        { toFun := fun z j ↦ z (Sum.inl j)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_pi_iff.mpr fun j ↦ continuous_apply (Sum.inl j) }
  projL.toContinuousAffineMap.comp (kktSolAff H C gAff bAff I)

/-- Explicit continuous affine dual multiplier map `x ↦ ν_I(x)` associated with active set `I`. -/
noncomputable def kktDualAff (H : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (gAff : E →ᴬ[ℝ] (ι → ℝ)) (bAff : E →ᴬ[ℝ] (κ → ℝ)) (I : Finset κ) : E →ᴬ[ℝ] (I → ℝ) :=
  let projR : (ι ⊕ I → ℝ) →L[ℝ] (I → ℝ) :=
    { toLinearMap :=
        { toFun := fun z i ↦ z (Sum.inr i)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_pi_iff.mpr fun i ↦ continuous_apply (Sum.inr i) }
  projR.toContinuousAffineMap.comp (kktSolAff H C gAff bAff I)

private lemma kktSolAff_elim_eq (H : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (gAff : E →ᴬ[ℝ] (ι → ℝ)) (bAff : E →ᴬ[ℝ] (κ → ℝ)) (I : Finset κ) (x : E) :
    Sum.elim (kktPrimalAff H C gAff bAff I x) (kktDualAff H C gAff bAff I x) =
      kktSolAff H C gAff bAff I x := by
  ext s; cases s <;> rfl

/-- Polyhedral critical region `CR_I` where `(kktPrimalAff I x, kktDualAff I x)` is primal and dual
feasible. -/
def kktCriticalRegion (H : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (gAff : E →ᴬ[ℝ] (ι → ℝ)) (bAff : E →ᴬ[ℝ] (κ → ℝ)) (I : Finset κ) : Set E :=
  {x : E |
    (∀ k : κ, (C *ᵥ kktPrimalAff H C gAff bAff I x) k ≤ bAff x k) ∧
    (∀ i : I, 0 ≤ kktDualAff H C gAff bAff I x i)}

/-- Every critical region `kktCriticalRegion H C gAff bAff I` is a convex polyhedron. -/
theorem isConvexPolyhedron_kktCriticalRegion [Finite κ] (H : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (gAff : E →ᴬ[ℝ] (ι → ℝ)) (bAff : E →ᴬ[ℝ] (κ → ℝ)) (I : Finset κ) :
    TauCeti.IsConvexPolyhedron (kktCriticalRegion H C gAff bAff I) := by
  have := Fintype.ofFinite κ
  let pAff := kktPrimalAff H C gAff bAff I
  let νAff := kktDualAff H C gAff bAff I
  let ineq : κ ⊕ I → (E →ᴬ[ℝ] ℝ) := Sum.elim
    (fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).toContinuousAffineMap.comp
      ((continuousLinearOfMatrix C).toContinuousAffineMap.comp pAff - bAff))
    (fun i ↦ -((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).toContinuousAffineMap.comp
      νAff))
  rw [show kktCriticalRegion H C gAff bAff I = {x : E | ∀ s : κ ⊕ I, ineq s x ≤ 0} by
    ext x; simp only [kktCriticalRegion, Set.mem_ofPred_eq, Sum.forall, ineq,
      Sum.elim_inl, Sum.elim_inr, ContinuousAffineMap.comp_apply,
      ContinuousAffineMap.sub_apply, ContinuousAffineMap.neg_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, neg_nonpos]
    refine and_congr (forall_congr' fun k ↦ ?_) Iff.rfl
    change (C *ᵥ pAff x) k ≤ bAff x k ↔ (C *ᵥ pAff x) k - bAff x k ≤ 0
    exact sub_nonpos.symm]
  exact TauCeti.isConvexPolyhedron_setOf_forall ineq

/-- On `kktCriticalRegion H C gAff bAff I`, for any linearly independent active set `I`, every
primal-optimal solution `p` of the parametric strictly convex QP equals `kktPrimalAff`. -/
theorem parametricQP_eq_kktPrimalAff_on_criticalRegion [Finite κ] {H : Matrix ι ι ℝ}
    (hH : H.PosDef) {C : Matrix κ ι ℝ} (gAff : E →ᴬ[ℝ] (ι → ℝ)) (bAff : E →ᴬ[ℝ] (κ → ℝ))
    {I : Finset κ} (hLI : LinearIndependent ℝ (fun i : I ↦ C i.1)) {x : E}
    (hx : x ∈ kktCriticalRegion H C gAff bAff I) {p : ι → ℝ}
    (hp : Optimization.IsQPPrimalOpt H (gAff x) C (bAff x) p) :
    p = kktPrimalAff H C gAff bAff I x := by
  have := Fintype.ofFinite κ
  have hdet := isUnit_det_kktMatrix_aux hH hLI
  let pI := kktPrimalAff H C gAff bAff I x
  let νI := kktDualAff H C gAff bAff I x
  have hmul : kktMatrix H C I *ᵥ Sum.elim pI νI = Sum.elim (-gAff x) (fun i : I ↦ bAff x i.1) := by
    have hsol : Sum.elim pI νI = (kktMatrix H C I)⁻¹ *ᵥ
        Sum.elim (-gAff x) (fun i : I ↦ bAff x i.1) := by
      rw [show Sum.elim pI νI = kktSolAff H C gAff bAff I x from
        kktSolAff_elim_eq H C gAff bAff I x]
      exact kktSolAff_apply H C gAff bAff I x
    rw [hsol, mulVec_mulVec, Matrix.mul_nonsing_inv (kktMatrix H C I) hdet, one_mulVec]
  rw [kktMatrix_mulVec_elim] at hmul
  have htop : H *ᵥ pI + (activeRows C I)ᵀ *ᵥ νI = -gAff x :=
    funext fun j ↦ congr_fun hmul (Sum.inl j)
  have hbot : activeRows C I *ᵥ pI = fun i : I ↦ bAff x i.1 :=
    funext fun i ↦ congr_fun hmul (Sum.inr i)
  let lam : κ → ℝ := fun k ↦ if hk : k ∈ I then νI ⟨k, hk⟩ else 0
  have hlam_supp : ∀ k ∉ I, lam k = 0 := fun k hk ↦ by simp [lam, hk]
  have hCT_lam : Cᵀ *ᵥ lam = (activeRows C I)ᵀ *ᵥ νI := by
    rw [transpose_mulVec_eq_sum C lam hlam_supp]
    ext j; simp [lam, mulVec, dotProduct, activeRows, mul_comm]
  have hkkt : Optimization.IsQPKKT H (gAff x) C (bAff x) pI lam := by
    refine ⟨hx.1, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · by_cases hk : k ∈ I
      · simp only [lam, hk, ↓reduceDIte]; exact hx.2 ⟨k, hk⟩
      · simp [lam, hk]
    · by_cases hk : k ∈ I
      · have heq : (C *ᵥ pI) k = bAff x k := by
          change (activeRows C I *ᵥ pI) ⟨k, hk⟩ = bAff x k
          exact congr_fun hbot ⟨k, hk⟩
        simp [heq]
      · simp [lam, hk]
    · rw [hCT_lam]
      ext j
      have hj := congr_fun htop j
      simp only [Pi.add_apply, Pi.neg_apply] at hj ⊢
      rw [Pi.zero_apply]; linarith
  have hpI_opt := Optimization.isQPPrimalOpt_of_isQPKKT hH.posSemidef hkkt
  exact Optimization.eq_of_isQPPrimalOpt_of_posDef hH hp hpI_opt

/-- Every point `x` at which the parametric strictly convex QP admits a primal minimizer lies in
`kktCriticalRegion H C gAff bAff I.1` for some linearly independent active constraint set `I`. -/
theorem mem_iUnion_kktCriticalRegion [Finite κ] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (C : Matrix κ ι ℝ) (gAff : E →ᴬ[ℝ] (ι → ℝ)) (bAff : E →ᴬ[ℝ] (κ → ℝ)) {x : E} {p : ι → ℝ}
    (hp : Optimization.IsQPPrimalOpt H (gAff x) C (bAff x) p) :
    ∃ I : {I : Finset κ // LinearIndependent ℝ (fun i : I ↦ C i.1)},
      x ∈ kktCriticalRegion H C gAff bAff I.1 := by
  have := Fintype.ofFinite κ
  obtain ⟨I, ν, hLI, hI_act, hν_nn, hstat⟩ := exists_linearIndependent_kkt hH (gAff x) C (bAff x) hp
  refine ⟨⟨I, hLI⟩, ?_⟩
  have hdet := isUnit_det_kktMatrix_aux hH hLI
  have hmul : kktMatrix H C I *ᵥ Sum.elim p ν = Sum.elim (-gAff x) (fun i : I ↦ bAff x i.1) := by
    rw [kktMatrix_mulVec_elim]
    ext s; cases s with
    | inl j =>
      have hj := congr_fun hstat j
      have hCT : ((activeRows C I)ᵀ *ᵥ ν) j = (∑ i : I, ν i • C i.1) j := by
        simp [mulVec, dotProduct, activeRows, mul_comm]
      simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply, hCT] at hj ⊢
      rw [Pi.zero_apply] at hj; linarith
    | inr i => exact hI_act i
  have hsol : Sum.elim p ν = kktSolAff H C gAff bAff I x := by
    have hinv := congrArg ((kktMatrix H C I)⁻¹ *ᵥ ·) hmul
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul (kktMatrix H C I) hdet, one_mulVec] at hinv
    rw [kktSolAff_apply]; exact hinv
  have hp_eq : kktPrimalAff H C gAff bAff I x = p := by
    ext j; exact (congr_fun hsol (Sum.inl j)).symm
  have hν_eq : kktDualAff H C gAff bAff I x = ν := by
    ext i; exact (congr_fun hsol (Sum.inr i)).symm
  refine ⟨fun k ↦ ?_, fun i ↦ ?_⟩
  · rw [hp_eq]; exact hp.feasible k
  · rw [hν_eq]; exact hν_nn i

end

/-- **Main parametric QP theorem**: on any domain `dom` where the strictly convex QP
`min_p qpObj H (gAff x) p s.t. C *ᵥ p ≤ bAff x` admits an optimizer `pOpt x`, the solution selector
`pOpt : E → (ι → ℝ)` is piecewise affine (`TauCeti.IsPiecewiseAffineOn pOpt dom`), covered by the
finitely many polyhedral critical regions indexed by linearly independent active sets. -/
theorem isPiecewiseAffineOn_parametricQP {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {ι κ : Type*} [Fintype ι] [Finite κ]
    {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (C : Matrix κ ι ℝ) (gAff : E →ᴬ[ℝ] (ι → ℝ)) (bAff : E →ᴬ[ℝ] (κ → ℝ)) (dom : Set E)
    (pOpt : E → (ι → ℝ))
    (hpOpt : ∀ x ∈ dom, Optimization.IsQPPrimalOpt H (gAff x) C (bAff x) (pOpt x)) :
    TauCeti.IsPiecewiseAffineOn pOpt dom := by
  classical
  let ιCR := {I : Finset κ // LinearIndependent ℝ (fun i : I ↦ C i.1)}
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := ιCR)
    (C := fun I ↦ kktCriticalRegion H C gAff bAff I.1)
    (A := fun I ↦ kktPrimalAff H C gAff bAff I.1)
    (fun I ↦ isConvexPolyhedron_kktCriticalRegion H C gAff bAff I.1) ?_ ?_
  · intro x hx
    obtain ⟨I, hxI⟩ := mem_iUnion_kktCriticalRegion hH C gAff bAff (hpOpt x hx)
    exact mem_iUnion.mpr ⟨I, hxI⟩
  · intro I x ⟨hx_dom, hx_CR⟩
    exact parametricQP_eq_kktPrimalAff_on_criticalRegion hH gAff bAff I.2 hx_CR (hpOpt x hx_dom)
end ParametricQPAffine

end Papers.arxiv_2210_09206
