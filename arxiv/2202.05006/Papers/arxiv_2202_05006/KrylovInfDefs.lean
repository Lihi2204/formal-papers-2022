module

public import PaperLib.Analysis.UnboundedOperator.RobertsonSchrodinger
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2202_05006.KrylovDefs
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

import Mathlib.Analysis.Normed.Lp.lpSpace

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hörnedal, Nicoletta Carabba,
   Apollonas S. Matsoukas-Roubeas, Adolfo del Campo, "Ultimate Speed Limits to the Growth of
   Operator Complexity", arXiv:2202.05006 (v1), https://arxiv.org/abs/2202.05006, DOI:
   https://doi.org/10.1038/s42005-022-00985-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Infinite-Dimensional Krylov Space, Unbounded Operators, and Trajectories

Section 4 (`KCbound.tex`, `D = \infty`) setup on `KrylovSpaceInf := lp (fun _ : ℕ ↦ ℂ) 2`:
1. Basis kets `ketInf` and orthonormality.
2. Unbounded diagonal operators `complexityOpInf` ($\mathcal{K}$) and `tildeKInf`
   ($\tilde{\mathcal{K}}$) on `KrylovSpaceInf` (via `private` `seqDiagOp` helpers, because
   `PaperLib.Analysis.UnboundedOperator.Multiplication` currently fails `lake build` on `HEAD`
   via `PaperLib/Analysis/UnboundedOperator/EssentialSelfAdjoint.lean:308,321` while
   `PaperLib/` is add-only).
3. Shift ladder operators `raisingOpInf`, `loweringOpInf`, `liouvillianInf`, `conjugateOpInf`,
   together with formal-adjoint / symmetry relations.
4. Domain-guarded unbounded observable statistics (`LinearPMap.opExpectation`,
   `LinearPMap.opVariance`, `LinearPMap.opStd`, `LinearPMap.opCovariance` from
   `PaperLib.Analysis.UnboundedOperator.RobertsonSchrodinger`) and infinite-dimensional Krylov
   trajectories `IsKrylovTrajectoryInf`.
-/

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2202_05006

public section

/-! ### 1. Infinite-Dimensional Krylov Space and Basis Kets -/

/-- Canonical infinite-dimensional Krylov Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$. -/
public abbrev KrylovSpaceInf : Type :=
  lp (fun _ : ℕ ↦ ℂ) 2

/-- The $n$-th Krylov basis ket $|\mathcal{O}_n\rangle$ in `KrylovSpaceInf`. -/
def ketInf (n : ℕ) : KrylovSpaceInf :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)

lemma ketInf_def (n : ℕ) : ketInf n = lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) := by
  unfold ketInf
  rfl

@[simp]
lemma ketInf_apply (n i : ℕ) : ketInf n i = if i = n then (1 : ℂ) else 0 := by
  rw [ketInf_def, lp.single_apply, Pi.single_apply]

theorem inner_ketInf (m n : ℕ) :
    ⟪ketInf m, ketInf n⟫_ℂ = if m = n then 1 else 0 := by
  rw [ketInf_def, ketInf_def, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

theorem orthonormal_ketInf : Orthonormal ℂ ketInf := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  exact inner_ketInf m n

theorem isNormalizedState_ketInf (n : ℕ) : QuantumInformation.IsNormalizedState (ketInf n) := by
  rw [QuantumInformation.isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), inner_ketInf,
    ite_eq_left rfl]

/-! ### 2. Unbounded Diagonal Operators (`complexityOpInf`, `tildeKInf`) -/

private def seqDiagDomain (Λ : ℕ → ℂ) : Submodule ℂ KrylovSpaceInf where
  carrier := {f : KrylovSpaceInf | Memℓp (fun i ↦ Λ i * f i) 2}
  zero_mem' := by
    change Memℓp (fun i ↦ Λ i * (0 : KrylovSpaceInf) i) 2
    have h0 : (fun i ↦ Λ i * (0 : KrylovSpaceInf) i) = ((0 : KrylovSpaceInf) : ℕ → ℂ) := by
      ext i
      simp
    rw [h0]
    exact lp.memℓp 0
  add_mem' {f g} hf hg := by
    change Memℓp (fun i ↦ Λ i * (f + g) i) 2
    change Memℓp (fun i ↦ Λ i * f i) 2 at hf
    change Memℓp (fun i ↦ Λ i * g i) 2 at hg
    have hadd : (fun i ↦ Λ i * (f + g) i) = (fun i ↦ Λ i * f i) + fun i ↦ Λ i * g i := by
      ext i
      simp [mul_add]
    rw [hadd]
    exact hf.add hg
  smul_mem' c {f} hf := by
    change Memℓp (fun i ↦ Λ i * (c • f) i) 2
    change Memℓp (fun i ↦ Λ i * f i) 2 at hf
    have hsmul : (fun i ↦ Λ i * (c • f) i) = fun i ↦ c • (Λ i * f i) := by
      ext i
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsmul]
    exact hf.const_smul c

private lemma mem_seqDiagDomain_iff (Λ : ℕ → ℂ) (f : KrylovSpaceInf) :
    f ∈ seqDiagDomain Λ ↔ Memℓp (fun i ↦ Λ i * f i) 2 :=
  Iff.rfl

private lemma mem_seqDiagDomain_iff_summable (Λ : ℕ → ℂ) (f : KrylovSpaceInf) :
    f ∈ seqDiagDomain Λ ↔ Summable (fun i ↦ ‖Λ i‖ ^ 2 * ‖f i‖ ^ 2) := by
  rw [mem_seqDiagDomain_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]

private def seqDiagOp (Λ : ℕ → ℂ) : KrylovSpaceInf →ₗ.[ℂ] KrylovSpaceInf where
  domain := seqDiagDomain Λ
  toFun :=
    { toFun := fun f ↦ ⟨fun i ↦ Λ i * (f : KrylovSpaceInf) i, f.2⟩
      map_add' := fun f g ↦ by
        ext i
        change Λ i * ((f : KrylovSpaceInf) i + (g : KrylovSpaceInf) i) =
          Λ i * (f : KrylovSpaceInf) i + Λ i * (g : KrylovSpaceInf) i
        rw [mul_add]
      map_smul' := fun c f ↦ by
        ext i
        change Λ i * (c * (f : KrylovSpaceInf) i) = c * (Λ i * (f : KrylovSpaceInf) i)
        ring }

private lemma seqDiagOp_domain (Λ : ℕ → ℂ) : (seqDiagOp Λ).domain = seqDiagDomain Λ :=
  rfl

private lemma seqDiagOp_apply (Λ : ℕ → ℂ) (f : (seqDiagOp Λ).domain) (i : ℕ) :
    seqDiagOp Λ f i = Λ i * (f : KrylovSpaceInf) i :=
  rfl

private lemma seqDiagOp_single_mem (Λ : ℕ → ℂ) (i : ℕ) (a : ℂ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 i a ∈ (seqDiagOp Λ).domain := by
  rw [seqDiagOp_domain, mem_seqDiagDomain_iff]
  have heq : (fun j ↦ Λ j * lp.single (E := fun _ : ℕ ↦ ℂ) 2 i a j) =
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (Λ i * a) : ℕ → ℂ) := by
    ext j
    by_cases h : j = i
    · subst h
      simp [lp.single_apply]
    · simp [lp.single_apply, h]
  rw [heq]
  exact lp.memℓp _

private lemma seqDiagOp_single (Λ : ℕ → ℂ) (i : ℕ) (a : ℂ) :
    seqDiagOp Λ ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 i a, seqDiagOp_single_mem Λ i a⟩ =
      Λ i • lp.single (E := fun _ : ℕ ↦ ℂ) 2 i a := by
  ext j
  rw [seqDiagOp_apply]
  by_cases h : j = i
  · subst h
    simp [lp.single_apply]
  · simp [lp.single_apply, h]

private lemma seqDiagOp_denseDomain (Λ : ℕ → ℂ) :
    Dense ((seqDiagOp Λ).domain : Set KrylovSpaceInf) := by
  intro f
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) f)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun i _ ↦ seqDiagOp_single_mem Λ i (f i)

private lemma seqDiagOp_isFormalAdjoint (Λ : ℕ → ℂ) :
    (seqDiagOp Λ).IsFormalAdjoint (seqDiagOp (star ∘ Λ)) := by
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [seqDiagOp_apply, seqDiagOp_apply, Function.comp_apply, RCLike.inner_apply,
    RCLike.inner_apply, map_mul, starRingEnd_apply]
  ring

private lemma seqDiagOp_adjoint (Λ : ℕ → ℂ) : (seqDiagOp Λ)† = seqDiagOp (star ∘ Λ) := by
  have hdense := seqDiagOp_denseDomain Λ
  refine le_antisymm ?_ ((seqDiagOp_isFormalAdjoint Λ).le_adjoint hdense)
  refine LinearPMap.le_of_eqLocus_ge fun g hg ↦ ?_
  set h : KrylovSpaceInf := (seqDiagOp Λ)† ⟨g, hg⟩
  have hcoord : ∀ i : ℕ, h i = star (Λ i) * g i := by
    intro i
    have hpair := LinearPMap.adjoint_isFormalAdjoint hdense ⟨g, hg⟩
      ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ), seqDiagOp_single_mem Λ i 1⟩
    rw [seqDiagOp_single Λ i 1, inner_smul_right, lp.inner_single_right,
      lp.inner_single_right, RCLike.inner_apply, RCLike.inner_apply, one_mul, one_mul] at hpair
    have hconj := congrArg (starRingEnd ℂ) hpair
    simp only [map_mul, starRingEnd_apply, star_star] at hconj
    exact hconj
  have hg_star : g ∈ (seqDiagOp (star ∘ Λ)).domain := by
    rw [seqDiagOp_domain, mem_seqDiagDomain_iff]
    have heq : (fun i ↦ (star ∘ Λ) i * g i) = (h : ℕ → ℂ) := funext fun i ↦ (hcoord i).symm
    rw [heq]
    exact lp.memℓp h
  refine ⟨hg, hg_star, ?_⟩
  ext i
  exact hcoord i

private lemma isSelfAdjoint_seqDiagOp_ofReal (Λ : ℕ → ℝ) :
    IsSelfAdjoint (seqDiagOp (fun i ↦ (Λ i : ℂ))) := by
  rw [LinearPMap.isSelfAdjoint_def, seqDiagOp_adjoint]
  congr 1
  ext i
  simp

/-- The Krylov complexity operator $\mathcal{K} = \sum_{n=0}^{\infty} n |\mathcal{O}_n\rangle
\langle \mathcal{O}_n|$ on `KrylovSpaceInf` (`KCbound.tex:317`). -/
def complexityOpInf : KrylovSpaceInf →ₗ.[ℂ] KrylovSpaceInf :=
  seqDiagOp (fun n : ℕ ↦ (n : ℂ))

private lemma complexityOpInf_eq : complexityOpInf = seqDiagOp (fun n : ℕ ↦ (n : ℂ)) :=
  rfl

theorem mem_complexityOpInf_domain_iff (ψ : KrylovSpaceInf) :
    ψ ∈ complexityOpInf.domain ↔ Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2) := by
  rw [complexityOpInf_eq, seqDiagOp_domain, mem_seqDiagDomain_iff_summable]
  simp only [Complex.norm_natCast]

@[simp]
lemma complexityOpInf_apply (ψ : complexityOpInf.domain) (n : ℕ) :
    complexityOpInf ψ n = (n : ℂ) * (ψ : KrylovSpaceInf) n := by
  unfold complexityOpInf
  rfl

lemma ketInf_mem_complexityOpInf_domain (n : ℕ) : ketInf n ∈ complexityOpInf.domain := by
  rw [complexityOpInf_eq, ketInf_def]
  exact seqDiagOp_single_mem (fun k : ℕ ↦ (k : ℂ)) n 1

theorem complexityOpInf_ketInf (n : ℕ) :
    complexityOpInf ⟨ketInf n, ketInf_mem_complexityOpInf_domain n⟩ = (n : ℂ) • ketInf n := by
  ext i
  simp only [complexityOpInf_apply, ketInf_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · simp

theorem isSelfAdjoint_complexityOpInf : IsSelfAdjoint complexityOpInf := by
  rw [complexityOpInf_eq,
    show (fun n : ℕ ↦ (n : ℂ)) = fun n : ℕ ↦ ((n : ℝ) : ℂ) from
      funext fun n ↦ (Complex.ofReal_natCast n).symm]
  exact isSelfAdjoint_seqDiagOp_ofReal (fun n : ℕ ↦ (n : ℝ))

theorem isFormalAdjoint_complexityOpInf : complexityOpInf.IsFormalAdjoint complexityOpInf :=
  isSelfAdjoint_complexityOpInf.isFormalAdjoint

theorem dense_complexityOpInf_domain : Dense (complexityOpInf.domain : Set KrylovSpaceInf) := by
  rw [complexityOpInf_eq]
  exact seqDiagOp_denseDomain _

/-- The commutator diagonal operator $\tilde{\mathcal{K}} = \sum_{n=0}^{\infty}
2(b_{n+1}^2 - b_n^2) |\mathcal{O}_n\rangle\langle \mathcal{O}_n|$ on `KrylovSpaceInf`. -/
def tildeKInf (b : ℕ → ℝ) : KrylovSpaceInf →ₗ.[ℂ] KrylovSpaceInf :=
  seqDiagOp (fun n : ℕ ↦ ((2 * (b (n + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ))

private lemma tildeKInf_eq (b : ℕ → ℝ) :
    tildeKInf b = seqDiagOp (fun n : ℕ ↦ ((2 * (b (n + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ)) :=
  rfl

theorem mem_tildeKInf_domain_iff (b : ℕ → ℝ) (ψ : KrylovSpaceInf) :
    ψ ∈ (tildeKInf b).domain ↔
      Memℓp (fun n : ℕ ↦ ((2 * (b (n + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) * ψ n) 2 := by
  rw [tildeKInf_eq, seqDiagOp_domain, mem_seqDiagDomain_iff]

theorem mem_tildeKInf_domain_iff_summable (b : ℕ → ℝ) (ψ : KrylovSpaceInf) :
    ψ ∈ (tildeKInf b).domain ↔
      Summable (fun n : ℕ ↦ (2 * (b (n + 1) ^ 2 - b n ^ 2)) ^ 2 * ‖ψ n‖ ^ 2) := by
  rw [tildeKInf_eq, seqDiagOp_domain, mem_seqDiagDomain_iff_summable]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

@[simp]
lemma tildeKInf_apply (b : ℕ → ℝ) (ψ : (tildeKInf b).domain) (n : ℕ) :
    tildeKInf b ψ n = ((2 * (b (n + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) * (ψ : KrylovSpaceInf) n := by
  unfold tildeKInf
  rfl

lemma ketInf_mem_tildeKInf_domain (b : ℕ → ℝ) (n : ℕ) : ketInf n ∈ (tildeKInf b).domain := by
  rw [tildeKInf_eq, ketInf_def]
  exact seqDiagOp_single_mem _ n 1

theorem tildeKInf_ketInf (b : ℕ → ℝ) (n : ℕ) :
    tildeKInf b ⟨ketInf n, ketInf_mem_tildeKInf_domain b n⟩ =
      ((2 * (b (n + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) • ketInf n := by
  ext i
  simp only [tildeKInf_apply, ketInf_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · simp

theorem isSelfAdjoint_tildeKInf (b : ℕ → ℝ) : IsSelfAdjoint (tildeKInf b) := by
  rw [tildeKInf_eq]
  exact isSelfAdjoint_seqDiagOp_ofReal (fun n ↦ 2 * (b (n + 1) ^ 2 - b n ^ 2))

theorem isFormalAdjoint_tildeKInf (b : ℕ → ℝ) : (tildeKInf b).IsFormalAdjoint (tildeKInf b) :=
  (isSelfAdjoint_tildeKInf b).isFormalAdjoint

theorem dense_tildeKInf_domain (b : ℕ → ℝ) : Dense ((tildeKInf b).domain : Set KrylovSpaceInf) := by
  rw [tildeKInf_eq]
  exact seqDiagOp_denseDomain _

/-! ### 3. Unbounded Ladder Operators and Liouvillian on `KrylovSpaceInf` -/

private lemma memℓp_raisingFun (b : ℕ → ℝ)
    (ψ : seqDiagDomain (fun n : ℕ ↦ (b (n + 1) : ℂ))) :
    Memℓp (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (b n : ℂ) * (ψ : KrylovSpaceInf) (n - 1)) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp, ← summable_nat_add_iff 1]
  have hmem := (mem_seqDiagDomain_iff (fun n : ℕ ↦ (b (n + 1) : ℂ)) (ψ : KrylovSpaceInf)).mp ψ.prop
  have hsum := (memℓp_gen_iff hp).mp hmem
  simpa using hsum

private lemma memℓp_loweringFun (b : ℕ → ℝ)
    (ψ : seqDiagDomain (fun n : ℕ ↦ (b n : ℂ))) :
    Memℓp (fun n : ℕ ↦ (b (n + 1) : ℂ) * (ψ : KrylovSpaceInf) (n + 1)) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem := (mem_seqDiagDomain_iff (fun n : ℕ ↦ (b n : ℂ)) (ψ : KrylovSpaceInf)).mp ψ.prop
  have hsum : Summable (fun n : ℕ ↦ ‖(b n : ℂ) * (ψ : KrylovSpaceInf) n‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_gen_iff hp).mp hmem
  rw [memℓp_gen_iff hp]
  exact (summable_nat_add_iff
    (f := fun n : ℕ ↦ ‖(b n : ℂ) * (ψ : KrylovSpaceInf) n‖ ^ (2 : ℝ≥0∞).toReal) 1).mpr hsum

/-- The Krylov raising operator $\mathcal{L}_+ |\mathcal{O}_n\rangle = b_{n+1}
|\mathcal{O}_{n+1}\rangle$ on `KrylovSpaceInf` (`KCbound.tex:501`). -/
def raisingOpInf (b : ℕ → ℝ) : KrylovSpaceInf →ₗ.[ℂ] KrylovSpaceInf where
  domain := seqDiagDomain (fun n : ℕ ↦ (b (n + 1) : ℂ))
  toFun :=
    { toFun := fun ψ ↦
        ⟨fun n : ℕ ↦ if n = 0 then 0 else (b n : ℂ) * (ψ : KrylovSpaceInf) (n - 1),
          memℓp_raisingFun b ψ⟩
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext n
        simp only [lp.coeFn_add, Pi.add_apply, Submodule.coe_add]
        split_ifs <;> ring
      map_smul' := fun c ψ ↦ by
        ext n
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, Submodule.coe_smul,
          smul_eq_mul]
        split_ifs <;> ring }

private lemma raisingOpInf_domain_eq (b : ℕ → ℝ) :
    (raisingOpInf b).domain = seqDiagDomain (fun n : ℕ ↦ (b (n + 1) : ℂ)) :=
  rfl

theorem mem_raisingOpInf_domain_iff (b : ℕ → ℝ) (ψ : KrylovSpaceInf) :
    ψ ∈ (raisingOpInf b).domain ↔ Summable (fun n : ℕ ↦ b (n + 1) ^ 2 * ‖ψ n‖ ^ 2) := by
  rw [raisingOpInf_domain_eq, mem_seqDiagDomain_iff_summable]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

@[simp]
lemma raisingOpInf_apply (b : ℕ → ℝ) (ψ : (raisingOpInf b).domain) (n : ℕ) :
    raisingOpInf b ψ n =
      if n = 0 then (0 : ℂ) else (b n : ℂ) * (ψ : KrylovSpaceInf) (n - 1) := by
  unfold raisingOpInf
  rfl

lemma ketInf_mem_raisingOpInf_domain (b : ℕ → ℝ) (n : ℕ) : ketInf n ∈ (raisingOpInf b).domain := by
  rw [raisingOpInf_domain_eq, ← seqDiagOp_domain, ketInf_def]
  exact seqDiagOp_single_mem (fun k : ℕ ↦ (b (k + 1) : ℂ)) n 1

theorem raisingOpInf_ketInf (b : ℕ → ℝ) (n : ℕ) :
    raisingOpInf b ⟨ketInf n, ketInf_mem_raisingOpInf_domain b n⟩ =
      (b (n + 1) : ℂ) • ketInf (n + 1) := by
  ext i
  simp only [raisingOpInf_apply, ketInf_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = 0
  · subst hi; simp
  · simp only [hi, ↓reduceIte]
    have hsub : i - 1 = n ↔ i = n + 1 := by omega
    simp only [hsub]
    split_ifs with h
    · subst h; simp
    · simp

/-- The Krylov lowering operator $\mathcal{L}_- |\mathcal{O}_n\rangle = b_n
|\mathcal{O}_{n-1}\rangle$ on `KrylovSpaceInf` (`KCbound.tex:502`). -/
def loweringOpInf (b : ℕ → ℝ) : KrylovSpaceInf →ₗ.[ℂ] KrylovSpaceInf where
  domain := seqDiagDomain (fun n : ℕ ↦ (b n : ℂ))
  toFun :=
    { toFun := fun ψ ↦
        ⟨fun n : ℕ ↦ (b (n + 1) : ℂ) * (ψ : KrylovSpaceInf) (n + 1),
          memℓp_loweringFun b ψ⟩
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext n
        simp only [lp.coeFn_add, Pi.add_apply, Submodule.coe_add]
        ring
      map_smul' := fun c ψ ↦ by
        ext n
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, Submodule.coe_smul,
          smul_eq_mul]
        ring }

private lemma loweringOpInf_domain_eq (b : ℕ → ℝ) :
    (loweringOpInf b).domain = seqDiagDomain (fun n : ℕ ↦ (b n : ℂ)) :=
  rfl

theorem mem_loweringOpInf_domain_iff (b : ℕ → ℝ) (ψ : KrylovSpaceInf) :
    ψ ∈ (loweringOpInf b).domain ↔ Summable (fun n : ℕ ↦ b n ^ 2 * ‖ψ n‖ ^ 2) := by
  rw [loweringOpInf_domain_eq, mem_seqDiagDomain_iff_summable]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

@[simp]
lemma loweringOpInf_apply (b : ℕ → ℝ) (ψ : (loweringOpInf b).domain) (n : ℕ) :
    loweringOpInf b ψ n = (b (n + 1) : ℂ) * (ψ : KrylovSpaceInf) (n + 1) := by
  unfold loweringOpInf
  rfl

lemma ketInf_mem_loweringOpInf_domain (b : ℕ → ℝ) (n : ℕ) :
    ketInf n ∈ (loweringOpInf b).domain := by
  rw [loweringOpInf_domain_eq, ← seqDiagOp_domain, ketInf_def]
  exact seqDiagOp_single_mem (fun k : ℕ ↦ (b k : ℂ)) n 1

theorem loweringOpInf_ketInf (b : ℕ → ℝ) (n : ℕ) :
    loweringOpInf b ⟨ketInf n, ketInf_mem_loweringOpInf_domain b n⟩ =
      if 0 < n then (b n : ℂ) • ketInf (n - 1) else 0 := by
  ext i
  simp only [loweringOpInf_apply, ketInf_apply]
  by_cases h0 : 0 < n
  · rw [ite_eq_left h0, lp.coeFn_smul, Pi.smul_apply, ketInf_apply, smul_eq_mul]
    by_cases hi : i + 1 = n
    · have hieq : i = n - 1 := by omega
      rw [ite_eq_left hi, ite_eq_left hieq, hi, mul_one]
    · have hine : i ≠ n - 1 := by omega
      rw [ite_eq_right hi, ite_eq_right hine, mul_zero, mul_zero]
  · rw [ite_eq_right h0, lp.coeFn_zero, Pi.zero_apply]
    have hn0 : n = 0 := by omega
    rw [hn0]
    simp

private lemma summable_inner_of_lp (f g : KrylovSpaceInf) :
    Summable (fun n : ℕ ↦ ⟪f n, g n⟫_ℂ) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hf : Summable (fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ)) := (memℓp_gen_iff hp).mp (lp.memℓp f)
  have hg : Summable (fun n : ℕ ↦ ‖g n‖ ^ (2 : ℝ)) := (memℓp_gen_iff hp).mp (lp.memℓp g)
  refine Summable.of_norm_bounded ((hf.add hg).div_const 2) fun n ↦ ?_
  rw [RCLike.inner_apply, Complex.norm_mul, Complex.norm_conj]
  have hf2 : ‖f n‖ ^ (2 : ℝ) = ‖f n‖ * ‖f n‖ := by norm_num [sq]
  have hg2 : ‖g n‖ ^ (2 : ℝ) = ‖g n‖ * ‖g n‖ := by norm_num [sq]
  rw [hf2, hg2]
  nlinarith [sq_nonneg (‖g n‖ - ‖f n‖)]

theorem isFormalAdjoint_raisingOpInf_loweringOpInf (b : ℕ → ℝ) :
    (raisingOpInf b).IsFormalAdjoint (loweringOpInf b) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable (fun n : ℕ ↦ ⟪raisingOpInf b x n, (y : KrylovSpaceInf) n⟫_ℂ) :=
    summable_inner_of_lp (raisingOpInf b x) (y : KrylovSpaceInf)
  rw [hsum.tsum_eq_zero_add]
  simp only [raisingOpInf_apply, ↓reduceIte, inner_zero_left, zero_add, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, Nat.add_sub_cancel]
  refine tsum_congr fun n ↦ ?_
  simp only [loweringOpInf_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem isFormalAdjoint_loweringOpInf_raisingOpInf (b : ℕ → ℝ) :
    (loweringOpInf b).IsFormalAdjoint (raisingOpInf b) :=
  (isFormalAdjoint_raisingOpInf_loweringOpInf b).symm

/-- The unbounded tridiagonal Liouvillian $\mathcal{L} = \mathcal{L}_+ + \mathcal{L}_-$ on
`KrylovSpaceInf`. -/
def liouvillianInf (b : ℕ → ℝ) : KrylovSpaceInf →ₗ.[ℂ] KrylovSpaceInf :=
  raisingOpInf b + loweringOpInf b

lemma liouvillianInf_def (b : ℕ → ℝ) :
    liouvillianInf b = raisingOpInf b + loweringOpInf b := by
  unfold liouvillianInf
  rfl

lemma liouvillianInf_domain (b : ℕ → ℝ) :
    (liouvillianInf b).domain = (raisingOpInf b).domain ⊓ (loweringOpInf b).domain := by
  rw [liouvillianInf_def, LinearPMap.add_domain]

theorem mem_liouvillianInf_domain_iff (b : ℕ → ℝ) (ψ : KrylovSpaceInf) :
    ψ ∈ (liouvillianInf b).domain ↔
      Summable (fun n : ℕ ↦ b (n + 1) ^ 2 * ‖ψ n‖ ^ 2) ∧
      Summable (fun n : ℕ ↦ b n ^ 2 * ‖ψ n‖ ^ 2) := by
  rw [liouvillianInf_domain, Submodule.mem_inf, mem_raisingOpInf_domain_iff,
    mem_loweringOpInf_domain_iff]

@[simp]
lemma liouvillianInf_apply (b : ℕ → ℝ) (ψ : (liouvillianInf b).domain) (n : ℕ) :
    liouvillianInf b ψ n =
      (if n = 0 then (0 : ℂ) else (b n : ℂ) * (ψ : KrylovSpaceInf) (n - 1)) +
      (b (n + 1) : ℂ) * (ψ : KrylovSpaceInf) (n + 1) := by
  have hmem : (ψ : KrylovSpaceInf) ∈ (raisingOpInf b).domain ⊓ (loweringOpInf b).domain := by
    simpa [liouvillianInf_domain] using ψ.prop
  have hadd := LinearPMap.add_apply (raisingOpInf b) (loweringOpInf b) ⟨(ψ : KrylovSpaceInf), hmem⟩
  change (liouvillianInf b ⟨(ψ : KrylovSpaceInf), ψ.prop⟩ : KrylovSpaceInf) n = _
  have hcast : (liouvillianInf b ⟨(ψ : KrylovSpaceInf), ψ.prop⟩ : KrylovSpaceInf) =
      (raisingOpInf b + loweringOpInf b) ⟨(ψ : KrylovSpaceInf), hmem⟩ := rfl
  rw [hcast, hadd, lp.coeFn_add, Pi.add_apply, raisingOpInf_apply, loweringOpInf_apply]

theorem isFormalAdjoint_liouvillianInf (b : ℕ → ℝ) :
    (liouvillianInf b).IsFormalAdjoint (liouvillianInf b) := by
  intro x y
  have hx : (x : KrylovSpaceInf) ∈ (raisingOpInf b).domain ⊓ (loweringOpInf b).domain := by
    simpa [liouvillianInf_domain] using x.prop
  have hy : (y : KrylovSpaceInf) ∈ (raisingOpInf b).domain ⊓ (loweringOpInf b).domain := by
    simpa [liouvillianInf_domain] using y.prop
  have hx' := Submodule.mem_inf.mp hx
  have hy' := Submodule.mem_inf.mp hy
  have hLx : liouvillianInf b x =
      raisingOpInf b ⟨(x : KrylovSpaceInf), hx'.1⟩ +
      loweringOpInf b ⟨(x : KrylovSpaceInf), hx'.2⟩ :=
    LinearPMap.add_apply (raisingOpInf b) (loweringOpInf b) ⟨(x : KrylovSpaceInf), hx⟩
  have hLy : liouvillianInf b y =
      raisingOpInf b ⟨(y : KrylovSpaceInf), hy'.1⟩ +
      loweringOpInf b ⟨(y : KrylovSpaceInf), hy'.2⟩ :=
    LinearPMap.add_apply (raisingOpInf b) (loweringOpInf b) ⟨(y : KrylovSpaceInf), hy⟩
  rw [hLx, hLy, inner_add_left, inner_add_right]
  rw [isFormalAdjoint_raisingOpInf_loweringOpInf b
    ⟨(x : KrylovSpaceInf), hx'.1⟩ ⟨(y : KrylovSpaceInf), hy'.2⟩]
  rw [isFormalAdjoint_loweringOpInf_raisingOpInf b
    ⟨(x : KrylovSpaceInf), hx'.2⟩ ⟨(y : KrylovSpaceInf), hy'.1⟩]
  rw [add_comm (⟪(x : KrylovSpaceInf), loweringOpInf b ⟨(y : KrylovSpaceInf), hy'.2⟩⟫_ℂ)]

/-- The anti-Hermitian conjugate operator $\mathcal{B} = \mathcal{L}_+ - \mathcal{L}_-$ on
`KrylovSpaceInf` (`KCbound.tex:500`). -/
def conjugateOpInf (b : ℕ → ℝ) : KrylovSpaceInf →ₗ.[ℂ] KrylovSpaceInf :=
  raisingOpInf b - loweringOpInf b

lemma conjugateOpInf_def (b : ℕ → ℝ) :
    conjugateOpInf b = raisingOpInf b - loweringOpInf b := by
  unfold conjugateOpInf
  rfl

lemma conjugateOpInf_domain (b : ℕ → ℝ) :
    (conjugateOpInf b).domain = (raisingOpInf b).domain ⊓ (loweringOpInf b).domain := by
  rw [conjugateOpInf_def, LinearPMap.sub_domain]

@[simp]
lemma conjugateOpInf_apply (b : ℕ → ℝ) (ψ : (conjugateOpInf b).domain) (n : ℕ) :
    conjugateOpInf b ψ n =
      (if n = 0 then (0 : ℂ) else (b n : ℂ) * (ψ : KrylovSpaceInf) (n - 1)) -
      (b (n + 1) : ℂ) * (ψ : KrylovSpaceInf) (n + 1) := by
  have hmem : (ψ : KrylovSpaceInf) ∈ (raisingOpInf b).domain ⊓ (loweringOpInf b).domain := by
    simpa [conjugateOpInf_domain] using ψ.prop
  have hsub := LinearPMap.sub_apply (raisingOpInf b) (loweringOpInf b) ⟨(ψ : KrylovSpaceInf), hmem⟩
  have hcast : (conjugateOpInf b ⟨(ψ : KrylovSpaceInf), ψ.prop⟩ : KrylovSpaceInf) =
      (raisingOpInf b - loweringOpInf b) ⟨(ψ : KrylovSpaceInf), hmem⟩ := rfl
  rw [hcast, hsub, lp.coeFn_sub, Pi.sub_apply, raisingOpInf_apply, loweringOpInf_apply]

theorem inner_conjugateOpInf_skew (b : ℕ → ℝ) (x y : (conjugateOpInf b).domain) :
    ⟪conjugateOpInf b x, (y : KrylovSpaceInf)⟫_ℂ =
      -⟪(x : KrylovSpaceInf), conjugateOpInf b y⟫_ℂ := by
  have hx : (x : KrylovSpaceInf) ∈ (raisingOpInf b).domain ⊓ (loweringOpInf b).domain := by
    simpa [conjugateOpInf_domain] using x.prop
  have hy : (y : KrylovSpaceInf) ∈ (raisingOpInf b).domain ⊓ (loweringOpInf b).domain := by
    simpa [conjugateOpInf_domain] using y.prop
  have hx' := Submodule.mem_inf.mp hx
  have hy' := Submodule.mem_inf.mp hy
  have hBx : conjugateOpInf b x =
      raisingOpInf b ⟨(x : KrylovSpaceInf), hx'.1⟩ -
      loweringOpInf b ⟨(x : KrylovSpaceInf), hx'.2⟩ :=
    LinearPMap.sub_apply (raisingOpInf b) (loweringOpInf b) ⟨(x : KrylovSpaceInf), hx⟩
  have hBy : conjugateOpInf b y =
      raisingOpInf b ⟨(y : KrylovSpaceInf), hy'.1⟩ -
      loweringOpInf b ⟨(y : KrylovSpaceInf), hy'.2⟩ :=
    LinearPMap.sub_apply (raisingOpInf b) (loweringOpInf b) ⟨(y : KrylovSpaceInf), hy⟩
  rw [hBx, hBy, inner_sub_left, inner_sub_right]
  rw [isFormalAdjoint_raisingOpInf_loweringOpInf b
    ⟨(x : KrylovSpaceInf), hx'.1⟩ ⟨(y : KrylovSpaceInf), hy'.2⟩]
  rw [isFormalAdjoint_loweringOpInf_raisingOpInf b
    ⟨(x : KrylovSpaceInf), hx'.2⟩ ⟨(y : KrylovSpaceInf), hy'.1⟩]
  ring

/-! ### 4. Infinite-Dimensional Krylov Trajectories (`IsKrylovTrajectoryInf`) -/

private lemma memℓp_stateOfAmp (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (hφ : Summable (fun n : ℕ ↦ φ n t ^ 2)) :
    Memℓp (fun n : ℕ ↦ Complex.I ^ n * (φ n t : ℂ)) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  convert hφ using 1
  ext n
  simp only [Complex.norm_mul, Complex.norm_pow, Complex.norm_I, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num [sq_abs]

/-- Construct the Krylov state $|\mathcal{O}(t)\rangle = \sum_{n=0}^{\infty} i^n \varphi_n(t)
|\mathcal{O}_n\rangle$ in `KrylovSpaceInf` from real square-summable amplitudes `φ n t`. -/
def stateOfAmpInf (φ : ℕ → ℝ → ℝ) (t : ℝ) (hφ : Summable (fun n : ℕ ↦ φ n t ^ 2)) :
    KrylovSpaceInf :=
  ⟨fun n : ℕ ↦ Complex.I ^ n * (φ n t : ℂ), memℓp_stateOfAmp φ t hφ⟩

@[simp]
lemma stateOfAmpInf_apply (φ : ℕ → ℝ → ℝ) (t : ℝ) (hφ : Summable (fun n : ℕ ↦ φ n t ^ 2))
    (n : ℕ) :
    stateOfAmpInf φ t hφ n = Complex.I ^ n * (φ n t : ℂ) := by
  unfold stateOfAmpInf
  rfl

theorem norm_stateOfAmpInf_eq_one (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (hφ : HasSum (fun n : ℕ ↦ φ n t ^ 2) 1) :
    ‖stateOfAmpInf φ t hφ.summable‖ = 1 := by
  have h2 : ‖stateOfAmpInf φ t hφ.summable‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
    rw [lp.norm_rpow_eq_tsum (by norm_num)]
    have hterm : (fun n : ℕ ↦ ‖stateOfAmpInf φ t hφ.summable n‖ ^ (2 : ℝ≥0∞).toReal) =
        fun n : ℕ ↦ φ n t ^ 2 := by
      ext n
      simp only [stateOfAmpInf_apply, Complex.norm_mul, Complex.norm_pow, Complex.norm_I, one_pow,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
      norm_num [sq_abs]
    rw [hterm, hφ.tsum_eq]
  have hsq : ‖stateOfAmpInf φ t hφ.summable‖ ^ 2 = 1 := by
    simpa using h2
  nlinarith [norm_nonneg (stateOfAmpInf φ t hφ.summable)]

theorem isNormalizedState_stateOfAmpInf (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (hφ : HasSum (fun n : ℕ ↦ φ n t ^ 2) 1) :
    QuantumInformation.IsNormalizedState (stateOfAmpInf φ t hφ.summable) := by
  rw [QuantumInformation.isNormalizedState_iff]
  exact norm_stateOfAmpInf_eq_one φ t hφ

/-- Krylov complexity $K(t) = \sum_{n=0}^{\infty} n |\varphi_n(t)|^2$ for real amplitudes
`φ : ℕ → ℝ → ℝ` (`KCbound.tex:314`). -/
def krylovComplexityInf (φ : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * φ n t ^ 2

lemma krylovComplexityInf_def (φ : ℕ → ℝ → ℝ) (t : ℝ) :
    krylovComplexityInf φ t = ∑' n : ℕ, (n : ℝ) * φ n t ^ 2 := by
  unfold krylovComplexityInf
  rfl

/-- An infinite-dimensional Krylov trajectory generated by Lanczos sequence `b : ℕ → ℝ`
and real amplitudes `φ : ℕ → ℝ → ℝ` (`KCbound.tex`, Methods §1), bundling initial conditions,
normalization, amplitude ODE, domain summability for $\mathcal{K}, \mathcal{L},
\mathcal{K}\mathcal{L}, \mathcal{L}\mathcal{K}$, and termwise complexity derivative. -/
structure IsKrylovTrajectoryInf (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) : Prop where
  init_zero : φ 0 0 = 1
  init_succ : ∀ n : ℕ, φ (n + 1) 0 = 0
  hasSum_sq_one : ∀ t : ℝ, HasSum (fun n : ℕ ↦ φ n t ^ 2) 1
  hasDerivAt_amp : ∀ (n : ℕ) (t : ℝ),
    HasDerivAt (φ n)
      ((if 0 < n then b n * φ (n - 1) t else 0) - b (n + 1) * φ (n + 1) t) t
  summable_K : ∀ t : ℝ, Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * φ n t ^ 2)
  summable_L : ∀ t : ℝ,
    Summable (fun n : ℕ ↦ b n ^ 2 * φ n t ^ 2) ∧
    Summable (fun n : ℕ ↦ b (n + 1) ^ 2 * φ n t ^ 2)
  summable_KL : ∀ t : ℝ,
    Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (b n * φ (n - 1) t) ^ 2) ∧
    Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (b (n + 1) * φ (n + 1) t) ^ 2)
  summable_LK : ∀ t : ℝ,
    Summable (fun n : ℕ ↦ b n ^ 2 * (n : ℝ) ^ 2 * φ n t ^ 2) ∧
    Summable (fun n : ℕ ↦ b (n + 1) ^ 2 * (n : ℝ) ^ 2 * φ n t ^ 2)
  hasDerivAt_K : ∀ t : ℝ,
    HasDerivAt (krylovComplexityInf φ) (∑' n : ℕ, (n : ℝ) * (2 * φ n t * deriv (φ n) t)) t

namespace IsKrylovTrajectoryInf

lemma summable_sq {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    Summable (fun n : ℕ ↦ φ n t ^ 2) :=
  (h.hasSum_sq_one t).summable

lemma stateOfAmpInf_mem_complexityOpInf {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    stateOfAmpInf φ t (h.summable_sq t) ∈ complexityOpInf.domain := by
  rw [mem_complexityOpInf_domain_iff]
  convert h.summable_K t using 1
  ext n
  simp only [stateOfAmpInf_apply, Complex.norm_mul, Complex.norm_pow, Complex.norm_I, one_pow,
    one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma stateOfAmpInf_mem_liouvillianInf {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    stateOfAmpInf φ t (h.summable_sq t) ∈ (liouvillianInf b).domain := by
  rw [mem_liouvillianInf_domain_iff]
  have hnorm : ∀ n : ℕ, ‖stateOfAmpInf φ t (h.summable_sq t) n‖ ^ 2 = φ n t ^ 2 := fun n ↦ by
    simp only [stateOfAmpInf_apply, Complex.norm_mul, Complex.norm_pow, Complex.norm_I, one_pow,
      one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  exact ⟨(h.summable_L t).2, (h.summable_L t).1⟩

lemma liouvillianInf_stateOfAmpInf_mem_complexityOpInf {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    (liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf) ∈ complexityOpInf.domain := by
  rw [mem_complexityOpInf_domain_iff]
  have h1 := (h.summable_KL t).1
  have h2 := (h.summable_KL t).2
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun n ↦ ?_) ((h1.add h2).mul_left 2)
  rw [liouvillianInf_apply, stateOfAmpInf_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, stateOfAmpInf_apply]
    have hnorm : ‖(b n : ℂ) * (Complex.I ^ (n - 1) * (φ (n - 1) t : ℂ)) +
        (b (n + 1) : ℂ) * (Complex.I ^ (n + 1) * (φ (n + 1) t : ℂ))‖ ^ 2 ≤
        2 * ((b n * φ (n - 1) t) ^ 2 + (b (n + 1) * φ (n + 1) t) ^ 2) := by
      have ha : ‖(b n : ℂ) * (Complex.I ^ (n - 1) * (φ (n - 1) t : ℂ))‖ =
          |b n * φ (n - 1) t| := by
        simp only [Complex.norm_mul, Complex.norm_pow, Complex.norm_I, one_pow, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hb : ‖(b (n + 1) : ℂ) * (Complex.I ^ (n + 1) * (φ (n + 1) t : ℂ))‖ =
          |b (n + 1) * φ (n + 1) t| := by
        simp only [Complex.norm_mul, Complex.norm_pow, Complex.norm_I, one_pow, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have htri := norm_add_le
        ((b n : ℂ) * (Complex.I ^ (n - 1) * (φ (n - 1) t : ℂ)))
        ((b (n + 1) : ℂ) * (Complex.I ^ (n + 1) * (φ (n + 1) t : ℂ)))
      rw [ha, hb] at htri
      have hsq : ‖(b n : ℂ) * (Complex.I ^ (n - 1) * (φ (n - 1) t : ℂ)) +
          (b (n + 1) : ℂ) * (Complex.I ^ (n + 1) * (φ (n + 1) t : ℂ))‖ ^ 2 ≤
          (|b n * φ (n - 1) t| + |b (n + 1) * φ (n + 1) t|) ^ 2 := by
        gcongr
      nlinarith [sq_abs (b n * φ (n - 1) t), sq_abs (b (n + 1) * φ (n + 1) t),
        sq_nonneg (|b n * φ (n - 1) t| - |b (n + 1) * φ (n + 1) t|)]
    have hmul := mul_le_mul_of_nonneg_left hnorm (sq_nonneg (n : ℝ))
    linarith

lemma complexityOpInf_stateOfAmpInf_mem_liouvillianInf {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    (complexityOpInf ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_complexityOpInf t⟩ : KrylovSpaceInf) ∈ (liouvillianInf b).domain := by
  rw [mem_liouvillianInf_domain_iff]
  have hnorm : ∀ n : ℕ,
      ‖(complexityOpInf ⟨stateOfAmpInf φ t (h.summable_sq t),
        h.stateOfAmpInf_mem_complexityOpInf t⟩ : KrylovSpaceInf) n‖ ^ 2 =
      (n : ℝ) ^ 2 * φ n t ^ 2 := fun n ↦ by
    simp only [complexityOpInf_apply, stateOfAmpInf_apply, Complex.norm_mul, Complex.norm_natCast,
      Complex.norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, sq_abs]
  simp_rw [hnorm, ← mul_assoc]
  exact ⟨(h.summable_LK t).2, (h.summable_LK t).1⟩

lemma summable_complexityInf {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    Summable (fun n : ℕ ↦ (n : ℝ) * φ n t ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))
    (fun n ↦ ?_) (h.summable_K t)
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

lemma summable_mul_deriv_complexityInf {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    Summable (fun n : ℕ ↦ (n : ℝ) * (φ n t * deriv (φ n) t)) := by
  have hdom := (h.summable_L t).1
  have hdom' : Summable (fun n : ℕ ↦ b (n + 1) ^ 2 * φ (n + 1) t ^ 2) :=
    (summable_nat_add_iff 1).mpr hdom
  have hprev : Summable (fun n : ℕ ↦ (if 0 < n then b n * φ (n - 1) t else 0) ^ 2) := by
    rw [← summable_nat_add_iff 1]
    simpa [mul_pow] using (h.summable_L t).2
  have hnext : Summable (fun n : ℕ ↦ (b (n + 1) * φ (n + 1) t) ^ 2) := by
    simpa [mul_pow] using hdom'
  have hderiv2 : Summable (fun n : ℕ ↦ deriv (φ n) t ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((hprev.add hnext).mul_left 2)
    rw [(h.hasDerivAt_amp n t).deriv]
    nlinarith [sq_nonneg ((if 0 < n then b n * φ (n - 1) t else 0) + b (n + 1) * φ (n + 1) t)]
  refine Summable.of_norm_bounded (((h.summable_K t).add hderiv2).div_const 2) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), ← mul_assoc]
  nlinarith [sq_nonneg ((n : ℝ) * |φ n t| - |deriv (φ n) t|),
    sq_abs (φ n t), sq_abs (deriv (φ n) t)]

end IsKrylovTrajectoryInf

end

end Papers.arxiv_2202_05006
