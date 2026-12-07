module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Nadeem, Sebastian A. Nugroho,
   Ahmad F. Taha, "Dynamic State Estimation of Nonlinear Differential Algebraic Equation Models
   of Power Networks", arXiv:2206.07623 (v1), https://arxiv.org/abs/2206.07623. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_07623.HInftyObserver
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Proportional-Integral Robust NDAE Observer for Unknown Control Inputs

Formalization of Section III-B (`arxiv_final.tex:500-552`) of `arXiv:2206.07623v1`:

1. Augmented PI-NDAE plant Eqs. `(26)`–`(27)` (`arxiv_final.tex:503-528`): augments the state
   `x : n → ℝ` with unknown control input deviations `Δu : n_u → ℝ` (`Δu̇ = 0`, i.e., `ψ = 0`),
   forming `ϱ = Sum.elim x Δu` and augmented matrices `piZ`, `piA`, `piF`, `piBu`, `piBq`,
   `piBw`, `piH`, `piC`, and `piLipschitzMatrix`.
2. Proportional-Integral NDAE observer Eq. `(28)` (`arxiv_final.tex:539-545`): uses proportional
   gain `L_P` on the state channels and integral gain `L_I` on the unknown-input channels
   (`piObserverGain L_P L_I`).
3. Augmented error dynamics Eq. `(30)` (`arxiv_final.tex:548`) and `H_∞` / `(P₂)` synthesis:
   reduces `H_∞` stability (`IsHInftyStable`) and exponential convergence of
   `(x - xHat, Δu - ΔuHat)` to `HInftyObserver.lean` via the state-reordering equivalence
   `piStatePerm : ((n_d ⊕ n_a) ⊕ n_u) ≃ ((n_d ⊕ n_u) ⊕ n_a)`.

## Main declarations

- `piZ`, `piA`, `piF`, `piNonlin`, `piBu`, `piBq`, `piBw`, `piH`, `piC`, `piLipschitzMatrix`,
  `piObserverGain`, `piObserverGain_split`: augmented PI descriptor matrices and gain splitting.
- `IsPINDAETrajectory`, `isPINDAETrajectory_iff_augmented`, `IsPIObserverTrajectory`,
  `isPIObserverTrajectory_iff_augmented`, `hasDerivAt_piObserverError`,
  `piObserverError_isNDAEErrorTrajectory`: plant, observer, and error trajectory equivalences.
- `piStatePerm`, `piDescriptorDecomposition`, `piZ_submatrix_piStatePerm_symm`,
  `piErrorTrajectory_to_reordered`, `theorem_pi_observer_isHInftyStable`,
  `theorem_pi_observer_zero_disturbance_exp_decay`, `theorem_pi_observer_trajectories`:
  PI observer `H_∞` stability and joint state/unknown-input convergence theorems.

## Source correspondence

Corresponds to Section III-B (`arxiv_final.tex:500-552`) of `arXiv:2206.07623v1`.
-/

public section

namespace Papers.arxiv_2206_07623

open Filter Matrix MeasureTheory Set
open scoped Topology

section AugmentedMatrices

/-- Augmented descriptor matrix `Z_ϱ = fromBlocks Z 0 0 1`. -/
def piZ {n : Type*} (Z : Matrix n n ℝ) (n_u : Type*) [DecidableEq n_u] :
    Matrix (n ⊕ n_u) (n ⊕ n_u) ℝ :=
  fromBlocks Z 0 0 (1 : Matrix n_u n_u ℝ)

/-- Definitional unfolding of `piZ`. -/
theorem piZ_def {n : Type*} (Z : Matrix n n ℝ) (n_u : Type*) [DecidableEq n_u] :
    piZ Z n_u = fromBlocks Z 0 0 (1 : Matrix n_u n_u ℝ) := by rfl

/-- Augmented linear state matrix `A_ϱ = fromBlocks A B_u 0 0` (`ψ = 0`). -/
def piA {n n_u : Type*} (A : Matrix n n ℝ) (B_u : Matrix n n_u ℝ) :
    Matrix (n ⊕ n_u) (n ⊕ n_u) ℝ :=
  fromBlocks A B_u 0 (0 : Matrix n_u n_u ℝ)

/-- Definitional unfolding of `piA`. -/
theorem piA_def {n n_u : Type*} (A : Matrix n n ℝ) (B_u : Matrix n n_u ℝ) :
    piA A B_u = fromBlocks A B_u 0 (0 : Matrix n_u n_u ℝ) := by rfl

/-- Augmented nonlinearity gain matrix `F_ϱ = fromRows F 0`. -/
def piF {n n_f : Type*} (F : Matrix n n_f ℝ) (n_u : Type*) :
    Matrix (n ⊕ n_u) n_f ℝ :=
  fromRows F 0

/-- Definitional unfolding of `piF`. -/
theorem piF_def {n n_f : Type*} (F : Matrix n n_f ℝ) (n_u : Type*) :
    piF F n_u = fromRows F 0 := by rfl

/-- Augmented nonlinearity evaluation `f_ϱ(ϱ) = f(x)` where `ϱ = [x; Δu]`. -/
def piNonlin {n n_f n_u : Type*} (f : (n → ℝ) → (n_f → ℝ)) (ϱ : n ⊕ n_u → ℝ) : n_f → ℝ :=
  f (ϱ ∘ Sum.inl)

/-- Augmented known control input matrix `B_{uϱ} = fromRows B_u 0`. -/
def piBu {n n_u : Type*} (B_u : Matrix n n_u ℝ) :
    Matrix (n ⊕ n_u) n_u ℝ :=
  fromRows B_u 0

/-- Augmented load/renewable input matrix `B_{qϱ} = fromRows B_q 0`. -/
def piBq {n n_q : Type*} (B_q : Matrix n n_q ℝ) (n_u : Type*) :
    Matrix (n ⊕ n_u) n_q ℝ :=
  fromRows B_q 0

/-- Augmented disturbance input matrix `B_{w,ϱ} = fromRows B_w 0`. -/
def piBw {n q : Type*} (B_w : Matrix n q ℝ) (n_u : Type*) :
    Matrix (n ⊕ n_u) q ℝ :=
  fromRows B_w 0

/-- Definitional unfolding of `piBw`. -/
theorem piBw_def {n q : Type*} (B_w : Matrix n q ℝ) (n_u : Type*) :
    piBw B_w n_u = fromRows B_w 0 := by rfl

/-- Augmented synchronous-speed vector `H_ϱ = Sum.elim H 0`. -/
def piH {n : Type*} (H : n → ℝ) (n_u : Type*) : n ⊕ n_u → ℝ :=
  Sum.elim H 0

/-- Augmented measurement matrix `C_ϱ = fromCols C 0`. -/
def piC {p n : Type*} (C : Matrix p n ℝ) (n_u : Type*) :
    Matrix p (n ⊕ n_u) ℝ :=
  fromCols C 0

/-- Definitional unfolding of `piC`. -/
theorem piC_def {p n : Type*} (C : Matrix p n ℝ) (n_u : Type*) :
    piC C n_u = fromCols C 0 := by rfl

/-- Augmented Lipschitz matrix `G_ϱ = fromCols G 0` (since `f_ϱ` depends only on `x`). -/
def piLipschitzMatrix {n_g n : Type*} (G : Matrix n_g n ℝ) (n_u : Type*) :
    Matrix n_g (n ⊕ n_u) ℝ :=
  fromCols G 0

/-- Definitional unfolding of `piLipschitzMatrix`. -/
theorem piLipschitzMatrix_def {n_g n : Type*} (G : Matrix n_g n ℝ) (n_u : Type*) :
    piLipschitzMatrix G n_u = fromCols G 0 := by rfl

/-- Proportional-Integral observer gain `L_ϱ = fromRows L_P L_I`. -/
def piObserverGain {n p n_u : Type*} (L_P : Matrix n p ℝ) (L_I : Matrix n_u p ℝ) :
    Matrix (n ⊕ n_u) p ℝ :=
  fromRows L_P L_I

/-- Definitional unfolding of `piObserverGain`. -/
theorem piObserverGain_def {n p n_u : Type*} (L_P : Matrix n p ℝ) (L_I : Matrix n_u p ℝ) :
    piObserverGain L_P L_I = fromRows L_P L_I := by rfl

/-- Every augmented observer gain matrix `L_ϱ : Matrix (n ⊕ n_u) p ℝ` splits uniquely into its
proportional block `L_P = L_ϱ.submatrix Sum.inl id` and integral block
`L_I = L_ϱ.submatrix Sum.inr id`. -/
theorem piObserverGain_split {n p n_u : Type*} (L_ϱ : Matrix (n ⊕ n_u) p ℝ) :
    L_ϱ = piObserverGain (L_ϱ.submatrix Sum.inl id) (L_ϱ.submatrix Sum.inr id) := by
  ext (i | k) j <;> rfl

end AugmentedMatrices

section PITrajectories

private noncomputable def inlCLM (n n_u : Type*) [Fintype n] :
    (n → ℝ) →L[ℝ] (n ⊕ n_u → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Sum.elim v (0 : n_u → ℝ)
      map_add' := fun u v ↦ by ext (i | j) <;> simp
      map_smul' := fun c v ↦ by ext (i | j) <;> simp }

private noncomputable def inrCLM (n n_u : Type*) [Fintype n_u] :
    (n_u → ℝ) →L[ℝ] (n ⊕ n_u → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ Sum.elim (0 : n → ℝ) u
      map_add' := fun u v ↦ by ext (i | j) <;> simp
      map_smul' := fun c u ↦ by ext (i | j) <;> simp }

private noncomputable def fstCLM (n n_u : Type*) [Fintype n] [Fintype n_u] :
    (n ⊕ n_u → ℝ) →L[ℝ] (n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ϱ ↦ ϱ ∘ Sum.inl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def sndCLM (n n_u : Type*) [Fintype n] [Fintype n_u] :
    (n ⊕ n_u → ℝ) →L[ℝ] (n_u → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ϱ ↦ ϱ ∘ Sum.inr
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- NDAE plant trajectory with unknown control input deviations `Δu(t)` (`Δu̇ = 0`). -/
def IsPINDAETrajectory {n n_f p n_u n_q q : Type*} [Fintype n] [Fintype n_f] [Fintype n_u]
    [Fintype n_q] [Fintype q] (Z A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (f : (n → ℝ) → (n_f → ℝ)) (C : Matrix p n ℝ) (B_u : Matrix n n_u ℝ)
    (B_q : Matrix n n_q ℝ) (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ) (H : n → ℝ) (ω₀ : ℝ)
    (uBar : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ) (w : ℝ → q → ℝ)
    (Δu : ℝ → n_u → ℝ) (x : ℝ → n → ℝ) (y : ℝ → p → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivAt (fun s ↦ Z *ᵥ x s)
      (A *ᵥ x t + F *ᵥ f (x t) + B_u *ᵥ Δu t + B_u *ᵥ uBar t + B_q *ᵥ qBar t +
        ω₀ • H + B_w *ᵥ w t) t ∧
    HasDerivAt Δu 0 t ∧
    y t = C *ᵥ x t + D_w *ᵥ w t

/-- Proportional-Integral NDAE observer trajectory with proportional gain `L_P` and integral gain
`L_I`. -/
def IsPIObserverTrajectory {n n_f p n_u n_q : Type*} [Fintype n] [Fintype n_f] [Fintype p]
    [Fintype n_u] [Fintype n_q] (Z A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (f : (n → ℝ) → (n_f → ℝ)) (C : Matrix p n ℝ) (L_P : Matrix n p ℝ) (L_I : Matrix n_u p ℝ)
    (B_u : Matrix n n_u ℝ) (B_q : Matrix n n_q ℝ) (H : n → ℝ) (ω₀ : ℝ)
    (uBar : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ) (y : ℝ → p → ℝ)
    (ΔuHat : ℝ → n_u → ℝ) (xHat : ℝ → n → ℝ) (yHat : ℝ → p → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivAt (fun s ↦ Z *ᵥ xHat s)
      (A *ᵥ xHat t + F *ᵥ f (xHat t) + B_u *ᵥ ΔuHat t + B_u *ᵥ uBar t +
        L_P *ᵥ (y t - yHat t) + B_q *ᵥ qBar t + ω₀ • H) t ∧
    HasDerivAt ΔuHat (L_I *ᵥ (y t - yHat t)) t ∧
    yHat t = C *ᵥ xHat t

/-- Definitional unfolding of `IsPINDAETrajectory`. -/
theorem isPINDAETrajectory_def {n n_f p n_u n_q q : Type*} [Fintype n] [Fintype n_f] [Fintype n_u]
    [Fintype n_q] [Fintype q] (Z A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (f : (n → ℝ) → (n_f → ℝ)) (C : Matrix p n ℝ) (B_u : Matrix n n_u ℝ)
    (B_q : Matrix n n_q ℝ) (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ) (H : n → ℝ) (ω₀ : ℝ)
    (uBar : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ) (w : ℝ → q → ℝ)
    (Δu : ℝ → n_u → ℝ) (x : ℝ → n → ℝ) (y : ℝ → p → ℝ) :
    IsPINDAETrajectory Z A F f C B_u B_q B_w D_w H ω₀ uBar qBar w Δu x y ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ Z *ᵥ x s)
          (A *ᵥ x t + F *ᵥ f (x t) + B_u *ᵥ Δu t + B_u *ᵥ uBar t + B_q *ᵥ qBar t +
            ω₀ • H + B_w *ᵥ w t) t ∧
        HasDerivAt Δu 0 t ∧
        y t = C *ᵥ x t + D_w *ᵥ w t := by
  rfl

/-- Definitional unfolding of `IsPIObserverTrajectory`. -/
theorem isPIObserverTrajectory_def {n n_f p n_u n_q : Type*} [Fintype n] [Fintype n_f]
    [Fintype p] [Fintype n_u] [Fintype n_q] (Z A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (f : (n → ℝ) → (n_f → ℝ)) (C : Matrix p n ℝ) (L_P : Matrix n p ℝ) (L_I : Matrix n_u p ℝ)
    (B_u : Matrix n n_u ℝ) (B_q : Matrix n n_q ℝ) (H : n → ℝ) (ω₀ : ℝ)
    (uBar : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ) (y : ℝ → p → ℝ)
    (ΔuHat : ℝ → n_u → ℝ) (xHat : ℝ → n → ℝ) (yHat : ℝ → p → ℝ) :
    IsPIObserverTrajectory Z A F f C L_P L_I B_u B_q H ω₀ uBar qBar y ΔuHat xHat yHat ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ Z *ᵥ xHat s)
          (A *ᵥ xHat t + F *ᵥ f (xHat t) + B_u *ᵥ ΔuHat t + B_u *ᵥ uBar t +
            L_P *ᵥ (y t - yHat t) + B_q *ᵥ qBar t + ω₀ • H) t ∧
        HasDerivAt ΔuHat (L_I *ᵥ (y t - yHat t)) t ∧
        yHat t = C *ᵥ xHat t := by
  rfl

/-- Equivalence between `IsPINDAETrajectory` and `IsNDAETrajectory` for the augmented PI system. -/
theorem isPINDAETrajectory_iff_augmented {n n_f p n_u n_q q : Type*} [Fintype n] [Fintype n_f]
    [Fintype n_u] [Fintype n_q] [Fintype q] [DecidableEq n_u]
    {Z A : Matrix n n ℝ} {F : Matrix n n_f ℝ}
    {f : (n → ℝ) → (n_f → ℝ)} {C : Matrix p n ℝ} {B_u : Matrix n n_u ℝ}
    {B_q : Matrix n n_q ℝ} {B_w : Matrix n q ℝ} {D_w : Matrix p q ℝ} {H : n → ℝ} {ω₀ : ℝ}
    {uBar : ℝ → n_u → ℝ} {qBar : ℝ → n_q → ℝ} {w : ℝ → q → ℝ}
    {Δu : ℝ → n_u → ℝ} {x : ℝ → n → ℝ} {y : ℝ → p → ℝ} :
    IsPINDAETrajectory Z A F f C B_u B_q B_w D_w H ω₀ uBar qBar w Δu x y ↔
      IsNDAETrajectory (piZ Z n_u) (piA A B_u) (piF F n_u) (piNonlin f) (piC C n_u)
        (piBu B_u) (piBq B_q n_u) (piBw B_w n_u) D_w (piH H n_u) ω₀ uBar qBar w
        (fun t ↦ Sum.elim (x t) (Δu t)) y := by
  have hz_eq : ∀ s : ℝ, piZ Z n_u *ᵥ Sum.elim (x s) (Δu s) =
      inlCLM n n_u (Z *ᵥ x s) + inrCLM n n_u (Δu s) := by
    intro s
    ext (i | j) <;> simp [piZ, fromBlocks_mulVec, inlCLM, inrCLM]
  have hrhs_eq : ∀ t : ℝ,
      piA A B_u *ᵥ Sum.elim (x t) (Δu t) + piF F n_u *ᵥ piNonlin f (Sum.elim (x t) (Δu t)) +
        piBu B_u *ᵥ uBar t + piBq B_q n_u *ᵥ qBar t + ω₀ • piH H n_u +
        piBw B_w n_u *ᵥ w t =
      Sum.elim
        (A *ᵥ x t + F *ᵥ f (x t) + B_u *ᵥ Δu t + B_u *ᵥ uBar t + B_q *ᵥ qBar t +
          ω₀ • H + B_w *ᵥ w t)
        (0 : n_u → ℝ) := by
    intro t
    ext (i | j)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, piA, piF, piNonlin, piBu, piBq, piH,
        piBw, fromBlocks_mulVec, fromRows_mulVec, Matrix.zero_mulVec, Sum.elim_inl, Sum.elim_inr,
        Function.comp_def]
      ring
    · simp [piA, piF, piBu, piBq, piH, piBw, fromBlocks_mulVec, fromRows_mulVec]
  have hy_eq : ∀ t : ℝ, piC C n_u *ᵥ Sum.elim (x t) (Δu t) + D_w *ᵥ w t =
      C *ᵥ x t + D_w *ᵥ w t := by
    intro t
    ext j
    simp [piC, fromCols, mulVec, dotProduct]
  rw [isNDAETrajectory_def]
  constructor
  · intro h t ht
    obtain ⟨hdx, hdu, hy⟩ := h t ht
    refine ⟨?_, by rw [hy_eq]; exact hy⟩
    have h1 := (inlCLM n n_u).hasFDerivAt.comp_hasDerivAt t hdx
    have h2 := (inrCLM n n_u).hasFDerivAt.comp_hasDerivAt t hdu
    have hsum := HasDerivAt.add h1 h2
    have hfn : ((⇑(inlCLM n n_u) ∘ fun s ↦ Z *ᵥ x s) + (⇑(inrCLM n n_u) ∘ Δu)) =
        fun s ↦ piZ Z n_u *ᵥ Sum.elim (x s) (Δu s) := funext fun s ↦ (hz_eq s).symm
    rw [hfn] at hsum
    refine hsum.congr_deriv ?_
    rw [hrhs_eq]
    ext (i | j) <;> simp [inlCLM, inrCLM]
  · intro h t ht
    obtain ⟨hd, hy⟩ := h t ht
    rw [hrhs_eq] at hd
    have h1 := (fstCLM n n_u).hasFDerivAt.comp_hasDerivAt t hd
    have h2 := (sndCLM n n_u).hasFDerivAt.comp_hasDerivAt t hd
    have hfn1 : (⇑(fstCLM n n_u) ∘ fun s ↦ piZ Z n_u *ᵥ Sum.elim (x s) (Δu s)) =
        fun s ↦ Z *ᵥ x s := funext fun s ↦ by
      dsimp only [Function.comp_apply]; rw [hz_eq]; ext i; simp [fstCLM, inlCLM, inrCLM]
    have hfn2 : (⇑(sndCLM n n_u) ∘ fun s ↦ piZ Z n_u *ᵥ Sum.elim (x s) (Δu s)) = Δu :=
      funext fun s ↦ by
        dsimp only [Function.comp_apply]; rw [hz_eq]; ext j; simp [sndCLM, inlCLM, inrCLM]
    rw [hfn1] at h1
    rw [hfn2] at h2
    refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_, by rw [← hy_eq]; exact hy⟩
    · ext i; simp [fstCLM]
    · ext j; simp [sndCLM]

/-- Equivalence between `IsPIObserverTrajectory` and `IsNDAEObserverTrajectory` for the augmented
PI observer. -/
theorem isPIObserverTrajectory_iff_augmented {n n_f p n_u n_q : Type*} [Fintype n] [Fintype n_f]
    [Fintype p] [Fintype n_u] [Fintype n_q] [DecidableEq n_u]
    {Z A : Matrix n n ℝ} {F : Matrix n n_f ℝ}
    {f : (n → ℝ) → (n_f → ℝ)} {C : Matrix p n ℝ} {L_P : Matrix n p ℝ} {L_I : Matrix n_u p ℝ}
    {B_u : Matrix n n_u ℝ} {B_q : Matrix n n_q ℝ} {H : n → ℝ} {ω₀ : ℝ}
    {uBar : ℝ → n_u → ℝ} {qBar : ℝ → n_q → ℝ} {y : ℝ → p → ℝ}
    {ΔuHat : ℝ → n_u → ℝ} {xHat : ℝ → n → ℝ} {yHat : ℝ → p → ℝ} :
    IsPIObserverTrajectory Z A F f C L_P L_I B_u B_q H ω₀ uBar qBar y ΔuHat xHat yHat ↔
      IsNDAEObserverTrajectory (piZ Z n_u) (piA A B_u) (piF F n_u) (piNonlin f) (piC C n_u)
        (piObserverGain L_P L_I) (piBu B_u) (piBq B_q n_u) (piH H n_u) ω₀ uBar qBar y
        (fun t ↦ Sum.elim (xHat t) (ΔuHat t)) yHat := by
  have hz_eq : ∀ s : ℝ, piZ Z n_u *ᵥ Sum.elim (xHat s) (ΔuHat s) =
      inlCLM n n_u (Z *ᵥ xHat s) + inrCLM n n_u (ΔuHat s) := by
    intro s
    ext (i | j) <;> simp [piZ, fromBlocks_mulVec, inlCLM, inrCLM]
  have hrhs_eq : ∀ t : ℝ,
      piA A B_u *ᵥ Sum.elim (xHat t) (ΔuHat t) +
        piF F n_u *ᵥ piNonlin f (Sum.elim (xHat t) (ΔuHat t)) +
        piObserverGain L_P L_I *ᵥ (y t - yHat t) +
        piBu B_u *ᵥ uBar t + piBq B_q n_u *ᵥ qBar t + ω₀ • piH H n_u =
      Sum.elim
        (A *ᵥ xHat t + F *ᵥ f (xHat t) + B_u *ᵥ ΔuHat t + B_u *ᵥ uBar t +
          L_P *ᵥ (y t - yHat t) + B_q *ᵥ qBar t + ω₀ • H)
        (L_I *ᵥ (y t - yHat t)) := by
    intro t
    ext (i | j)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, piA, piF, piNonlin, piObserverGain,
        piBu, piBq, piH, fromBlocks_mulVec, fromRows_mulVec, Matrix.zero_mulVec, Sum.elim_inl,
        Sum.elim_inr, Function.comp_def]
      ring
    · simp [piA, piF, piObserverGain, piBu, piBq, piH, fromBlocks_mulVec, fromRows_mulVec]
  have hy_eq : ∀ t : ℝ, piC C n_u *ᵥ Sum.elim (xHat t) (ΔuHat t) = C *ᵥ xHat t := by
    intro t
    ext j
    simp [piC, fromCols, mulVec, dotProduct]
  rw [isNDAEObserverTrajectory_def]
  constructor
  · intro h t ht
    obtain ⟨hdx, hdu, hy⟩ := h t ht
    refine ⟨?_, by rw [hy_eq]; exact hy⟩
    have h1 := (inlCLM n n_u).hasFDerivAt.comp_hasDerivAt t hdx
    have h2 := (inrCLM n n_u).hasFDerivAt.comp_hasDerivAt t hdu
    have hsum := HasDerivAt.add h1 h2
    have hfn : ((⇑(inlCLM n n_u) ∘ fun s ↦ Z *ᵥ xHat s) + (⇑(inrCLM n n_u) ∘ ΔuHat)) =
        fun s ↦ piZ Z n_u *ᵥ Sum.elim (xHat s) (ΔuHat s) := funext fun s ↦ (hz_eq s).symm
    rw [hfn] at hsum
    refine hsum.congr_deriv ?_
    rw [hrhs_eq]
    ext (i | j) <;> simp [inlCLM, inrCLM]
  · intro h t ht
    obtain ⟨hd, hy⟩ := h t ht
    rw [hrhs_eq] at hd
    have h1 := (fstCLM n n_u).hasFDerivAt.comp_hasDerivAt t hd
    have h2 := (sndCLM n n_u).hasFDerivAt.comp_hasDerivAt t hd
    have hfn1 : (⇑(fstCLM n n_u) ∘ fun s ↦ piZ Z n_u *ᵥ Sum.elim (xHat s) (ΔuHat s)) =
        fun s ↦ Z *ᵥ xHat s := funext fun s ↦ by
      dsimp only [Function.comp_apply]; rw [hz_eq]; ext i; simp [fstCLM, inlCLM, inrCLM]
    have hfn2 : (⇑(sndCLM n n_u) ∘ fun s ↦ piZ Z n_u *ᵥ Sum.elim (xHat s) (ΔuHat s)) = ΔuHat :=
      funext fun s ↦ by
        dsimp only [Function.comp_apply]; rw [hz_eq]; ext j; simp [sndCLM, inlCLM, inrCLM]
    rw [hfn1] at h1
    rw [hfn2] at h2
    refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_, by rw [← hy_eq]; exact hy⟩
    · ext i; simp [fstCLM]
    · ext j; simp [sndCLM]

/-- Derivation of the augmented PI estimation error dynamics:
`Z_ϱ * d(e_ϱ)/dt = (A_ϱ - L_ϱ C_ϱ) e_ϱ + F_ϱ Δf + (B_{w,ϱ} - L_ϱ D_w) w`. -/
theorem hasDerivAt_piObserverError {n n_f p n_u n_q q : Type*} [Fintype n] [Fintype n_f]
    [Fintype p] [Fintype n_u] [Fintype n_q] [Fintype q] [DecidableEq n_u]
    {Z A : Matrix n n ℝ} {F : Matrix n n_f ℝ}
    {f : (n → ℝ) → (n_f → ℝ)} {C : Matrix p n ℝ} {L_P : Matrix n p ℝ} {L_I : Matrix n_u p ℝ}
    {B_u : Matrix n n_u ℝ} {B_q : Matrix n n_q ℝ} {B_w : Matrix n q ℝ} {D_w : Matrix p q ℝ}
    {H : n → ℝ} {ω₀ : ℝ} {uBar : ℝ → n_u → ℝ} {qBar : ℝ → n_q → ℝ} {w : ℝ → q → ℝ}
    {Δu ΔuHat : ℝ → n_u → ℝ} {x xHat : ℝ → n → ℝ} {y yHat : ℝ → p → ℝ}
    (hx : IsPINDAETrajectory Z A F f C B_u B_q B_w D_w H ω₀ uBar qBar w Δu x y)
    (hxHat : IsPIObserverTrajectory Z A F f C L_P L_I B_u B_q H ω₀ uBar qBar y ΔuHat xHat yHat) :
    ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s ↦ piZ Z n_u *ᵥ Sum.elim (x s - xHat s) (Δu s - ΔuHat s))
        ((piA A B_u - piObserverGain L_P L_I * piC C n_u) *ᵥ
            Sum.elim (x t - xHat t) (Δu t - ΔuHat t) +
          piF F n_u *ᵥ (f (x t) - f (xHat t)) +
          (piBw B_w n_u - piObserverGain L_P L_I * D_w) *ᵥ w t) t := by
  have haug := hasDerivAt_ndaeError
    (isPINDAETrajectory_iff_augmented.mp hx)
    (isPIObserverTrajectory_iff_augmented.mp hxHat)
  intro t ht
  have hsub : ∀ s : ℝ,
      Sum.elim (x s) (Δu s) - Sum.elim (xHat s) (ΔuHat s) =
      Sum.elim (x s - xHat s) (Δu s - ΔuHat s) := by
    intro s; ext (i | j) <;> simp
  simpa only [hsub, piNonlin, Function.comp_def, Sum.elim_inl] using haug t ht

/-- Lipschitz-bounded plant and PI observer trajectories yield an augmented
`IsNDAEErrorTrajectory`. -/
theorem piObserverError_isNDAEErrorTrajectory {n n_f p n_u n_q q n_g : Type*} [Fintype n]
    [Fintype n_f] [Fintype p] [Fintype n_u] [Fintype n_q] [Fintype q] [Fintype n_g]
    [DecidableEq n_u]
    {Z A : Matrix n n ℝ} {F : Matrix n n_f ℝ}
    {f : (n → ℝ) → (n_f → ℝ)} {C : Matrix p n ℝ} {L_P : Matrix n p ℝ} {L_I : Matrix n_u p ℝ}
    {B_u : Matrix n n_u ℝ} {B_q : Matrix n n_q ℝ} {B_w : Matrix n q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g n ℝ} {H : n → ℝ} {ω₀ : ℝ}
    {uBar : ℝ → n_u → ℝ} {qBar : ℝ → n_q → ℝ} {w : ℝ → q → ℝ}
    {Δu ΔuHat : ℝ → n_u → ℝ} {x xHat : ℝ → n → ℝ} {y yHat : ℝ → p → ℝ}
    (hx : IsPINDAETrajectory Z A F f C B_u B_q B_w D_w H ω₀ uBar qBar w Δu x y)
    (hxHat : IsPIObserverTrajectory Z A F f C L_P L_I B_u B_q H ω₀ uBar qBar y ΔuHat xHat yHat)
    (hLip : ∀ t : ℝ, 0 ≤ t →
      euclideanNorm (f (x t) - f (xHat t)) ≤ euclideanNorm (G *ᵥ (x t - xHat t))) :
    IsNDAEErrorTrajectory (piZ Z n_u) (piA A B_u) (piF F n_u) (piC C n_u)
      (piBw B_w n_u) D_w (piLipschitzMatrix G n_u) (piObserverGain L_P L_I)
      (fun t ↦ Sum.elim (x t - xHat t) (Δu t - ΔuHat t))
      (fun t ↦ f (x t) - f (xHat t)) w := by
  rw [isNDAEErrorTrajectory_def]
  intro t ht
  refine ⟨hasDerivAt_piObserverError hx hxHat t ht, ?_⟩
  have hG : piLipschitzMatrix G n_u *ᵥ Sum.elim (x t - xHat t) (Δu t - ΔuHat t) =
      G *ᵥ (x t - xHat t) := by
    ext j
    simp [piLipschitzMatrix, fromCols, mulVec, dotProduct]
  rw [hG]
  exact hLip t ht

end PITrajectories

section DescriptorPermutationReduction

/-- State-reordering equivalence `((n_d ⊕ n_a) ⊕ n_u) ≃ ((n_d ⊕ n_u) ⊕ n_a)` grouping the
differential state `n_d` and integral state `n_u` together before the algebraic state `n_a`. -/
@[expose] def piStatePerm (n_d n_a n_u : Type*) : ((n_d ⊕ n_a) ⊕ n_u) ≃ ((n_d ⊕ n_u) ⊕ n_a) :=
  (Equiv.sumAssoc n_d n_a n_u).trans
    ((Equiv.refl n_d).sumCongr (Equiv.sumComm n_a n_u) |>.trans
      (Equiv.sumAssoc n_d n_u n_a).symm)

@[simp]
theorem piStatePerm_inl_inl (n_d n_a n_u : Type*) (i : n_d) :
    piStatePerm n_d n_a n_u (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i) := rfl

@[simp]
theorem piStatePerm_inl_inr (n_d n_a n_u : Type*) (j : n_a) :
    piStatePerm n_d n_a n_u (Sum.inl (Sum.inr j)) = Sum.inr j := rfl

@[simp]
theorem piStatePerm_inr (n_d n_a n_u : Type*) (k : n_u) :
    piStatePerm n_d n_a n_u (Sum.inr k) = Sum.inl (Sum.inr k) := rfl

@[simp]
theorem piStatePerm_symm_inl_inl (n_d n_a n_u : Type*) (i : n_d) :
    (piStatePerm n_d n_a n_u).symm (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i) := rfl

@[simp]
theorem piStatePerm_symm_inl_inr (n_d n_a n_u : Type*) (k : n_u) :
    (piStatePerm n_d n_a n_u).symm (Sum.inl (Sum.inr k)) = Sum.inr k := rfl

@[simp]
theorem piStatePerm_symm_inr (n_d n_a n_u : Type*) (j : n_a) :
    (piStatePerm n_d n_a n_u).symm (Sum.inr j) = Sum.inl (Sum.inr j) := rfl

private noncomputable def permCLM {α β : Type*} [Fintype α] (e : β ≃ α) :
    (α → ℝ) →L[ℝ] (β → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v ∘ e
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma permCLM_apply {α β : Type*} [Fintype α] (e : β ≃ α) (v : α → ℝ) :
    permCLM e v = v ∘ e := rfl

/-- Canonical `DescriptorDecomposition` for the PI-augmented descriptor matrix after
reordering via `piStatePerm`. -/
noncomputable def piDescriptorDecomposition (n_d n_a n_u : Type*) [Fintype n_d] [Fintype n_a]
    [Fintype n_u] [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_u] :
    DescriptorDecomposition (n_d ⊕ n_u) n_a :=
  canonicalDescriptorDecomposition (n_d ⊕ n_u) n_a

@[simp]
theorem piDescriptorDecomposition_Z (n_d n_a n_u : Type*) [Fintype n_d] [Fintype n_a]
    [Fintype n_u] [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_u] :
    (piDescriptorDecomposition n_d n_a n_u).Z =
      fromBlocks (1 : Matrix (n_d ⊕ n_u) (n_d ⊕ n_u) ℝ) 0 0 (0 : Matrix n_a n_a ℝ) := by
  rw [piDescriptorDecomposition, canonicalDescriptorDecomposition_Z]

@[simp]
theorem piDescriptorDecomposition_M (n_d n_a n_u : Type*) [Fintype n_d] [Fintype n_a]
    [Fintype n_u] [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_u] :
    (piDescriptorDecomposition n_d n_a n_u).M = 1 := by
  rw [piDescriptorDecomposition, canonicalDescriptorDecomposition_M]

/-- Under `piStatePerm`, `piZ (canonicalDescriptorDecomposition n_d n_a).Z n_u` equals
`(piDescriptorDecomposition n_d n_a n_u).Z`. -/
theorem piZ_submatrix_piStatePerm_symm (n_d n_a n_u : Type*) [Fintype n_d] [Fintype n_a]
    [Fintype n_u] [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_u] :
    (piZ (canonicalDescriptorDecomposition n_d n_a).Z n_u).submatrix
        (piStatePerm n_d n_a n_u).symm (piStatePerm n_d n_a n_u).symm =
      (piDescriptorDecomposition n_d n_a n_u).Z := by
  ext ((i | k) | j) ((i' | k') | j') <;>
    simp [piZ, piDescriptorDecomposition, canonicalDescriptorDecomposition_Z, fromBlocks,
      Matrix.one_apply]

/-- Conjugating an augmented `IsNDAEErrorTrajectory` by `piStatePerm` yields a canonical
`IsNDAEErrorTrajectory` for `(piDescriptorDecomposition n_d n_a n_u).Z`. -/
theorem piErrorTrajectory_to_reordered {n_d n_a n_f p q n_g n_u : Type*} [Fintype n_d]
    [Fintype n_a] [Fintype n_f] [Fintype p] [Fintype q] [Fintype n_g] [Fintype n_u]
    [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_u]
    {A_ϱ : Matrix ((n_d ⊕ n_a) ⊕ n_u) ((n_d ⊕ n_a) ⊕ n_u) ℝ}
    {F_ϱ : Matrix ((n_d ⊕ n_a) ⊕ n_u) n_f ℝ}
    {C_ϱ : Matrix p ((n_d ⊕ n_a) ⊕ n_u) ℝ}
    {Bw_ϱ : Matrix ((n_d ⊕ n_a) ⊕ n_u) q ℝ} {D_w : Matrix p q ℝ}
    {G_ϱ : Matrix n_g ((n_d ⊕ n_a) ⊕ n_u) ℝ}
    {L_ϱ : Matrix ((n_d ⊕ n_a) ⊕ n_u) p ℝ}
    {e_ϱ : ℝ → ((n_d ⊕ n_a) ⊕ n_u) → ℝ} {Δf : ℝ → n_f → ℝ} {w : ℝ → q → ℝ}
    (herr : IsNDAEErrorTrajectory (piZ (canonicalDescriptorDecomposition n_d n_a).Z n_u)
      A_ϱ F_ϱ C_ϱ Bw_ϱ D_w G_ϱ L_ϱ e_ϱ Δf w) :
    let σ := piStatePerm n_d n_a n_u
    IsNDAEErrorTrajectory (piDescriptorDecomposition n_d n_a n_u).Z
      (A_ϱ.submatrix σ.symm σ.symm)
      (F_ϱ.submatrix σ.symm (Equiv.refl _))
      (C_ϱ.submatrix (Equiv.refl _) σ.symm)
      (Bw_ϱ.submatrix σ.symm (Equiv.refl _))
      D_w
      (G_ϱ.submatrix (Equiv.refl _) σ.symm)
      (L_ϱ.submatrix σ.symm (Equiv.refl _))
      (fun t ↦ e_ϱ t ∘ σ.symm) Δf w := by
  intro σ
  rw [isNDAEErrorTrajectory_def] at herr ⊢
  intro t ht
  obtain ⟨hd, hLip⟩ := herr t ht
  have hmul_sub : ∀ (M : Matrix ((n_d ⊕ n_a) ⊕ n_u) ((n_d ⊕ n_a) ⊕ n_u) ℝ)
      (v : ((n_d ⊕ n_a) ⊕ n_u) → ℝ),
      M.submatrix σ.symm σ.symm *ᵥ (v ∘ σ.symm) = (M *ᵥ v) ∘ σ.symm := by
    intro M v
    ext idx
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact σ.symm.sum_comp (fun k ↦ M (σ.symm idx) k * v k)
  have hF_mul : F_ϱ.submatrix σ.symm (Equiv.refl n_f) *ᵥ Δf t = (F_ϱ *ᵥ Δf t) ∘ σ.symm := rfl
  have hBw_mul : Bw_ϱ.submatrix σ.symm (Equiv.refl q) *ᵥ w t = (Bw_ϱ *ᵥ w t) ∘ σ.symm := rfl
  have hL_mul : L_ϱ.submatrix σ.symm (Equiv.refl p) *ᵥ (C_ϱ *ᵥ e_ϱ t) =
      (L_ϱ *ᵥ (C_ϱ *ᵥ e_ϱ t)) ∘ σ.symm := rfl
  have hLD_mul : L_ϱ.submatrix σ.symm (Equiv.refl p) *ᵥ (D_w *ᵥ w t) =
      (L_ϱ *ᵥ (D_w *ᵥ w t)) ∘ σ.symm := rfl
  have hC_mul : C_ϱ.submatrix (Equiv.refl p) σ.symm *ᵥ (e_ϱ t ∘ σ.symm) = C_ϱ *ᵥ e_ϱ t := by
    ext idx
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact σ.symm.sum_comp (fun k ↦ C_ϱ idx k * e_ϱ t k)
  have hG_mul : G_ϱ.submatrix (Equiv.refl n_g) σ.symm *ᵥ (e_ϱ t ∘ σ.symm) = G_ϱ *ᵥ e_ϱ t := by
    ext idx
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact σ.symm.sum_comp (fun k ↦ G_ϱ idx k * e_ϱ t k)
  refine ⟨?_, ?_⟩
  · have hd' := (permCLM σ.symm).hasFDerivAt.comp_hasDerivAt t hd
    have hfn :
        (⇑(permCLM σ.symm) ∘
          fun s ↦ piZ (canonicalDescriptorDecomposition n_d n_a).Z n_u *ᵥ e_ϱ s) =
        fun s ↦ (piDescriptorDecomposition n_d n_a n_u).Z *ᵥ (e_ϱ s ∘ σ.symm) := by
      funext s
      simp only [Function.comp_apply, permCLM_apply]
      rw [← piZ_submatrix_piStatePerm_symm, hmul_sub]
    rw [hfn] at hd'
    refine hd'.congr_deriv ?_
    ext idx
    have hLC : (L_ϱ.submatrix σ.symm (Equiv.refl p) * C_ϱ.submatrix (Equiv.refl p) σ.symm) *ᵥ
        (e_ϱ t ∘ σ.symm) = ((L_ϱ * C_ϱ) *ᵥ e_ϱ t) ∘ σ.symm := by
      rw [← Matrix.mulVec_mulVec, hC_mul, hL_mul, Matrix.mulVec_mulVec]
    have hLD : (L_ϱ.submatrix σ.symm (Equiv.refl p) * D_w) *ᵥ w t =
        ((L_ϱ * D_w) *ᵥ w t) ∘ σ.symm := by
      rw [← Matrix.mulVec_mulVec, hLD_mul, Matrix.mulVec_mulVec]
    simp only [permCLM_apply, Matrix.sub_mulVec, hmul_sub, hF_mul, hBw_mul, hLC, hLD,
      Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  · rw [hG_mul]
    exact hLip

private lemma euclideanNorm_comp_piStatePerm_symm {n_d n_a n_u : Type*} [Fintype n_d]
    [Fintype n_a] [Fintype n_u] (v : ((n_d ⊕ n_a) ⊕ n_u) → ℝ) :
    euclideanNorm (v ∘ (piStatePerm n_d n_a n_u).symm) = euclideanNorm v := by
  have hsq : euclideanNorm (v ∘ (piStatePerm n_d n_a n_u).symm) ^ 2 = euclideanNorm v ^ 2 := by
    rw [euclideanNorm_sq_eq_dotProduct, euclideanNorm_sq_eq_dotProduct]
    simp only [dotProduct, Function.comp_apply]
    exact (piStatePerm n_d n_a n_u).symm.sum_comp (fun k ↦ v k * v k)
  nlinarith [euclideanNorm_nonneg (v ∘ (piStatePerm n_d n_a n_u).symm), euclideanNorm_nonneg v]

private lemma piObserverGain_reordered_eq {n_d n_a p n_u : Type*}
    (G_mat : Matrix ((n_d ⊕ n_u) ⊕ n_a) p ℝ) :
    let σ := piStatePerm n_d n_a n_u
    let L_ϱ := G_mat.submatrix σ (Equiv.refl p)
    (piObserverGain (L_ϱ.submatrix Sum.inl id) (L_ϱ.submatrix Sum.inr id)).submatrix
        σ.symm (Equiv.refl p) = G_mat := by
  intro σ L_ϱ
  rw [← piObserverGain_split L_ϱ]
  ext idx j
  simp [L_ϱ]

/-- Augmented PI observer $H_\infty$ stability theorem: if the `piStatePerm`-reordered augmented
PI matrices `(piA A B_u, piF F n_u, piC C n_u, piBw B_w n_u, D_w, piLipschitzMatrix G n_u)` satisfy
`IsP1Feasible` with `(X, R, Y, ε, γ)`, then the recovered PI observer gain
`piObserverGain L_P L_I` achieves `IsHInftyStable` with attenuation level `γ`. -/
theorem theorem_pi_observer_isHInftyStable {n_d n_a n_f p q n_g n_m n_u : Type*} [Fintype n_d]
    [Fintype n_a] [Fintype n_f] [Fintype p] [Fintype q] [Fintype n_g] [Fintype n_m] [Fintype n_u]
    [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_f] [DecidableEq q] [DecidableEq n_u]
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {B_u : Matrix (n_d ⊕ n_a) n_u ℝ}
    {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {C : Matrix p (n_d ⊕ n_a) ℝ}
    {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ}
    {Γ_ϱ : Matrix n_m ((n_d ⊕ n_a) ⊕ n_u) ℝ}
    {X : Matrix ((n_d ⊕ n_u) ⊕ n_a) ((n_d ⊕ n_u) ⊕ n_a) ℝ}
    {R : Matrix p ((n_d ⊕ n_u) ⊕ n_a) ℝ}
    {Y : Matrix n_a ((n_d ⊕ n_u) ⊕ n_a) ℝ} {ε γ : ℝ}
    (hP1 : let σ := piStatePerm n_d n_a n_u
      IsP1Feasible (piDescriptorDecomposition n_d n_a n_u)
        ((piA A B_u).submatrix σ.symm σ.symm)
        ((piF F n_u).submatrix σ.symm (Equiv.refl _))
        ((piC C n_u).submatrix (Equiv.refl _) σ.symm)
        ((piBw B_w n_u).submatrix σ.symm (Equiv.refl _))
        D_w
        ((piLipschitzMatrix G n_u).submatrix (Equiv.refl _) σ.symm)
        (Γ_ϱ.submatrix (Equiv.refl _) σ.symm)
        X R Y ε γ) :
    let D_pi := piDescriptorDecomposition n_d n_a n_u
    let L_ϱ := (((X * D_pi.Z + D_pi.perpT * Y)ᵀ)⁻¹ * Rᵀ).submatrix
      (piStatePerm n_d n_a n_u) (Equiv.refl _)
    IsHInftyStable (piZ (canonicalDescriptorDecomposition n_d n_a).Z n_u)
      (piA A B_u) (piF F n_u) (piC C n_u) (piBw B_w n_u) D_w
      (piLipschitzMatrix G n_u) Γ_ϱ
      (piObserverGain (L_ϱ.submatrix Sum.inl id) (L_ϱ.submatrix Sum.inr id)) γ := by
  intro D_pi L_ϱ
  let σ := piStatePerm n_d n_a n_u
  rw [isHInftyStable_def]
  obtain ⟨hlyap, hconv⟩ := theorem_HInfty_observer_lyapunov_stable D_pi hP1
  obtain ⟨δ, _, hIci⟩ := theorem_HInfty_observer_L2_gain_Ici D_pi hP1
  have hL_sub := piObserverGain_reordered_eq (n_d := n_d) (n_a := n_a) (n_u := n_u)
    (((X * D_pi.Z + D_pi.perpT * Y)ᵀ)⁻¹ * Rᵀ)
  dsimp only at hL_sub
  have hΓ_perm : ∀ v : ((n_d ⊕ n_a) ⊕ n_u) → ℝ,
      Γ_ϱ.submatrix (Equiv.refl _) σ.symm *ᵥ (v ∘ σ.symm) = Γ_ϱ *ᵥ v := by
    intro v
    ext idx
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact σ.symm.sum_comp (fun k ↦ Γ_ϱ idx k * v k)
  refine ⟨?_, ?_, ?_⟩
  · intro ε' hε'
    obtain ⟨η, hη, hbound⟩ := hlyap ε' hε'
    refine ⟨η, hη, fun e_ϱ Δf herr he0 t ht ↦ ?_⟩
    have herr' := piErrorTrajectory_to_reordered herr
    dsimp only at herr'
    rw [hL_sub] at herr'
    have he0' : euclideanNorm (e_ϱ 0 ∘ σ.symm) < η := by rwa [euclideanNorm_comp_piStatePerm_symm]
    have ht' := hbound (fun s ↦ e_ϱ s ∘ σ.symm) Δf herr' he0' t ht
    rwa [euclideanNorm_comp_piStatePerm_symm] at ht'
  · intro e_ϱ Δf herr
    have herr' := piErrorTrajectory_to_reordered herr
    dsimp only at herr'
    rw [hL_sub] at herr'
    have ht' := hconv (fun s ↦ e_ϱ s ∘ σ.symm) Δf herr'
    rw [tendsto_pi_nhds] at ht' ⊢
    intro idx
    simpa [Function.comp_apply] using ht' (σ idx)
  · intro e_ϱ Δf w herr he0 he_m hΔ_m hw_m hloc hw_int
    have herr' := piErrorTrajectory_to_reordered herr
    dsimp only at herr'
    rw [hL_sub] at herr'
    have he0' : (fun s ↦ e_ϱ s ∘ σ.symm) 0 = 0 := by
      ext idx; simp [he0]
    have he_m' : AEStronglyMeasurable (fun s ↦ e_ϱ s ∘ σ.symm) (volume.restrict (Ici 0)) :=
      (permCLM σ.symm).continuous.comp_aestronglyMeasurable he_m
    have hloc' : ∀ T : ℝ, 0 ≤ T →
        IntervalIntegrable (fun t ↦ euclideanNorm (e_ϱ t ∘ σ.symm) ^ 2) volume 0 T ∧
        IntervalIntegrable (fun t ↦ euclideanNorm (Δf t) ^ 2) volume 0 T := by
      intro T hT
      simpa only [σ, euclideanNorm_comp_piStatePerm_symm] using hloc T hT
    obtain ⟨hΓ_int, hle⟩ :=
      hIci (fun s ↦ e_ϱ s ∘ σ.symm) Δf w herr' he0' he_m' hΔ_m hw_m hloc' hw_int
    have hΓ_eq : (fun t ↦ euclideanNorm
        (Γ_ϱ.submatrix (Equiv.refl _) (piStatePerm n_d n_a n_u).symm *ᵥ (e_ϱ t ∘ σ.symm)) ^ 2) =
        fun t ↦ euclideanNorm (Γ_ϱ *ᵥ e_ϱ t) ^ 2 :=
      funext fun t ↦ by rw [hΓ_perm]
    rw [hΓ_eq] at hΓ_int hle
    have hw_nonneg : 0 ≤ ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2 :=
      setIntegral_nonneg measurableSet_Ici fun t _ ↦ sq_nonneg _
    refine ⟨hΓ_int, ?_⟩
    nlinarith

/-- Augmented PI observer exponential decay theorem under `IsP2Feasible`: at zero disturbance
`w = 0`, the augmented Lyapunov energy decays at the LMI-controlled rate `δ / κ`. -/
theorem theorem_pi_observer_zero_disturbance_exp_decay {n_d n_a n_f p q n_g n_m n_u : Type*}
    [Fintype n_d] [Fintype n_a] [Fintype n_f] [Fintype p] [Fintype q] [Fintype n_g] [Fintype n_m]
    [Fintype n_u] [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_f] [DecidableEq q]
    [DecidableEq n_u]
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {B_u : Matrix (n_d ⊕ n_a) n_u ℝ}
    {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {C : Matrix p (n_d ⊕ n_a) ℝ}
    {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ}
    {Γ_ϱ : Matrix n_m ((n_d ⊕ n_a) ⊕ n_u) ℝ}
    {X : Matrix ((n_d ⊕ n_u) ⊕ n_a) ((n_d ⊕ n_u) ⊕ n_a) ℝ}
    {R : Matrix p ((n_d ⊕ n_u) ⊕ n_a) ℝ}
    {Y : Matrix n_a ((n_d ⊕ n_u) ⊕ n_a) ℝ} {ε γ κ : ℝ}
    (hP2 : let σ := piStatePerm n_d n_a n_u
      IsP2Feasible (piDescriptorDecomposition n_d n_a n_u)
        ((piA A B_u).submatrix σ.symm σ.symm)
        ((piF F n_u).submatrix σ.symm (Equiv.refl _))
        ((piC C n_u).submatrix (Equiv.refl _) σ.symm)
        ((piBw B_w n_u).submatrix σ.symm (Equiv.refl _))
        D_w
        ((piLipschitzMatrix G n_u).submatrix (Equiv.refl _) σ.symm)
        (Γ_ϱ.submatrix (Equiv.refl _) σ.symm)
        X R Y ε γ κ) :
    let D_pi := piDescriptorDecomposition n_d n_a n_u
    let L_ϱ := (((X * D_pi.Z + D_pi.perpT * Y)ᵀ)⁻¹ * Rᵀ).submatrix
      (piStatePerm n_d n_a n_u) (Equiv.refl _)
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (e_ϱ : ℝ → ((n_d ⊕ n_a) ⊕ n_u) → ℝ) (Δf : ℝ → n_f → ℝ),
        IsNDAEErrorTrajectory (piZ (canonicalDescriptorDecomposition n_d n_a).Z n_u)
          (piA A B_u) (piF F n_u) (piC C n_u) (piBw B_w n_u) D_w (piLipschitzMatrix G n_u)
          (piObserverGain (L_ϱ.submatrix Sum.inl id) (L_ϱ.submatrix Sum.inr id)) e_ϱ Δf 0 →
        ∀ t : ℝ, 0 ≤ t →
          D_pi.lyapunovEnergy X (e_ϱ t ∘ (piStatePerm n_d n_a n_u).symm) ≤
            Real.exp (-(δ / κ) * t) *
              D_pi.lyapunovEnergy X (e_ϱ 0 ∘ (piStatePerm n_d n_a n_u).symm) := by
  intro D_pi L_ϱ
  obtain ⟨δ, hδ, hdec⟩ := p2_decay_rate_bound D_pi hP2
  have hL_sub := piObserverGain_reordered_eq (n_d := n_d) (n_a := n_a) (n_u := n_u)
    (((X * D_pi.Z + D_pi.perpT * Y)ᵀ)⁻¹ * Rᵀ)
  dsimp only at hL_sub
  refine ⟨δ, hδ, fun e_ϱ Δf herr t ht ↦ ?_⟩
  have herr' := piErrorTrajectory_to_reordered herr
  dsimp only at herr'
  rw [hL_sub] at herr'
  exact hdec (fun s ↦ e_ϱ s ∘ (piStatePerm n_d n_a n_u).symm) Δf herr' t ht

/-- Plant-and-observer trajectory guarantees for the Proportional-Integral unknown-input observer:
under `IsP1Feasible` for the `piStatePerm`-reordered augmented PI matrices, the proportional gain
`L_P` and integral gain `L_I` guarantee:
1. For `w = 0`, uniform exponential decay of both `x t - xHat t` and `Δu t - ΔuHat t` as well as
   `x t - xHat t → 0` and `Δu t - ΔuHat t → 0` as `t → ∞`;
2. For `x 0 = xHat 0` and `Δu 0 = ΔuHat 0`, global `L²`-gain attenuation with level `γ`. -/
theorem theorem_pi_observer_trajectories {n_d n_a n_f p q n_g n_m n_u n_q : Type*}
    [Fintype n_d] [Fintype n_a] [Fintype n_f] [Fintype p] [Fintype q]
    [Fintype n_g] [Fintype n_m] [Fintype n_u] [Fintype n_q]
    [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_f] [DecidableEq q] [DecidableEq n_u]
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {B_u : Matrix (n_d ⊕ n_a) n_u ℝ}
    {F : Matrix (n_d ⊕ n_a) n_f ℝ} {f : (n_d ⊕ n_a → ℝ) → (n_f → ℝ)}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_q : Matrix (n_d ⊕ n_a) n_q ℝ}
    {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ}
    {Γ_ϱ : Matrix n_m ((n_d ⊕ n_a) ⊕ n_u) ℝ}
    {H : n_d ⊕ n_a → ℝ} {ω₀ : ℝ}
    {X : Matrix ((n_d ⊕ n_u) ⊕ n_a) ((n_d ⊕ n_u) ⊕ n_a) ℝ}
    {R : Matrix p ((n_d ⊕ n_u) ⊕ n_a) ℝ}
    {Y : Matrix n_a ((n_d ⊕ n_u) ⊕ n_a) ℝ} {ε γ : ℝ}
    (hP1 : let σ := piStatePerm n_d n_a n_u
      IsP1Feasible (piDescriptorDecomposition n_d n_a n_u)
        ((piA A B_u).submatrix σ.symm σ.symm)
        ((piF F n_u).submatrix σ.symm (Equiv.refl _))
        ((piC C n_u).submatrix (Equiv.refl _) σ.symm)
        ((piBw B_w n_u).submatrix σ.symm (Equiv.refl _))
        D_w
        ((piLipschitzMatrix G n_u).submatrix (Equiv.refl _) σ.symm)
        (Γ_ϱ.submatrix (Equiv.refl _) σ.symm)
        X R Y ε γ) :
    let D_pi := piDescriptorDecomposition n_d n_a n_u
    let L_ϱ := (((X * D_pi.Z + D_pi.perpT * Y)ᵀ)⁻¹ * Rᵀ).submatrix
      (piStatePerm n_d n_a n_u) (Equiv.refl _)
    let L_P := L_ϱ.submatrix Sum.inl id
    let L_I := L_ϱ.submatrix Sum.inr id
    (∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ (uBar : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ)
        (Δu ΔuHat : ℝ → n_u → ℝ) (x xHat : ℝ → n_d ⊕ n_a → ℝ) (y yHat : ℝ → p → ℝ),
        IsPINDAETrajectory (canonicalDescriptorDecomposition n_d n_a).Z A F f C B_u B_q B_w D_w
          H ω₀ uBar qBar 0 Δu x y →
        IsPIObserverTrajectory (canonicalDescriptorDecomposition n_d n_a).Z A F f C L_P L_I B_u
          B_q H ω₀ uBar qBar y ΔuHat xHat yHat →
        (∀ t : ℝ, 0 ≤ t →
          euclideanNorm (f (x t) - f (xHat t)) ≤ euclideanNorm (G *ᵥ (x t - xHat t))) →
        (∀ t : ℝ, 0 ≤ t →
          euclideanNorm (Sum.elim (x t - xHat t) (Δu t - ΔuHat t)) ≤
            K * Real.exp (-α * t) *
              euclideanNorm (Sum.elim (x 0 - xHat 0) (Δu 0 - ΔuHat 0))) ∧
        Tendsto (fun t ↦ x t - xHat t) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ Δu t - ΔuHat t) atTop (𝓝 0)) ∧
    (∀ (uBar : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ) (w : ℝ → q → ℝ)
      (Δu ΔuHat : ℝ → n_u → ℝ) (x xHat : ℝ → n_d ⊕ n_a → ℝ) (y yHat : ℝ → p → ℝ),
      IsPINDAETrajectory (canonicalDescriptorDecomposition n_d n_a).Z A F f C B_u B_q B_w D_w
        H ω₀ uBar qBar w Δu x y →
      IsPIObserverTrajectory (canonicalDescriptorDecomposition n_d n_a).Z A F f C L_P L_I B_u
        B_q H ω₀ uBar qBar y ΔuHat xHat yHat →
      (∀ t : ℝ, 0 ≤ t →
        euclideanNorm (f (x t) - f (xHat t)) ≤ euclideanNorm (G *ᵥ (x t - xHat t))) →
      x 0 = xHat 0 →
      Δu 0 = ΔuHat 0 →
      AEStronglyMeasurable (fun t ↦ Sum.elim (x t - xHat t) (Δu t - ΔuHat t))
        (volume.restrict (Ici 0)) →
      AEStronglyMeasurable (fun t ↦ f (x t) - f (xHat t)) (volume.restrict (Ici 0)) →
      AEStronglyMeasurable w (volume.restrict (Ici 0)) →
      (∀ T : ℝ, 0 ≤ T →
        IntervalIntegrable
          (fun t ↦ euclideanNorm (Sum.elim (x t - xHat t) (Δu t - ΔuHat t)) ^ 2) volume 0 T ∧
        IntervalIntegrable (fun t ↦ euclideanNorm (f (x t) - f (xHat t)) ^ 2) volume 0 T) →
      IntegrableOn (fun t ↦ euclideanNorm (w t) ^ 2) (Ici 0) →
      IntegrableOn
        (fun t ↦ euclideanNorm (Γ_ϱ *ᵥ Sum.elim (x t - xHat t) (Δu t - ΔuHat t)) ^ 2) (Ici 0) ∧
      ∫ t in Ici (0 : ℝ),
        euclideanNorm (Γ_ϱ *ᵥ Sum.elim (x t - xHat t) (Δu t - ΔuHat t)) ^ 2 ≤
          γ * ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2) := by
  intro D_pi L_ϱ L_P L_I
  obtain ⟨K, α, hK, hα, hdec_reord⟩ := theorem_HInfty_observer_zero_disturbance_exp_decay D_pi hP1
  have hstab_pi := theorem_pi_observer_isHInftyStable hP1
  dsimp only at hstab_pi
  rw [isHInftyStable_def] at hstab_pi
  obtain ⟨_, hconv_pi, hL2_pi⟩ := hstab_pi
  have hL_sub := piObserverGain_reordered_eq (n_d := n_d) (n_a := n_a) (n_u := n_u)
    (((X * D_pi.Z + D_pi.perpT * Y)ᵀ)⁻¹ * Rᵀ)
  dsimp only at hL_sub
  refine ⟨⟨K, α, hK, hα, fun uBar qBar Δu ΔuHat x xHat y yHat hx hxHat hLip ↦ ?_⟩,
    fun uBar qBar w Δu ΔuHat x xHat y yHat hx hxHat hLip hx0 hΔu0 he_m hΔ_m hw_m hloc hw_int ↦ ?_⟩
  · have herr := piObserverError_isNDAEErrorTrajectory hx hxHat hLip
    have herr_reord := piErrorTrajectory_to_reordered herr
    dsimp only at herr_reord
    rw [hL_sub] at herr_reord
    have hconv_elim := hconv_pi _ _ herr
    rw [tendsto_pi_nhds] at hconv_elim
    refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
    · have hd := hdec_reord _ _ herr_reord t ht
      change euclideanNorm (Sum.elim (x t - xHat t) (Δu t - ΔuHat t) ∘
          (piStatePerm n_d n_a n_u).symm) ≤
        K * Real.exp (-α * t) *
          euclideanNorm (Sum.elim (x 0 - xHat 0) (Δu 0 - ΔuHat 0) ∘
            (piStatePerm n_d n_a n_u).symm) at hd
      rwa [euclideanNorm_comp_piStatePerm_symm, euclideanNorm_comp_piStatePerm_symm] at hd
    · rw [tendsto_pi_nhds]
      intro i
      simpa using hconv_elim (Sum.inl i)
    · rw [tendsto_pi_nhds]
      intro k
      simpa using hconv_elim (Sum.inr k)
  · have herr := piObserverError_isNDAEErrorTrajectory hx hxHat hLip
    have he0 : Sum.elim (x 0 - xHat 0) (Δu 0 - ΔuHat 0) = 0 := by
      rw [sub_eq_zero.mpr hx0, sub_eq_zero.mpr hΔu0]
      ext (i | k) <;> rfl
    exact hL2_pi _ _ w herr he0 he_m hΔ_m hw_m hloc hw_int

end DescriptorPermutationReduction

end Papers.arxiv_2206_07623
