module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, Alev Kelleci, Tareq
   Hamadneh, "Surfaces of coordinate finite type in the Lorentz-Minkowski 3-space",
   arXiv:2208.12578 (v1), https://arxiv.org/abs/2208.12578. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12578.TypeIII
public import Papers.arxiv_2208_12578.TypeIIINormal

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Transfer Between General Type III (`typeIIIGenParam`) and Reparametrized `(4.43)` (`typeIIIParam`)

Chain-rule and `swapCoordEquiv` transfer of first, second, and third fundamental forms, Gaussian
and mean curvatures, `Δ^{III} x`, `IsNonParabolicOn`, `IsMinimalHypersurfaceOn`, quadric
membership (`S²₁(0, c)`, `H²(0, c)`), and `SatisfiesMatrixLaplaceIII` between `typeIIIGenParam`
under `lorentzPPMSign` and `typeIIIParam` under `lorentzMPPSign` in `arXiv:2208.12578v1`
(Sections 2--3), proved under standard Lean axioms.

## Main declarations

- `typeIIIGenParam_firstFundForm_transfer`, `typeIIIGenParam_secondFundForm_transfer`
- `typeIIIGenParam_curvatures_transfer`
- `typeIIIGen_isNonParabolicOn_iff`, `typeIIIGen_isMinimal_iff`
- `typeIIIGen_isOnPseudosphere_iff`, `typeIIIGen_isOnHyperbolicSpace_iff`
- `typeIIIGen_thirdFundForm_transfer`, `typeIIIGen_thirdFundLaplacianVec_transfer`
- `typeIIIGen_satisfiesMatrixLaplaceIII_iff`, `typeIIIGen_coordFiniteTypeIII_iff_sub`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 3, lines 1889--1940):
  reduction from general Type III `(2.3)` to `(4.43)` under coordinate permutation and
  profile reparametrization.
-/

public section

namespace Papers.arxiv_2208_12578

open scoped BigOperators Matrix
open PseudoEuclidean

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma fin2_eta (y : Fin 2 → ℝ) : ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl
private lemma fin2_update_zero (s θ t : ℝ) : Function.update ![s, θ] 0 t = ![t, θ] := by
  ext i; fin_cases i <;> rfl
private lemma fin2_update_one (s θ u : ℝ) : Function.update ![s, θ] 1 u = ![s, u] := by
  ext i; fin_cases i <;> rfl

private lemma contDiffOn_diffAt {n : WithTop ℕ∞} {a b s : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioo a b)) (hn : n ≠ 0) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ h s :=
  (hh.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt hn

private lemma contDiffOn_deriv_diffAt {a b s : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ (deriv h) s := by
  have h1 : ContDiffOn ℝ 1 (deriv h) (Set.Ioo a b) :=
    hh.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact contDiffOn_diffAt h1 (by norm_num) hs

private lemma contDiffOn_deriv2_diffAt {a b s : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ (deriv (deriv k)) s := by
  have hk1 : ContDiffOn ℝ 2 (deriv k) (Set.Ioo a b) :=
    hk.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact contDiffOn_deriv_diffAt hk1 hs

private lemma coordPartial_swapCoordEquiv (i : Fin 2) (Φ : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (x : Fin 2 → ℝ) (hΦ : DifferentiableAt ℝ (fun t ↦ Φ (Function.update x i t)) (x i)) :
    coordPartial i (fun y ↦ swapCoordEquiv (Φ y)) x = swapCoordEquiv (coordPartial i Φ x) := by
  have hpi := hasDerivAt_pi.mp hΦ.hasDerivAt
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  rcases fin3_cases a with rfl | rfl | rfl
  · simpa [swapCoordEquiv_apply, coordPartial_def] using hpi 2
  · simpa [swapCoordEquiv_apply, coordPartial_def] using hpi 1
  · simpa [swapCoordEquiv_apply, coordPartial_def] using hpi 0

private lemma coordPartial_swapCoordEquiv_typeIIIGenParam {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (i : Fin 2) {y : Fin 2 → ℝ} (hy : y 0 ∈ Set.Ioo a b) :
    coordPartial i (fun z ↦ swapCoordEquiv (typeIIIGenParam f g z)) y =
      swapCoordEquiv (coordPartial i (typeIIIGenParam f g) y) :=
  coordPartial_swapCoordEquiv i (typeIIIGenParam f g) y
    (typeIIIGenParam_differentiableAt_slice hf hg hy i)

private lemma secondPartial_swapCoordEquiv_typeIIIGenParam {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (i j : Fin 2) {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    secondPartial i j (fun z ↦ swapCoordEquiv (typeIIIGenParam f g z)) ![s, θ] =
      swapCoordEquiv (secondPartial i j (typeIIIGenParam f g) ![s, θ]) := by
  have hfd := (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
  have hgd := (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
  have hf1d := (contDiffOn_deriv_diffAt (hf.of_le (by norm_num)) hs).hasDerivAt
  have hg1d := (contDiffOn_deriv_diffAt (hg.of_le (by norm_num)) hs).hasDerivAt
  have hdiff_coord : DifferentiableAt ℝ
      (fun t ↦ coordPartial j (typeIIIGenParam f g) (Function.update ![s, θ] i t))
      ((![s, θ] : Fin 2 → ℝ) i) := by
    rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases i with rfl | rfl
    · have hev : (fun t ↦ coordPartial 0 (typeIIIGenParam f g)
          (Function.update ![s, θ] 0 t)) =ᶠ[nhds s] fun t ↦
            ![θ * (deriv f t - deriv g t),
              deriv g t + (1 / 2) * θ ^ 2 * (deriv f t - deriv g t),
              deriv f t + (1 / 2) * θ ^ 2 * (deriv f t - deriv g t)] := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        rw [fin2_update_zero, coordPartial_zero_typeIIIGenParam hf hg ht θ]
      refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev)
      refine differentiableAt_pi.mpr fun c ↦ ?_; rcases fin3_cases c with rfl | rfl | rfl
      · exact (hf1d.sub hg1d).const_mul θ |>.differentiableAt
      · exact (hg1d.add ((hf1d.sub hg1d).const_mul ((1 / 2) * θ ^ 2))).differentiableAt
      · exact (hf1d.add ((hf1d.sub hg1d).const_mul ((1 / 2) * θ ^ 2))).differentiableAt
    · have heq : (fun u ↦ coordPartial 0 (typeIIIGenParam f g)
          (Function.update ![s, θ] 1 u)) = fun u ↦
            ![u * (deriv f s - deriv g s),
              deriv g s + (1 / 2) * u ^ 2 * (deriv f s - deriv g s),
              deriv f s + (1 / 2) * u ^ 2 * (deriv f s - deriv g s)] := by
        ext u c; rw [fin2_update_one, coordPartial_zero_typeIIIGenParam hf hg hs u]
      rw [heq]; refine differentiableAt_pi.mpr fun c ↦ ?_
      rcases fin3_cases c with rfl | rfl | rfl
      · exact differentiableAt_id.mul_const _
      · exact differentiableAt_const _ |>.add
          ((differentiableAt_const _ |>.mul (differentiableAt_id.pow 2)).mul_const _)
      · exact differentiableAt_const _ |>.add
          ((differentiableAt_const _ |>.mul (differentiableAt_id.pow 2)).mul_const _)
    · have heq : (fun t ↦ coordPartial 1 (typeIIIGenParam f g)
          (Function.update ![s, θ] 0 t)) = fun t ↦
            ![f t - g t, θ * (f t - g t), θ * (f t - g t)] := by
        ext t c; rw [fin2_update_zero, coordPartial_one_typeIIIGenParam f g t θ]
      rw [heq]; refine differentiableAt_pi.mpr fun c ↦ ?_
      rcases fin3_cases c with rfl | rfl | rfl
      · exact (hfd.sub hgd).differentiableAt
      · exact ((hfd.sub hgd).const_mul θ).differentiableAt
      · exact ((hfd.sub hgd).const_mul θ).differentiableAt
    · have heq : (fun u ↦ coordPartial 1 (typeIIIGenParam f g)
          (Function.update ![s, θ] 1 u)) = fun u ↦
            ![f s - g s, u * (f s - g s), u * (f s - g s)] := by
        ext u c; rw [fin2_update_one, coordPartial_one_typeIIIGenParam f g s u]
      rw [heq]; refine differentiableAt_pi.mpr fun c ↦ ?_
      rcases fin3_cases c with rfl | rfl | rfl
      · exact differentiableAt_const _
      · exact differentiableAt_id.mul_const _
      · exact differentiableAt_id.mul_const _
  have hev_nhds : ∀ᶠ t in nhds ((![s, θ] : Fin 2 → ℝ) i),
      (Function.update ![s, θ] i t) 0 ∈ Set.Ioo a b := by
    rcases fin2_cases i with rfl | rfl
    · filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht; simpa [fin2_update_zero] using ht
    · exact Filter.Eventually.of_forall fun u ↦ by simpa [fin2_update_one] using hs
  have hev : (fun t ↦ coordPartial j (fun z ↦ swapCoordEquiv (typeIIIGenParam f g z))
      (Function.update ![s, θ] i t)) =ᶠ[nhds ((![s, θ] : Fin 2 → ℝ) i)]
      fun t ↦ swapCoordEquiv (coordPartial j (typeIIIGenParam f g)
        (Function.update ![s, θ] i t)) := by
    filter_upwards [hev_nhds] with t ht
    exact coordPartial_swapCoordEquiv_typeIIIGenParam hf hg j ht
  rw [secondPartial_def, coordPartial_def, hev.deriv_eq,
    ← coordPartial_def (Ψ := fun y ↦ swapCoordEquiv (coordPartial j (typeIIIGenParam f g) y)),
    coordPartial_swapCoordEquiv i _ ![s, θ] hdiff_coord, ← secondPartial_def]

private lemma typeIIIParam_slice_zero_differentiableAt {a b s : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    DifferentiableAt ℝ (fun t ↦ typeIIIParam k ![t, θ]) s := by
  have hkd := (contDiffOn_diffAt hk (by norm_num) hs).hasDerivAt
  refine differentiableAt_pi.mpr fun c ↦ ?_; rcases fin3_cases c with rfl | rfl | rfl
  · simpa [typeIIIParam_zero] using ((hkd.fun_sub (hasDerivAt_id s)).fun_sub
      ((hasDerivAt_id s).const_mul (θ ^ 2))).differentiableAt
  · simpa [typeIIIParam_one] using ((hkd.fun_add (hasDerivAt_id s)).fun_sub
      ((hasDerivAt_id s).const_mul (θ ^ 2))).differentiableAt
  · simpa [typeIIIParam_two] using
      (((hasDerivAt_id s).const_mul (-2 : ℝ)).mul_const θ).differentiableAt

private lemma typeIIIParam_coordPartial_reparam {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    coordPartial 0 (fun y ↦ swapCoordEquiv (typeIIIGenParam f g y)) ![s, θ] =
      deriv u s • coordPartial 0 (typeIIIParam k) ![u s, θ] ∧
    coordPartial 1 (fun y ↦ swapCoordEquiv (typeIIIGenParam f g y)) ![s, θ] =
      coordPartial 1 (typeIIIParam k) ![u s, θ] := by
  intro u k
  have hk_cd := typeIIIGenReparamK_contDiffAt hf hg hp hs
  have hu_cd := (typeIIIGenReparamU_contDiffOn hf hg).contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hu_d : HasDerivAt u (deriv u s) s :=
    (hu_cd.differentiableAt (by norm_num)).hasDerivAt
  have hev0 :
      (fun t ↦ swapCoordEquiv (typeIIIGenParam f g (Function.update ![s, θ] 0 t))) =ᶠ[nhds s]
        fun t ↦ typeIIIParam k ![u t, θ] := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [fin2_update_zero, swapCoordEquiv_typeIIIGenParam_eq_typeIIIParam hf hg hp ht θ]
  have hkd_at : DifferentiableAt ℝ k (u s) := hk_cd.differentiableAt (by norm_num)
  have hslice_d : DifferentiableAt ℝ (fun r ↦ typeIIIParam k ![r, θ]) (u s) :=
    differentiableAt_pi.mpr fun c ↦ by
      rcases fin3_cases c with rfl | rfl | rfl
      · simpa [typeIIIParam_zero] using
          ((hkd_at.fun_sub differentiableAt_id).fun_sub (differentiableAt_id.const_mul (θ ^ 2)))
      · simpa [typeIIIParam_one] using
          ((hkd_at.fun_add differentiableAt_id).fun_sub (differentiableAt_id.const_mul (θ ^ 2)))
      · simpa [typeIIIParam_two] using ((differentiableAt_id.const_mul (-2 : ℝ)).mul_const θ)
  refine ⟨?_, ?_⟩
  · have hcomp := hslice_d.hasDerivAt.scomp s hu_d
    have heq : (fun t ↦ typeIIIParam k (Function.update ![u s, θ] 0 t)) =
        fun t ↦ typeIIIParam k ![t, θ] := funext fun t ↦ by rw [fin2_update_zero]
    rw [coordPartial_def]; dsimp only [Matrix.cons_val_zero]
    rw [hev0.deriv_eq]
    change deriv ((fun r ↦ typeIIIParam k ![r, θ]) ∘ u) s = _
    rw [hcomp.deriv, coordPartial_def, heq]
    dsimp only [Matrix.cons_val_zero]
  · have heq : (fun v ↦ swapCoordEquiv (typeIIIGenParam f g (Function.update ![s, θ] 1 v))) =
        fun v ↦ typeIIIParam k (Function.update ![u s, θ] 1 v) := by
      ext v c; rw [fin2_update_one, fin2_update_one,
        swapCoordEquiv_typeIIIGenParam_eq_typeIIIParam hf hg hp hs v]
    rw [coordPartial_def, coordPartial_def, heq]; rfl

private lemma typeIIIParam_secondPartial_reparam {a b a' b' : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    {s : ℝ} (hs : s ∈ Set.Ioo a' b') (θ : ℝ) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    let Φ := fun y ↦ swapCoordEquiv (typeIIIGenParam f g y)
    let Ψ₂ := typeIIIParam k
    secondPartial 0 0 Φ ![s, θ] =
      deriv u s ^ 2 • secondPartial 0 0 Ψ₂ ![u s, θ] +
        deriv (deriv u) s • coordPartial 0 Ψ₂ ![u s, θ] ∧
    secondPartial 0 1 Φ ![s, θ] = deriv u s • secondPartial 0 1 Ψ₂ ![u s, θ] ∧
    secondPartial 1 0 Φ ![s, θ] = deriv u s • secondPartial 1 0 Ψ₂ ![u s, θ] ∧
    secondPartial 1 1 Φ ![s, θ] = secondPartial 1 1 Ψ₂ ![u s, θ] := by
  intro u k Φ Ψ₂
  have him := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
  set c' := min (u a') (u b'); set d' := max (u a') (u b')
  have hk_cd : ContDiffOn ℝ 3 k (Set.Ioo c' d') := him.2.2.1
  have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩
  have hus_cd : u s ∈ Set.Ioo c' d' := by rw [← him.2.1]; exact ⟨s, hs, rfl⟩
  have hk0_cd := contDiffOn_diffAt hk_cd (by norm_num) hus_cd
  have hk1_cd := contDiffOn_deriv_diffAt (hk_cd.of_le (by norm_num)) hus_cd
  have hu_cd := typeIIIGenReparamU_contDiffOn hf hg
  have hu0_d := (contDiffOn_diffAt hu_cd (by norm_num) hs_ab).hasDerivAt
  have hu1_d := (contDiffOn_deriv_diffAt (hu_cd.of_le (by norm_num)) hs_ab).hasDerivAt
  have hΨ2_c0 : ∀ r ∈ Set.Ioo c' d', ∀ v : ℝ,
      coordPartial 0 Ψ₂ ![r, v] = ![deriv k r - 1 - v ^ 2, deriv k r + 1 - v ^ 2, -2 * v] := by
    intro r hr v; refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
    have hkd := (contDiffOn_diffAt hk_cd (by norm_num) hr).hasDerivAt
    rcases fin3_cases a with rfl | rfl | rfl
    · rw [show (fun t ↦ Ψ₂ (Function.update ![r, v] 0 t) 0) = fun t ↦ k t - t - t * v ^ 2 by
        ext t; simp [Ψ₂, fin2_update_zero, typeIIIParam_zero, mul_comm]]
      exact ((hkd.sub (hasDerivAt_id r)).sub ((hasDerivAt_id r).mul_const (v ^ 2))).congr_deriv
        (by simp)
    · rw [show (fun t ↦ Ψ₂ (Function.update ![r, v] 0 t) 1) = fun t ↦ k t + t - t * v ^ 2 by
        ext t; simp [Ψ₂, fin2_update_zero, typeIIIParam_one, mul_comm]]
      exact ((hkd.add (hasDerivAt_id r)).sub ((hasDerivAt_id r).mul_const (v ^ 2))).congr_deriv
        (by simp)
    · rw [show (fun t ↦ Ψ₂ (Function.update ![r, v] 0 t) 2) = fun t ↦ t * (-2 * v) by
        ext t; simp [Ψ₂, fin2_update_zero, typeIIIParam_two]; ring]
      exact ((hasDerivAt_id r).mul_const (-2 * v)).congr_deriv (by simp)
  have hΨ2_c1 : ∀ r v : ℝ, coordPartial 1 Ψ₂ ![r, v] = ![-2 * r * v, -2 * r * v, -2 * r] := by
    intro r v; refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
    rcases fin3_cases a with rfl | rfl | rfl
    · rw [show (fun w ↦ Ψ₂ (Function.update ![r, v] 1 w) 0) = fun w ↦ k r - r - w ^ 2 * r by
        ext w; simp [Ψ₂, fin2_update_one, typeIIIParam_zero]]
      exact ((hasDerivAt_const v (k r - r)).sub ((hasDerivAt_pow 2 v).mul_const r)).congr_deriv
        (by simp; ring)
    · rw [show (fun w ↦ Ψ₂ (Function.update ![r, v] 1 w) 1) = fun w ↦ k r + r - w ^ 2 * r by
        ext w; simp [Ψ₂, fin2_update_one, typeIIIParam_one]]
      exact ((hasDerivAt_const v (k r + r)).sub ((hasDerivAt_pow 2 v).mul_const r)).congr_deriv
        (by simp; ring)
    · rw [show (fun w ↦ Ψ₂ (Function.update ![r, v] 1 w) 2) = fun w ↦ w * (-2 * r) by
        ext w; simp [Ψ₂, fin2_update_one, typeIIIParam_two]; ring]
      exact ((hasDerivAt_id v).mul_const (-2 * r)).congr_deriv (by simp)
  have hΨ2_00 : secondPartial 0 0 Ψ₂ ![u s, θ] =
      ![deriv (deriv k) (u s), deriv (deriv k) (u s), 0] := by
    have hev : (fun r ↦ coordPartial 0 Ψ₂ (Function.update ![u s, θ] 0 r)) =ᶠ[nhds (u s)]
        fun r ↦ ![deriv k r - 1 - θ ^ 2, deriv k r + 1 - θ ^ 2, -2 * θ] := by
      filter_upwards [isOpen_Ioo.mem_nhds hus_cd] with r hr
      rw [fin2_update_zero, hΨ2_c0 r hr θ]
    refine HasDerivAt.secondPartial_eq ((hasDerivAt_pi.mpr fun c ↦ ?_).congr_of_eventuallyEq hev)
    rcases fin3_cases c with rfl | rfl | rfl
    · simpa using (hk1_cd.hasDerivAt.sub_const 1).sub_const (θ ^ 2)
    · simpa using (hk1_cd.hasDerivAt.add_const 1).sub_const (θ ^ 2)
    · simpa using hasDerivAt_const (u s) (-2 * θ)
  have hΨ2_01 : secondPartial 0 1 Ψ₂ ![u s, θ] = ![-2 * θ, -2 * θ, -2] := by
    have heq : (fun r ↦ coordPartial 1 Ψ₂ (Function.update ![u s, θ] 0 r)) =
        fun r ↦ ![r * (-2 * θ), r * (-2 * θ), r * (-2 : ℝ)] := by
      ext r c; rw [fin2_update_zero, hΨ2_c1]
      rcases fin3_cases c with rfl | rfl | rfl <;> simp <;> ring
    rw [secondPartial_def, coordPartial_def, heq]
    refine (hasDerivAt_pi.mpr fun c ↦ ?_).deriv
    rcases fin3_cases c with rfl | rfl | rfl
    · simpa using ((hasDerivAt_id (u s)).mul_const (-2 * θ)).congr_deriv (by simp)
    · simpa using ((hasDerivAt_id (u s)).mul_const (-2 * θ)).congr_deriv (by simp)
    · simpa using ((hasDerivAt_id (u s)).mul_const (-2 : ℝ)).congr_deriv (by simp)
  have hΨ2_10 : secondPartial 1 0 Ψ₂ ![u s, θ] = ![-2 * θ, -2 * θ, -2] := by
    have heq : (fun v ↦ coordPartial 0 Ψ₂ (Function.update ![u s, θ] 1 v)) =
        fun v ↦ ![deriv k (u s) - 1 - v ^ 2, deriv k (u s) + 1 - v ^ 2, v * (-2 : ℝ)] := by
      ext v c; rw [fin2_update_one, hΨ2_c0 (u s) hus_cd v]
      rcases fin3_cases c with rfl | rfl | rfl <;> simp; ring
    rw [secondPartial_def, coordPartial_def, heq]
    refine (hasDerivAt_pi.mpr fun c ↦ ?_).deriv
    rcases fin3_cases c with rfl | rfl | rfl
    · simpa using (hasDerivAt_const θ (deriv k (u s) - 1)).fun_sub (hasDerivAt_pow 2 θ)
    · simpa using (hasDerivAt_const θ (deriv k (u s) + 1)).fun_sub (hasDerivAt_pow 2 θ)
    · simpa using ((hasDerivAt_id θ).mul_const (-2 : ℝ)).congr_deriv (by simp)
  have hΨ2_11 : secondPartial 1 1 Ψ₂ ![u s, θ] = ![-2 * u s, -2 * u s, 0] := by
    have heq : (fun v ↦ coordPartial 1 Ψ₂ (Function.update ![u s, θ] 1 v)) =
        fun v ↦ ![v * (-2 * u s), v * (-2 * u s), -2 * u s] := by
      ext v c; rw [fin2_update_one, hΨ2_c1]
      rcases fin3_cases c with rfl | rfl | rfl <;> simp <;> ring
    rw [secondPartial_def, coordPartial_def, heq]
    refine (hasDerivAt_pi.mpr fun c ↦ ?_).deriv
    rcases fin3_cases c with rfl | rfl | rfl
    · simpa using ((hasDerivAt_id θ).mul_const (-2 * u s)).congr_deriv (by simp)
    · simpa using ((hasDerivAt_id θ).mul_const (-2 * u s)).congr_deriv (by simp)
    · simpa using hasDerivAt_const θ (-2 * u s)
  have h0_ev : ∀ θ', (fun t ↦ coordPartial 0 Φ (Function.update ![s, θ'] 0 t)) =ᶠ[nhds s]
      fun t ↦ deriv u t • coordPartial 0 Ψ₂ ![u t, θ'] := by
    intro θ'; filter_upwards [isOpen_Ioo.mem_nhds hs_ab] with t ht
    rw [fin2_update_zero]; exact (typeIIIParam_coordPartial_reparam hf hg hp ht θ').1
  have h1_ev : ∀ θ', (fun t ↦ coordPartial 1 Φ (Function.update ![s, θ'] 0 t)) =ᶠ[nhds s]
      fun t ↦ coordPartial 1 Ψ₂ ![u t, θ'] := by
    intro θ'; filter_upwards [isOpen_Ioo.mem_nhds hs_ab] with t ht
    rw [fin2_update_zero]; exact (typeIIIParam_coordPartial_reparam hf hg hp ht θ').2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hΨ2_slice_d : HasDerivAt (fun t ↦ coordPartial 0 Ψ₂ ![u t, θ])
        (deriv u s • secondPartial 0 0 Ψ₂ ![u s, θ]) s := by
      have hev : (fun t ↦ coordPartial 0 Ψ₂ ![u t, θ]) =ᶠ[nhds s]
          fun t ↦ ![deriv k (u t) - 1 - θ ^ 2, deriv k (u t) + 1 - θ ^ 2, -2 * θ] := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        have hur : u t ∈ Set.Ioo c' d' := by rw [← him.2.1]; exact ⟨t, ht, rfl⟩
        exact hΨ2_c0 (u t) hur θ
      refine (hasDerivAt_pi.mpr fun c ↦ ?_).congr_of_eventuallyEq hev
      have hkcomp := (hk1_cd.hasDerivAt.comp s hu0_d).congr_deriv (mul_comm _ _)
      rw [hΨ2_00]; rcases fin3_cases c with rfl | rfl | rfl
      · simpa using (hkcomp.sub_const 1).sub_const (θ ^ 2)
      · simpa using (hkcomp.add_const 1).sub_const (θ ^ 2)
      · simpa using hasDerivAt_const s (-2 * θ)
    have hprod : HasDerivAt (fun t ↦ deriv u t • coordPartial 0 Ψ₂ ![u t, θ])
        (deriv u s • deriv u s • secondPartial 0 0 Ψ₂ ![u s, θ] +
          deriv (deriv u) s • coordPartial 0 Ψ₂ ![u s, θ]) s := hu1_d.smul hΨ2_slice_d
    rw [secondPartial_def, coordPartial_def]
    dsimp only [Matrix.cons_val_zero]
    rw [(h0_ev θ).deriv_eq, hprod.deriv]
    simp [smul_smul, pow_two, add_comm]
  · have hev : (fun t ↦ coordPartial 1 Ψ₂ ![u t, θ]) =
        fun t ↦ ![-2 * u t * θ, -2 * u t * θ, -2 * u t] := by
      ext t c; exact congr_fun (hΨ2_c1 (u t) θ) c
    have hd : HasDerivAt (fun t ↦ coordPartial 1 Ψ₂ ![u t, θ])
        (deriv u s • secondPartial 0 1 Ψ₂ ![u s, θ]) s := by
      rw [hev, hΨ2_01]; refine hasDerivAt_pi.mpr fun c ↦ ?_
      rcases fin3_cases c with rfl | rfl | rfl
      · simpa using ((hu0_d.const_mul (-2)).mul_const θ).congr_deriv (by simp; ring)
      · simpa using ((hu0_d.const_mul (-2)).mul_const θ).congr_deriv (by simp; ring)
      · simpa using (hu0_d.const_mul (-2)).congr_deriv (by simp; ring)
    rw [secondPartial_def, coordPartial_def]
    dsimp only [Matrix.cons_val_zero]
    rw [(h1_ev θ).deriv_eq, hd.deriv]
  · have heq : (fun v ↦ coordPartial 0 Φ (Function.update ![s, θ] 1 v)) =
        fun v ↦ deriv u s • coordPartial 0 Ψ₂ ![u s, v] := by
      ext v c; rw [fin2_update_one]
      exact congr_fun (typeIIIParam_coordPartial_reparam hf hg hp hs_ab v).1 c
    have hd : HasDerivAt (fun v ↦ coordPartial 0 Ψ₂ ![u s, v])
        (secondPartial 1 0 Ψ₂ ![u s, θ]) θ := by
      have heq2 : (fun v ↦ coordPartial 0 Ψ₂ ![u s, v]) =
          fun v ↦ ![deriv k (u s) - 1 - v ^ 2, deriv k (u s) + 1 - v ^ 2, v * (-2 : ℝ)] := by
        ext v c; rw [hΨ2_c0 (u s) hus_cd v]; rcases fin3_cases c with rfl | rfl | rfl <;> simp; ring
      rw [heq2, hΨ2_10]; refine hasDerivAt_pi.mpr fun c ↦ ?_
      rcases fin3_cases c with rfl | rfl | rfl
      · simpa using (hasDerivAt_const θ (deriv k (u s) - 1)).fun_sub (hasDerivAt_pow 2 θ)
      · simpa using (hasDerivAt_const θ (deriv k (u s) + 1)).fun_sub (hasDerivAt_pow 2 θ)
      · simpa using ((hasDerivAt_id θ).mul_const (-2 : ℝ)).congr_deriv (by simp)
    rw [secondPartial_def, coordPartial_def, heq]
    exact (hd.const_smul (deriv u s)).deriv
  · have heq : (fun v ↦ coordPartial 1 Φ (Function.update ![s, θ] 1 v)) =
        fun v ↦ coordPartial 1 Ψ₂ ![u s, v] := by
      ext v c; rw [fin2_update_one]
      exact congr_fun (typeIIIParam_coordPartial_reparam hf hg hp hs_ab v).2 c
    have heq2 : (fun v ↦ coordPartial 1 Ψ₂ ![u s, v]) =
        fun v ↦ coordPartial 1 Ψ₂ (Function.update ![u s, θ] 1 v) := by
      ext v c; rw [fin2_update_one]
    rw [secondPartial_def, coordPartial_def, heq, heq2]; rfl

/-! ### 1. Transfer of Fundamental Forms and Curvatures -/

/-- Matrix transfer of `firstFundForm` between `typeIIIGenParam f g` under `lorentzPPMSign` and
`typeIIIParam k` under `lorentzMPPSign` with `D = diag(u'(s), 1)`. -/
theorem typeIIIGenParam_firstFundForm_transfer {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    let D := Matrix.diagonal ![deriv u s, (1 : ℝ)]
    firstFundForm lorentzPPMSign (typeIIIGenParam f g) ![s, θ] =
      D * firstFundForm lorentzMPPSign (typeIIIParam k) ![u s, θ] * D := by
  intro u k D
  have hcp := typeIIIParam_coordPartial_reparam hf hg hp hs θ
  have hlin : ∀ i, coordPartial i (fun y ↦ swapCoordEquiv (typeIIIGenParam f g y)) ![s, θ] =
      swapCoordEquiv (coordPartial i (typeIIIGenParam f g) ![s, θ]) :=
    fun i ↦ coordPartial_swapCoordEquiv_typeIIIGenParam hf hg i hs
  have hcol0 : coordPartial 0 (fun y ↦ swapCoordEquiv (typeIIIGenParam f g y)) ![s, θ] =
      deriv u s • coordPartial 0 (typeIIIParam k) ![u s, θ] := hcp.1
  have hcol1 : coordPartial 1 (fun y ↦ swapCoordEquiv (typeIIIGenParam f g y)) ![s, θ] =
      coordPartial 1 (typeIIIParam k) ![u s, θ] := hcp.2
  ext i j
  rw [firstFundForm_apply, ← signedInner_swapCoordEquiv_ppm_mpp, ← hlin i, ← hlin j]
  dsimp only [D]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [hcol0, hcol1, signedInner_smul_left, signedInner_smul_right,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
      ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.cons_val_zero,
      Matrix.cons_val_one, firstFundForm_apply, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul] <;> ring

/-- Transfer of `secondFundForm` between `typeIIIGenParam f g` and `typeIIIParam k` with
constant normal sign `σN ∈ {1, -1}`. -/
theorem typeIIIGenParam_secondFundForm_transfer {a b a' b' : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (hq : ∀ t ∈ Set.Ioo a b, deriv f t + deriv g t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    {s : ℝ} (hs : s ∈ Set.Ioo a' b') (θ : ℝ) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    let D := Matrix.diagonal ![deriv u s, (1 : ℝ)]
    let σN : ℝ := if 0 < deriv g ((a + b) / 2) - deriv f ((a + b) / 2) then 1 else -1
    secondFundForm lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g) ![s, θ] =
      σN • (D * secondFundForm lorentzMPPSign (typeIIIParam k)
        (typeIIINormal k) ![u s, θ] * D) := by
  intro u k D σN
  have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩
  have him := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
  set c' := min (u a') (u b'); set d' := max (u a') (u b')
  have hus_cd : u s ∈ Set.Ioo c' d' := by rw [← him.2.1]; exact ⟨s, hs, rfl⟩
  have hdk0 : deriv k (u s) ≠ 0 := by
    rw [(typeIIIGenReparamK_hasDerivAt hf hg hp hs_ab).deriv]
    exact div_ne_zero (hq s hs_ab) (hp s hs_ab)
  have horth0 := (typeIIIParam_isUnitNormalAt him.2.2.1 hus_cd hdk0 θ).orthogonal 0
  have hsp := typeIIIParam_secondPartial_reparam hf hg hp haa' ha'b' hb'b hs θ
  have hlin2 : ∀ i j, secondPartial i j (fun y ↦ swapCoordEquiv (typeIIIGenParam f g y)) ![s, θ] =
      swapCoordEquiv (secondPartial i j (typeIIIGenParam f g) ![s, θ]) :=
    fun i j ↦ secondPartial_swapCoordEquiv_typeIIIGenParam hf hg i j hs_ab θ
  have hN := swapCoordEquiv_typeIIIGenNormal_eq_typeIIINormal hf hg hp hs_ab θ
  ext i j
  rw [secondFundForm_apply, ← signedInner_swapCoordEquiv_ppm_mpp, ← hlin2 i j, hN,
    signedInner_smul_right]
  dsimp only [D]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
    Fin.sum_univ_two, secondFundForm_apply]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · rw [hsp.1, signedInner_add_left, signedInner_smul_left, signedInner_smul_left, horth0,
      mul_zero, add_zero]
    simp only [Matrix.cons_val_zero, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
      mul_zero, zero_mul, add_zero]
    ring
  · rw [hsp.2.1, signedInner_smul_left]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_ne_one, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
    ring
  · rw [hsp.2.2.1, signedInner_smul_left]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, one_mul]
    ring
  · rw [hsp.2.2.2]; dsimp only [σN, k, u]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_ne_one,
      one_ne_zero, ↓reduceIte, mul_zero, zero_mul, zero_add, mul_one, one_mul]

/-- Curvature transfer: `gaussCurv` is identical and `meanCurv` differs by the constant sign
`σN ∈ {1, -1}` under `swapCoordEquiv` and `u`. -/
theorem typeIIIGenParam_curvatures_transfer {a b a' b' : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (hq : ∀ t ∈ Set.Ioo a b, deriv f t + deriv g t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    {s : ℝ} (hs : s ∈ Set.Ioo a' b') (θ : ℝ) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    let σN : ℝ := if 0 < deriv g ((a + b) / 2) - deriv f ((a + b) / 2) then 1 else -1
    gaussCurv lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g) ![s, θ] =
      gaussCurv lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![u s, θ] ∧
    meanCurv lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g) ![s, θ] =
      σN * meanCurv lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![u s, θ] := by
  intro u k σN
  have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩
  have hu'0 : deriv u s ≠ 0 := by
    rw [typeIIIGenReparamU_deriv hf hg hs_ab]; exact div_ne_zero (hp s hs_ab) two_ne_zero
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![deriv u s, (1 : ℝ)]
  have hDdet : D.det = deriv u s := by
    dsimp only [D]; rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hDinv : D * Matrix.diagonal ![(deriv u s)⁻¹, (1 : ℝ)] = 1 := by
    dsimp [D]; rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hu'0]
  have hDinv' : D⁻¹ = Matrix.diagonal ![(deriv u s)⁻¹, (1 : ℝ)] := Matrix.inv_eq_right_inv hDinv
  have hσ2 : σN ^ 2 = 1 := by dsimp [σN]; split_ifs <;> norm_num
  have hI := typeIIIGenParam_firstFundForm_transfer hf hg hp hs_ab θ
  have hII := typeIIIGenParam_secondFundForm_transfer hf hg hp hq haa' ha'b' hb'b hs θ
  have hN := swapCoordEquiv_typeIIIGenNormal_eq_typeIIINormal hf hg hp hs_ab θ
  have hnn : signedInner lorentzPPMSign (typeIIIGenNormal f g ![s, θ])
        (typeIIIGenNormal f g ![s, θ]) =
      signedInner lorentzMPPSign (typeIIINormal k ![u s, θ]) (typeIIINormal k ![u s, θ]) := by
    rw [← signedInner_swapCoordEquiv_ppm_mpp, hN, signedInner_smul_left, signedInner_smul_right]
    calc σN * (σN * signedInner lorentzMPPSign (typeIIINormal k ![u s, θ])
          (typeIIINormal k ![u s, θ])) =
        σN ^ 2 * signedInner lorentzMPPSign (typeIIINormal k ![u s, θ])
          (typeIIINormal k ![u s, θ]) := by ring
      _ = _ := by rw [hσ2, one_mul]
  have hdetI : (firstFundForm lorentzPPMSign (typeIIIGenParam f g) ![s, θ]).det =
      deriv u s ^ 2 * (firstFundForm lorentzMPPSign (typeIIIParam k) ![u s, θ]).det := by
    rw [hI, Matrix.det_mul, Matrix.det_mul, hDdet]; ring
  have hdetII : (secondFundForm lorentzPPMSign (typeIIIGenParam f g)
        (typeIIIGenNormal f g) ![s, θ]).det =
      deriv u s ^ 2 * (secondFundForm lorentzMPPSign (typeIIIParam k)
        (typeIIINormal k) ![u s, θ]).det := by
    rw [hII, Matrix.det_smul, Fintype.card_fin, hσ2, one_mul,
      Matrix.det_mul, Matrix.det_mul, hDdet]; ring
  refine ⟨?_, ?_⟩
  · rw [gaussCurv_def, gaussCurv_def, hnn, hdetI, hdetII]
    by_cases hd0 : (firstFundForm lorentzMPPSign (typeIIIParam k) ![u s, θ]).det = 0
    · simp [hd0]
    · field_simp [hu'0]
  · set I₂ := firstFundForm lorentzMPPSign (typeIIIParam k) ![u s, θ]
    set II₂ := secondFundForm lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![u s, θ]
    have hDu : IsUnit D.det := isUnit_iff_ne_zero.mpr (by rw [hDdet]; exact hu'0)
    have hI0_eq : (firstFundForm lorentzPPMSign (typeIIIGenParam f g) ![s, θ])⁻¹ =
        D⁻¹ * I₂⁻¹ * D⁻¹ := by
      rw [hI, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDinv', ← Matrix.mul_assoc]
    have hS : shapeOp lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g) ![s, θ] =
        σN • (D⁻¹ * shapeOp lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![u s, θ] * D) := by
      rw [shapeOp_def, shapeOp_def, hI0_eq, hII, Matrix.mul_smul]
      congr 1
      calc (D⁻¹ * I₂⁻¹ * D⁻¹) * (D * II₂ * D)
          = D⁻¹ * I₂⁻¹ * ((D⁻¹ * D) * (II₂ * D)) := by simp only [Matrix.mul_assoc]
        _ = D⁻¹ * (I₂⁻¹ * II₂) * D := by
            rw [Matrix.nonsing_inv_mul _ hDu, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    have htr : (D⁻¹ * shapeOp lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![u s, θ] *
          D).trace =
        (shapeOp lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![u s, θ]).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hDu, Matrix.one_mul]
    rw [meanCurv_def, meanCurv_def, hnn, hS, Matrix.trace_smul, smul_eq_mul, htr]; ring

/-! ### 2. Transfer of Geometric Predicates on Subintervals `(a', b')` -/

/-- Equivalence of `IsNonParabolicOn` between `typeIIIGenParam f g` on `paramRect (Ioo a' b') J`
and `typeIIIParam k` on `paramRect (Ioo c' d') J`. -/
theorem typeIIIGen_isNonParabolicOn_iff {a b a' b' : ℝ} {f g : ℝ → ℝ} {J : Set ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hh0 : ∀ t ∈ Set.Ioo a b, f t - g t ≠ 0)
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (hq : ∀ t ∈ Set.Ioo a b, deriv f t + deriv g t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hNunit : ∀ y ∈ paramRect (Set.Ioo a b) J,
      IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N y) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N (paramRect (Set.Ioo a' b') J) ↔
      IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
        (paramRect (Set.Ioo (min (u a') (u b')) (max (u a') (u b'))) J) := by
  intro u k
  have hsub : paramRect (Set.Ioo a' b') J ⊆ paramRect (Set.Ioo a b) J := fun y hy ↦
    mem_paramRect_iff.mpr ⟨⟨lt_trans haa' (mem_paramRect_iff.mp hy).1.1,
      lt_trans (mem_paramRect_iff.mp hy).1.2 hb'b⟩, (mem_paramRect_iff.mp hy).2⟩
  have hdet : ∀ t ∈ Set.Ioo a b, deriv g t ^ 2 - deriv f t ^ 2 ≠ 0 := fun t ht ↦ by
    rw [show deriv g t ^ 2 - deriv f t ^ 2 = (deriv g t - deriv f t) * (deriv f t + deriv g t) by
      ring]
    exact mul_ne_zero (hp t ht) (hq t ht)
  have hN0 := isNonParabolicOn_typeIIIGenNormal_iff (J := J)
    (hf.mono fun t ht ↦ ⟨lt_trans haa' ht.1, lt_trans ht.2 hb'b⟩)
    (hg.mono fun t ht ↦ ⟨lt_trans haa' ht.1, lt_trans ht.2 hb'b⟩)
    (fun t ht ↦ hh0 t ⟨lt_trans haa' ht.1, lt_trans ht.2 hb'b⟩)
    (fun t ht ↦ hdet t ⟨lt_trans haa' ht.1, lt_trans ht.2 hb'b⟩)
    fun y hy ↦ hNunit y (hsub hy)
  have him := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
  have hk_ne := typeIIIGenReparam_image_Ioo_ne_zero hf hg hh0 hp hq haa' ha'b' hb'b
  have hpt : ∀ {s : ℝ} (hs : s ∈ Set.Ioo a' b') (θ : ℝ),
      (IsNonDegenerateAt lorentzPPMSign (typeIIIGenParam f g) ![s, θ] ∧
        IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g) ![s, θ] ∧
        gaussCurv lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g) ![s, θ] ≠ 0) ↔
      (IsNonDegenerateAt lorentzMPPSign (typeIIIParam k) ![u s, θ] ∧
        IsUnitNormalAt lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![u s, θ] ∧
        gaussCurv lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![u s, θ] ≠ 0) := by
    intro s hs θ
    have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩
    have hus_cd : u s ∈ Set.Ioo (min (u a') (u b')) (max (u a') (u b')) := by
      rw [← him.2.1]; exact ⟨s, hs, rfl⟩
    have hI := typeIIIGenParam_firstFundForm_transfer hf hg hp hs_ab θ
    have hDdet : (Matrix.diagonal ![deriv u s, (1 : ℝ)]).det = deriv u s := by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp
    have hu'0 : deriv u s ≠ 0 := by
      rw [typeIIIGenReparamU_deriv hf hg hs_ab]; exact div_ne_zero (hp s hs_ab) two_ne_zero
    have hnd_iff : IsNonDegenerateAt lorentzPPMSign (typeIIIGenParam f g) ![s, θ] ↔
        IsNonDegenerateAt lorentzMPPSign (typeIIIParam k) ![u s, θ] := by
      simp only [isNonDegenerateAt_iff]
      rw [hI, Matrix.det_mul, Matrix.det_mul, hDdet]
      exact ⟨fun h h0 ↦ h (by rw [h0, mul_zero, zero_mul]),
        fun h ↦ mul_ne_zero (mul_ne_zero hu'0 h) hu'0⟩
    have hK := (typeIIIGenParam_curvatures_transfer hf hg hp hq haa' ha'b' hb'b hs θ).1
    refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨hnd_iff.mp h1,
        typeIIIParam_isUnitNormalAt him.2.2.1 hus_cd (hk_ne (u s) hus_cd).2 θ, by rwa [← hK]⟩,
      fun ⟨h1, _, h3⟩ ↦ ⟨hnd_iff.mpr h1,
        typeIIIGenParam_isUnitNormalAt hf hg hs_ab (hdet s hs_ab) θ, by rwa [hK]⟩⟩
  rw [hN0, isNonParabolicOn_iff, isNonParabolicOn_iff]
  constructor
  · intro h y hy; rw [mem_paramRect_iff] at hy
    obtain ⟨s, hs, hsu⟩ := by rw [← him.2.1] at hy; exact hy.1
    rw [← fin2_eta y, ← hsu]
    exact (hpt hs (y 1)).mp (h ![s, y 1] (mem_paramRect_iff.mpr ⟨hs, hy.2⟩))
  · intro h y hy; rw [mem_paramRect_iff] at hy
    have hus : u (y 0) ∈ Set.Ioo (min (u a') (u b')) (max (u a') (u b')) := by
      rw [← him.2.1]; exact ⟨y 0, hy.1, rfl⟩
    rw [← fin2_eta y]
    exact (hpt hy.1 (y 1)).mpr (h ![u (y 0), y 1] (mem_paramRect_iff.mpr ⟨hus, hy.2⟩))

/-- Equivalence of `IsMinimalHypersurfaceOn` between `typeIIIGenParam f g` on
`paramRect (Ioo a' b') J` and `typeIIIParam k` on `paramRect (Ioo c' d') J`. -/
theorem typeIIIGen_isMinimal_iff {a b a' b' : ℝ} {f g : ℝ → ℝ} {J : Set ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hh0 : ∀ t ∈ Set.Ioo a b, f t - g t ≠ 0)
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (hq : ∀ t ∈ Set.Ioo a b, deriv f t + deriv g t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hNunit : ∀ y ∈ paramRect (Set.Ioo a b) J,
      IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N y) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    IsMinimalHypersurfaceOn lorentzPPMSign (typeIIIGenParam f g) N (paramRect (Set.Ioo a' b') J) ↔
      IsMinimalHypersurfaceOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
        (paramRect (Set.Ioo (min (u a') (u b')) (max (u a') (u b'))) J) := by
  intro u k
  have hsub : paramRect (Set.Ioo a' b') J ⊆ paramRect (Set.Ioo a b) J := fun y hy ↦
    mem_paramRect_iff.mpr ⟨⟨lt_trans haa' (mem_paramRect_iff.mp hy).1.1,
      lt_trans (mem_paramRect_iff.mp hy).1.2 hb'b⟩, (mem_paramRect_iff.mp hy).2⟩
  have hdet : ∀ t ∈ Set.Ioo a b, deriv g t ^ 2 - deriv f t ^ 2 ≠ 0 := fun t ht ↦ by
    rw [show deriv g t ^ 2 - deriv f t ^ 2 = (deriv g t - deriv f t) * (deriv f t + deriv g t) by
      ring]
    exact mul_ne_zero (hp t ht) (hq t ht)
  have him := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
  have hk_ne := typeIIIGenReparam_image_Ioo_ne_zero hf hg hh0 hp hq haa' ha'b' hb'b
  let σN : ℝ := if 0 < deriv g ((a + b) / 2) - deriv f ((a + b) / 2) then 1 else -1
  have hσN : σN ≠ 0 := by dsimp [σN]; split_ifs <;> norm_num
  have hpt : ∀ {s : ℝ} (hs : s ∈ Set.Ioo a' b') {θ : ℝ} (hθ : θ ∈ J),
      (IsNonDegenerateAt lorentzPPMSign (typeIIIGenParam f g) ![s, θ] ∧
        IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N ![s, θ] ∧
        meanCurv lorentzPPMSign (typeIIIGenParam f g) N ![s, θ] = 0) ↔
      (IsNonDegenerateAt lorentzMPPSign (typeIIIParam k) ![u s, θ] ∧
        IsUnitNormalAt lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![u s, θ] ∧
        meanCurv lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![u s, θ] = 0) := by
    intro s hs θ hθ
    have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩
    have hmem : ![s, θ] ∈ paramRect (Set.Ioo a b) J := mem_paramRect_iff.mpr ⟨hs_ab, hθ⟩
    have hus_cd : u s ∈ Set.Ioo (min (u a') (u b')) (max (u a') (u b')) := by
      rw [← him.2.1]; exact ⟨s, hs, rfl⟩
    have hI := typeIIIGenParam_firstFundForm_transfer hf hg hp hs_ab θ
    have hDdet : (Matrix.diagonal ![deriv u s, (1 : ℝ)]).det = deriv u s := by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp
    have hu'0 : deriv u s ≠ 0 := by
      rw [typeIIIGenReparamU_deriv hf hg hs_ab]; exact div_ne_zero (hp s hs_ab) two_ne_zero
    have hnd_iff : IsNonDegenerateAt lorentzPPMSign (typeIIIGenParam f g) ![s, θ] ↔
        IsNonDegenerateAt lorentzMPPSign (typeIIIParam k) ![u s, θ] := by
      simp only [isNonDegenerateAt_iff]
      rw [hI, Matrix.det_mul, Matrix.det_mul, hDdet]
      exact ⟨fun h h0 ↦ h (by rw [h0, mul_zero, zero_mul]),
        fun h ↦ mul_ne_zero (mul_ne_zero hu'0 h) hu'0⟩
    have hH0 : meanCurv lorentzPPMSign (typeIIIGenParam f g) N ![s, θ] = 0 ↔
        meanCurv lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g) ![s, θ] = 0 := by
      rcases typeIIIGenNormal_eq_or_neg hf hg hs_ab (hh0 s hs_ab) (hdet s hs_ab) θ
          (hNunit ![s, θ] hmem) with heq | heq
      · simp only [meanCurv_def, secondFundForm_def, shapeOp_def, heq]
      · have heq2 : secondFundForm lorentzPPMSign (typeIIIGenParam f g) N ![s, θ] =
            -secondFundForm lorentzPPMSign (typeIIIGenParam f g)
              (typeIIIGenNormal f g) ![s, θ] := by
          ext i j; simp [secondFundForm_apply, heq]
        simp only [meanCurv_def, shapeOp_def, heq, heq2, Matrix.trace_neg,
          signedInner_neg_left, signedInner_neg_right, neg_neg, neg_div, mul_neg, neg_eq_zero]
    have hHtr := (typeIIIGenParam_curvatures_transfer hf hg hp hq haa' ha'b' hb'b hs θ).2
    refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨hnd_iff.mp h1,
        typeIIIParam_isUnitNormalAt him.2.2.1 hus_cd (hk_ne (u s) hus_cd).2 θ, ?_⟩,
      fun ⟨h1, _, h3⟩ ↦ ⟨hnd_iff.mpr h1, hNunit ![s, θ] hmem, ?_⟩⟩
    · have h4 := hH0.mp h3; rw [hHtr] at h4; exact (mul_eq_zero.mp h4).resolve_left hσN
    · apply hH0.mpr; rw [hHtr, h3, mul_zero]
  simp only [isMinimalHypersurfaceOn_iff]
  constructor
  · intro h y hy; rw [mem_paramRect_iff] at hy
    obtain ⟨s, hs, hsu⟩ := by rw [← him.2.1] at hy; exact hy.1
    rw [← fin2_eta y, ← hsu]
    exact (hpt hs hy.2).mp (h ![s, y 1] (mem_paramRect_iff.mpr ⟨hs, hy.2⟩))
  · intro h y hy; rw [mem_paramRect_iff] at hy
    have hus : u (y 0) ∈ Set.Ioo (min (u a') (u b')) (max (u a') (u b')) := by
      rw [← him.2.1]; exact ⟨y 0, hy.1, rfl⟩
    rw [← fin2_eta y]
    exact (hpt hy.1 hy.2).mpr (h ![u (y 0), y 1] (mem_paramRect_iff.mpr ⟨hus, hy.2⟩))

/-- Equivalence of `IsOnPseudosphere` between `typeIIIGenParam f g` and `typeIIIParam k`. -/
theorem typeIIIGen_isOnPseudosphere_iff {a b a' b' c : ℝ} {f g : ℝ → ℝ} {J : Set ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    IsOnPseudosphere lorentzPPMSign (typeIIIGenParam f g) (paramRect (Set.Ioo a' b') J) c ↔
      IsOnPseudosphere lorentzMPPSign (typeIIIParam k)
        (paramRect (Set.Ioo (min (u a') (u b')) (max (u a') (u b'))) J) c := by
  intro u k
  have him := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
  simp only [isOnPseudosphere_iff]
  constructor
  · intro h y hy; rw [mem_paramRect_iff] at hy
    obtain ⟨s, hs, hsu⟩ := by rw [← him.2.1] at hy; exact hy.1
    have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩
    rw [← fin2_eta y, ← hsu, ← swapCoordEquiv_typeIIIGenParam_eq_typeIIIParam hf hg hp hs_ab (y 1),
      swapCoordEquiv_mem_pseudoSphere_iff]
    exact h ![s, y 1] (mem_paramRect_iff.mpr ⟨hs, hy.2⟩)
  · intro h y hy; rw [mem_paramRect_iff] at hy
    have hs_ab : y 0 ∈ Set.Ioo a b := ⟨lt_trans haa' hy.1.1, lt_trans hy.1.2 hb'b⟩
    have hus : u (y 0) ∈ Set.Ioo (min (u a') (u b')) (max (u a') (u b')) := by
      rw [← him.2.1]; exact ⟨y 0, hy.1, rfl⟩
    rw [← fin2_eta y, ← swapCoordEquiv_mem_pseudoSphere_iff,
      swapCoordEquiv_typeIIIGenParam_eq_typeIIIParam hf hg hp hs_ab (y 1)]
    exact h ![u (y 0), y 1] (mem_paramRect_iff.mpr ⟨hus, hy.2⟩)

/-- Equivalence of `IsOnHyperbolicSpace` between `typeIIIGenParam f g` and `typeIIIParam k`. -/
theorem typeIIIGen_isOnHyperbolicSpace_iff {a b a' b' c : ℝ} {f g : ℝ → ℝ} {J : Set ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    IsOnHyperbolicSpace lorentzPPMSign (typeIIIGenParam f g) (paramRect (Set.Ioo a' b') J) c ↔
      IsOnHyperbolicSpace lorentzMPPSign (typeIIIParam k)
        (paramRect (Set.Ioo (min (u a') (u b')) (max (u a') (u b'))) J) c := by
  intro u k
  have him := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
  simp only [isOnHyperbolicSpace_iff]
  constructor
  · intro h y hy; rw [mem_paramRect_iff] at hy
    obtain ⟨s, hs, hsu⟩ := by rw [← him.2.1] at hy; exact hy.1
    have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩
    rw [← fin2_eta y, ← hsu, ← swapCoordEquiv_typeIIIGenParam_eq_typeIIIParam hf hg hp hs_ab (y 1),
      swapCoordEquiv_mem_pseudoHyperbolicSphere_iff]
    exact h ![s, y 1] (mem_paramRect_iff.mpr ⟨hs, hy.2⟩)
  · intro h y hy; rw [mem_paramRect_iff] at hy
    have hs_ab : y 0 ∈ Set.Ioo a b := ⟨lt_trans haa' hy.1.1, lt_trans hy.1.2 hb'b⟩
    have hus : u (y 0) ∈ Set.Ioo (min (u a') (u b')) (max (u a') (u b')) := by
      rw [← him.2.1]; exact ⟨y 0, hy.1, rfl⟩
    rw [← fin2_eta y, ← swapCoordEquiv_mem_pseudoHyperbolicSphere_iff,
      swapCoordEquiv_typeIIIGenParam_eq_typeIIIParam hf hg hp hs_ab (y 1)]
    exact h ![u (y 0), y 1] (mem_paramRect_iff.mpr ⟨hus, hy.2⟩)

/-! ### 3. Third Fundamental Form, `Δ^{III} x`, and `IsCoordFiniteTypeIII` Transfer -/

private lemma typeIIINormal_differentiableAt_slice_r {c' d' r : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo c' d')) (hr : r ∈ Set.Ioo c' d')
    (hk'0 : deriv k r ≠ 0) (θ : ℝ) :
    DifferentiableAt ℝ (fun t ↦ typeIIINormal k ![t, θ]) r := by
  have hk1_d := contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hr
  rcases lt_or_gt_of_ne hk'0 with hneg | hpos
  · have hev : (fun t ↦ typeIIINormal k ![t, θ]) =ᶠ[nhds r] fun t ↦
        let w := Real.sqrt (-deriv k t)
        ![(θ ^ 2 + 1) / (2 * w) - w / 2, (θ ^ 2 - 1) / (2 * w) - w / 2, θ / w] := by
      filter_upwards [hk1_d.continuousAt.eventually (gt_mem_nhds hneg)] with t ht
      rw [typeIIINormal_eq_timelike (y := ![t, θ]) (by simpa using ht), typeIIITimelikeNormal_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hw : DifferentiableAt ℝ (fun t ↦ Real.sqrt (-deriv k t)) r :=
      (HasDerivAt.sqrt hk1_d.hasDerivAt.fun_neg (neg_ne_zero.mpr hk'0)).differentiableAt
    have hw0 : Real.sqrt (-deriv k r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hneg))
    refine differentiableAt_pi.mpr fun c ↦ ?_; rcases fin3_cases c with rfl | rfl | rfl
    · exact ((differentiableAt_const _).fun_div (hw.const_mul 2)
        (mul_ne_zero two_ne_zero hw0)).fun_sub (hw.div_const 2)
    · exact ((differentiableAt_const _).fun_div (hw.const_mul 2)
        (mul_ne_zero two_ne_zero hw0)).fun_sub (hw.div_const 2)
    · exact (differentiableAt_const _).fun_div hw hw0
  · have hev : (fun t ↦ typeIIINormal k ![t, θ]) =ᶠ[nhds r] fun t ↦
        let w := Real.sqrt (deriv k t)
        ![(θ ^ 2 + 1) / (2 * w) + w / 2, (θ ^ 2 - 1) / (2 * w) + w / 2, θ / w] := by
      filter_upwards [hk1_d.continuousAt.eventually (lt_mem_nhds hpos)] with t ht
      rw [typeIIINormal_eq_spacelike (y := ![t, θ]) (by simpa using ht),
        typeIIISpacelikeNormal_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hw : DifferentiableAt ℝ (fun t ↦ Real.sqrt (deriv k t)) r :=
      (HasDerivAt.sqrt hk1_d.hasDerivAt hk'0).differentiableAt
    have hw0 : Real.sqrt (deriv k r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    refine differentiableAt_pi.mpr fun c ↦ ?_; rcases fin3_cases c with rfl | rfl | rfl
    · exact ((differentiableAt_const _).fun_div (hw.const_mul 2)
        (mul_ne_zero two_ne_zero hw0)).fun_add (hw.div_const 2)
    · exact ((differentiableAt_const _).fun_div (hw.const_mul 2)
        (mul_ne_zero two_ne_zero hw0)).fun_add (hw.div_const 2)
    · exact (differentiableAt_const _).fun_div hw hw0

private lemma typeIIINormal_differentiableAt_slice_theta (k : ℝ → ℝ) (r θ : ℝ) :
    DifferentiableAt ℝ (fun v ↦ typeIIINormal k ![r, v]) θ := by
  by_cases hpos : 0 < deriv k r
  · rw [show (fun v ↦ typeIIINormal k ![r, v]) = fun v ↦
        let w := Real.sqrt (deriv k r)
        ![(v ^ 2 + 1) / (2 * w) + w / 2, (v ^ 2 - 1) / (2 * w) + w / 2, v / w] from
      funext fun v ↦ by simp [typeIIINormal_eq_spacelike (y := ![r, v]) hpos,
        typeIIISpacelikeNormal_def]]
    refine differentiableAt_pi.mpr fun c ↦ ?_; rcases fin3_cases c with rfl | rfl | rfl
    · exact (((differentiableAt_id.pow 2).add_const 1).div_const _).add_const _
    · exact (((differentiableAt_id.pow 2).sub_const 1).div_const _).add_const _
    · exact differentiableAt_id.div_const _
  · rw [show (fun v ↦ typeIIINormal k ![r, v]) = fun v ↦
        let w := Real.sqrt (-deriv k r)
        ![(v ^ 2 + 1) / (2 * w) - w / 2, (v ^ 2 - 1) / (2 * w) - w / 2, v / w] from
      funext fun v ↦ by simp [typeIIINormal_def, hpos, typeIIITimelikeNormal_def]]
    refine differentiableAt_pi.mpr fun c ↦ ?_; rcases fin3_cases c with rfl | rfl | rfl
    · exact (((differentiableAt_id.pow 2).add_const 1).div_const _).sub_const _
    · exact (((differentiableAt_id.pow 2).sub_const 1).div_const _).sub_const _
    · exact differentiableAt_id.div_const _

/-- Transfer of `thirdFundForm` between `typeIIIGenNormal f g` under `lorentzPPMSign` and
`typeIIINormal k` under `lorentzMPPSign` on `(a', b')`. -/
theorem typeIIIGen_thirdFundForm_transfer {a b a' b' : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (hq : ∀ t ∈ Set.Ioo a b, deriv f t + deriv g t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    {s : ℝ} (hs : s ∈ Set.Ioo a' b') (θ : ℝ) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    thirdFundForm lorentzPPMSign (typeIIIGenNormal f g) ![s, θ] =
      Matrix.diagonal
        ![deriv u s ^ 2 * (thirdFundForm lorentzMPPSign (typeIIINormal k) ![u s, θ]) 0 0,
          (thirdFundForm lorentzMPPSign (typeIIINormal k) ![u s, θ]) 1 1] := by
  intro u k
  have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩
  have hdet : ∀ t ∈ Set.Ioo a b, deriv g t ^ 2 - deriv f t ^ 2 ≠ 0 := fun t ht ↦ by
    rw [show deriv g t ^ 2 - deriv f t ^ 2 = (deriv g t - deriv f t) * (deriv f t + deriv g t) by
      ring]
    exact mul_ne_zero (hp t ht) (hq t ht)
  have him := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
  set c' := min (u a') (u b'); set d' := max (u a') (u b')
  have hus_cd : u s ∈ Set.Ioo c' d' := by rw [← him.2.1]; exact ⟨s, hs, rfl⟩
  have hdk : deriv k (u s) ≠ 0 := by
    rw [(typeIIIGenReparamK_hasDerivAt hf hg hp hs_ab).deriv]
    exact div_ne_zero (hq s hs_ab) (hp s hs_ab)
  have hN0_diff : ∀ i : Fin 2, DifferentiableAt ℝ
      (fun t ↦ typeIIIGenNormal f g (Function.update ![s, θ] i t)) ((![s, θ] : Fin 2 → ℝ) i) :=
    fun i ↦ typeIIIGenNormal_differentiableAt_slice hf hg hdet hs_ab i
  let σN : ℝ := if 0 < deriv g ((a + b) / 2) - deriv f ((a + b) / 2) then 1 else -1
  have hσ2 : σN ^ 2 = 1 := by dsimp [σN]; split_ifs <;> norm_num
  have hev_N : (fun y ↦ swapCoordEquiv (typeIIIGenNormal f g y)) =ᶠ[nhds ![s, θ]]
      σN • fun y ↦ typeIIINormal k ![u (y 0), y 1] := by
    have hy0 : ∀ᶠ y : Fin 2 → ℝ in nhds ![s, θ], y 0 ∈ Set.Ioo a b :=
      (continuous_apply 0).continuousAt.eventually (isOpen_Ioo.mem_nhds hs_ab)
    filter_upwards [hy0] with y hy
    rw [← fin2_eta y]
    exact swapCoordEquiv_typeIIIGenNormal_eq_typeIIINormal hf hg hp hy (y 1)
  have hIII_eq : thirdFundForm lorentzPPMSign (typeIIIGenNormal f g) ![s, θ] =
      thirdFundForm lorentzMPPSign (fun y ↦ typeIIINormal k ![u (y 0), y 1]) ![s, θ] := by
    have h_iso := thirdFundForm_comp_isometry
      (swapCoordEquiv : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
      signedInner_swapCoordEquiv_ppm_mpp hN0_diff
    have hev_N' : (fun y ↦ (swapCoordEquiv : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
        (typeIIIGenNormal f g y)) =ᶠ[nhds ![s, θ]] σN • fun y ↦ typeIIINormal k ![u (y 0), y 1] :=
      hev_N
    rw [← h_iso, thirdFundForm_congr_of_nhds hev_N', thirdFundForm_smul, hσ2, one_smul]
  have hu_d := (contDiffOn_diffAt (typeIIIGenReparamU_contDiffOn hf hg) (by norm_num)
    hs_ab).hasDerivAt
  have hN2_0 := (typeIIINormal_differentiableAt_slice_r him.2.2.1 hus_cd hdk θ).hasDerivAt
  have hN2_1 := (typeIIINormal_differentiableAt_slice_theta k (u s) θ).hasDerivAt
  have hcp0 : coordPartial 0 (fun y ↦ typeIIINormal k ![u (y 0), y 1]) ![s, θ] =
      deriv u s • coordPartial 0 (typeIIINormal k) ![u s, θ] := by
    have hcomp := hN2_0.scomp s hu_d
    have h1 : (fun t ↦ typeIIINormal k (Function.update ![u s, θ] 0 t)) =
        fun t ↦ typeIIINormal k ![t, θ] := funext fun t ↦ by rw [fin2_update_zero]
    have h0 : (fun t ↦ typeIIINormal k ![u ((Function.update ![s, θ] 0 t) 0),
        (Function.update ![s, θ] 0 t) 1]) = fun t ↦ typeIIINormal k ![u t, θ] := by
      ext t c; simp
    rw [coordPartial_def]; dsimp only [Matrix.cons_val_zero]
    rw [h0]
    change deriv ((fun t ↦ typeIIINormal k ![t, θ]) ∘ u) s = _
    rw [hcomp.deriv, coordPartial_def]; dsimp only [Matrix.cons_val_zero]
    rw [h1]
  have hcp1 : coordPartial 1 (fun y ↦ typeIIINormal k ![u (y 0), y 1]) ![s, θ] =
      coordPartial 1 (typeIIINormal k) ![u s, θ] := by
    have h0 : (fun v ↦ typeIIINormal k ![u ((Function.update ![s, θ] 1 v) 0),
        (Function.update ![s, θ] 1 v) 1]) = fun v ↦ typeIIINormal k ![u s, v] := by
      ext v c; simp
    have h1 : (fun v ↦ typeIIINormal k (Function.update ![u s, θ] 1 v)) =
        fun v ↦ typeIIINormal k ![u s, v] := funext fun v ↦ by rw [fin2_update_one]
    rw [coordPartial_def, h0, coordPartial_def, h1]; rfl
  have hdiag : thirdFundForm lorentzMPPSign (typeIIINormal k) ![u s, θ] =
      Matrix.diagonal
        ![(if 0 < deriv k (u s) then 1 else -1) *
            (deriv (deriv k) (u s) ^ 2 / (4 * deriv k (u s) ^ 2)),
          (if 0 < deriv k (u s) then 1 else -1) * (1 / deriv k (u s))] := by
    rcases lt_or_gt_of_ne hdk with hneg | hpos
    · simpa [not_lt.mpr (le_of_lt hneg)] using
        typeIIIParam_thirdFundForm (Or.inr rfl) him.2.2.1 hus_cd (by linarith) θ
    · simpa [hpos] using
        typeIIIParam_thirdFundForm (Or.inl rfl) him.2.2.1 hus_cd (by linarith) θ
  have h01 : (thirdFundForm lorentzMPPSign (typeIIINormal k) ![u s, θ]) 0 1 = 0 := by
    rw [hdiag]; simp
  have h10 : (thirdFundForm lorentzMPPSign (typeIIINormal k) ![u s, θ]) 1 0 = 0 := by
    rw [hdiag]; simp
  rw [hIII_eq]; ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · simp only [thirdFundForm_apply, hcp0, signedInner_smul_left, signedInner_smul_right,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero]; ring
  · simp only [thirdFundForm_apply] at h01 ⊢
    rw [hcp0, hcp1, signedInner_smul_left, h01, mul_zero]; simp
  · simp only [thirdFundForm_apply] at h10 ⊢
    rw [hcp0, hcp1, signedInner_smul_right, h10, mul_zero]; simp
  · simp only [thirdFundForm_apply, hcp1, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_zero]

/-- Transfer of `thirdFundLaplacianVec` between `typeIIIGenParam f g` (with any continuous unit
normal `N` and non-parabolic point `k''(u s) ≠ 0`) and `typeIIIParam k` under `swapCoordEquiv`. -/
theorem typeIIIGen_thirdFundLaplacianVec_transfer {a b a' b' : ℝ} {f g : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hh0 : ∀ t ∈ Set.Ioo a b, f t - g t ≠ 0)
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (hq : ∀ t ∈ Set.Ioo a b, deriv f t + deriv g t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hNcont : ContinuousOn N (paramRect (Set.Ioo a b) J))
    (hNunit : ∀ y ∈ paramRect (Set.Ioo a b) J,
      IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N y)
    {s : ℝ} (hs : s ∈ Set.Ioo a' b') {θ : ℝ} (hθ : θ ∈ J)
    (hk'' : deriv (deriv (typeIIIGenReparamK f g a b)) (typeIIIGenReparamU f g s) ≠ 0) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    swapCoordEquiv (thirdFundLaplacianVec lorentzPPMSign N (typeIIIGenParam f g) ![s, θ]) =
      thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k) ![u s, θ] := by
  intro u k
  have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩
  have him := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
  set c' := min (u a') (u b'); set d' := max (u a') (u b')
  have hus_cd : u s ∈ Set.Ioo c' d' := by rw [← him.2.1]; exact ⟨s, hs, rfl⟩
  have hdet : ∀ t ∈ Set.Ioo a b, deriv g t ^ 2 - deriv f t ^ 2 ≠ 0 := fun t ht ↦ by
    rw [show deriv g t ^ 2 - deriv f t ^ 2 = (deriv g t - deriv f t) * (deriv f t + deriv g t) by
      ring]
    exact mul_ne_zero (hp t ht) (hq t ht)
  have hk'0 : ∀ r ∈ Set.Ioo c' d', deriv k r ≠ 0 := fun r hr ↦
    (typeIIIGenReparam_image_Ioo_ne_zero hf hg hh0 hp hq haa' ha'b' hb'b r hr).2
  have hdk_sgn : (∀ r ∈ Set.Ioo c' d', 0 < deriv k r) ∨
      (∀ r ∈ Set.Ioo c' d', deriv k r < 0) := by
    have hk1_cd : ContinuousOn (deriv k) (Set.Ioo c' d') :=
      (him.2.2.1.deriv_of_isOpen isOpen_Ioo (m := 2) (by norm_num)).continuousOn
    rcases lt_or_gt_of_ne (hk'0 (u s) hus_cd) with hneg | hpos
    · right; intro r hr; by_contra! hge
      obtain ⟨w, hw, hw0⟩ := (isPreconnected_Ioo.image (deriv k) hk1_cd).ordConnected.out
        ⟨u s, hus_cd, rfl⟩ ⟨r, hr, rfl⟩ ⟨le_of_lt hneg, hge⟩
      exact hk'0 w hw hw0
    · left; intro r hr; by_contra! hle
      obtain ⟨w, hw, hw0⟩ := (isPreconnected_Ioo.image (deriv k) hk1_cd).ordConnected.out
        ⟨r, hr, rfl⟩ ⟨u s, hus_cd, rfl⟩ ⟨hle, le_of_lt hpos⟩
      exact hk'0 w hw hw0
  obtain ⟨σ, hσ, hσk⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ r ∈ Set.Ioo c' d', 0 < σ * deriv k r := by
    rcases hdk_sgn with hpos | hneg
    · exact ⟨1, Or.inl rfl, fun r hr ↦ by simpa using hpos r hr⟩
    · exact ⟨-1, Or.inr rfl, fun r hr ↦ by linarith [hneg r hr]⟩
  let a₀ : ℝ → ℝ := fun r ↦ σ * (deriv (deriv k) r ^ 2 / (4 * deriv k r ^ 2))
  let b₀ : ℝ → ℝ := fun r ↦ σ * (1 / deriv k r)
  have hu_cd := typeIIIGenReparamU_contDiffOn hf hg
  have hu_ev : ∀ᶠ t in nhds s, DifferentiableAt ℝ u t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs_ab] with t ht
    exact contDiffOn_diffAt hu_cd (by norm_num) ht
  have hu'_d := contDiffOn_deriv_diffAt (hu_cd.of_le (by norm_num)) hs_ab
  have hu'0 : deriv u s ≠ 0 := by
    rw [typeIIIGenReparamU_deriv hf hg hs_ab]; exact div_ne_zero (hp s hs_ab) two_ne_zero
  have hk1_d := contDiffOn_deriv_diffAt (him.2.2.1.of_le (by norm_num)) hus_cd
  have hk2_d := contDiffOn_deriv2_diffAt him.2.2.1 hus_cd
  have ha_d : DifferentiableAt ℝ a₀ (u s) :=
    ((hk2_d.pow 2).div ((hk1_d.pow 2).const_mul 4)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hk'0 (u s) hus_cd)))).const_mul σ
  have hb_d : DifferentiableAt ℝ b₀ (u s) :=
    ((differentiableAt_const 1).div hk1_d (hk'0 (u s) hus_cd)).const_mul σ
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have ha0 : a₀ (u s) ≠ 0 := mul_ne_zero hσ0 (div_ne_zero (pow_ne_zero 2 hk'')
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hk'0 (u s) hus_cd))))
  have hb0 : b₀ (u s) ≠ 0 := mul_ne_zero hσ0 (one_div_ne_zero (hk'0 (u s) hus_cd))
  have hg₁ : thirdFundForm lorentzPPMSign N =ᶠ[nhds ![s, θ]]
      fun y ↦ Matrix.diagonal ![deriv u (y 0) ^ 2 * a₀ (u (y 0)), b₀ (u (y 0))] := by
    have hN_nh := thirdFundForm_typeIIIGen_nhds hJ hf hg hh0 hdet hNcont hNunit
      (y := ![s, θ]) (mem_paramRect_iff.mpr ⟨hs_ab, hθ⟩)
    have hy0 : ∀ᶠ y : Fin 2 → ℝ in nhds ![s, θ], y 0 ∈ Set.Ioo a' b' :=
      (continuous_apply 0).continuousAt.eventually (isOpen_Ioo.mem_nhds hs)
    filter_upwards [hN_nh, hy0] with y hNy hy
    have huy : u (y 0) ∈ Set.Ioo c' d' := by rw [← him.2.1]; exact ⟨y 0, hy, rfl⟩
    rw [hNy, ← fin2_eta y, typeIIIGen_thirdFundForm_transfer hf hg hp hq haa' ha'b' hb'b hy (y 1),
      typeIIIParam_thirdFundForm hσ him.2.2.1 huy (hσk (u (y 0)) huy) (y 1)]
    dsimp only [u, k, a₀, b₀]; simp
  have hg₂ : thirdFundForm lorentzMPPSign (typeIIINormal k) =ᶠ[nhds ![u s, θ]]
      fun y ↦ Matrix.diagonal ![a₀ (y 0), b₀ (y 0)] := by
    have hy0 : ∀ᶠ y : Fin 2 → ℝ in nhds ![u s, θ], y 0 ∈ Set.Ioo c' d' :=
      (continuous_apply 0).continuousAt.eventually (isOpen_Ioo.mem_nhds hus_cd)
    filter_upwards [hy0] with y hy
    rw [← fin2_eta y, typeIIIParam_thirdFundForm hσ him.2.2.1 hy (hσk (y 0) hy) (y 1)]
    dsimp only [u, k, a₀, b₀]; simp
  ext c
  have hswap_pt : (swapCoordEquiv (thirdFundLaplacianVec lorentzPPMSign N
        (typeIIIGenParam f g) ![s, θ])) c =
      coordBeltramiLaplacian (thirdFundForm lorentzPPMSign N)
        (fun y ↦ swapCoordEquiv (typeIIIGenParam f g y) c) ![s, θ] := by
    rcases fin3_cases c with rfl | rfl | rfl <;>
      simp only [swapCoordEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, thirdFundLaplacianVec_apply,
        thirdFundLaplacian_def]
  have hΨ_nh : (fun y ↦ swapCoordEquiv (typeIIIGenParam f g y) c) =ᶠ[nhds ![s, θ]]
      fun y ↦ typeIIIParam k ![u (y 0), y 1] c := by
    have hy0 : ∀ᶠ y : Fin 2 → ℝ in nhds ![s, θ], y 0 ∈ Set.Ioo a b :=
      (continuous_apply 0).continuousAt.eventually (isOpen_Ioo.mem_nhds hs_ab)
    filter_upwards [hy0] with y hy
    have hpt := swapCoordEquiv_typeIIIGenParam_eq_typeIIIParam hf hg hp hy (y 1)
    rw [fin2_eta y] at hpt
    exact congrFun hpt c
  have hp_slice : ∀ᶠ r in nhds (u s),
      DifferentiableAt ℝ (fun t ↦ typeIIIParam k ![t, θ] c) r := by
    filter_upwards [isOpen_Ioo.mem_nhds hus_cd] with r hr
    exact (differentiableAt_pi.mp (typeIIIParam_slice_zero_differentiableAt him.2.2.1 hr θ)) c
  have hp0 : DifferentiableAt ℝ
      (fun t ↦ coordPartialScalar 0 (fun z ↦ typeIIIParam k z c) ![t, θ]) (u s) := by
    have hev : (fun t ↦ coordPartialScalar 0 (fun z ↦ typeIIIParam k z c) ![t, θ]) =ᶠ[nhds (u s)]
        fun t ↦ match c with
          | 0 => deriv k t - 1 - θ ^ 2
          | 1 => deriv k t + 1 - θ ^ 2
          | 2 => -2 * θ := by
      filter_upwards [isOpen_Ioo.mem_nhds hus_cd] with t ht
      have hkd := (contDiffOn_diffAt him.2.2.1 (by norm_num) ht).hasDerivAt
      dsimp only [k] at hkd ⊢
      refine HasDerivAt.coordPartialScalar_eq ?_
      rcases fin3_cases c with rfl | rfl | rfl
      · rw [show (fun r ↦ typeIIIParam (typeIIIGenReparamK f g a b)
            (Function.update ![t, θ] 0 r) 0) =
            fun r ↦ typeIIIGenReparamK f g a b r - r - r * θ ^ 2 by
          ext r; simp [fin2_update_zero, typeIIIParam_zero, mul_comm]]
        exact ((hkd.sub (hasDerivAt_id t)).sub ((hasDerivAt_id t).mul_const (θ ^ 2))).congr_deriv
          (by simp)
      · rw [show (fun r ↦ typeIIIParam (typeIIIGenReparamK f g a b)
            (Function.update ![t, θ] 0 r) 1) =
            fun r ↦ typeIIIGenReparamK f g a b r + r - r * θ ^ 2 by
          ext r; simp [fin2_update_zero, typeIIIParam_one, mul_comm]]
        exact ((hkd.add (hasDerivAt_id t)).sub ((hasDerivAt_id t).mul_const (θ ^ 2))).congr_deriv
          (by simp)
      · rw [show (fun r ↦ typeIIIParam (typeIIIGenReparamK f g a b)
            (Function.update ![t, θ] 0 r) 2) =
            fun r ↦ r * (-2 * θ) by ext r; simp [fin2_update_zero, typeIIIParam_two]; ring]
        exact ((hasDerivAt_id t).mul_const (-2 * θ)).congr_deriv (by simp)
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    rcases fin3_cases c with rfl | rfl | rfl
    · exact (hk1_d.sub_const 1).sub_const (θ ^ 2)
    · exact (hk1_d.add_const 1).sub_const (θ ^ 2)
    · exact differentiableAt_const _
  have hp1 : DifferentiableAt ℝ
      (fun v ↦ coordPartialScalar 1 (fun z ↦ typeIIIParam k z c) ![u s, v]) θ := by
    have heq : (fun v ↦ coordPartialScalar 1 (fun z ↦ typeIIIParam k z c) ![u s, v]) =
        fun v ↦ match c with | 0 => -2 * u s * v | 1 => -2 * u s * v | 2 => -2 * u s := by
      ext v; refine HasDerivAt.coordPartialScalar_eq ?_
      rcases fin3_cases c with rfl | rfl | rfl
      · rw [show (fun w ↦ typeIIIParam k (Function.update ![u s, v] 1 w) 0) =
            fun w ↦ k (u s) - u s - w ^ 2 * u s by ext w; simp [fin2_update_one, typeIIIParam_zero]]
        exact ((hasDerivAt_const v _).sub ((hasDerivAt_pow 2 v).mul_const _)).congr_deriv
          (by simp; ring)
      · rw [show (fun w ↦ typeIIIParam k (Function.update ![u s, v] 1 w) 1) =
            fun w ↦ k (u s) + u s - w ^ 2 * u s by ext w; simp [fin2_update_one, typeIIIParam_one]]
        exact ((hasDerivAt_const v _).sub ((hasDerivAt_pow 2 v).mul_const _)).congr_deriv
          (by simp; ring)
      · rw [show (fun w ↦ typeIIIParam k (Function.update ![u s, v] 1 w) 2) =
            fun w ↦ w * (-2 * u s) by ext w; simp [fin2_update_one, typeIIIParam_two]; ring]
        exact ((hasDerivAt_id v).mul_const _).congr_deriv (by simp)
    rw [heq]; rcases fin3_cases c with rfl | rfl | rfl
    · exact differentiableAt_id.const_mul _
    · exact differentiableAt_id.const_mul _
    · exact differentiableAt_const _
  rw [hswap_pt, coordBeltramiLaplacian_congr_of_nhds Filter.EventuallyEq.rfl hΨ_nh,
    coordBeltramiLaplacian_diag2_reparam hu_ev hu'_d hu'0 ha_d hb_d ha0 hb0 hg₁ hg₂
      hp_slice hp0 hp1,
    ← thirdFundLaplacian_def, ← thirdFundLaplacianVec_apply]

/-- Matrix-Laplace equation transfer between `typeIIIGenParam f g` on `paramRect (Ioo a' b') J`
and `typeIIIParam k` on `paramRect (Ioo c' d') J` via `B = swapMatrix * A * swapMatrix`. -/
theorem typeIIIGen_satisfiesMatrixLaplaceIII_iff {a b a' b' : ℝ} {f g : ℝ → ℝ} {J : Set ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : IsOpen J) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hh0 : ∀ t ∈ Set.Ioo a b, f t - g t ≠ 0)
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (hq : ∀ t ∈ Set.Ioo a b, deriv f t + deriv g t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hNcont : ContinuousOn N (paramRect (Set.Ioo a b) J))
    (hNunit : ∀ y ∈ paramRect (Set.Ioo a b) J,
      IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N y)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a' b') J)) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    SatisfiesMatrixLaplaceIII lorentzPPMSign (typeIIIGenParam f g) N A
        (paramRect (Set.Ioo a' b') J) ↔
      SatisfiesMatrixLaplaceIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
        (swapMatrix * A * swapMatrix)
        (paramRect (Set.Ioo (min (u a') (u b')) (max (u a') (u b'))) J) := by
  intro u k
  have him := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
  set c' := min (u a') (u b'); set d' := max (u a') (u b')
  have hnp2 := (typeIIIGen_isNonParabolicOn_iff hf hg hh0 hp hq haa' ha'b' hb'b hNunit).mp hnp
  have hmul_conj : ∀ v : Fin 3 → ℝ,
      swapCoordEquiv (A.mulVec v) = (swapMatrix * A * swapMatrix).mulVec (swapCoordEquiv v) := by
    intro v
    rw [swapCoordEquiv_eq_mulVec, swapCoordEquiv_eq_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc (swapMatrix * A), swapMatrix_mul_self, Matrix.mul_one]
  by_cases hJne : J.Nonempty
  · have hk_ne := typeIIIParam_nonparabolic_ne_zero hJne him.2.2.1 hnp2
    simp only [satisfiesMatrixLaplaceIII_iff]
    constructor
    · intro h y hy; rw [mem_paramRect_iff] at hy
      obtain ⟨s, hs, hsu⟩ := by rw [← him.2.1] at hy; exact hy.1
      have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩
      have hk''0 := (hk_ne (u s) (by rw [← him.2.1]; exact ⟨s, hs, rfl⟩)).2.2
      rw [← fin2_eta y, ← hsu,
        ← typeIIIGen_thirdFundLaplacianVec_transfer hJ hf hg hh0 hp hq haa' ha'b' hb'b
          hNcont hNunit hs hy.2 hk''0,
        ← swapCoordEquiv_typeIIIGenParam_eq_typeIIIParam hf hg hp hs_ab (y 1),
        h ![s, y 1] (mem_paramRect_iff.mpr ⟨hs, hy.2⟩), hmul_conj]
    · intro h y hy; rw [mem_paramRect_iff] at hy
      have hs_ab : y 0 ∈ Set.Ioo a b := ⟨lt_trans haa' hy.1.1, lt_trans hy.1.2 hb'b⟩
      have hus : u (y 0) ∈ Set.Ioo c' d' := by rw [← him.2.1]; exact ⟨y 0, hy.1, rfl⟩
      have hk''0 := (hk_ne (u (y 0)) hus).2.2
      have hsw := h ![u (y 0), y 1] (mem_paramRect_iff.mpr ⟨hus, hy.2⟩)
      rw [← typeIIIGen_thirdFundLaplacianVec_transfer hJ hf hg hh0 hp hq haa' ha'b' hb'b
          hNcont hNunit hy.1 hy.2 hk''0,
        ← swapCoordEquiv_typeIIIGenParam_eq_typeIIIParam hf hg hp hs_ab (y 1), ← hmul_conj]
        at hsw
      rw [← fin2_eta y]; exact swapCoordEquiv.injective hsw
  · simp only [satisfiesMatrixLaplaceIII_iff, mem_paramRect_iff]
    exact ⟨fun _ _ hx ↦ False.elim (hJne ⟨_, hx.2⟩), fun _ _ hx ↦ False.elim (hJne ⟨_, hx.2⟩)⟩

/-- Subinterval equivalence of `IsCoordFiniteTypeIII` between `typeIIIGenParam f g` and
`typeIIIParam k`. -/
theorem typeIIIGen_coordFiniteTypeIII_iff_sub {a b a' b' : ℝ} {f g : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hh0 : ∀ t ∈ Set.Ioo a b, f t - g t ≠ 0)
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (hq : ∀ t ∈ Set.Ioo a b, deriv f t + deriv g t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hNcont : ContinuousOn N (paramRect (Set.Ioo a b) J))
    (hNunit : ∀ y ∈ paramRect (Set.Ioo a b) J,
      IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N y)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a' b') J)) :
    let u := typeIIIGenReparamU f g
    let k := typeIIIGenReparamK f g a b
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIIGenParam f g) N (paramRect (Set.Ioo a' b') J) ↔
      IsCoordFiniteTypeIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
        (paramRect (Set.Ioo (min (u a') (u b')) (max (u a') (u b'))) J) := by
  have hiff : ∀ A, SatisfiesMatrixLaplaceIII lorentzPPMSign (typeIIIGenParam f g) N A
        (paramRect (Set.Ioo a' b') J) ↔
      SatisfiesMatrixLaplaceIII lorentzMPPSign (typeIIIParam (typeIIIGenReparamK f g a b))
        (typeIIINormal (typeIIIGenReparamK f g a b)) (swapMatrix * A * swapMatrix)
        (paramRect (Set.Ioo (min (typeIIIGenReparamU f g a') (typeIIIGenReparamU f g b'))
          (max (typeIIIGenReparamU f g a') (typeIIIGenReparamU f g b'))) J) := fun A ↦
    typeIIIGen_satisfiesMatrixLaplaceIII_iff hJ hf hg hh0 hp hq haa' ha'b' hb'b hNcont hNunit hnp
  simp only [isCoordFiniteTypeIII_iff]
  refine ⟨fun ⟨A, hA⟩ ↦ ⟨swapMatrix * A * swapMatrix, (hiff A).mp hA⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  refine ⟨swapMatrix * B * swapMatrix, (hiff (swapMatrix * B * swapMatrix)).mpr ?_⟩
  rwa [show swapMatrix * (swapMatrix * B * swapMatrix) * swapMatrix = B by
    calc swapMatrix * (swapMatrix * B * swapMatrix) * swapMatrix
        = (swapMatrix * swapMatrix) * B * (swapMatrix * swapMatrix) := by
            simp only [Matrix.mul_assoc]
      _ = B := by rw [swapMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]]

end Papers.arxiv_2208_12578
