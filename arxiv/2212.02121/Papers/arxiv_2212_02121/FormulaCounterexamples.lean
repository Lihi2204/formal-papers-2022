module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ayatola Dramé, Ameth Ndiaye,
   Abdoul Salam Diallo, "2-Ruled Hypersurfaces in a Walker 4-Manifold", arXiv:2212.02121,
   https://arxiv.org/abs/2212.02121, DOI: https://doi.org/10.22190/FUMI221202005D. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02121.WitnessesAndErrata

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Formula Counterexamples for Printed Expressions in Section 3

Counterexamples under standard Lean axioms showing that literal printed formulas in Section 3
disagree with the true geometric quantities on non-degenerate hypersurfaces (and, for
Corollary 3.15, vanish identically on a degenerate orthogonal type-3 hypersurface):
- `Papers.«arxiv-2212.02121».counterexample_eq3_10_firstFundForm_signs`
- `Papers.«arxiv-2212.02121».counterexample_eq3_14_secondFundForm_entries`
- `Papers.«arxiv-2212.02121».counterexample_meanNumer_subscript_typos`
- `Papers.«arxiv-2212.02121».counterexample_meanNumer_type23_typos`
- `Papers.«arxiv-2212.02121».counterexample_eq3_23_laplaceBeltrami_quotient`
- `Papers.«arxiv-2212.02121».counterexample_laplaceBeltrami_type23_typos`
- `Papers.«arxiv-2212.02121».counterexample_corollary3_15_type3_orth_minimal`
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff Matrix

namespace Papers.arxiv_2212_02121

private lemma hasDerivAt_fin4 {γ : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ} {t : ℝ}
    (h : ∀ i : Fin 4, HasDerivAt (fun s ↦ γ s i) (v i) t) : HasDerivAt γ v t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt using 1; ext c; simp

private lemma deriv_curve4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t)
    (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) :
    deriv (fun s ↦ ![f₀ s, f₁ s, f₂ s, f₃ s]) t = ![d₀, d₁, d₂, d₃] :=
  HasDerivAt.deriv (hasDerivAt_fin4 fun i ↦ by fin_cases i <;> assumption)

private lemma deriv2_const_curve4 {v : Fin 4 → ℝ} {g : ℝ → Fin 4 → ℝ} (hg : ∀ t, deriv g t = v) :
    deriv (deriv g) 0 = 0 := by rw [show deriv g = fun _ : ℝ ↦ v from funext hg, deriv_const]

private lemma coordPartialScalar_const_update (g : (Fin 3 → ℝ) → ℝ) (i : Fin 3)
    (u : Fin 3 → ℝ) (c : ℝ) (h : ∀ t, g (Function.update u i t) = c) :
    PseudoEuclidean.coordPartialScalar i g u = 0 := by
  rw [PseudoEuclidean.coordPartialScalar_def,
    show (fun t ↦ g (Function.update u i t)) = fun _ ↦ c from funext h, deriv_const]

private lemma coordPartialScalar_zero_eq (g : (Fin 3 → ℝ) → ℝ) (f₀ : ℝ → ℝ) (d : ℝ)
    (hf : ∀ v : Fin 3 → ℝ, g v = f₀ (v 0)) (hd : HasDerivAt f₀ d 0) :
    PseudoEuclidean.coordPartialScalar 0 g 0 = d := by
  rw [PseudoEuclidean.coordPartialScalar_def, show (fun t : ℝ ↦
    g (Function.update (0 : Fin 3 → ℝ) 0 t)) = f₀ from funext fun t ↦ by rw [hf]; simp]
  exact hd.deriv

private lemma walkerF3_curvedWalkerF (x : Fin 4 → ℝ) : walkerF3 curvedWalkerF x = x 3 := by
  rw [walkerF3_def]; exact ((hasDerivAt_id' (x 2)).mul_const (x 3)).deriv.trans (one_mul _)

private lemma walkerF4_curvedWalkerF (x : Fin 4 → ℝ) : walkerF4 curvedWalkerF x = x 2 := by
  rw [walkerF4_def]; exact ((hasDerivAt_id' (x 3)).const_mul (x 2)).deriv.trans (mul_one _)

private lemma walkerF3_linearWalkerF (x : Fin 4 → ℝ) : walkerF3 linearWalkerF x = 1 := by
  rw [walkerF3_def]
  exact ((hasDerivAt_id' (x 2)).fun_add (hasDerivAt_const (x 2) (x 3))).deriv.trans (add_zero _)

private lemma walkerF4_linearWalkerF (x : Fin 4 → ℝ) : walkerF4 linearWalkerF x = 1 := by
  rw [walkerF4_def]
  exact ((hasDerivAt_const (x 3) (x 2)).fun_add (hasDerivAt_id' (x 3))).deriv.trans (zero_add _)

private lemma curvedWalkerF_apply (u₃ u₄ : ℝ) : curvedWalkerF u₃ u₄ = u₃ * u₄ := rfl
private lemma linearWalkerF_apply (u₃ u₄ : ℝ) : linearWalkerF u₃ u₄ = u₃ + u₄ := rfl
private lemma curvedWitnessAlpha12_apply (t : ℝ) :
    curvedWitnessAlpha12 t = ![t ^ 2, 0, 1 + t, 1 + 3 * t] := by ext i; fin_cases i <;> rfl
private lemma curvedWitnessBeta1_apply (t : ℝ) :
    curvedWitnessBeta1 t = ![1, 0, 1 / 2, 0] := by ext i; fin_cases i <;> rfl
private lemma curvedWitnessGamma1_apply (t : ℝ) :
    curvedWitnessGamma1 t = ![-(1 / 2 : ℝ), 1, 0, 1 / 2] := by ext i; fin_cases i <;> rfl

private lemma deriv_curvedWitnessAlpha12 (t : ℝ) : deriv curvedWitnessAlpha12 t =
    ![2 * t, 0, 1, 3] :=
  HasDerivAt.deriv (hasDerivAt_fin4 fun i ↦ by
    simp only [curvedWitnessAlpha12_apply]; fin_cases i <;> dsimp
    · simpa using hasDerivAt_pow 2 t
    · exact hasDerivAt_const t (0 : ℝ)
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul (3 : ℝ)))

private lemma deriv2_curvedWitnessAlpha12 : deriv (deriv curvedWitnessAlpha12) 0 =
    ![2, 0, 0, 0] := by
  rw [show deriv curvedWitnessAlpha12 = fun s ↦ ![2 * s, 0, 1, 3] from
    funext deriv_curvedWitnessAlpha12]
  simpa using deriv_curve4 (t := (0 : ℝ)) ((hasDerivAt_id' 0).const_mul 2)
    (hasDerivAt_const 0 0) (hasDerivAt_const 0 1) (hasDerivAt_const 0 3)

private lemma contDiff_curvedWitnessAlpha12 : ContDiff ℝ 3 curvedWitnessAlpha12 :=
  contDiff_pi.mpr fun i ↦ by
    simp only [curvedWitnessAlpha12_apply]; fin_cases i <;> dsimp <;> fun_prop

private lemma deriv_curvedWitnessBeta1 (t : ℝ) : deriv curvedWitnessBeta1 t = 0 := deriv_const t _
private lemma deriv_curvedWitnessGamma1 (t : ℝ) : deriv curvedWitnessGamma1 t = 0 := deriv_const t _

/-- **Counterexample to `\label{eq3.10}` first fundamental form signs (`main.tex:453-454`)**:
on `curvedWitnessBeta1`, `β₄ = 0` makes `F₄₃ = 0` so `g₁₂` agrees while `g₁₃` disagrees
(`7/4 ≠ 13/4`); with `β₁(t) = ![1, 1/2, 0, 1]`, both `g₁₂` and `g₁₃` simultaneously disagree
(`1 ≠ 4`, `7/4 ≠ 13/4`). -/
theorem counterexample_eq3_10_firstFundForm_signs :
    let u : Fin 3 → ℝ := ![0, 0, 1]
    let fu := curvedWalkerF
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u 2)
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u 3)
    let E := ruledE curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u
    let β₁ : ℝ → Fin 4 → ℝ := fun _ ↦ ![1, 1 / 2, 0, 1]
    let fu₁ := curvedWalkerF (twoRuledMap curvedWitnessAlpha12 β₁ curvedWitnessGamma1 u 2)
      (twoRuledMap curvedWitnessAlpha12 β₁ curvedWitnessGamma1 u 3)
    let F₁ := ruledF curvedWitnessAlpha12 β₁ curvedWitnessGamma1 u
    let E₁ := ruledE curvedWitnessAlpha12 β₁ curvedWitnessGamma1 u
    IsTwoRuledType1 curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1
        Set.univ ∧
      IsNonDegenerateWalkerAt curvedWalkerF
        (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1) u ∧
      fu * (E 2 3 - E 3 2) + (E 0 2 + E 2 0 + (E 1 3 + E 3 1)) ≠
        walkerFirstFundForm curvedWalkerF
          (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1) u 0 2 ∧
      IsTwoRuledType1 curvedWalkerF curvedWitnessAlpha12 β₁ curvedWitnessGamma1 Set.univ ∧
      IsNonDegenerateWalkerAt curvedWalkerF
        (twoRuledMap curvedWitnessAlpha12 β₁ curvedWitnessGamma1) u ∧
      fu₁ * (F₁ 2 3 - F₁ 3 2) + (F₁ 0 2 + F₁ 2 0 + (F₁ 1 3 + F₁ 3 1)) ≠
        walkerFirstFundForm curvedWalkerF
          (twoRuledMap curvedWitnessAlpha12 β₁ curvedWitnessGamma1) u 0 1 ∧
      fu₁ * (E₁ 2 3 - E₁ 3 2) + (E₁ 0 2 + E₁ 2 0 + (E₁ 1 3 + E₁ 3 1)) ≠
        walkerFirstFundForm curvedWalkerF
          (twoRuledMap curvedWitnessAlpha12 β₁ curvedWitnessGamma1) u 0 2 := by
  intro u fu E β₁ fu₁ F₁ E₁
  have ht1 := curvedType1_nondegenerate_and_nonflat.1
  have ht1' : IsTwoRuledType1 curvedWalkerF curvedWitnessAlpha12 β₁ curvedWitnessGamma1
      Set.univ := ⟨fun _ _ ↦ contDiff_curvedWitnessAlpha12.contDiffAt, fun _ _ ↦ contDiffAt_const,
    fun _ _ ↦ contDiffAt_const, fun v _ ↦ by simp [β₁, walkerBilin_self, curvedWitnessGamma1_apply]⟩
  have hff := walkerFirstFundForm_type1 curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta1
    curvedWitnessGamma1 ht1 (Set.mem_univ u)
  have hff' := walkerFirstFundForm_type1 curvedWalkerF curvedWitnessAlpha12 β₁
    curvedWitnessGamma1 ht1' (Set.mem_univ u)
  refine ⟨ht1, ?_, ?_, ht1', ?_, ?_, ?_⟩
  · rw [IsNonDegenerateWalkerAt_def, det_walkerFirstFundForm_type1 curvedWalkerF
      curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 ht1 (Set.mem_univ u)]
    simp [u, ruledDetType1_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def,
      ruledF_def, deriv_curvedWitnessAlpha12, deriv_curvedWitnessBeta1, deriv_curvedWitnessGamma1,
      curvedWitnessAlpha12_apply, curvedWitnessBeta1_apply, curvedWitnessGamma1_apply,
      curvedWalkerF_apply]; norm_num
  · rw [hff]; simp [u, fu, E, ruledC_def, ruledE_def, deriv_curvedWitnessAlpha12,
      deriv_curvedWitnessBeta1, deriv_curvedWitnessGamma1, curvedWitnessAlpha12_apply,
      curvedWitnessBeta1_apply, curvedWitnessGamma1_apply, curvedWalkerF_apply]; norm_num
  · rw [IsNonDegenerateWalkerAt_def, det_walkerFirstFundForm_type1 curvedWalkerF
      curvedWitnessAlpha12 β₁ curvedWitnessGamma1 ht1' (Set.mem_univ u)]
    simp [u, β₁, ruledDetType1_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def,
      ruledF_def, deriv_curvedWitnessAlpha12, deriv_curvedWitnessGamma1,
      curvedWitnessAlpha12_apply, curvedWitnessGamma1_apply, curvedWalkerF_apply]; norm_num
  · rw [hff']; simp [u, β₁, fu₁, F₁, ruledB_def, ruledF_def, deriv_curvedWitnessAlpha12,
      deriv_curvedWitnessGamma1, curvedWitnessAlpha12_apply, curvedWitnessGamma1_apply,
      curvedWalkerF_apply]; norm_num
  · rw [hff']; simp [u, β₁, fu₁, E₁, ruledC_def, ruledE_def, deriv_curvedWitnessAlpha12,
      deriv_curvedWitnessGamma1, curvedWitnessAlpha12_apply, curvedWitnessGamma1_apply,
      curvedWalkerF_apply]; norm_num

/-- **Counterexample to `\label{eq3.14}` second fundamental form entries (`main.tex:486-487`)**:
on `U = {u | -(1 / 4 : ℝ) < u 0}` at `u = ![0, 0, 1]` with `β(t) = ![1, 1/2, 0, 1]` and
`γ(t) = ![-(1 / 2 : ℝ), (1 / 2) / (1 / 2 + t), 0, 1 / 2 + t]`, the radicand
`2 * f * G₃ * G₄ + (G₁ * G₃ + G₂ * G₄) = 4 > 0` is strictly positive, printed `h₁₁` (`7`)
disagrees with `walkerSecondFundForm ... u 0 0` (`2 * √23`), and printed `h₁₂` (`3/4`) disagrees
with `walkerSecondFundForm ... u 0 1` (`6 / √23`). -/
theorem counterexample_eq3_14_secondFundForm_entries :
    let β₂ : ℝ → Fin 4 → ℝ := fun _ ↦ ![1, 1 / 2, 0, 1]
    let γ₂ : ℝ → Fin 4 → ℝ := fun t ↦ ![-(1 / 2 : ℝ), (1 / 2) / (1 / 2 + t), 0, 1 / 2 + t]
    let U₂ : Set (Fin 3 → ℝ) := {u | -(1 / 4 : ℝ) < u 0}; let u₂ : Fin 3 → ℝ := ![0, 0, 1]
    let x₂ := twoRuledMap curvedWitnessAlpha12 β₂ γ₂ u₂; let fu₂ := curvedWalkerF (x₂ 2) (x₂ 3)
    let N₂ := ruledNormalVec curvedWalkerF curvedWitnessAlpha12 β₂ γ₂ u₂
    let v1₂ := deriv curvedWitnessAlpha12 (u₂ 0) + u₂ 1 • deriv β₂ (u₂ 0) +
      u₂ 2 • deriv γ₂ (u₂ 0)
    let w11₂ := deriv (deriv curvedWitnessAlpha12) (u₂ 0) +
      u₂ 1 • deriv (deriv β₂) (u₂ 0) + u₂ 2 • deriv (deriv γ₂) (u₂ 0)
    IsOpen U₂ ∧ u₂ ∈ U₂ ∧
      IsTwoRuledType1 curvedWalkerF curvedWitnessAlpha12 β₂ γ₂ U₂ ∧
      IsNonDegenerateWalkerAt curvedWalkerF (twoRuledMap curvedWitnessAlpha12 β₂ γ₂) u₂ ∧
      deriv γ₂ (u₂ 0) 3 = 1 ∧
      0 < 2 * fu₂ * N₂ 2 * N₂ 3 + (N₂ 0 * N₂ 2 + N₂ 1 * N₂ 3) ∧
      (walkerF3 curvedWalkerF x₂ * N₂ 3 * v1₂ 2 + walkerF4 curvedWalkerF x₂ * N₂ 2 * v1₂ 3 +
          (N₂ 2 * w11₂ 0 + N₂ 3 * w11₂ 1)) /
          Real.sqrt (2 * fu₂ * N₂ 2 * N₂ 3 + (N₂ 0 * N₂ 2 + N₂ 1 * N₂ 3)) ≠
        walkerSecondFundForm curvedWalkerF (twoRuledMap curvedWitnessAlpha12 β₂ γ₂) u₂ 0 0 ∧
      (walkerF3 curvedWalkerF x₂ * β₂ (u₂ 0) 2 * N₂ 3 *
          (deriv curvedWitnessAlpha12 (u₂ 0) 2 + u₂ 1 * deriv β₂ (u₂ 0) 2 +
            u₂ 2 * deriv γ₂ (u₂ 0) 2) +
        walkerF4 curvedWalkerF x₂ * β₂ (u₂ 0) 3 * N₂ 2 *
          (deriv curvedWitnessAlpha12 (u₂ 0) 3 + u₂ 1 * deriv β₂ (u₂ 0) 3 -
            u₂ 2 * deriv γ₂ (u₂ 0) 3) +
        (N₂ 2 * deriv β₂ (u₂ 0) 0 + N₂ 3 * deriv β₂ (u₂ 0) 1)) /
        Real.sqrt (2 * fu₂ * N₂ 2 * N₂ 3 + (N₂ 0 * N₂ 2 + N₂ 1 * N₂ 3)) ≠
      walkerSecondFundForm curvedWalkerF (twoRuledMap curvedWitnessAlpha12 β₂ γ₂) u₂ 0 1 := by
  intro β₂ γ₂ U₂ u₂ x₂ fu₂ N₂ v1₂ w11₂
  have hU₂ : IsOpen U₂ := isOpen_Ioi.preimage (continuous_apply (0 : Fin 3))
  have hu₂U : u₂ ∈ U₂ := by simp [U₂, u₂]
  have hne_fn : ∀ v ∈ U₂, (1 / 2 : ℝ) + v 0 ≠ 0 := fun v hv ↦ by
    simp only [U₂, Set.mem_ofPred_eq] at hv; linarith
  have ht1₂ : IsTwoRuledType1 curvedWalkerF curvedWitnessAlpha12 β₂ γ₂ U₂ :=
    ⟨fun _ _ ↦ contDiff_curvedWitnessAlpha12.contDiffAt, fun _ _ ↦ contDiffAt_const,
      fun v hv ↦ contDiffAt_pi.mpr fun i ↦ by fin_cases i <;> dsimp only [γ₂] <;>
        first | exact contDiffAt_const | exact contDiffAt_const.add contDiffAt_id |
          exact contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (hne_fn v hv),
      fun v hv ↦ ⟨by simp [β₂, walkerBilin_self], by
        rw [mem_walkerSitterSpace_iff, walkerBilin_self]
        change 2 * (-(1 / 2 : ℝ)) * 0 + 2 * ((1 / 2) / (1 / 2 + v 0)) * (1 / 2 + v 0) +
          2 * curvedWalkerF _ _ * 0 * (1 / 2 + v 0) = 1
        linear_combination 2 * div_mul_cancel₀ (1 / 2 : ℝ) (hne_fn v hv)⟩⟩
  have hdγ_near : ∀ t ∈ Set.Ioi (-(1 / 4 : ℝ)),
      deriv γ₂ t = ![0, -(1 / 2 : ℝ) / (1 / 2 + t) ^ 2, 0, 1] := fun t ht ↦ by
    have hne : (1 / 2 : ℝ) + t ≠ 0 := by simp only [Set.mem_Ioi] at ht; linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) + s) (0 + 1) t :=
      (hasDerivAt_const t _).fun_add (hasDerivAt_id' t)
    dsimp only [γ₂]
    refine deriv_curve4 (hasDerivAt_const t _) ?_ (hasDerivAt_const t _) (by simpa using hd1)
    convert (hasDerivAt_const t (1 / 2 : ℝ)).fun_div hd1 hne using 1
    ring
  have hdγ0 : deriv γ₂ 0 = ![0, -2, 0, 1] := by
    rw [hdγ_near 0 (by norm_num)]; norm_num
  have hd2γ0 : deriv (deriv γ₂) 0 = ![0, 8, 0, 0] := by
    have hev : deriv γ₂ =ᶠ[nhds (0 : ℝ)]
        fun t ↦ ![0, -(1 / 2 : ℝ) / (1 / 2 + t) ^ 2, 0, 1] := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : -(1 / 4 : ℝ) < 0)] with t ht
      exact hdγ_near t ht
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) + s) ^ 2) 1 0 := by
      convert (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_add (hasDerivAt_id' 0)).pow 2) using 1
      norm_num
    refine deriv_curve4 (hasDerivAt_const 0 _) ?_ (hasDerivAt_const 0 _) (hasDerivAt_const 0 _)
    convert (hasDerivAt_const (0 : ℝ) (-(1 / 2 : ℝ))).fun_div hd1 (by norm_num) using 1
    norm_num
  have hu₂0 : u₂ 0 = 0 := rfl
  have hdet₂ : ruledDetType1 curvedWalkerF curvedWitnessAlpha12 β₂ γ₂ u₂ = 23 / 4 := by
    simp only [ruledDetType1_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def,
      ruledF_def, hu₂0, deriv_curvedWitnessAlpha12, hdγ0]
    simp [u₂, β₂, γ₂, curvedWitnessAlpha12_apply, curvedWalkerF_apply]; norm_num
  have hA₂ : ruledNormFactor curvedWalkerF curvedWitnessAlpha12 β₂ γ₂ u₂ = Real.sqrt 23 / 2 := by
    rw [ruledNormFactor_type1_eq _ _ _ _ ht1₂ hu₂U, hdet₂,
      show |(23 / 4 : ℝ)| = 23 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hden₂ : 2 * fu₂ * N₂ 2 * N₂ 3 + (N₂ 0 * N₂ 2 + N₂ 1 * N₂ 3) = 4 := by
    simp only [fu₂, x₂, N₂, u₂, ruledNormalVec_def, ruledG1_def, ruledG2_def, ruledG3_def,
      ruledG4_def, ruledE_def, hu₂0, deriv_curvedWitnessAlpha12, hdγ0]
    simp [β₂, γ₂, curvedWitnessAlpha12_apply, curvedWalkerF_apply]; norm_num
  have hsq23 : Real.sqrt 23 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨hU₂, hu₂U, ht1₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsNonDegenerateWalkerAt_def, det_walkerFirstFundForm_type1 curvedWalkerF
      curvedWitnessAlpha12 β₂ γ₂ ht1₂ hu₂U, hdet₂]; norm_num
  · rw [hu₂0, hdγ0]; rfl
  · rw [hden₂]; norm_num
  · have hlhs1 :
        (walkerF3 curvedWalkerF x₂ * N₂ 3 * v1₂ 2 + walkerF4 curvedWalkerF x₂ * N₂ 2 * v1₂ 3 +
            (N₂ 2 * w11₂ 0 + N₂ 3 * w11₂ 1)) /
            Real.sqrt (2 * fu₂ * N₂ 2 * N₂ 3 + (N₂ 0 * N₂ 2 + N₂ 1 * N₂ 3)) =
          7 := by
      rw [hden₂, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [x₂, N₂, v1₂, w11₂, ruledNormalVec_def, walkerF3_curvedWalkerF,
        walkerF4_curvedWalkerF, ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def,
        hu₂0, deriv_curvedWitnessAlpha12, deriv2_curvedWitnessAlpha12, hdγ0, hd2γ0]
      simp [u₂, β₂, γ₂, curvedWitnessAlpha12_apply]; norm_num
    have hval1 : walkerSecondFundForm curvedWalkerF
        (twoRuledMap curvedWitnessAlpha12 β₂ γ₂) u₂ 0 0 = 2 * Real.sqrt 23 := by
      rw [walkerSecondFundForm_twoRuledMap curvedWalkerF ((ht1₂.1 u₂ hu₂U).of_le (by decide))
          ((ht1₂.2.1 u₂ hu₂U).of_le (by decide)) ((ht1₂.2.2.1 u₂ hu₂U).of_le (by decide))]
      change ruledH11 curvedWalkerF curvedWitnessAlpha12 β₂ γ₂ u₂ = 2 * Real.sqrt 23
      simp only [ruledH11_def, ruledNormalVec_def, hA₂, walkerF3_curvedWalkerF,
        walkerF4_curvedWalkerF, walkerBilin_eq, ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def,
        ruledE_def, hu₂0, deriv_curvedWitnessAlpha12, deriv2_curvedWitnessAlpha12, hdγ0, hd2γ0]
      simp [u₂, β₂, γ₂, curvedWitnessAlpha12_apply, curvedWalkerF_apply]
      field_simp [hsq23]
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 23)]
    rw [hlhs1, hval1]
    intro h
    have hsq : Real.sqrt 23 = 7 / 2 := by linarith
    exact absurd (congrArg (· ^ 2) hsq) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  · have hlhs₂ :
        (walkerF3 curvedWalkerF x₂ * β₂ (u₂ 0) 2 * N₂ 3 *
            (deriv curvedWitnessAlpha12 (u₂ 0) 2 + u₂ 1 * deriv β₂ (u₂ 0) 2 +
              u₂ 2 * deriv γ₂ (u₂ 0) 2) +
          walkerF4 curvedWalkerF x₂ * β₂ (u₂ 0) 3 * N₂ 2 *
            (deriv curvedWitnessAlpha12 (u₂ 0) 3 + u₂ 1 * deriv β₂ (u₂ 0) 3 -
              u₂ 2 * deriv γ₂ (u₂ 0) 3) +
          (N₂ 2 * deriv β₂ (u₂ 0) 0 + N₂ 3 * deriv β₂ (u₂ 0) 1)) /
          Real.sqrt (2 * fu₂ * N₂ 2 * N₂ 3 + (N₂ 0 * N₂ 2 + N₂ 1 * N₂ 3)) =
        3 / 4 := by
      rw [hden₂, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [x₂, N₂, ruledNormalVec_def, walkerF3_curvedWalkerF, walkerF4_curvedWalkerF,
        ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def, hu₂0,
        deriv_curvedWitnessAlpha12, hdγ0]
      simp [u₂, β₂, γ₂, curvedWitnessAlpha12_apply]; norm_num
    have hval₂ : walkerSecondFundForm curvedWalkerF
        (twoRuledMap curvedWitnessAlpha12 β₂ γ₂) u₂ 0 1 = 6 / Real.sqrt 23 := by
      rw [walkerSecondFundForm_twoRuledMap curvedWalkerF ((ht1₂.1 u₂ hu₂U).of_le (by decide))
          ((ht1₂.2.1 u₂ hu₂U).of_le (by decide)) ((ht1₂.2.2.1 u₂ hu₂U).of_le (by decide))]
      simp only [Matrix.of_apply, ruledH12_def, ruledNormalVec_def, hA₂,
        walkerF3_curvedWalkerF, walkerF4_curvedWalkerF, walkerBilin_eq, ruledG1_def, ruledG2_def,
        ruledG3_def, ruledG4_def, ruledE_def, hu₂0, deriv_curvedWitnessAlpha12, hdγ0,
        u₂, β₂, γ₂, deriv_const, curvedWitnessAlpha12_apply, curvedWalkerF_apply, Fin.isValue,
        twoRuledMap_apply, Nat.succ_eq_add_one, Nat.reduceAdd, mul_zero,
        add_zero, mul_one, Matrix.cons_val_zero, zero_add, Matrix.cons_val_one, mul_neg, inv_div,
        Matrix.cons_add, Matrix.empty_add_empty, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty,
        Pi.add_apply, Pi.zero_apply, neg_mul, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_two, Matrix.cons_val_three]
      field_simp [hsq23]; norm_num
    rw [hlhs₂, hval₂]
    intro h; have hsq : Real.sqrt 23 = 8 := by field_simp at h; linarith
    exact absurd (congrArg (· ^ 2) hsq) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- **Counterexample to `\label{eq3.17}` subscript typo (`main.tex:534`)**: on `linearWalkerF`
(`f₃ = 1 ≠ 0`, unlike `f = 1` where `f₃ = 0`), with `α(t) = ![t, 0, t, 0]`,
`β(t) = ![1, t, 1 / 2, 0]`, `γ = curvedWitnessGamma1` at `u = ![0, 1, 0]`, the literal
`\label{eq3.17}` expression with `u 1 * deriv β (u 0) 1` (`u₂ β'₂` instead of `u₂ β'₃`)
disagrees with `ruledMeanNumerType1` (`-147/256 ≠ -105/128`). -/
theorem counterexample_meanNumer_subscript_typos :
    let f := linearWalkerF; let γ := curvedWitnessGamma1
    let α : ℝ → Fin 4 → ℝ := fun t ↦ ![t, 0, t, 0]
    let β : ℝ → Fin 4 → ℝ := fun t ↦ ![1, t, 1 / 2, 0]
    let u : Fin 3 → ℝ := ![0, 1, 0]; let x := twoRuledMap α β γ u
    let f3 := walkerF3 f x; let f4 := walkerF4 f x
    let a := ruledA f α β γ u; let b := ruledB f α β γ u
    let c := ruledC f α β γ u; let e := ruledEInner f α β γ u
    let G2 := ruledG3 α β γ u; let G3 := ruledG4 α β γ u
    let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
    let w11 := deriv (deriv α) (u 0) + u 1 • deriv (deriv β) (u 0) + u 2 • deriv (deriv γ) (u 0)
    IsTwoRuledType1 f α β γ Set.univ ∧
      ruledDetType1 f α β γ u ≠ 0 ∧
      (1 - e ^ 2) *
          (f3 * G3 * (deriv α (u 0) 2 + u 1 * deriv β (u 0) 1 + u 2 * deriv γ (u 0) 2) +
            f4 * G2 * v1 3 + (G2 * w11 0 + G3 * w11 1)) +
        2 * (c * e - b) *
          (f3 * β (u 0) 2 * G3 * v1 2 + f4 * β (u 0) 3 * G2 * v1 3 +
            (G2 * deriv β (u 0) 0 + G3 * deriv β (u 0) 1)) +
        2 * (b * e - c) *
          (f3 * γ (u 0) 2 * G3 * v1 2 + f4 * γ (u 0) 3 * G2 * v1 3 +
            (G2 * deriv γ (u 0) 0 + G3 * deriv γ (u 0) 1)) +
        2 * (b * c - a * e) *
          (f3 * β (u 0) 2 * γ (u 0) 2 * G3 + f4 * β (u 0) 3 * γ (u 0) 3 * G2) +
        (a - c ^ 2) * (f3 * β (u 0) 2 ^ 2 * G3 + f4 * β (u 0) 3 ^ 2 * G2) +
        (a - b ^ 2) * (f3 * γ (u 0) 2 ^ 2 * G3 + f4 * γ (u 0) 3 ^ 2 * G2) ≠
      ruledMeanNumerType1 f α β γ u := by
  intro f γ α β u x f3 f4 a b c e G2 G3 v1 w11
  have ht1 : IsTwoRuledType1 f α β γ Set.univ := ⟨fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> dsimp [α] <;> fun_prop).contDiffAt, fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> dsimp [β] <;> fun_prop).contDiffAt, fun _ _ ↦ contDiffAt_const,
    fun v _ ↦ by simp [α, β, γ, walkerBilin_self, curvedWitnessGamma1_apply]⟩
  have hdα : ∀ t : ℝ, deriv α t = ![1, 0, 1, 0] := fun t ↦
    deriv_curve4 (hasDerivAt_id' t) (hasDerivAt_const t 0) (hasDerivAt_id' t) (hasDerivAt_const t 0)
  have hd2α : deriv (deriv α) 0 = 0 := deriv2_const_curve4 hdα
  have hdβ : ∀ t : ℝ, deriv β t = ![0, 1, 0, 0] := fun t ↦ deriv_curve4 (hasDerivAt_const t 1)
    (hasDerivAt_id' t) (hasDerivAt_const t (1 / 2)) (hasDerivAt_const t 0)
  have hd2β : deriv (deriv β) 0 = 0 := deriv2_const_curve4 hdβ
  have hu0 : u 0 = 0 := rfl
  have hdet : ruledDetType1 f α β γ u = -(7 / 16 : ℝ) := by
    rw [ruledDetType1_def]
    simp only [ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def, ruledF_def, hu0,
      hdα, hdβ]
    simp [f, u, α, β, γ, curvedWitnessGamma1_apply, linearWalkerF_apply]; norm_num
  have hAne : ruledNormFactor f α β γ u ≠ 0 :=
    ruledNormFactor_ne_zero_of_type1 f α β γ ht1 (Set.mem_univ u) (by rw [hdet]; norm_num)
  refine ⟨ht1, by rw [hdet]; norm_num, ?_⟩
  dsimp only [f, γ, x, f3, f4, a, b, c, e, G2, G3, v1, w11]; dsimp only [f, α, β, γ, u] at hAne
  rw [ruledMeanNumerType1_def]
  simp only [ruledUnnormH11_def, ruledUnnormH12_def, ruledUnnormH13_def, ruledUnnormH22_def,
    ruledUnnormH23_def, ruledUnnormH33_def, ruledNormalVec_def, walkerF3_linearWalkerF,
    walkerF4_linearWalkerF, walkerBilin_eq, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def,
    ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def, ruledF_def, hu0, hdα, hd2α,
    hdβ, hd2β]
  simp [u, α, β, deriv_curvedWitnessGamma1, curvedWitnessGamma1_apply, linearWalkerF_apply]
  field_simp [hAne]; norm_num

/-- **Counterexample to `\label{eq3.23}` Laplace-Beltrami quotient rule (`main.tex:632-640`)**:
on `f = 1`, `α(t) = ![t ^ 2, 0, t, 0]`, `β = curvedWitnessBeta1`, `γ = curvedWitnessGamma1` at
`u = 0`, `coord = 2`, omitting `1 / 2` in `V_k N_k` (`-1 / 2`) disagrees with `Δφ` (`0`). -/
theorem counterexample_eq3_23_laplaceBeltrami_quotient :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let α : ℝ → Fin 4 → ℝ := fun t ↦ ![t ^ 2, 0, t, 0]
    let β := curvedWitnessBeta1; let γ := curvedWitnessGamma1
    let u : Fin 3 → ℝ := 0; let coord : Fin 4 := 2
    let a := ruledA f α β γ; let b := ruledB f α β γ; let c := ruledC f α β γ
    let W : (Fin 3 → ℝ) → ℝ := fun v ↦ a v - b v ^ 2 - c v ^ 2
    let N1 : (Fin 3 → ℝ) → ℝ := fun v ↦
      (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) -
        b v * β (v 0) coord - c v * γ (v 0) coord
    let N2 : (Fin 3 → ℝ) → ℝ := fun v ↦
      -b v * (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
        (a v - c v ^ 2) * β (v 0) coord + b v * c v * γ (v 0) coord
    let N3 : (Fin 3 → ℝ) → ℝ := fun v ↦
      -c v * (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
        b v * c v * β (v 0) coord + (a v - b v ^ 2) * γ (v 0) coord
    let Wu := W u; let V1 := PseudoEuclidean.coordPartialScalar 0 W u
    let V2 := PseudoEuclidean.coordPartialScalar 1 W u
    let V3 := PseudoEuclidean.coordPartialScalar 2 W u
    IsTwoRuledType1 f α β γ Set.univ ∧
      IsOrthogonalDirectors f α β γ Set.univ ∧
      ruledDetType1 f α β γ 0 = -1 ∧
      ruledDetType1 f α β γ 0 ≠ 0 ∧
      (Real.sqrt |Wu|)⁻¹ *
          ((PseudoEuclidean.coordPartialScalar 0 N1 u * Wu - V1 * N1 u) /
              (|Wu| * Real.sqrt |Wu|) +
            (PseudoEuclidean.coordPartialScalar 1 N2 u * Wu - V2 * N2 u) /
              (|Wu| * Real.sqrt |Wu|) +
            (PseudoEuclidean.coordPartialScalar 2 N3 u * Wu - V3 * N3 u) /
              (|Wu| * Real.sqrt |Wu|)) ≠
        walkerLaplaceBeltrami f (twoRuledMap α β γ) (fun w ↦ twoRuledMap α β γ w 2) 0 := by
  intro f α β γ u coord a b c W N1 N2 N3 Wu V1 V2 V3
  have ht1 : IsTwoRuledType1 f α β γ Set.univ := ⟨fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> dsimp [α] <;> fun_prop).contDiffAt, fun _ _ ↦ contDiffAt_const,
    fun _ _ ↦ contDiffAt_const, fun v _ ↦ by
      simp [f, β, γ, walkerBilin_self, curvedWitnessBeta1_apply, curvedWitnessGamma1_apply]⟩
  have horth : IsOrthogonalDirectors f α β γ Set.univ := fun v _ ↦ by
    simp [f, β, γ, walkerBilin_eq, curvedWitnessBeta1_apply, curvedWitnessGamma1_apply]
  have hdα : ∀ t : ℝ, deriv α t = ![2 * t, 0, 1, 0] := fun t ↦ deriv_curve4
    (by simpa using hasDerivAt_pow 2 t) (hasDerivAt_const t 0) (hasDerivAt_id' t)
      (hasDerivAt_const t 0)
  have ha_eq : ∀ v : Fin 3 → ℝ, a v = 4 * v 0 := fun v ↦ by
    simp [a, f, β, γ, ruledA_def, hdα, deriv_curvedWitnessBeta1, deriv_curvedWitnessGamma1]; ring
  have hb_eq : ∀ v : Fin 3 → ℝ, b v = v 0 + 1 := fun v ↦ by
    simp [b, f, β, γ, ruledB_def, ruledF_def, hdα, deriv_curvedWitnessBeta1,
      deriv_curvedWitnessGamma1, curvedWitnessBeta1_apply]; ring
  have hc_eq : ∀ v : Fin 3 → ℝ, c v = 0 := fun v ↦ by
    simp [c, f, β, γ, ruledC_def, ruledE_def, hdα, deriv_curvedWitnessBeta1,
      deriv_curvedWitnessGamma1, curvedWitnessGamma1_apply]
  have hW_eq : ∀ v : Fin 3 → ℝ, W v = -(v 0 - 1) ^ 2 := fun v ↦ by
    simp [W, ha_eq, hb_eq, hc_eq]; ring
  have hdet : ruledDetType1 f α β γ 0 = -1 := by
    simp [ruledDetType1_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def,
      ruledF_def, f, β, γ, hdα, deriv_curvedWitnessBeta1, deriv_curvedWitnessGamma1,
      curvedWitnessBeta1_apply, curvedWitnessGamma1_apply]
  have hne0 : ruledDetType1 f α β γ 0 ≠ 0 := by rw [hdet]; norm_num
  have hlap : walkerLaplaceBeltrami f (twoRuledMap α β γ) (fun w ↦ twoRuledMap α β γ w 2) 0 =
      ruledLaplaceType1OrthComp f α β γ 0 2 := walkerLaplaceBeltrami_type1_orth f α β γ 2
    isOpen_univ ht1 horth (Set.mem_univ 0) hne0 (differentiableAt_const (1 : ℝ))
  have hV1 : V1 = 2 := coordPartialScalar_zero_eq W (fun t ↦ -(t - 1) ^ 2) 2 hW_eq
    (by convert (((hasDerivAt_id' (0 : ℝ)).sub_const 1).pow 2).neg using 1; norm_num)
  have hV2 : V2 = 0 := coordPartialScalar_const_update W 1 u (-1) fun t ↦ by rw [hW_eq]; simp [u]
  have hV3 : V3 = 0 := coordPartialScalar_const_update W 2 u (-1) fun t ↦ by rw [hW_eq]; simp [u]
  have hN1_eq : ∀ v : Fin 3 → ℝ, N1 v = (1 - v 0) / 2 := fun v ↦ by
    simp [N1, β, γ, coord, hb_eq, hc_eq, hdα, deriv_curvedWitnessBeta1, deriv_curvedWitnessGamma1,
      curvedWitnessBeta1_apply, curvedWitnessGamma1_apply]; ring
  have hN2_eq : ∀ v : Fin 3 → ℝ, N2 v = v 0 - 1 := fun v ↦ by
    simp [N2, β, γ, coord, ha_eq, hb_eq, hc_eq, hdα, deriv_curvedWitnessBeta1,
      deriv_curvedWitnessGamma1, curvedWitnessBeta1_apply, curvedWitnessGamma1_apply]; ring
  have hN3_eq : ∀ v : Fin 3 → ℝ, N3 v = 0 := fun v ↦ by
    simp [N3, β, γ, coord, hc_eq, deriv_curvedWitnessGamma1, curvedWitnessGamma1_apply]
  have hdN1 : PseudoEuclidean.coordPartialScalar 0 N1 u = -(1 / 2 : ℝ) :=
    coordPartialScalar_zero_eq N1 (fun t ↦ (1 - t) / 2) (-(1 / 2)) hN1_eq
      (by convert ((hasDerivAt_const (0 : ℝ) 1).fun_sub (hasDerivAt_id' 0)).div_const 2 using 1
          norm_num)
  have hdN2 : PseudoEuclidean.coordPartialScalar 1 N2 u = 0 :=
    coordPartialScalar_const_update N2 1 u (-1) fun t ↦ by rw [hN2_eq]; simp [u]
  have hdN3 : PseudoEuclidean.coordPartialScalar 2 N3 u = 0 :=
    coordPartialScalar_const_update N3 2 u 0 fun t ↦ by rw [hN3_eq]
  refine ⟨ht1, horth, hdet, hne0, ?_⟩
  have htrue0 : walkerLaplaceBeltrami f (twoRuledMap α β γ) (fun w ↦ twoRuledMap α β γ w 2) 0 =
      0 := by
    rw [hlap, ruledLaplaceType1OrthComp_def]
    dsimp only [Wu, V1, V2, V3, W, N1, N2, N3, a, b, c, u, coord] at hV1 hV2 hV3 hdN1 hdN2 hdN3
    dsimp only; rw [hV1, hV2, hV3, hdN1, hdN2, hdN3]
    simp [f, ruledA_def, ruledB_def, ruledF_def, ruledC_def, ruledE_def, hdα, β, γ,
      curvedWitnessBeta1_apply, curvedWitnessGamma1_apply]; norm_num
  rw [htrue0, hV1, hV2, hV3, hdN1, hdN2, hdN3]; simp [Wu, hW_eq, hN1_eq, hN2_eq, hN3_eq, u]
  norm_num

private lemma curvedWitnessBeta2_apply (t : ℝ) :
    curvedWitnessBeta2 t = ![-1, 0, 1 / 2, 0] := by ext i; fin_cases i <;> rfl

private lemma curvedWitnessGamma2_apply (t : ℝ) :
    curvedWitnessGamma2 t = ![-(1 / 2 : ℝ), -1, 0, 1 / 2] := by ext i; fin_cases i <;> rfl

private lemma deriv_curvedWitnessBeta2 (t : ℝ) : deriv curvedWitnessBeta2 t = 0 := deriv_const t _
private lemma deriv_curvedWitnessGamma2 (t : ℝ) : deriv curvedWitnessGamma2 t = 0 := deriv_const t _

private lemma coordPartialScalar_eq_of_hasDerivAt (g : (Fin 3 → ℝ) → ℝ) (i : Fin 3)
    (u : Fin 3 → ℝ) (h : ℝ → ℝ) (d : ℝ) (hf : ∀ t, g (Function.update u i t) = h t)
    (hd : HasDerivAt h d (u i)) : PseudoEuclidean.coordPartialScalar i g u = d := by
  rw [PseudoEuclidean.coordPartialScalar_def,
    show (fun t ↦ g (Function.update u i t)) = h from funext hf]
  exact hd.deriv

/-- **Counterexamples to `\label{eq3.18}`, `\label{eq4.7}`, `\label{eq4.8}`, and `\label{eq5.7}`
subscript typos (`main.tex:577-582, 724-729, 767-772, 886-897`)**: on explicit non-degenerate
hypersurfaces (`ruledDetType* ≠ 0`) with `linearWalkerF` (`f₃ = f₄ = 1`),
(i) `\label{eq3.18}` (`u₃ γ'₄`, `γ'₄`, `f₄ γ₄² G₃`) disagrees with `ruledMeanNumerType1Orth`;
(ii) `\label{eq4.7}` (`u₂ γ'₄` in `h₁₁`) disagrees with `ruledMeanNumerType2`;
(iii) `\label{eq4.8}` (`u₂ β'₂`, `f₄ γ₄² G₃`) disagrees with `ruledMeanNumerType2Orth`;
(iv) `\label{eq5.7}` (`u₂ γ'₄` in `h₁₁`) disagrees with `ruledMeanNumerType3`. -/
theorem counterexample_meanNumer_type23_typos :
    let f := linearWalkerF
    let α₁ : ℝ → Fin 4 → ℝ := fun t ↦ ![t, t, 1, t]
    let β₁ : ℝ → Fin 4 → ℝ := fun _ ↦ ![1, 0, 1 / 2, 0]
    let γ₁ : ℝ → Fin 4 → ℝ := fun t ↦ ![-(1 / 2 : ℝ), (1 / 2) / (1 / 2 + t), 0, 1 / 2 + t]
    let U₁ : Set (Fin 3 → ℝ) := {u | -(1 / 4 : ℝ) < u 0 ∧
      walkerBilin f (twoRuledMap α₁ β₁ γ₁ u) (β₁ (u 0)) (γ₁ (u 0)) = 0}
    let u₁ : Fin 3 → ℝ := ![0, 1, -1]
    let x₁ := twoRuledMap α₁ β₁ γ₁ u₁
    let f3₁ := walkerF3 f x₁; let f4₁ := walkerF4 f x₁
    let a₁ := ruledA f α₁ β₁ γ₁ u₁; let b₁ := ruledB f α₁ β₁ γ₁ u₁
    let c₁ := ruledC f α₁ β₁ γ₁ u₁
    let G3₁ := ruledG3 α₁ β₁ γ₁ u₁; let G4₁ := ruledG4 α₁ β₁ γ₁ u₁
    let v1₁ := deriv α₁ (u₁ 0) + u₁ 1 • deriv β₁ (u₁ 0) + u₁ 2 • deriv γ₁ (u₁ 0)
    let w11₁ := deriv (deriv α₁) (u₁ 0) + u₁ 1 • deriv (deriv β₁) (u₁ 0) +
      u₁ 2 • deriv (deriv γ₁) (u₁ 0)
    let α₂ : ℝ → Fin 4 → ℝ := fun t ↦ ![t, t, 0, 0]
    let β₂ : ℝ → Fin 4 → ℝ := fun _ ↦ ![-1, 0, 1 / 2, 0]
    let γ₂ : ℝ → Fin 4 → ℝ := fun t ↦ ![-(1 / 2 : ℝ), -(1 / 2) / (1 / 2 + t), 0, 1 / 2 + t]
    let U₂ : Set (Fin 3 → ℝ) := {u | -(1 / 4 : ℝ) < u 0}
    let u₂ : Fin 3 → ℝ := ![0, 1, 0]
    let x₂ := twoRuledMap α₂ β₂ γ₂ u₂
    let f3₂ := walkerF3 f x₂; let f4₂ := walkerF4 f x₂
    let a₂ := ruledA f α₂ β₂ γ₂ u₂; let b₂ := ruledB f α₂ β₂ γ₂ u₂
    let c₂ := ruledC f α₂ β₂ γ₂ u₂; let e₂ := ruledEInner f α₂ β₂ γ₂ u₂
    let G3₂ := ruledG3 α₂ β₂ γ₂ u₂; let G4₂ := ruledG4 α₂ β₂ γ₂ u₂
    let v1₂ := deriv α₂ (u₂ 0) + u₂ 1 • deriv β₂ (u₂ 0) + u₂ 2 • deriv γ₂ (u₂ 0)
    let w11₂ := deriv (deriv α₂) (u₂ 0) + u₂ 1 • deriv (deriv β₂) (u₂ 0) +
      u₂ 2 • deriv (deriv γ₂) (u₂ 0)
    let α₃ : ℝ → Fin 4 → ℝ := fun t ↦ ![t, t, 1, 0]
    let β₃ : ℝ → Fin 4 → ℝ := fun t ↦ ![-1, t, 1 / 2, 0]
    let γ₃ : ℝ → Fin 4 → ℝ := fun _ ↦ ![-(1 / 2 : ℝ), -1, 0, 1 / 2]
    let U₃ : Set (Fin 3 → ℝ) :=
      {u | walkerBilin f (twoRuledMap α₃ β₃ γ₃ u) (β₃ (u 0)) (γ₃ (u 0)) = 0}
    let u₃ : Fin 3 → ℝ := ![0, 1, -1]
    let x₃ := twoRuledMap α₃ β₃ γ₃ u₃
    let f3₃ := walkerF3 f x₃; let f4₃ := walkerF4 f x₃
    let a₃ := ruledA f α₃ β₃ γ₃ u₃; let b₃ := ruledB f α₃ β₃ γ₃ u₃
    let c₃ := ruledC f α₃ β₃ γ₃ u₃
    let G3₃ := ruledG3 α₃ β₃ γ₃ u₃; let G4₃ := ruledG4 α₃ β₃ γ₃ u₃
    let v1₃ := deriv α₃ (u₃ 0) + u₃ 1 • deriv β₃ (u₃ 0) + u₃ 2 • deriv γ₃ (u₃ 0)
    let w11₃ := deriv (deriv α₃) (u₃ 0) + u₃ 1 • deriv (deriv β₃) (u₃ 0) +
      u₃ 2 • deriv (deriv γ₃) (u₃ 0)
    let α₄ : ℝ → Fin 4 → ℝ := fun t ↦ ![t, 0, t, 0]
    let β₄ : ℝ → Fin 4 → ℝ := fun _ ↦ ![0, 1, 0, 0]
    let γ₄ : ℝ → Fin 4 → ℝ := fun t ↦ ![0, 0, 0, 1 + t]
    let u₄ : Fin 3 → ℝ := ![0, 1, 0]
    let x₄ := twoRuledMap α₄ β₄ γ₄ u₄
    let f3₄ := walkerF3 f x₄; let f4₄ := walkerF4 f x₄
    let a₄ := ruledA f α₄ β₄ γ₄ u₄; let b₄ := ruledB f α₄ β₄ γ₄ u₄
    let c₄ := ruledC f α₄ β₄ γ₄ u₄; let e₄ := ruledEInner f α₄ β₄ γ₄ u₄
    let G3₄ := ruledG3 α₄ β₄ γ₄ u₄; let G4₄ := ruledG4 α₄ β₄ γ₄ u₄
    let v1₄ := deriv α₄ (u₄ 0) + u₄ 1 • deriv β₄ (u₄ 0) + u₄ 2 • deriv γ₄ (u₄ 0)
    let w11₄ := deriv (deriv α₄) (u₄ 0) + u₄ 1 • deriv (deriv β₄) (u₄ 0) +
      u₄ 2 • deriv (deriv γ₄) (u₄ 0)
    (IsTwoRuledType1 f α₁ β₁ γ₁ U₁ ∧ IsOrthogonalDirectors f α₁ β₁ γ₁ U₁ ∧ u₁ ∈ U₁ ∧
      ruledDetType1 f α₁ β₁ γ₁ u₁ ≠ 0 ∧
      ((f3₁ * G4₁ * v1₁ 2 + f4₁ * G3₁ * v1₁ 3 + (G3₁ * w11₁ 0 + G4₁ * w11₁ 1)) -
        2 * b₁ * (f3₁ * β₁ (u₁ 0) 2 * G4₁ * (deriv α₁ (u₁ 0) 2 + u₁ 1 * deriv β₁ (u₁ 0) 2 +
            u₁ 2 * deriv γ₁ (u₁ 0) 3) +
          f4₁ * β₁ (u₁ 0) 3 * G3₁ * (deriv α₁ (u₁ 0) 3 + u₁ 1 * deriv β₁ (u₁ 0) 3 +
            deriv γ₁ (u₁ 0) 3) +
          (G3₁ * deriv β₁ (u₁ 0) 0 + G4₁ * deriv β₁ (u₁ 0) 1)) -
        2 * c₁ * (f3₁ * γ₁ (u₁ 0) 2 * G4₁ * v1₁ 2 + f4₁ * γ₁ (u₁ 0) 3 * G3₁ * v1₁ 3 +
          (G3₁ * deriv γ₁ (u₁ 0) 0 + G4₁ * deriv γ₁ (u₁ 0) 1)) +
        2 * b₁ * c₁ * (f3₁ * β₁ (u₁ 0) 2 * γ₁ (u₁ 0) 2 * G4₁ +
          f4₁ * β₁ (u₁ 0) 3 * γ₁ (u₁ 0) 3 * G3₁) +
        (a₁ - c₁ ^ 2) * (f3₁ * β₁ (u₁ 0) 2 ^ 2 * G4₁ + f4₁ * γ₁ (u₁ 0) 3 ^ 2 * G3₁) +
        (a₁ - b₁ ^ 2) * (f3₁ * γ₁ (u₁ 0) 2 ^ 2 * G4₁ + f4₁ * γ₁ (u₁ 0) 3 ^ 2 * G3₁)) ≠
      ruledMeanNumerType1Orth f α₁ β₁ γ₁ u₁) ∧
    (IsTwoRuledType2 f α₂ β₂ γ₂ U₂ ∧ u₂ ∈ U₂ ∧ ruledDetType2 f α₂ β₂ γ₂ u₂ ≠ 0 ∧
      ((1 - e₂ ^ 2) * (f3₂ * G4₂ * v1₂ 2 +
          f4₂ * G3₂ * (deriv α₂ (u₂ 0) 3 + u₂ 1 * deriv γ₂ (u₂ 0) 3 + u₂ 2 * deriv γ₂ (u₂ 0) 3) +
          (G3₂ * w11₂ 0 + G4₂ * w11₂ 1)) +
        2 * (c₂ * e₂ + b₂) * (f3₂ * β₂ (u₂ 0) 2 * G4₂ * v1₂ 2 + f4₂ * β₂ (u₂ 0) 3 * G3₂ * v1₂ 3 +
          (G3₂ * deriv β₂ (u₂ 0) 0 + G4₂ * deriv β₂ (u₂ 0) 1)) +
        2 * (b₂ * e₂ + c₂) * (f3₂ * γ₂ (u₂ 0) 2 * G4₂ * v1₂ 2 + f4₂ * γ₂ (u₂ 0) 3 * G3₂ * v1₂ 3 +
          (G3₂ * deriv γ₂ (u₂ 0) 0 + G4₂ * deriv γ₂ (u₂ 0) 1)) +
        2 * (b₂ * c₂ - a₂ * e₂) * (f3₂ * β₂ (u₂ 0) 2 * γ₂ (u₂ 0) 2 * G4₂ +
          f4₂ * β₂ (u₂ 0) 3 * γ₂ (u₂ 0) 3 * G3₂) +
        (-a₂ - c₂ ^ 2) * (f3₂ * β₂ (u₂ 0) 2 ^ 2 * G4₂ + f4₂ * β₂ (u₂ 0) 3 ^ 2 * G3₂) +
        (-a₂ - b₂ ^ 2) * (f3₂ * γ₂ (u₂ 0) 2 ^ 2 * G4₂ + f4₂ * γ₂ (u₂ 0) 3 ^ 2 * G3₂)) ≠
      ruledMeanNumerType2 f α₂ β₂ γ₂ u₂) ∧
    (IsTwoRuledType2 f α₃ β₃ γ₃ U₃ ∧ IsOrthogonalDirectors f α₃ β₃ γ₃ U₃ ∧ u₃ ∈ U₃ ∧
      ruledDetType2 f α₃ β₃ γ₃ u₃ ≠ 0 ∧
      ((f3₃ * G4₃ * v1₃ 2 + f4₃ * G3₃ * v1₃ 3 + (G3₃ * w11₃ 0 + G4₃ * w11₃ 1)) +
        2 * b₃ * (f3₃ * β₃ (u₃ 0) 2 * G4₃ * v1₃ 2 + f4₃ * β₃ (u₃ 0) 3 * G3₃ * v1₃ 3 +
          (G3₃ * deriv β₃ (u₃ 0) 0 + G4₃ * deriv β₃ (u₃ 0) 1)) +
        2 * c₃ * (f3₃ * γ₃ (u₃ 0) 2 * G4₃ * v1₃ 2 +
          f4₃ * γ₃ (u₃ 0) 3 * G3₃ * (deriv α₃ (u₃ 0) 3 + u₃ 1 * deriv β₃ (u₃ 0) 1 +
            u₃ 2 * deriv γ₃ (u₃ 0) 3) +
          (G3₃ * deriv γ₃ (u₃ 0) 0 + G4₃ * deriv γ₃ (u₃ 0) 1)) +
        2 * b₃ * c₃ * (f3₃ * β₃ (u₃ 0) 2 * γ₃ (u₃ 0) 2 * G4₃ +
          f4₃ * β₃ (u₃ 0) 3 * γ₃ (u₃ 0) 3 * G3₃) +
        (-a₃ - c₃ ^ 2) * (f3₃ * β₃ (u₃ 0) 2 ^ 2 * G4₃ + f4₃ * γ₃ (u₃ 0) 3 ^ 2 * G3₃) +
        (-a₃ - b₃ ^ 2) * (f3₃ * γ₃ (u₃ 0) 2 ^ 2 * G4₃ + f4₃ * γ₃ (u₃ 0) 3 ^ 2 * G3₃)) ≠
      ruledMeanNumerType2Orth f α₃ β₃ γ₃ u₃) ∧
    (IsTwoRuledType3 f α₄ β₄ γ₄ Set.univ ∧ ruledDetType3 f α₄ β₄ γ₄ u₄ ≠ 0 ∧
      (-e₄ ^ 2 * (f3₄ * G4₄ * v1₄ 2 +
          f4₄ * G3₄ * (deriv α₄ (u₄ 0) 3 + u₄ 1 * deriv γ₄ (u₄ 0) 3 + u₄ 2 * deriv γ₄ (u₄ 0) 3) +
          (G3₄ * w11₄ 0 + G4₄ * w11₄ 1)) +
        2 * c₄ * e₄ * (f3₄ * β₄ (u₄ 0) 2 * G4₄ * v1₄ 2 + f4₄ * β₄ (u₄ 0) 3 * G3₄ * v1₄ 3 +
          (G3₄ * deriv β₄ (u₄ 0) 0 + G4₄ * deriv β₄ (u₄ 0) 1)) +
        2 * b₄ * e₄ * (f3₄ * γ₄ (u₄ 0) 2 * G4₄ * v1₄ 2 + f4₄ * γ₄ (u₄ 0) 3 * G3₄ * v1₄ 3 +
          (G3₄ * deriv γ₄ (u₄ 0) 0 + G4₄ * deriv γ₄ (u₄ 0) 1)) +
        2 * (b₄ * c₄ - a₄ * e₄) * (f3₄ * β₄ (u₄ 0) 2 * γ₄ (u₄ 0) 2 * G4₄ +
          f4₄ * β₄ (u₄ 0) 3 * γ₄ (u₄ 0) 3 * G3₄) -
        c₄ ^ 2 * (f3₄ * β₄ (u₄ 0) 2 ^ 2 * G4₄ + f4₄ * β₄ (u₄ 0) 3 ^ 2 * G3₄) -
        b₄ ^ 2 * (f3₄ * γ₄ (u₄ 0) 2 ^ 2 * G4₄ + f4₄ * γ₄ (u₄ 0) 3 ^ 2 * G3₄)) ≠
      ruledMeanNumerType3 f α₄ β₄ γ₄ u₄) := by
  intro f α₁ β₁ γ₁ U₁ u₁ x₁ f3₁ f4₁ a₁ b₁ c₁ G3₁ G4₁ v1₁ w11₁
    α₂ β₂ γ₂ U₂ u₂ x₂ f3₂ f4₂ a₂ b₂ c₂ e₂ G3₂ G4₂ v1₂ w11₂
    α₃ β₃ γ₃ U₃ u₃ x₃ f3₃ f4₃ a₃ b₃ c₃ G3₃ G4₃ v1₃ w11₃
    α₄ β₄ γ₄ u₄ x₄ f3₄ f4₄ a₄ b₄ c₄ e₄ G3₄ G4₄ v1₄ w11₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hne1 : ∀ v ∈ U₁, (1 / 2 : ℝ) + v 0 ≠ 0 := fun v hv ↦ by
      simp only [U₁, Set.mem_ofPred_eq] at hv; linarith [hv.1]
    have ht1 : IsTwoRuledType1 f α₁ β₁ γ₁ U₁ :=
      ⟨fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp [α₁] <;> fun_prop).contDiffAt,
        fun _ _ ↦ contDiffAt_const,
        fun v hv ↦ contDiffAt_pi.mpr fun i ↦ by fin_cases i <;> dsimp only [γ₁] <;>
          first | exact contDiffAt_const | exact contDiffAt_const.add contDiffAt_id |
            exact contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (hne1 v hv),
        fun v hv ↦ ⟨by simp [β₁, walkerBilin_self], by
          rw [mem_walkerSitterSpace_iff, walkerBilin_self]
          change 2 * (-(1 / 2 : ℝ)) * 0 + 2 * ((1 / 2) / (1 / 2 + v 0)) * (1 / 2 + v 0) +
            2 * f _ _ * 0 * (1 / 2 + v 0) = 1
          linear_combination 2 * div_mul_cancel₀ (1 / 2 : ℝ) (hne1 v hv)⟩⟩
    have horth1 : IsOrthogonalDirectors f α₁ β₁ γ₁ U₁ := fun _ hv ↦ hv.2
    have hu1U : u₁ ∈ U₁ := by
      refine ⟨by simp [u₁], ?_⟩
      simp [u₁, f, α₁, β₁, γ₁, walkerBilin_eq, linearWalkerF_apply]
    have hdα1 : ∀ t : ℝ, deriv α₁ t = ![1, 1, 0, 1] := fun t ↦ deriv_curve4
      (hasDerivAt_id' t) (hasDerivAt_id' t) (hasDerivAt_const t 1) (hasDerivAt_id' t)
    have hd2α1 : deriv (deriv α₁) 0 = 0 := deriv2_const_curve4 hdα1
    have hdγ_near1 : ∀ t ∈ Set.Ioi (-(1 / 4 : ℝ)),
        deriv γ₁ t = ![0, -(1 / 2 : ℝ) / (1 / 2 + t) ^ 2, 0, 1] := fun t ht ↦ by
      have hne : (1 / 2 : ℝ) + t ≠ 0 := by simp only [Set.mem_Ioi] at ht; linarith
      have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) + s) (0 + 1) t :=
        (hasDerivAt_const t _).fun_add (hasDerivAt_id' t)
      dsimp only [γ₁]
      refine deriv_curve4 (hasDerivAt_const t _) ?_ (hasDerivAt_const t _) (by simpa using hd1)
      convert (hasDerivAt_const t (1 / 2 : ℝ)).fun_div hd1 hne using 1; ring
    have hdγ01 : deriv γ₁ 0 = ![0, -2, 0, 1] := by rw [hdγ_near1 0 (by norm_num)]; norm_num
    have hd2γ01 : deriv (deriv γ₁) 0 = ![0, 8, 0, 0] := by
      have hev : deriv γ₁ =ᶠ[nhds (0 : ℝ)]
          fun t ↦ ![0, -(1 / 2 : ℝ) / (1 / 2 + t) ^ 2, 0, 1] := by
        filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : -(1 / 4 : ℝ) < 0)] with t ht
        exact hdγ_near1 t ht
      rw [hev.deriv_eq]
      have hd1 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) + s) ^ 2) 1 0 := by
        convert (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_add (hasDerivAt_id' 0)).pow 2) using 1
        norm_num
      refine deriv_curve4 (hasDerivAt_const 0 _) ?_ (hasDerivAt_const 0 _) (hasDerivAt_const 0 _)
      convert (hasDerivAt_const (0 : ℝ) (-(1 / 2 : ℝ))).fun_div hd1 (by norm_num) using 1; norm_num
    have hd2β1 : deriv (deriv β₁) 0 = 0 := deriv2_const_curve4 (fun t ↦ deriv_const t _)
    have hu10 : u₁ 0 = 0 := rfl
    have hdet1 : ruledDetType1 f α₁ β₁ γ₁ u₁ = -(5 / 2 : ℝ) := by
      simp only [ruledDetType1_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def,
        ruledE_def, ruledF_def, hu10, hdα1, hdγ01]
      simp [f, u₁, α₁, β₁, γ₁, linearWalkerF_apply]; norm_num
    refine ⟨ht1, horth1, hu1U, by rw [hdet1]; norm_num, ?_⟩
    dsimp only [f, x₁, f3₁, f4₁, a₁, b₁, c₁, G3₁, G4₁, v1₁, w11₁]
    rw [ruledMeanNumerType1Orth_def]
    simp only [ruledUnnormH11_def, ruledUnnormH12_def, ruledUnnormH13_def, ruledUnnormH22_def,
      ruledUnnormH23_def, ruledUnnormH33_def, ruledNormalVec_def, walkerF3_linearWalkerF,
      walkerF4_linearWalkerF, walkerBilin_eq, ruledA_def, ruledB_def, ruledC_def, ruledG1_def,
      ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def, ruledF_def, hu10, hdα1, hd2α1, hd2β1,
      hdγ01, hd2γ01]
    simp [u₁, α₁, β₁, γ₁, linearWalkerF_apply]; norm_num
  · have hne2 : ∀ v ∈ U₂, (1 / 2 : ℝ) + v 0 ≠ 0 := fun v hv ↦ by
      simp only [U₂, Set.mem_ofPred_eq] at hv; linarith
    have ht2 : IsTwoRuledType2 f α₂ β₂ γ₂ U₂ :=
      ⟨fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp [α₂] <;> fun_prop).contDiffAt,
        fun _ _ ↦ contDiffAt_const,
        fun v hv ↦ contDiffAt_pi.mpr fun i ↦ by fin_cases i <;> dsimp only [γ₂] <;>
          first | exact contDiffAt_const | exact contDiffAt_const.add contDiffAt_id |
            exact contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (hne2 v hv),
        fun v hv ↦ ⟨by simp [β₂, walkerBilin_self], by
          rw [mem_walkerHyperbolicSpace_iff, walkerBilin_self]
          change 2 * (-(1 / 2 : ℝ)) * 0 + 2 * (-(1 / 2 : ℝ) / (1 / 2 + v 0)) * (1 / 2 + v 0) +
            2 * f _ _ * 0 * (1 / 2 + v 0) = -1
          linear_combination 2 * div_mul_cancel₀ (-(1 / 2 : ℝ)) (hne2 v hv)⟩⟩
    have hu2U : u₂ ∈ U₂ := by simp [U₂, u₂]
    have hdα2 : ∀ t : ℝ, deriv α₂ t = ![1, 1, 0, 0] := fun t ↦ deriv_curve4
      (hasDerivAt_id' t) (hasDerivAt_id' t) (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    have hd2α2 : deriv (deriv α₂) 0 = 0 := deriv2_const_curve4 hdα2
    have hd2β2 : deriv (deriv β₂) 0 = 0 := deriv2_const_curve4 (fun t ↦ deriv_const t _)
    have hdγ02 : deriv γ₂ 0 = ![0, 2, 0, 1] := by
      dsimp only [γ₂]
      have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) + t) (0 + 1) 0 :=
        (hasDerivAt_const 0 _).fun_add (hasDerivAt_id' 0)
      exact deriv_curve4 (hasDerivAt_const 0 _)
        (by convert (hasDerivAt_const 0 (-(1 / 2 : ℝ))).fun_div hd1 (by norm_num) using 1; norm_num)
        (hasDerivAt_const 0 _) (by simpa using hd1)
    have hu20 : u₂ 0 = 0 := rfl
    have hdet2 : ruledDetType2 f α₂ β₂ γ₂ u₂ = 7 / 16 := by
      simp only [ruledDetType2_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def,
        ruledE_def, ruledF_def, hu20, hdα2, hdγ02]
      simp [f, u₂, α₂, β₂, γ₂, linearWalkerF_apply]; norm_num
    refine ⟨ht2, hu2U, by rw [hdet2]; norm_num, ?_⟩
    dsimp only [f, x₂, f3₂, f4₂, a₂, b₂, c₂, e₂, G3₂, G4₂, v1₂, w11₂]
    rw [ruledMeanNumerType2_def]
    simp only [ruledUnnormH11_def, ruledUnnormH12_def, ruledUnnormH13_def, ruledUnnormH22_def,
      ruledUnnormH23_def, ruledUnnormH33_def, ruledNormalVec_def, walkerF3_linearWalkerF,
      walkerF4_linearWalkerF, walkerBilin_eq, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def,
      ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def, ruledF_def, hu20, hdα2,
      hd2α2, hd2β2, hdγ02]
    simp [u₂, α₂, β₂, γ₂, linearWalkerF_apply]; norm_num
  · have ht3 : IsTwoRuledType2 f α₃ β₃ γ₃ U₃ :=
      ⟨fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp [α₃] <;> fun_prop).contDiffAt,
        fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp [β₃] <;> fun_prop).contDiffAt,
        fun _ _ ↦ contDiffAt_const,
        fun v _ ↦ ⟨by simp [β₃, walkerBilin_self], by simp [γ₃, walkerBilin_self]⟩⟩
    have horth3 : IsOrthogonalDirectors f α₃ β₃ γ₃ U₃ := fun _ hv ↦ hv
    have hu3U : u₃ ∈ U₃ := by
      simp [U₃, u₃, f, α₃, β₃, γ₃, walkerBilin_eq, linearWalkerF_apply]
    have hdα3 : ∀ t : ℝ, deriv α₃ t = ![1, 1, 0, 0] := fun t ↦ deriv_curve4
      (hasDerivAt_id' t) (hasDerivAt_id' t) (hasDerivAt_const t 1) (hasDerivAt_const t 0)
    have hd2α3 : deriv (deriv α₃) 0 = 0 := deriv2_const_curve4 hdα3
    have hdβ3 : ∀ t : ℝ, deriv β₃ t = ![0, 1, 0, 0] := fun t ↦ deriv_curve4
      (hasDerivAt_const t (-1)) (hasDerivAt_id' t) (hasDerivAt_const t (1 / 2))
      (hasDerivAt_const t 0)
    have hd2β3 : deriv (deriv β₃) 0 = 0 := deriv2_const_curve4 hdβ3
    have hd2γ3 : deriv (deriv γ₃) 0 = 0 := deriv2_const_curve4 (fun t ↦ deriv_const t _)
    have hu30 : u₃ 0 = 0 := rfl
    have hdet3 : ruledDetType2 f α₃ β₃ γ₃ u₃ = 5 / 4 := by
      simp only [ruledDetType2_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def,
        ruledE_def, ruledF_def, hu30, hdα3, hdβ3]
      simp [f, u₃, α₃, β₃, γ₃, linearWalkerF_apply]; norm_num
    refine ⟨ht3, horth3, hu3U, by rw [hdet3]; norm_num, ?_⟩
    dsimp only [f, x₃, f3₃, f4₃, a₃, b₃, c₃, G3₃, G4₃, v1₃, w11₃]
    rw [ruledMeanNumerType2Orth_def]
    simp only [ruledUnnormH11_def, ruledUnnormH12_def, ruledUnnormH13_def, ruledUnnormH22_def,
      ruledUnnormH23_def, ruledUnnormH33_def, ruledNormalVec_def, walkerF3_linearWalkerF,
      walkerF4_linearWalkerF, walkerBilin_eq, ruledA_def, ruledB_def, ruledC_def, ruledG1_def,
      ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def, ruledF_def, hu30, hdα3, hd2α3, hdβ3,
      hd2β3, hd2γ3]
    simp [u₃, α₃, β₃, γ₃, linearWalkerF_apply]; norm_num
  · have ht4 : IsTwoRuledType3 f α₄ β₄ γ₄ Set.univ :=
      ⟨fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp [α₄] <;> fun_prop).contDiffAt,
        fun _ _ ↦ contDiffAt_const,
        fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp [γ₄] <;> fun_prop).contDiffAt,
        fun _ _ ↦ ⟨by simp [β₄, walkerBilin_self], by simp [γ₄, walkerBilin_self]⟩⟩
    have hdα4 : ∀ t : ℝ, deriv α₄ t = ![1, 0, 1, 0] := fun t ↦ deriv_curve4
      (hasDerivAt_id' t) (hasDerivAt_const t 0) (hasDerivAt_id' t) (hasDerivAt_const t 0)
    have hd2α4 : deriv (deriv α₄) 0 = 0 := deriv2_const_curve4 hdα4
    have hd2β4 : deriv (deriv β₄) 0 = 0 := deriv2_const_curve4 (fun t ↦ deriv_const t _)
    have hdγ4 : ∀ t : ℝ, deriv γ₄ t = ![0, 0, 0, 1] := fun t ↦ deriv_curve4
      (hasDerivAt_const t 0) (hasDerivAt_const t 0) (hasDerivAt_const t 0)
      (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t))
    have hd2γ4 : deriv (deriv γ₄) 0 = 0 := deriv2_const_curve4 hdγ4
    have hu40 : u₄ 0 = 0 := rfl
    have hdet4 : ruledDetType3 f α₄ β₄ γ₄ u₄ = -2 := by
      simp only [ruledDetType3_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def,
        ruledE_def, ruledF_def, hu40, hdα4, hdγ4]
      simp [f, u₄, α₄, β₄, γ₄, linearWalkerF_apply]
    refine ⟨ht4, by rw [hdet4]; norm_num, ?_⟩
    dsimp only [f, x₄, f3₄, f4₄, a₄, b₄, c₄, e₄, G3₄, G4₄, v1₄, w11₄]
    rw [ruledMeanNumerType3_def]
    simp only [ruledUnnormH11_def, ruledUnnormH12_def, ruledUnnormH13_def, ruledUnnormH22_def,
      ruledUnnormH23_def, ruledUnnormH33_def, ruledNormalVec_def, walkerF3_linearWalkerF,
      walkerF4_linearWalkerF, walkerBilin_eq, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def,
      ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def, ruledF_def, hu40, hdα4,
      hd2α4, hd2β4, hdγ4, hd2γ4]
    simp [u₄, α₄, β₄, γ₄, linearWalkerF_apply]

/-- **Counterexamples to `\label{eq4.9}` and `\label{eq5.9}` Laplace-Beltrami formulas
(`main.tex:781-796, 946-956`)**: on explicit non-degenerate hypersurfaces with strictly positive
determinants (`0 < T` and `0 < L`):
(i) on `f = 1`, `α₂(t) = ![t ^ 2, 0, t, 0]`, `β₂ = curvedWitnessBeta2`, `γ₂ = curvedWitnessGamma2`
at `u = 0`, `coord = 2` (`T = 1 > 0`), omitting `1 / 2` in `\label{eq4.9}` (`-1 / 2`)
disagrees with `walkerLaplaceBeltrami` (`0`);
(ii) on `f = curvedWalkerF`, `α₃(t) = ![t ^ 2, -t, 1 + 2 * t, 1 + t]`, `β₃(t) = ![0, 0, 1, 0]`,
`γ₃(t) = ![1, 1, 0, 0]` at `u = 0`, `coord = 2` (`L = 4 > 0`), the literal printed `\label{eq5.9}`
expression using the type-2 inverse entry `((-a - c ^ 2) * β_i)_{u_2}` and omitting `1 / 2`
(`-1 / 2`) disagrees with `walkerLaplaceBeltrami` (`-1 / 8`). -/
theorem counterexample_laplaceBeltrami_type23_typos :
    let f₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let α₂ : ℝ → Fin 4 → ℝ := fun t ↦ ![t ^ 2, 0, t, 0]
    let β₂ := curvedWitnessBeta2; let γ₂ := curvedWitnessGamma2
    let u : Fin 3 → ℝ := 0; let coord : Fin 4 := 2
    let a₂ := ruledA f₂ α₂ β₂ γ₂; let b₂ := ruledB f₂ α₂ β₂ γ₂; let c₂ := ruledC f₂ α₂ β₂ γ₂
    let T : (Fin 3 → ℝ) → ℝ := fun v ↦ a₂ v + b₂ v ^ 2 + c₂ v ^ 2
    let N1₂ : (Fin 3 → ℝ) → ℝ := fun v ↦
      (deriv α₂ (v 0) coord + v 1 * deriv β₂ (v 0) coord + v 2 * deriv γ₂ (v 0) coord) +
        b₂ v * β₂ (v 0) coord + c₂ v * γ₂ (v 0) coord
    let N2₂ : (Fin 3 → ℝ) → ℝ := fun v ↦
      b₂ v * (deriv α₂ (v 0) coord + v 1 * deriv β₂ (v 0) coord + v 2 * deriv γ₂ (v 0) coord) +
        (-a₂ v - c₂ v ^ 2) * β₂ (v 0) coord + b₂ v * c₂ v * γ₂ (v 0) coord
    let N3₂ : (Fin 3 → ℝ) → ℝ := fun v ↦
      c₂ v * (deriv α₂ (v 0) coord + v 1 * deriv β₂ (v 0) coord + v 2 * deriv γ₂ (v 0) coord) +
        b₂ v * c₂ v * β₂ (v 0) coord + (-a₂ v - b₂ v ^ 2) * γ₂ (v 0) coord
    let Tu := T u; let R1 := PseudoEuclidean.coordPartialScalar 0 T u
    let R2 := PseudoEuclidean.coordPartialScalar 1 T u
    let R3 := PseudoEuclidean.coordPartialScalar 2 T u
    let f₃ := curvedWalkerF
    let α₃ : ℝ → Fin 4 → ℝ := fun t ↦ ![t ^ 2, -t, 1 + 2 * t, 1 + t]
    let β₃ : ℝ → Fin 4 → ℝ := fun _ ↦ ![0, 0, 1, 0]
    let γ₃ : ℝ → Fin 4 → ℝ := fun _ ↦ ![1, 1, 0, 0]
    let a₃ := ruledA f₃ α₃ β₃ γ₃; let b₃ := ruledB f₃ α₃ β₃ γ₃; let c₃ := ruledC f₃ α₃ β₃ γ₃
    let L : (Fin 3 → ℝ) → ℝ := fun v ↦ ruledDetType3 f₃ α₃ β₃ γ₃ v
    let N1₃ : (Fin 3 → ℝ) → ℝ := fun v ↦
      (deriv α₃ (v 0) coord + v 1 * deriv β₃ (v 0) coord + v 2 * deriv γ₃ (v 0) coord) +
        b₃ v * β₃ (v 0) coord + c₃ v * γ₃ (v 0) coord
    let N2₃ : (Fin 3 → ℝ) → ℝ := fun v ↦
      b₃ v * (deriv α₃ (v 0) coord + v 1 * deriv β₃ (v 0) coord + v 2 * deriv γ₃ (v 0) coord) +
        (-a₃ v - c₃ v ^ 2) * β₃ (v 0) coord + b₃ v * c₃ v * γ₃ (v 0) coord
    let N3₃ : (Fin 3 → ℝ) → ℝ := fun v ↦
      c₃ v * (deriv α₃ (v 0) coord + v 1 * deriv β₃ (v 0) coord + v 2 * deriv γ₃ (v 0) coord) +
        b₃ v * c₃ v * β₃ (v 0) coord + (-a₃ v - b₃ v ^ 2) * γ₃ (v 0) coord
    let Lu := L u; let J1 := PseudoEuclidean.coordPartialScalar 0 L u
    let J2 := PseudoEuclidean.coordPartialScalar 1 L u
    let J3 := PseudoEuclidean.coordPartialScalar 2 L u
    (IsTwoRuledType2 f₂ α₂ β₂ γ₂ Set.univ ∧ IsOrthogonalDirectors f₂ α₂ β₂ γ₂ Set.univ ∧
      0 < Tu ∧ ruledDetType2 f₂ α₂ β₂ γ₂ u ≠ 0 ∧
      (Real.sqrt Tu)⁻¹ *
          ((PseudoEuclidean.coordPartialScalar 0 N1₂ u * Tu - R1 * N1₂ u) /
              (Tu * Real.sqrt Tu) +
            (PseudoEuclidean.coordPartialScalar 1 N2₂ u * Tu - R2 * N2₂ u) /
              (Tu * Real.sqrt Tu) +
            (PseudoEuclidean.coordPartialScalar 2 N3₂ u * Tu - R3 * N3₂ u) /
              (Tu * Real.sqrt Tu)) ≠
        walkerLaplaceBeltrami f₂ (twoRuledMap α₂ β₂ γ₂)
          (fun w ↦ twoRuledMap α₂ β₂ γ₂ w coord) u) ∧
    (IsTwoRuledType3 f₃ α₃ β₃ γ₃ Set.univ ∧ 0 < Lu ∧ ruledDetType3 f₃ α₃ β₃ γ₃ u ≠ 0 ∧
      (Real.sqrt Lu)⁻¹ *
          ((PseudoEuclidean.coordPartialScalar 0 N1₃ u * Lu - J1 * N1₃ u) /
              (Lu * Real.sqrt Lu) +
            ((b₃ u * deriv β₃ (u 0) coord +
                PseudoEuclidean.coordPartialScalar 1
                  (fun v ↦ (-a₃ v - c₃ v ^ 2) * β₃ (v 0) coord + b₃ v * c₃ v * γ₃ (v 0) coord)
                  u) * Lu - J2 * N2₃ u) /
              (Lu * Real.sqrt Lu) +
            ((c₃ u * deriv γ₃ (u 0) coord +
                PseudoEuclidean.coordPartialScalar 2
                  (fun v ↦ b₃ v * c₃ v * β₃ (v 0) coord + (-a₃ v - b₃ v ^ 2) * γ₃ (v 0) coord)
                  u) * Lu - J3 * N3₃ u) /
              (Lu * Real.sqrt Lu)) ≠
        walkerLaplaceBeltrami f₃ (twoRuledMap α₃ β₃ γ₃)
          (fun w ↦ twoRuledMap α₃ β₃ γ₃ w coord) u) := by
  intro f₂ α₂ β₂ γ₂ u coord a₂ b₂ c₂ T N1₂ N2₂ N3₂ Tu R1 R2 R3
    f₃ α₃ β₃ γ₃ a₃ b₃ c₃ L N1₃ N2₃ N3₃ Lu J1 J2 J3
  refine ⟨?_, ?_⟩
  · have ht2 : IsTwoRuledType2 f₂ α₂ β₂ γ₂ Set.univ := ⟨fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> dsimp [α₂] <;> fun_prop).contDiffAt, fun _ _ ↦ contDiffAt_const,
      fun _ _ ↦ contDiffAt_const, fun v _ ↦ by
        simp [f₂, β₂, γ₂, walkerBilin_self, curvedWitnessBeta2_apply, curvedWitnessGamma2_apply]⟩
    have horth : IsOrthogonalDirectors f₂ α₂ β₂ γ₂ Set.univ := fun v _ ↦ by
      simp [f₂, β₂, γ₂, walkerBilin_eq, curvedWitnessBeta2_apply, curvedWitnessGamma2_apply]
    have hdα2 : ∀ t : ℝ, deriv α₂ t = ![2 * t, 0, 1, 0] := fun t ↦ deriv_curve4
      (by simpa using hasDerivAt_pow 2 t) (hasDerivAt_const t 0) (hasDerivAt_id' t)
      (hasDerivAt_const t 0)
    have ha_eq : ∀ v : Fin 3 → ℝ, a₂ v = 4 * v 0 := fun v ↦ by
      simp [a₂, f₂, β₂, γ₂, ruledA_def, hdα2, deriv_curvedWitnessBeta2,
        deriv_curvedWitnessGamma2]; ring
    have hb_eq : ∀ v : Fin 3 → ℝ, b₂ v = v 0 - 1 := fun v ↦ by
      simp [b₂, f₂, β₂, γ₂, ruledB_def, ruledF_def, hdα2, deriv_curvedWitnessBeta2,
        deriv_curvedWitnessGamma2, curvedWitnessBeta2_apply]; ring
    have hc_eq : ∀ v : Fin 3 → ℝ, c₂ v = 0 := fun v ↦ by
      simp [c₂, f₂, β₂, γ₂, ruledC_def, ruledE_def, hdα2, deriv_curvedWitnessBeta2,
        deriv_curvedWitnessGamma2, curvedWitnessGamma2_apply]
    have hT_eq : ∀ v : Fin 3 → ℝ, T v = (v 0 + 1) ^ 2 := fun v ↦ by
      simp [T, ha_eq, hb_eq, hc_eq]; ring
    have hdet2 : ruledDetType2 f₂ α₂ β₂ γ₂ u = 1 := by
      simp [ruledDetType2_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def,
        ruledF_def, f₂, β₂, γ₂, hdα2, deriv_curvedWitnessBeta2, deriv_curvedWitnessGamma2,
        curvedWitnessBeta2_apply, curvedWitnessGamma2_apply, u]
    have hne2 : ruledDetType2 f₂ α₂ β₂ γ₂ u ≠ 0 := by rw [hdet2]; norm_num
    have hposT : 0 < Tu := by simp [Tu, hT_eq, u]
    have hR1 : R1 = 2 := coordPartialScalar_eq_of_hasDerivAt T 0 u (fun t ↦ (t + 1) ^ 2) 2
      (fun t ↦ by rw [hT_eq]; simp [u])
      (by convert ((hasDerivAt_id' (0 : ℝ)).add_const 1).pow 2 using 1; norm_num)
    have hR2 : R2 = 0 := coordPartialScalar_const_update T 1 u 1 fun t ↦ by
      rw [hT_eq]; simp [u]
    have hR3 : R3 = 0 := coordPartialScalar_const_update T 2 u 1 fun t ↦ by
      rw [hT_eq]; simp [u]
    have hN1_eq : ∀ v : Fin 3 → ℝ, N1₂ v = (v 0 + 1) / 2 := fun v ↦ by
      simp [N1₂, β₂, γ₂, coord, hb_eq, hc_eq, hdα2, deriv_curvedWitnessBeta2,
        deriv_curvedWitnessGamma2, curvedWitnessBeta2_apply, curvedWitnessGamma2_apply]; ring
    have hN2_eq : ∀ v : Fin 3 → ℝ, N2₂ v = -v 0 - 1 := fun v ↦ by
      simp [N2₂, β₂, γ₂, coord, ha_eq, hb_eq, hc_eq, hdα2, deriv_curvedWitnessBeta2,
        deriv_curvedWitnessGamma2, curvedWitnessBeta2_apply, curvedWitnessGamma2_apply]; ring
    have hN3_eq : ∀ v : Fin 3 → ℝ, N3₂ v = 0 := fun v ↦ by
      simp [N3₂, β₂, γ₂, coord, hc_eq, hb_eq, hdα2, deriv_curvedWitnessBeta2,
        deriv_curvedWitnessGamma2, curvedWitnessBeta2_apply, curvedWitnessGamma2_apply]
    have hdN1 : PseudoEuclidean.coordPartialScalar 0 N1₂ u = 1 / 2 :=
      coordPartialScalar_eq_of_hasDerivAt N1₂ 0 u (fun t ↦ (t + 1) / 2) (1 / 2)
        (fun t ↦ by rw [hN1_eq]; simp [u])
        (by convert ((hasDerivAt_id' (0 : ℝ)).add_const 1).div_const 2 using 1)
    have hdN2 : PseudoEuclidean.coordPartialScalar 1 N2₂ u = 0 :=
      coordPartialScalar_const_update N2₂ 1 u (-1) fun t ↦ by rw [hN2_eq]; simp [u]
    have hdN3 : PseudoEuclidean.coordPartialScalar 2 N3₂ u = 0 :=
      coordPartialScalar_const_update N3₂ 2 u 0 fun t ↦ by rw [hN3_eq]
    have hlap : walkerLaplaceBeltrami f₂ (twoRuledMap α₂ β₂ γ₂)
        (fun w ↦ twoRuledMap α₂ β₂ γ₂ w coord) u = ruledLaplaceType2OrthComp f₂ α₂ β₂ γ₂ u coord :=
      walkerLaplaceBeltrami_type2_orth f₂ α₂ β₂ γ₂ coord isOpen_univ ht2 horth (Set.mem_univ u)
        hne2 (differentiableAt_const (1 : ℝ))
    have htrue : walkerLaplaceBeltrami f₂ (twoRuledMap α₂ β₂ γ₂)
        (fun w ↦ twoRuledMap α₂ β₂ γ₂ w coord) u = 0 := by
      rw [hlap, ruledLaplaceType2OrthComp_def]
      dsimp only [Tu, R1, R2, R3, T, N1₂, a₂, b₂, c₂, u, coord] at hR1 hR2 hR3 hdN1
      dsimp only [N2₂, N3₂, a₂, b₂, c₂, u, coord] at hdN2 hdN3
      dsimp only; rw [hR1, hR2, hR3, hdN1, hdN2, hdN3]
      simp [f₂, ruledA_def, ruledB_def, ruledF_def, ruledC_def, ruledE_def, hdα2, β₂, γ₂,
        curvedWitnessBeta2_apply, curvedWitnessGamma2_apply, coord, u]
      norm_num
    refine ⟨ht2, horth, hposT, hne2, ?_⟩
    rw [htrue, hR1, hR2, hR3, hdN1, hdN2, hdN3]
    simp [Tu, hT_eq, hN1_eq, hN2_eq, hN3_eq, u]
    norm_num
  · have ht3 : IsTwoRuledType3 f₃ α₃ β₃ γ₃ Set.univ := ⟨fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> dsimp [α₃] <;> fun_prop).contDiffAt, fun _ _ ↦ contDiffAt_const,
      fun _ _ ↦ contDiffAt_const, fun v _ ↦ ⟨by simp [β₃, walkerBilin_self],
        by simp [γ₃, walkerBilin_self]⟩⟩
    have hdα3 : ∀ t : ℝ, deriv α₃ t = ![2 * t, -1, 2, 1] := fun t ↦ deriv_curve4
      (by simpa using hasDerivAt_pow 2 t) (hasDerivAt_id' t).neg
      (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul 2))
      (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t))
    have ha3_eq : ∀ v : Fin 3 → ℝ,
        a₃ v = 8 * v 0 - 2 + 4 * (1 + 2 * v 0 + v 1) * (1 + v 0) := fun v ↦ by
      simp [a₃, f₃, α₃, β₃, γ₃, ruledA_def, hdα3, curvedWalkerF_apply]; ring
    have hb3_eq : ∀ v : Fin 3 → ℝ,
        b₃ v = 2 * v 0 + (1 + 2 * v 0 + v 1) * (1 + v 0) := fun v ↦ by
      simp [b₃, f₃, α₃, β₃, γ₃, ruledB_def, ruledF_def, hdα3, curvedWalkerF_apply]; ring
    have hc3_eq : ∀ v : Fin 3 → ℝ, c₃ v = 3 := fun v ↦ by
      simp [c₃, f₃, β₃, γ₃, ruledC_def, ruledE_def, hdα3, curvedWalkerF_apply]; ring
    have he3_eq : ∀ v : Fin 3 → ℝ, ruledEInner f₃ α₃ β₃ γ₃ v = 1 := fun v ↦ by
      simp [f₃, β₃, γ₃, ruledEInner_def, curvedWalkerF_apply]
    have ha3_eq' : ∀ v : Fin 3 → ℝ,
        ruledA f₃ α₃ β₃ γ₃ v = 8 * v 0 - 2 + 4 * (1 + 2 * v 0 + v 1) * (1 + v 0) := ha3_eq
    have hb3_eq' : ∀ v : Fin 3 → ℝ,
        ruledB f₃ α₃ β₃ γ₃ v = 2 * v 0 + (1 + 2 * v 0 + v 1) * (1 + v 0) := hb3_eq
    have hc3_eq' : ∀ v : Fin 3 → ℝ, ruledC f₃ α₃ β₃ γ₃ v = 3 := hc3_eq
    have hL_eq : ∀ v : Fin 3 → ℝ,
        L v = 4 * v 0 + 2 + 2 * (1 + 2 * v 0 + v 1) * (1 + v 0) := fun v ↦ by
      simp [L, ruledDetType3_def, ha3_eq', hb3_eq', hc3_eq', he3_eq]; ring
    have hdet3 : ruledDetType3 f₃ α₃ β₃ γ₃ u = 4 := by
      change L u = 4; rw [hL_eq]; simp [u]; norm_num
    have hne3 : ruledDetType3 f₃ α₃ β₃ γ₃ u ≠ 0 := by rw [hdet3]; norm_num
    have hposL : 0 < Lu := by change 0 < ruledDetType3 f₃ α₃ β₃ γ₃ u; rw [hdet3]; norm_num
    have hJ1 : J1 = 10 := coordPartialScalar_eq_of_hasDerivAt L 0 u
      (fun t ↦ 4 * t ^ 2 + 10 * t + 4) 10
      (fun t ↦ by rw [hL_eq]; simp [u]; ring)
      (by convert (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4).add
            ((hasDerivAt_id' (0 : ℝ)).const_mul 10)).add_const 4 using 1
          norm_num)
    have hJ2 : J2 = 2 := coordPartialScalar_eq_of_hasDerivAt L 1 u (fun t ↦ 4 + 2 * t) 2
      (fun t ↦ by rw [hL_eq]; simp [u]; ring)
      (by convert (hasDerivAt_const (0 : ℝ) 4).add ((hasDerivAt_id' (0 : ℝ)).const_mul 2) using 1
          norm_num)
    have hJ3 : J3 = 0 := coordPartialScalar_const_update L 2 u 4 fun t ↦ by
      rw [hL_eq]; simp [u]; norm_num
    have hN1_eq : ∀ v : Fin 3 → ℝ,
        N1₃ v = 2 + 2 * v 0 + (1 + 2 * v 0 + v 1) * (1 + v 0) := fun v ↦ by
      simp [N1₃, α₃, β₃, γ₃, coord, hb3_eq, hc3_eq, hdα3]; ring
    have hdN1 : PseudoEuclidean.coordPartialScalar 0 N1₃ u = 5 :=
      coordPartialScalar_eq_of_hasDerivAt N1₃ 0 u
        (fun t ↦ 2 * t ^ 2 + 5 * t + 3) 5
        (fun t ↦ by rw [hN1_eq]; simp [u]; ring)
        (by convert (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2).add
              ((hasDerivAt_id' (0 : ℝ)).const_mul 5)).add_const 3 using 1
            norm_num)
    have hdM2 : PseudoEuclidean.coordPartialScalar 1
        (fun v ↦ (-a₃ v - c₃ v ^ 2) * β₃ (v 0) coord + b₃ v * c₃ v * γ₃ (v 0) coord) u = -4 :=
      coordPartialScalar_eq_of_hasDerivAt
        (fun v ↦ (-a₃ v - c₃ v ^ 2) * β₃ (v 0) coord + b₃ v * c₃ v * γ₃ (v 0) coord) 1 u
        (fun t ↦ -4 * t - 11) (-4)
        (fun t ↦ by simp [ha3_eq, hc3_eq, β₃, γ₃, coord, u]; ring)
        (by convert ((hasDerivAt_id' (0 : ℝ)).const_mul (-4 : ℝ)).sub_const 11 using 1; norm_num)
    have hdM3 : PseudoEuclidean.coordPartialScalar 2
        (fun v ↦ b₃ v * c₃ v * β₃ (v 0) coord + (-a₃ v - b₃ v ^ 2) * γ₃ (v 0) coord) u = 0 :=
      coordPartialScalar_const_update
        (fun v ↦ b₃ v * c₃ v * β₃ (v 0) coord + (-a₃ v - b₃ v ^ 2) * γ₃ (v 0) coord) 2 u 3
        fun t ↦ by simp [hb3_eq, hc3_eq, β₃, γ₃, coord, u]
    have hf3 : DifferentiableAt ℝ (Function.uncurry f₃)
        (twoRuledMap α₃ β₃ γ₃ u 2, twoRuledMap α₃ β₃ γ₃ u 3) := by
      change DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 * p.2) _; fun_prop
    have hlap3 : walkerLaplaceBeltrami f₃ (twoRuledMap α₃ β₃ γ₃)
        (fun w ↦ twoRuledMap α₃ β₃ γ₃ w coord) u = ruledLaplaceType3Comp f₃ α₃ β₃ γ₃ u coord :=
      walkerLaplaceBeltrami_type3 f₃ α₃ β₃ γ₃ coord isOpen_univ ht3 (Set.mem_univ u) hne3 hf3
    have htrue3 : walkerLaplaceBeltrami f₃ (twoRuledMap α₃ β₃ γ₃)
        (fun w ↦ twoRuledMap α₃ β₃ γ₃ w coord) u = -(1 / 8 : ℝ) := by
      rw [hlap3, ruledLaplaceType3Comp_def]
      dsimp only [Lu, J1, J2, J3, L] at hJ1 hJ2 hJ3
      have htrueN0 : PseudoEuclidean.coordPartialScalar 0
          (fun v ↦ -(ruledEInner f₃ α₃ β₃ γ₃ v ^ 2) *
              (deriv α₃ (v 0) coord + v 1 * deriv β₃ (v 0) coord + v 2 * deriv γ₃ (v 0) coord) +
            ruledC f₃ α₃ β₃ γ₃ v * ruledEInner f₃ α₃ β₃ γ₃ v * β₃ (v 0) coord +
            ruledB f₃ α₃ β₃ γ₃ v * ruledEInner f₃ α₃ β₃ γ₃ v * γ₃ (v 0) coord) u = 0 :=
        coordPartialScalar_const_update _ 0 u 1 fun t ↦ by
          simp [he3_eq, hc3_eq', hdα3, β₃, γ₃, coord]; norm_num
      have htrueN1 : PseudoEuclidean.coordPartialScalar 1
          (fun v ↦ ruledC f₃ α₃ β₃ γ₃ v * ruledEInner f₃ α₃ β₃ γ₃ v *
              (deriv α₃ (v 0) coord + v 1 * deriv β₃ (v 0) coord + v 2 * deriv γ₃ (v 0) coord) -
            ruledC f₃ α₃ β₃ γ₃ v ^ 2 * β₃ (v 0) coord +
            (ruledB f₃ α₃ β₃ γ₃ v * ruledC f₃ α₃ β₃ γ₃ v -
              ruledA f₃ α₃ β₃ γ₃ v * ruledEInner f₃ α₃ β₃ γ₃ v) * γ₃ (v 0) coord) u = 0 :=
        coordPartialScalar_const_update _ 1 u (-3) fun t ↦ by
          simp [he3_eq, hc3_eq', hdα3, β₃, γ₃, coord]; norm_num
      have htrueN2 : PseudoEuclidean.coordPartialScalar 2
          (fun v ↦ ruledB f₃ α₃ β₃ γ₃ v * ruledEInner f₃ α₃ β₃ γ₃ v *
              (deriv α₃ (v 0) coord + v 1 * deriv β₃ (v 0) coord + v 2 * deriv γ₃ (v 0) coord) +
            (ruledB f₃ α₃ β₃ γ₃ v * ruledC f₃ α₃ β₃ γ₃ v -
              ruledA f₃ α₃ β₃ γ₃ v * ruledEInner f₃ α₃ β₃ γ₃ v) * β₃ (v 0) coord -
            ruledB f₃ α₃ β₃ γ₃ v ^ 2 * γ₃ (v 0) coord) u = 0 :=
        coordPartialScalar_const_update _ 2 u 3 fun t ↦ by
          simp [he3_eq, hc3_eq', hb3_eq', ha3_eq', hdα3, β₃, γ₃, coord, u]; ring
      dsimp only
      rw [hJ1, hJ2, hJ3, htrueN0, htrueN1, htrueN2, hdet3]
      simp only [he3_eq, hc3_eq', hb3_eq', ha3_eq', hdα3, β₃, γ₃, coord, u,
        Nat.abs_ofNat, zero_mul, one_div, Fin.isValue, neg_mul, zero_sub, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel₀, one_mul, neg_add_rev,
        neg_sub, mul_zero, sub_self, zero_div, add_zero]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    refine ⟨ht3, hposL, hne3, ?_⟩
    rw [htrue3, hJ1, hJ2, hJ3, hdN1, hdM2, hdM3]
    simp only [Lu, L, hdet3, hN1_eq, N2₃, N3₃, ha3_eq, hb3_eq, hc3_eq, hdα3, β₃, γ₃, coord, u,
      Fin.isValue, add_zero, zero_mul, sub_zero, one_div, ne_eq]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- **Counterexample to Corollary 3.15 (`\label{eq5.8}`, `main.tex:933-939`)**: on
`f = cubicWalkerF` (smooth everywhere on `ℝ⁴` with `f₃ ≠ 0` and `f₄ ≠ 0`),
`α(t) = ![0, 0, 1 + t, 1 + t]`, `β(t) = ![1, 0, 0, 0]`, `γ(t) = ![0, 1, 0, 0]` on the open
domain `U = Set.univ`, the hypersurface is an open `3D` immersion of type-3 with orthogonal
directors and `b ≠ 0, c ≠ 0` everywhere on `U`, both `ruledMeanNumerType3Orth` and the literal
printed `\label{eq5.8}` expression vanish identically on `U`, yet `det[g_{ij}] = 0` everywhere
on `U` and `¬ IsMinimalWalkerHypersurfaceOn`. -/
theorem counterexample_corollary3_15_type3_orth_minimal :
    let f := cubicWalkerF
    let α : ℝ → Fin 4 → ℝ := fun t ↦ ![0, 0, 1 + t, 1 + t]
    let β : ℝ → Fin 4 → ℝ := fun _ ↦ ![1, 0, 0, 0]
    let γ : ℝ → Fin 4 → ℝ := fun _ ↦ ![0, 1, 0, 0]
    let U : Set (Fin 3 → ℝ) := Set.univ
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) ⊤ ∧
      (∀ x : Fin 4 → ℝ, walkerF3 f x ≠ 0 ∧ walkerF4 f x ≠ 0) ∧
      IsTwoRuledType3 f α β γ U ∧
      IsOrthogonalDirectors f α β γ U ∧
      IsOpen U ∧
      (∀ u ∈ U, LinearIndependent ℝ
        (fun i : Fin 3 ↦ PseudoEuclidean.coordPartial i (twoRuledMap α β γ) u)) ∧
      (∀ u ∈ U, ruledB f α β γ u ≠ 0 ∧ ruledC f α β γ u ≠ 0) ∧
      (∀ u ∈ U, ruledMeanNumerType3Orth f α β γ u = 0) ∧
      (∀ u ∈ U,
        let x := twoRuledMap α β γ u
        let f3 := walkerF3 f x
        let f4 := walkerF4 f x
        let b := ruledB f α β γ u
        let c := ruledC f α β γ u
        let G3 := ruledG3 α β γ u
        let G4 := ruledG4 α β γ u
        2 * b * c * (f3 * β (u 0) 2 * γ (u 0) 2 * G4 + f4 * β (u 0) 3 * γ (u 0) 3 * G3) -
          c ^ 2 * (f3 * β (u 0) 2 ^ 2 * G4 + f4 * γ (u 0) 3 ^ 2 * G3) -
          b ^ 2 * (f3 * γ (u 0) 2 ^ 2 * G4 + f4 * γ (u 0) 3 ^ 2 * G3) = 0) ∧
      (∀ u ∈ U, (walkerFirstFundForm f (twoRuledMap α β γ) u).det = 0) ∧
      ¬ IsMinimalWalkerHypersurfaceOn f (twoRuledMap α β γ) U := by
  intro f α β γ U
  have hf34 : ∀ x : Fin 4 → ℝ, walkerF3 f x ≠ 0 ∧ walkerF4 f x ≠ 0 := fun x ↦ by
    rw [walkerF3_cubicWalkerF, walkerF4_cubicWalkerF]; exact ⟨by positivity, by positivity⟩
  have ht3 : IsTwoRuledType3 f α β γ U :=
    ⟨fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp [α] <;> fun_prop).contDiffAt,
      fun _ _ ↦ contDiffAt_const, fun _ _ ↦ contDiffAt_const,
      fun _ _ ↦ ⟨by simp [β, walkerBilin_self], by simp [γ, walkerBilin_self]⟩⟩
  have horth : IsOrthogonalDirectors f α β γ U := fun _ _ ↦ by
    simp [β, γ, walkerBilin_eq]
  have hdα : ∀ t : ℝ, deriv α t = ![0, 0, 1, 1] := fun t ↦ deriv_curve4
    (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t))
    (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t))
  have hlin : ∀ u ∈ U, LinearIndependent ℝ
      (fun i : Fin 3 ↦ PseudoEuclidean.coordPartial i (twoRuledMap α β γ) u) := by
    intro u hu
    have hdb : deriv β (u 0) = 0 := deriv_const (u 0) _
    have hdg : deriv γ (u 0) = 0 := deriv_const (u 0) _
    have h0 : PseudoEuclidean.coordPartial 0 (twoRuledMap α β γ) u = deriv α (u 0) := by
      rw [coordPartial_zero_twoRuledMap ((ht3.1 u hu).differentiableAt (by decide))
        ((ht3.2.1 u hu).differentiableAt (by decide))
        ((ht3.2.2.1 u hu).differentiableAt (by decide)),
        hdb, hdg, smul_zero, smul_zero, add_zero, add_zero]
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcomp : ∀ k : Fin 4,
        c 0 * deriv α (u 0) k + c 1 * β (u 0) k + c 2 * γ (u 0) k = 0 := fun k ↦ by
      have h := congr_fun hc k
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        h0, coordPartial_one_twoRuledMap, coordPartial_two_twoRuledMap] at h
      exact h
    have hc0 := hcomp 0; have hc1 := hcomp 1; have hc2 := hcomp 2
    rw [hdα] at hc0 hc1 hc2
    change c 0 * 0 + c 1 * 1 + c 2 * 0 = 0 at hc0
    change c 0 * 0 + c 1 * 0 + c 2 * 1 = 0 at hc1
    change c 0 * 1 + c 1 * 0 + c 2 * 0 = 0 at hc2
    fin_cases i <;> dsimp <;> linarith
  have hbc : ∀ u ∈ U, ruledB f α β γ u ≠ 0 ∧ ruledC f α β γ u ≠ 0 := by
    intro u _
    have hdb : deriv β (u 0) = 0 := deriv_const (u 0) _
    have hdg : deriv γ (u 0) = 0 := deriv_const (u 0) _
    have hb1 : ruledB f α β γ u = 1 := by
      simp [ruledB_def, ruledF_def, hdα, hdb, hdg, β]
    have hc1 : ruledC f α β γ u = 1 := by
      simp [ruledC_def, ruledE_def, hdα, hdb, hdg, γ]
    exact ⟨by rw [hb1]; exact one_ne_zero, by rw [hc1]; exact one_ne_zero⟩
  have hnum : ∀ u ∈ U, ruledMeanNumerType3Orth f α β γ u = 0 := fun u _ ↦ by
    simp [ruledMeanNumerType3Orth_def, ruledUnnormH22_def, ruledUnnormH23_def, ruledUnnormH33_def,
      β, γ]
  have hlit : ∀ u ∈ U,
      let x := twoRuledMap α β γ u
      let f3 := walkerF3 f x
      let f4 := walkerF4 f x
      let b := ruledB f α β γ u
      let c := ruledC f α β γ u
      let G3 := ruledG3 α β γ u
      let G4 := ruledG4 α β γ u
      2 * b * c * (f3 * β (u 0) 2 * γ (u 0) 2 * G4 + f4 * β (u 0) 3 * γ (u 0) 3 * G3) -
        c ^ 2 * (f3 * β (u 0) 2 ^ 2 * G4 + f4 * γ (u 0) 3 ^ 2 * G3) -
        b ^ 2 * (f3 * γ (u 0) 2 ^ 2 * G4 + f4 * γ (u 0) 3 ^ 2 * G3) = 0 := fun u _ ↦ by
    simp [β, γ]
  have hdet : ∀ u ∈ U, (walkerFirstFundForm f (twoRuledMap α β γ) u).det = 0 := fun u hu ↦
    det_walkerFirstFundForm_type3_eq_zero_of_orth f α β γ ht3 horth hu
  have hnotmin : ¬ IsMinimalWalkerHypersurfaceOn f (twoRuledMap α β γ) U :=
    not_isMinimalWalkerHypersurfaceOn_type3_of_orth f α β γ ht3 horth ⟨0, Set.mem_univ 0⟩
  exact ⟨contDiffOn_cubicWalkerF, hf34, ht3, horth, isOpen_univ, hlin, hbc, hnum, hlit, hdet,
    hnotmin⟩

end Papers.arxiv_2212_02121
