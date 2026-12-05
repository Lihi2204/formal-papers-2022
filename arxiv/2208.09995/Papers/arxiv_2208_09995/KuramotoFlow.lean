module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, and Jiandong Zhu,
"A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
nonidentical Kuramoto oscillators", arXiv:2208.09995 (v1), https://arxiv.org/abs/2208.09995v1.
Original paper copyright (c) 2022 Yushi Shi, Ting Li, and Jiandong Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2208_09995.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Papers.arxiv_2208_09995.FreqSubspace
import Papers.arxiv_2208_09995.LimitSets

/-!
# Global Existence, Uniqueness, and Invariance of High-Dimensional Kuramoto Flows

Real-analytic smoothness, local Lipschitz regularity, unit-sphere norm conservation, and global
two-sided well-posedness of the unit-sphere and augmented high-dimensional Kuramoto flows from
Yushi Shi, Ting Li, and Jiandong Zhu, *A Necessary and Sufficient Condition for Complete phase
synchronization of high-dimensional nonidentical Kuramoto oscillators* (`arXiv:2208.09995v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_09995.contDiff_kuramotoSphereField`,
  `Papers.arxiv_2208_09995.locallyLipschitz_kuramotoSphereField`,
  `Papers.arxiv_2208_09995.contDiff_kuramotoAugmentedField`,
  `Papers.arxiv_2208_09995.locallyLipschitz_kuramotoAugmentedField`,
  `Papers.arxiv_2208_09995.norm_eq_one_of_hasDerivWithinAt_kuramotoSphereField`,
  `Papers.arxiv_2208_09995.norm_eq_one_of_hasDerivWithinAt_kuramotoSphereField_Ici`,
  `Papers.arxiv_2208_09995.existsUnique_isODESolution_kuramotoSphereField`,
  `Papers.arxiv_2208_09995.IsKuramotoSphereSolution.isForwardODESolution`,
  `Papers.arxiv_2208_09995.existsUnique_isForwardODESolution_kuramotoSphereField`,
  `Papers.arxiv_2208_09995.existsUnique_isODESolution_kuramotoAugmentedField`.

## Source correspondence

* Section 3 (`Shi_Zhu_820.tex`, lines 340–377): Eqs. `\label{eq001}`, `\label{eqn008}`
  (`contDiff_kuramotoSphereField`,
  `locallyLipschitz_kuramotoSphereField`, `contDiff_kuramotoAugmentedField`,
  `locallyLipschitz_kuramotoAugmentedField`, `norm_eq_one_of_hasDerivWithinAt_kuramotoSphereField`,
  `norm_eq_one_of_hasDerivWithinAt_kuramotoSphereField_Ici`,
  `existsUnique_isODESolution_kuramotoSphereField`,
  `existsUnique_isODESolution_kuramotoAugmentedField`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_09995

open Filter Matrix Set Topology
open scoped ContDiff NNReal

/-! ### Global Existence, Uniqueness, and Invariance of Kuramoto Flows -/

section KuramotoGlobalFlow

private lemma inner_self_toEuclideanLin_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : Mᵀ = -M) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (M.toEuclideanLin x) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply]
  have h1 : (M *ᵥ x.ofLp) ⬝ᵥ x.ofLp = x.ofLp ⬝ᵥ (Mᵀ *ᵥ x.ofLp) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hM, Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm] at h1
  rw [dotProduct_comm]; linarith

/-- The unit-sphere high-dimensional Kuramoto vector field `kuramotoSphereField Ω k A` is `C^∞`
(and real-analytic, `ContDiff ℝ ⊤`) on `Fin m → EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_kuramotoSphereField {m n : ℕ}
    (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    ContDiff ℝ ⊤ (kuramotoSphereField Ω k A) := by
  rw [show kuramotoSphereField Ω k A = _ from funext (kuramotoSphereField_def Ω k A)]
  refine contDiff_pi.mpr fun i ↦ ?_
  let Lᵢ := (Ω i).toEuclideanLin.toContinuousLinearMap
  have hsum : ContDiff ℝ ⊤ (fun r : Fin m → EuclideanSpace ℝ (Fin n) ↦
      ∑ j, A i j • (r j - inner ℝ (r i) (r j) • r i)) :=
    ContDiff.sum fun j _ ↦
      ((contDiff_apply ℝ _ j).sub (((contDiff_apply ℝ _ i).inner ℝ (contDiff_apply ℝ _ j)).smul
        (contDiff_apply ℝ _ i))).const_smul (A i j)
  exact (Lᵢ.contDiff.comp (contDiff_apply ℝ _ i)).add (hsum.const_smul k)

/-- `kuramotoSphereField Ω k A` is globally locally Lipschitz. -/
theorem locallyLipschitz_kuramotoSphereField {m n : ℕ}
    (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    LocallyLipschitz (kuramotoSphereField Ω k A) :=
  ((contDiff_kuramotoSphereField Ω k A).of_le le_top).locallyLipschitz

/-- The augmented Kuramoto vector field `kuramotoAugmentedField Ω k A` is `ContDiff ℝ ⊤`. -/
theorem contDiff_kuramotoAugmentedField {m n : ℕ} [NeZero m]
    (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    ContDiff ℝ ⊤ (kuramotoAugmentedField Ω k A) := by
  rw [show kuramotoAugmentedField Ω k A = _ from funext (kuramotoAugmentedField_def Ω k A)]
  exact ((contDiff_kuramotoSphereField Ω k A).comp contDiff_fst).prodMk
    ((Ω 0).toEuclideanLin.toContinuousLinearMap.contDiff.comp contDiff_snd)

/-- `kuramotoAugmentedField Ω k A` is globally locally Lipschitz. -/
theorem locallyLipschitz_kuramotoAugmentedField {m n : ℕ} [NeZero m]
    (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    LocallyLipschitz (kuramotoAugmentedField Ω k A) :=
  ((contDiff_kuramotoAugmentedField Ω k A).of_le le_top).locallyLipschitz

/-- **Unit-sphere norm conservation along `kuramotoSphereField` on `[0, T]`**: if each `Ω i` is
skew-symmetric, `‖r 0 i‖ = 1` for all `i`, and `r` solves `r' = kuramotoSphereField Ω k A r` within
`Set.Icc 0 T` for all `t ∈ Set.Icc 0 T`, then `‖r t i‖ = 1` for every `t ∈ Set.Icc 0 T` and `i`. -/
theorem norm_eq_one_of_hasDerivWithinAt_kuramotoSphereField {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hr0 : ∀ i, ‖r 0 i‖ = 1)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt r (kuramotoSphereField Ω k A (r t)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin m) :
    ‖r t i‖ = 1 := by
  have hr_cont : ContinuousOn r (Icc 0 T) := fun s hs ↦ (hd s hs).continuousWithinAt
  let c : ℝ → ℝ := fun s ↦ -2 * k * ∑ j, A i j * inner ℝ (r s i) (r s j)
  have hc_cont : ContinuousOn c (Icc 0 T) :=
    (by fun_prop : Continuous fun u : Fin m → EuclideanSpace ℝ (Fin n) ↦
      -2 * k * ∑ j, A i j * inner ℝ (u i) (u j)).comp_continuousOn hr_cont
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hc_cont).isBounded.exists_norm_le
  let L : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  let y : ℝ → ℝ := fun s ↦ inner ℝ (r s i) (r s i) - 1
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    (by fun_prop : Continuous fun u : Fin m → EuclideanSpace ℝ (Fin n) ↦
      inner ℝ (u i) (u i) - 1).comp_continuousOn hr_cont
  have hy_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (c s * y s) (Ici s) s := fun s hs ↦ by
    have hri := hasDerivWithinAt_pi.mp (hd s (Ico_subset_Icc_self hs)) i
    have hsq := (hri.inner ℝ hri).sub_const (1 : ℝ)
    have hval : inner ℝ (r s i) (kuramotoSphereField Ω k A (r s) i) +
        inner ℝ (kuramotoSphereField Ω k A (r s) i) (r s i) = c s * y s := by
      rw [real_inner_comm (r s i) (kuramotoSphereField Ω k A (r s) i), ← two_mul,
        kuramotoSphereField_apply, inner_add_right,
        inner_self_toEuclideanLin_eq_zero (hΩ i), zero_add, inner_smul_right, inner_sum]
      calc 2 * (k * ∑ j, inner ℝ (r s i) (A i j • (r s j - inner ℝ (r s i) (r s j) • r s i)))
          = 2 * (k * ∑ j, (A i j * inner ℝ (r s i) (r s j)) *
              (1 - inner ℝ (r s i) (r s i))) := by
            congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_smul_right, inner_sub_right, inner_smul_right]; ring
        _ = 2 * (k * ((∑ j, A i j * inner ℝ (r s i) (r s j)) *
              (1 - inner ℝ (r s i) (r s i)))) := by rw [← Finset.sum_mul]
        _ = c s * y s := by dsimp only [c, y]; ring
    rw [hval] at hsq
    exact hsq.mono_of_mem_nhdsWithin
      (mem_of_superset (Ico_mem_nhdsGE hs.2) fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩)
  have hlip : ∀ s ∈ Ico 0 T, LipschitzOnWith L (fun u : ℝ ↦ c s * u) univ := fun s hs ↦
    (LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      have h1 : |c s| ≤ M := Real.norm_eq_abs (c s) ▸ hM (c s) ⟨s, Ico_subset_Icc_self hs, rfl⟩
      exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left M 0)) (abs_nonneg _)).lipschitzOnWith
  have heq : EqOn y (fun _ ↦ 0) (Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun s u ↦ c s * u) (s := fun _ ↦ univ) (K := L)
      hlip hy_cont hy_deriv (fun _ _ ↦ trivial) continuousOn_const
      (fun s _ ↦ by simpa using hasDerivWithinAt_const s (Ici s) (0 : ℝ))
      (fun _ _ ↦ trivial) (by simp [y, hr0 i])
  have hyt : inner ℝ (r t i) (r t i) - 1 = 0 := heq ht
  rw [real_inner_self_eq_norm_sq, sub_eq_zero] at hyt
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hyt)

/-- **Unit-sphere norm conservation along `kuramotoSphereField` on `[0, ∞)`**: if each `Ω i` is
skew-symmetric, `‖r 0 i‖ = 1` for all `i`, and `r` solves `r' = kuramotoSphereField Ω k A r` within
`Set.Ici 0` for all `t ≥ 0`, then `‖r t i‖ = 1` for every `t ≥ 0` and `i`. -/
theorem norm_eq_one_of_hasDerivWithinAt_kuramotoSphereField_Ici {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hr0 : ∀ i, ‖r 0 i‖ = 1)
    (hd : ∀ t ≥ 0, HasDerivWithinAt r (kuramotoSphereField Ω k A (r t)) (Ici 0) t)
    {t : ℝ} (ht : t ≥ 0) (i : Fin m) :
    ‖r t i‖ = 1 :=
  norm_eq_one_of_hasDerivWithinAt_kuramotoSphereField hΩ hr0
    (fun s hs ↦ (hd s hs.1).mono Icc_subset_Ici_self) ⟨ht, le_rfl⟩ i

private lemma exists_two_sided_of_compactTrapping {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {K : Set E} (hF : ContDiff ℝ 1 F)
    (hK : IsCompact K) {x₀ : E}
    (htrapPos : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ univ ∧ HasDerivWithinAt γ (F (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K)
    (htrapNeg : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ univ ∧ HasDerivWithinAt γ (-F (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t : ℝ, γ t ∈ K ∧ HasDerivAt γ (F (γ t)) t := by
  obtain ⟨γPos, hPos0, hPos, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ hF.contDiffOn (mem_univ x₀) hK (subset_univ K) htrapPos
  obtain ⟨γNeg, hNeg0, hNeg, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ hF.neg.contDiffOn (mem_univ x₀) hK (subset_univ K) htrapNeg
  let γ : ℝ → E := fun t ↦ if 0 ≤ t then γPos t else γNeg (-t)
  have hγ0 : γ 0 = x₀ := by simp [γ, hPos0]
  have hγK : ∀ t : ℝ, γ t ∈ K := fun t ↦ by
    dsimp [γ]; split_ifs with ht
    · exact (hPos t ht).2.1
    · exact (hNeg (-t) (neg_nonneg.mpr (le_of_not_ge ht))).2.1
  refine ⟨γ, hγ0, fun t ↦ ⟨hγK t, ?_⟩⟩
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · have hev : γ =ᶠ[𝓝 t] γPos := by
      filter_upwards [Ioi_mem_nhds ht] with _ (hs : 0 < _) using ite_eq_left hs.le
    have hd := (hPos t ht.le).2.2.congr_of_eventuallyEq hev
    rwa [show γ t = γPos t from ite_eq_left ht.le]
  · have hright : HasDerivWithinAt γ (F x₀) (Ici 0) 0 :=
      (show HasDerivWithinAt γPos (F x₀) (Ici 0) 0 by
        simpa only [hPos0] using (hPos 0 le_rfl).2.2.hasDerivWithinAt).congr
        (fun _ hs ↦ ite_eq_left hs) (hγ0.trans hPos0.symm)
    have hNeg_at0 : HasDerivAt γNeg (-F (γNeg 0)) (-0) := by
      simpa only [neg_zero] using (hNeg 0 le_rfl).2.2
    have hrev0 : HasDerivAt (fun s ↦ γNeg (-s)) (F x₀) 0 := by
      simpa [Function.comp_def, hNeg0] using hNeg_at0.scomp (0 : ℝ) (hasDerivAt_neg 0)
    have hleft : HasDerivWithinAt γ (F x₀) (Iic 0) 0 :=
      hrev0.hasDerivWithinAt.congr (fun s (hs : s ≤ 0) ↦ by
        rcases hs.eq_or_lt with rfl | hslt; · simp [γ, hPos0, hNeg0]
        · exact ite_eq_right hslt.not_ge) (by simp [hγ0, hNeg0])
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion; simpa only [hγ0] using hunion
  · have hev : γ =ᶠ[𝓝 t] fun s ↦ γNeg (-s) := by
      filter_upwards [Iio_mem_nhds ht] with _ (hs : _ < 0) using ite_eq_right hs.not_ge
    have hrev : HasDerivAt (fun s ↦ γNeg (-s)) (F (γNeg (-t))) t := by
      simpa [Function.comp_def] using
        (hNeg (-t) (neg_nonneg.mpr ht.le)).2.2.scomp t (hasDerivAt_neg t)
    have hd := hrev.congr_of_eventuallyEq hev
    rwa [show γ t = γNeg (-t) from ite_eq_right ht.not_ge]

/-- **Global existence, uniqueness, and sphere invariance for `kuramotoSphereField`**: if every
`Ω i` is skew-symmetric and `‖r₀ i‖ = 1` for all `i`, there exists a unique global two-sided
solution `r` of `r' = kuramotoSphereField Ω k A r` on `ℝ` with `r 0 = r₀`; moreover `‖r t i‖ = 1`
for all `t ∈ ℝ` and `i`, and `r` satisfies `IsKuramotoSphereSolution Ω k A r`. -/
theorem existsUnique_isODESolution_kuramotoSphereField {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} (k : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) {r₀ : Fin m → EuclideanSpace ℝ (Fin n)} (hr₀ : ∀ i, ‖r₀ i‖ = 1) :
    ∃ r : ℝ → Fin m → EuclideanSpace ℝ (Fin n), r 0 = r₀ ∧
      IsODESolution univ (kuramotoSphereField Ω k A) r ∧ (∀ t : ℝ, ∀ i, ‖r t i‖ = 1) ∧
      IsKuramotoSphereSolution Ω k A r ∧ ∀ r' : ℝ → Fin m → EuclideanSpace ℝ (Fin n),
        r' 0 = r₀ → IsODESolution univ (kuramotoSphereField Ω k A) r' → r' = r := by
  let K : Set (Fin m → EuclideanSpace ℝ (Fin n)) := {r | ∀ i, ‖r i‖ = 1}
  have hK : IsCompact K := (Set.ext fun r ↦ by simp [K] : K =
      Set.pi univ fun _ : Fin m ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ▸
      isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1
  have hneg_eq : -kuramotoSphereField Ω k A = kuramotoSphereField (-Ω) (-k) A := by
    ext r i : 2; simp [kuramotoSphereField_apply, neg_smul, add_comm]
  have hΩ_neg : ∀ i, ((-Ω) i)ᵀ = -(-Ω) i := fun i ↦ by
    simp only [Pi.neg_apply, Matrix.transpose_neg, hΩ i, neg_neg]
  obtain ⟨r, hr0, hr⟩ := exists_two_sided_of_compactTrapping (K := K) (x₀ := r₀)
    ((contDiff_kuramotoSphereField Ω k A).of_le le_top) hK
    (fun T δ _ hδ0 hδ t ht i ↦ norm_eq_one_of_hasDerivWithinAt_kuramotoSphereField hΩ
      (fun j ↦ hδ0 ▸ hr₀ j)
      (fun s hs ↦ (hδ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.mono Icc_subset_Ici_self) ⟨ht.1, le_rfl⟩ i)
    (fun T δ _ hδ0 hδ t ht i ↦ norm_eq_one_of_hasDerivWithinAt_kuramotoSphereField hΩ_neg
      (fun j ↦ hδ0 ▸ hr₀ j) (fun s hs ↦ by
        have hd := (hδ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.mono
          (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)
        have heq : -kuramotoSphereField Ω k A (δ s) = kuramotoSphereField (-Ω) (-k) A (δ s) :=
          congr_fun hneg_eq (δ s)
        rwa [heq] at hd)
      ⟨ht.1, le_rfl⟩ i)
  have hr_sol : IsODESolution univ (kuramotoSphereField Ω k A) r :=
    isODESolution_iff.mpr fun t ↦ ⟨mem_univ _, (hr t).2⟩
  refine ⟨r, hr0, hr_sol, fun t ↦ (hr t).1,
    isKuramotoSphereSolution_iff.mpr fun t _ ↦ ⟨(hr t).1, (hr t).2.hasDerivWithinAt⟩,
    fun r' hr'0 hr' ↦ eq_of_isODESolution_of_locallyLipschitzOn
      (locallyLipschitz_kuramotoSphereField Ω k A).locallyLipschitzOn hr' hr_sol
      (hr'0.trans hr0.symm)⟩

/-- Every unit-sphere Kuramoto solution restricts to a forward ODE solution on `[0, ∞)` in
`Set.univ`. -/
theorem IsKuramotoSphereSolution.isForwardODESolution {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)} (hr : IsKuramotoSphereSolution Ω k A r) :
    IsForwardODESolution univ (kuramotoSphereField Ω k A) r :=
  isForwardODESolution_iff.mpr fun t ht ↦
    ⟨mem_univ _, (isKuramotoSphereSolution_iff.mp hr t ht).2⟩

/-- **Global forward existence and uniqueness for `kuramotoSphereField`**: if every `Ω i` is
skew-symmetric and `‖r₀ i‖ = 1` for all `i`, there exists a unique forward solution `r` on
`[0, ∞)` of `r' = kuramotoSphereField Ω k A r` with `r 0 = r₀`. -/
theorem existsUnique_isForwardODESolution_kuramotoSphereField {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} (k : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) {r₀ : Fin m → EuclideanSpace ℝ (Fin n)} (hr₀ : ∀ i, ‖r₀ i‖ = 1) :
    ∃ r : ℝ → Fin m → EuclideanSpace ℝ (Fin n), r 0 = r₀ ∧
      IsForwardODESolution univ (kuramotoSphereField Ω k A) r ∧
      IsKuramotoSphereSolution Ω k A r ∧
      ∀ r' : ℝ → Fin m → EuclideanSpace ℝ (Fin n),
        r' 0 = r₀ → IsForwardODESolution univ (kuramotoSphereField Ω k A) r' →
          EqOn r' r (Ici 0) := by
  obtain ⟨r, hr0, _, _, hr_sphere, _⟩ :=
    existsUnique_isODESolution_kuramotoSphereField k A hΩ hr₀
  exact ⟨r, hr0, hr_sphere.isForwardODESolution, hr_sphere, fun r' hr'0 hr' ↦
    eqOn_Ici_of_isForwardODESolution_of_locallyLipschitzOn
      (locallyLipschitz_kuramotoSphereField Ω k A).locallyLipschitzOn hr'
      hr_sphere.isForwardODESolution (hr'0.trans hr0.symm)⟩

private lemma exists_linear_ode_in_freqSyncSubspace {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} (hΩ : ∀ i, (Ω i)ᵀ = -Ω i)
    {η₀ : EuclideanSpace ℝ (Fin n)} (hη₀_norm : ‖η₀‖ = 1) (hη₀_W : η₀ ∈ freqSyncSubspace Ω) :
    ∃ η : ℝ → EuclideanSpace ℝ (Fin n), η 0 = η₀ ∧
      (∀ t : ℝ, ‖η t‖ = 1 ∧ η t ∈ freqSyncSubspace Ω ∧
        HasDerivAt η ((Ω 0).toEuclideanLin (η t)) t) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := freqSyncSubspace Ω
  let vW : W →L[ℝ] W := (((Ω 0).toEuclideanLin.domRestrict W).codRestrict W
    (fun x ↦ toEuclideanLin_mem_freqSyncSubspace x.2 0)).toContinuousLinearMap
  have hvW_orth : ∀ x : W, inner ℝ x (vW x) = 0 := fun x ↦
    inner_self_toEuclideanLin_eq_zero (hΩ 0) x.1
  have htrap_W : ∀ (sgn : ℝ) (T : ℝ) (γ : ℝ → W), 0 < T → γ 0 = ⟨η₀, hη₀_W⟩ →
      (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set W) ∧ HasDerivWithinAt γ (sgn • vW (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ Metric.sphere (0 : W) 1 := fun sgn T γ _ hγ0 hγ t ht ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    rcases eq_or_lt_of_le ht.1 with h0t | h0t
    · rw [← h0t, hγ0]; exact hη₀_norm
    · have hsub_Icc : Icc (0 : ℝ) t ⊆ Ici 0 := Icc_subset_Ici_self
      have hconst := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun s ↦ inner ℝ (γ s) (γ s))
        (fun s hs ↦ (((hγ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.mono hsub_Icc).inner ℝ
          ((hγ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.mono hsub_Icc)).differentiableWithinAt)
        (fun s hs ↦ by
          have hsq := ((hγ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.mono hsub_Icc).inner ℝ
            ((hγ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.mono hsub_Icc)
          rw [real_inner_comm (γ s) (sgn • vW (γ s)), inner_smul_right, hvW_orth (γ s),
            mul_zero, add_zero] at hsq
          simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
            hsq.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h0t s hs))
        ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.1⟩
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        (by simpa [real_inner_self_eq_norm_sq, hγ0, hη₀_norm] using hconst)
  obtain ⟨γW, hγW0, hγW⟩ := exists_two_sided_of_compactTrapping (F := vW)
    (K := Metric.sphere (0 : W) 1) (x₀ := ⟨η₀, hη₀_W⟩) vW.contDiff (isCompact_sphere 0 1)
    (fun T γ hT hγ0 hγ ↦ htrap_W 1 T γ hT hγ0 (by simpa only [one_smul] using hγ))
    (fun T γ hT hγ0 hγ ↦ htrap_W (-1) T γ hT hγ0 (by simpa only [neg_one_smul] using hγ))
  have hvW_val : ∀ x : W, (vW x : EuclideanSpace ℝ (Fin n)) = (Ω 0).toEuclideanLin x.1 :=
    fun _ ↦ rfl
  refine ⟨fun t ↦ (γW t).1, congr_arg Subtype.val hγW0, fun t ↦ ⟨by simpa using (hγW t).1,
    (γW t).2, ?_⟩⟩
  simpa only [W.coe_subtypeL, Submodule.coe_subtype, Function.comp_def, hvW_val] using
    W.subtypeL.hasFDerivAt.comp_hasDerivAt t (hγW t).2

/-- **Global existence, uniqueness, sphere/subspace invariance, and projection agreement for
`kuramotoAugmentedField`**: for `[NeZero m]`, skew-symmetric `Ω i`, `‖r₀ i‖ = 1` for all `i`,
`‖η₀‖ = 1`, and `η₀ ∈ freqSyncSubspace Ω`, there exists a unique global two-sided solution `p` of
`p' = kuramotoAugmentedField Ω k A p` on `ℝ` with `p 0 = (r₀, η₀)`. Moreover, for all `t ∈ ℝ`,
`‖(p t).1 i‖ = 1`, `‖(p t).2‖ = 1`, and `(p t).2 ∈ freqSyncSubspace Ω`, and for every unit-sphere
Kuramoto solution `r` (`IsKuramotoSphereSolution Ω k A r`) with `r 0 = r₀`, `(p t).1 = r t` for all
`t ≥ 0`. -/
theorem existsUnique_isODESolution_kuramotoAugmentedField {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} (k : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) {r₀ : Fin m → EuclideanSpace ℝ (Fin n)} (hr₀ : ∀ i, ‖r₀ i‖ = 1)
    {η₀ : EuclideanSpace ℝ (Fin n)} (hη₀_norm : ‖η₀‖ = 1) (hη₀_W : η₀ ∈ freqSyncSubspace Ω) :
    ∃ p : ℝ → (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n), p 0 = (r₀, η₀) ∧
      IsODESolution univ (kuramotoAugmentedField Ω k A) p ∧
      (∀ t : ℝ, (∀ i, ‖(p t).1 i‖ = 1) ∧ ‖(p t).2‖ = 1 ∧ (p t).2 ∈ freqSyncSubspace Ω) ∧
      (∀ r : ℝ → Fin m → EuclideanSpace ℝ (Fin n),
        IsKuramotoSphereSolution Ω k A r → r 0 = r₀ → ∀ t ≥ 0, (p t).1 = r t) ∧
      ∀ p' : ℝ → (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n),
        p' 0 = (r₀, η₀) → IsODESolution univ (kuramotoAugmentedField Ω k A) p' → p' = p := by
  obtain ⟨r_sol, hr0, hr_sol, hr_norm, _, _⟩ :=
    existsUnique_isODESolution_kuramotoSphereField k A hΩ hr₀
  obtain ⟨η_sol, hη0, hη⟩ := exists_linear_ode_in_freqSyncSubspace hΩ hη₀_norm hη₀_W
  let p : ℝ → (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) :=
    fun t ↦ (r_sol t, η_sol t)
  have hp0 : p 0 = (r₀, η₀) := Prod.ext hr0 hη0
  have hp_sol : IsODESolution univ (kuramotoAugmentedField Ω k A) p :=
    isODESolution_iff.mpr fun t ↦ ⟨mem_univ _,
      (kuramotoAugmentedField_def Ω k A (p t)).symm ▸
        ((isODESolution_iff.mp hr_sol t).2).prodMk (hη t).2.2⟩
  have hp_fst : ∀ r : ℝ → Fin m → EuclideanSpace ℝ (Fin n),
      IsKuramotoSphereSolution Ω k A r → r 0 = r₀ → ∀ t ≥ 0, (p t).1 = r t := fun r hr h0 t ht ↦
    eqOn_Ici_of_isForwardODESolution_of_locallyLipschitzOn
      (locallyLipschitz_kuramotoSphereField Ω k A).locallyLipschitzOn hr_sol.isForwardODESolution
      (isForwardODESolution_iff.mpr fun s hs ↦
        ⟨mem_univ _, (isKuramotoSphereSolution_iff.mp hr s hs).2⟩) (hr0.trans h0.symm) ht
  refine ⟨p, hp0, hp_sol, fun t ↦ ⟨hr_norm t, (hη t).1, (hη t).2.1⟩, hp_fst, fun p' hp'0 hp' ↦
    eq_of_isODESolution_of_locallyLipschitzOn
      (locallyLipschitz_kuramotoAugmentedField Ω k A).locallyLipschitzOn hp' hp_sol
      (hp'0.trans hp0.symm)⟩

end KuramotoGlobalFlow

end Papers.arxiv_2208_09995
