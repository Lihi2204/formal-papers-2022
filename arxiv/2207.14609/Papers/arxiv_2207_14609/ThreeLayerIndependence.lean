module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Yurii
   Kolomoitsev, "Spline Representation and Redundancies of One-Dimensional ReLU Neural Network
   Models", arXiv:2207.14609, https://arxiv.org/abs/2207.14609. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14609.ThreeLayerIndependenceBase
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Topology.Order.Basic

/-!
# Parameter Independence of Normalized Three-Hidden-Layer ReLU Models (Theorem 4.6)

Formalizes Part 2 of **Theorem 4.6** of Plonka, Riebe, and
Kolomoitsev (`arXiv:2207.14609`) for all $n_1 \ge 0$, $n_2 \ge 1$, and $n_3 \ge 1$: after
normalizing $\mathbf{A}^{(1)} = \mathbf{1}$, $\mathbf{c}^{(2)} \in \{-1, 0, 1\}^{n_2}$, and
$\mathbf{c}^{(3)} \in \{-1, 0, 1\}^{n_3}$, fixing any nonempty subset `S` of the remaining
$n_1 + (n_1 + 1) n_2 + (n_2 + 1) n_3 + n_3 + 2$ real parameters strictly shrinks
$\mathcal{Y}_{n_1,n_2,n_3}$ (`threeHiddenRestrictedSpace_ssubset` and
`threeHiddenZeroRestrictedSpace_ssubset`).

## Main declarations

* `Papers.arxiv_2207_14609.threeHiddenRestrictedSpace_ssubset` (**Theorem 4.6**)
* `Papers.arxiv_2207_14609.threeHiddenZeroRestrictedSpace_ssubset` (**Theorem 4.6**)

## Source correspondence & errata

* `Relu_spline.tex`, lines 1354–1366: **Theorem 4.6**.
* Errata: None.
-/

public section

namespace Papers.arxiv_2207_14609

open FreeKnotSpline Matrix
open scoped Topology

/-! ### Local ReLU Helpers and Width `n₂ ≥ 2` Independence Construction -/

private noncomputable def threeLayerIndepW (n₁ n₂ : ℕ) : ℝ :=
  let R : ℝ := 2 * (n₂ : ℝ) + 2 * (n₁ : ℝ) + 5
  let S_rat : ℝ := R * ((n₂ : ℝ) + 2)
  let M : ℝ := 2 * ((n₁ : ℝ) * (n₂ : ℝ) * S_rat ^ (n₁ + 1) +
    (n₂ : ℝ) * ((n₁ : ℝ) + 1) * S_rat ^ n₁) * R
  2 * (n₂ : ℝ) + 3 + M / 2

private lemma relu_mul_sub_eq_cplSplineEval (μ z t : ℝ) :
    relu (μ * (t - z)) =
      cplSplineEval (if μ < 0 then μ else 0) (if μ < 0 then -μ * z else 0) ![z] ![|μ|] t := by
  have h := relu_affine_decomp μ (-μ * z) t
  rw [show μ * t + -μ * z = μ * (t - z) by ring] at h
  rw [h, cplSplineEval_apply, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_zero]
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · have hdiv : t + -μ * z / μ = t - z := by field_simp [hμ.ne]; ring
    simp only [hμ, ↓reduceIte, hdiv]; ring
  · simp [abs_zero]
  · simp only [not_lt_of_gt hμ, hμ.ne', ↓reduceIte, zero_mul, zero_add]
    have hdiv : t + -μ * z / μ = t - z := by field_simp [hμ.ne']; ring
    rw [hdiv]

private lemma slopeJump_relu_mul_sub_eq (μ z : ℝ) :
    slopeJump (fun t ↦ relu (μ * (t - z))) z = |μ| := by
  have heq : (fun t ↦ relu (μ * (t - z))) =
      cplSplineEval (if μ < 0 then μ else 0) (if μ < 0 then -μ * z else 0) ![z] ![|μ|] :=
    funext (relu_mul_sub_eq_cplSplineEval μ z)
  rw [heq]
  simpa using slopeJump_cplSplineEval_knot (if μ < 0 then μ else 0)
    (if μ < 0 then -μ * z else 0) (Function.injective_of_subsingleton ![z]) ![|μ|] 0

private lemma slopeJump_relu_mul_sub_of_ne {μ z t₀ : ℝ} (hne : t₀ ≠ z) :
    slopeJump (fun t ↦ relu (μ * (t - z))) t₀ = 0 := by
  have heq : (fun t ↦ relu (μ * (t - z))) =
      cplSplineEval (if μ < 0 then μ else 0) (if μ < 0 then -μ * z else 0) ![z] ![|μ|] :=
    funext (relu_mul_sub_eq_cplSplineEval μ z)
  rw [heq, slopeJump_cplSplineEval]
  have h0 : Finset.univ.filter (fun k : Fin 1 ↦ (![z] : Fin 1 → ℝ) k = t₀) = ∅ := by
    ext k; fin_cases k; simp [hne.symm]
  rw [h0, Finset.sum_empty]

private lemma differentiableAt_iff_of_eventuallyEq {f g : ℝ → ℝ} {z : ℝ} (h : f =ᶠ[𝓝 z] g) :
    DifferentiableAt ℝ f z ↔ DifferentiableAt ℝ g z :=
  ⟨fun hf ↦ hf.congr_of_eventuallyEq h.symm, fun hg ↦ hg.congr_of_eventuallyEq h⟩

private lemma isActiveBreakpoint_of_eventuallyEq {f g : ℝ → ℝ} {z : ℝ} (h : f =ᶠ[𝓝 z] g) :
    z ∈ activeBreakpointSet f ↔ z ∈ activeBreakpointSet g := by
  simp only [mem_activeBreakpointSet_iff, isActiveBreakpoint_iff,
    differentiableAt_iff_of_eventuallyEq h]

private lemma exists_threeHidden_notMem_two_le {n₁ n₂ m : ℕ} (hn₂ : 2 ≤ n₂)
    {S : Set (ThreeHiddenRealCoord n₁ n₂ (m + 1))} (hS : S.Nonempty)
    (θ₀ : ThreeHiddenRealCoord n₁ n₂ (m + 1) → ℝ) :
    ∃ f₄ ∈ threeHiddenSpace n₁ n₂ (m + 1),
      f₄ ∉ threeHiddenRestrictedSpace n₁ n₂ (m + 1) S θ₀ := by
  classical
  rcases hS with ⟨i₀, hi₀⟩
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {θ₀ i₀}
  let W : ℝ := threeLayerIndepW n₁ n₂
  have hW_ge : 2 * (n₂ : ℝ) + 3 ≤ W := by
    dsimp only [W, threeLayerIndepW]
    have hnn : 0 ≤ 2 * ((n₁ : ℝ) * (n₂ : ℝ) * ((2 * (n₂ : ℝ) + 2 * (n₁ : ℝ) + 5) *
        ((n₂ : ℝ) + 2)) ^ (n₁ + 1) + (n₂ : ℝ) * ((n₁ : ℝ) + 1) *
        ((2 * (n₂ : ℝ) + 2 * (n₁ : ℝ) + 5) * ((n₂ : ℝ) + 2)) ^ n₁) *
        (2 * (n₂ : ℝ) + 2 * (n₁ : ℝ) + 5) / 2 := by positivity
    linarith
  let Idx := Bool ⊕ Fin n₁ ⊕ Fin n₂ ⊕ (Fin n₂ × Fin n₁) ⊕ Fin n₂ ⊕ Unit ⊕
    (Fin m × Fin (n₂ + 1)) ⊕ Fin (m + 1)
  let B : Idx → ℝ × ℝ
    | .inl _ => (1, 2) | .inr (.inl k) => (2 * (k.val : ℝ) + 1, 2 * (k.val : ℝ) + 2)
    | .inr (.inr (.inl j)) =>
        (2 * (j.val : ℝ) - 2 * (n₂ : ℝ) - 1, 2 * (j.val : ℝ) - 2 * (n₂ : ℝ))
    | .inr (.inr (.inr (.inl (j, k)))) =>
        (2 * (k.val : ℝ) + 2 + ((j.val : ℝ) + 1) / ((n₂ : ℝ) + 2),
         2 * (k.val : ℝ) + 2 + ((j.val : ℝ) + 2) / ((n₂ : ℝ) + 2))
    | .inr (.inr (.inr (.inr (.inl j)))) => if Even (j.val + 1) then (-2, -1) else (1, 2)
    | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => (-W - 1, -W)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (r', j))))))) =>
        (-2 * (n₂ : ℝ) - 2 + 2 * (j.val : ℝ) + ((r'.val : ℝ) + 1) / ((m : ℝ) + 2),
         -2 * (n₂ : ℝ) - 2 + 2 * (j.val : ℝ) + ((r'.val : ℝ) + 2) / ((m : ℝ) + 2))
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => (1, 2)
  obtain ⟨η, hη_mem, hη_ind⟩ := exists_algInd_Ioo_singleton (θ₀ i₀) (B := B) fun idx ↦ by
    rcases idx with b | k | j | ⟨j, k⟩ | j | ⟨⟩ | ⟨r', j⟩ | r <;> dsimp only [B]
    · norm_num
    · linarith
    · linarith
    · linarith [div_lt_div_of_pos_right (a := (j.val : ℝ) + 1) (b := (j.val : ℝ) + 2)
        (by linarith) (by positivity : (0 : ℝ) < (n₂ : ℝ) + 2)]
    · split_ifs <;> norm_num
    · linarith
    · linarith [div_lt_div_of_pos_right (a := (r'.val : ℝ) + 1) (b := (r'.val : ℝ) + 2)
        (by linarith) (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
    · norm_num
  let c₄ := η (.inl false); let b₄ := η (.inl true); let x : Fin n₁ → ℝ := fun k ↦ η (.inr (.inl k))
  let x₂₀ : Fin n₂ → ℝ := fun j ↦ η (.inr (.inr (.inl j)))
  let x₂_succ : Fin n₂ × Fin n₁ → ℝ := fun p ↦ η (.inr (.inr (.inr (.inl p))))
  let A₃₀ : Fin n₂ → ℝ := fun j ↦ η (.inr (.inr (.inr (.inr (.inl j)))))
  let w₀ := η (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
  let x₃_tail : Fin m → Fin (n₂ + 1) → ℝ := fun r' j ↦
    η (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r', j))))))))
  let a₄ : Fin (m + 1) → ℝ := fun r ↦ η (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))
  let RestIdx := Bool ⊕ Fin n₁ ⊕ Fin n₂ ⊕ (Fin n₂ × Fin n₁) ⊕ Fin n₂ ⊕ Unit ⊕
    (Fin m × Fin (n₂ + 1))
  let rest : RestIdx → ℝ := Sum.elim (fun b ↦ η (.inl b)) <| Sum.elim x <| Sum.elim x₂₀ <|
    Sum.elim x₂_succ <| Sum.elim A₃₀ <| Sum.elim (fun _ ↦ w₀) fun p ↦ x₃_tail p.1 p.2
  let F_adjoin : IntermediateField ↥K ℝ := IntermediateField.adjoin ↥K (Set.range rest)
  let F_rest : IntermediateField ℚ ℝ := F_adjoin.restrictScalars ℚ
  have ha₄_ind : AlgebraicIndependent ↥F_adjoin a₄ := by
    let emb : Fin (m + 1) ⊕ RestIdx → Idx := Sum.elim
      (fun r ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))
      (Sum.elim .inl <| Sum.elim (fun k ↦ .inr (.inl k)) <|
        Sum.elim (fun j ↦ .inr (.inr (.inl j))) <| Sum.elim (fun p ↦ .inr (.inr (.inr (.inl p)))) <|
        Sum.elim (fun j ↦ .inr (.inr (.inr (.inr (.inl j))))) <|
        Sum.elim (fun _ ↦ .inr (.inr (.inr (.inr (.inr (.inl ()))))))
        fun p ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))
    have hemb : Function.Injective emb := by
      rintro (r₁ | b₁ | k₁ | j₁ | p₁ | j₁ | ⟨⟩ | p₁) (r₂ | b₂ | k₂ | j₂ | p₂ | j₂ | ⟨⟩ | p₂) h <;>
        cases h <;> rfl
    have hcomp : η ∘ emb = Sum.elim a₄ rest := by
      ext (r | b | k | j | p | j | ⟨⟩ | p) <;> rfl
    exact (IntermediateField.algebraicIndependent_adjoin_iff (F := ↥K) (s := Set.range rest)).mpr
      (AlgebraicIndependent.sumElim_iff.mp (hcomp ▸ hη_ind.comp emb hemb)).2
  have hx : StrictMono x := strictMono_Ioo_two_mul fun k ↦ hη_mem (.inr (.inl k))
  let x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ := fun j ↦ Fin.cases (x₂₀ j) (fun k ↦ x₂_succ (j, k))
  have hx₂₀_Ioo (j : Fin n₂) :
      x₂₀ j ∈ Set.Ioo (2 * (j.val : ℝ) - 2 * (n₂ : ℝ) - 1) (2 * (j.val : ℝ) - 2 * (n₂ : ℝ)) :=
    hη_mem (.inr (.inr (.inl j)))
  have hx₂₀_mono : StrictMono x₂₀ := fun j₁ j₂ hj ↦ by
    have hle : (j₁.val : ℝ) + 1 ≤ j₂.val := by exact_mod_cast hj
    linarith [(hx₂₀_Ioo j₁).2, (hx₂₀_Ioo j₂).1]
  have hx₂₀_range (j : Fin n₂) : -(2 * (n₂ : ℝ) + 1) < x₂₀ j ∧ x₂₀ j < -2 := by
    have h0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have hj : (j.val : ℝ) + 1 ≤ n₂ := by exact_mod_cast j.isLt
    exact ⟨by linarith [(hx₂₀_Ioo j).1], by linarith [(hx₂₀_Ioo j).2]⟩
  have hx₂_lo (j : Fin n₂) (ν : Fin (n₁ + 1)) : -(2 * (n₂ : ℝ) + 1) < x₂ j ν := by
    refine Fin.cases (hx₂₀_range j).1 (fun k ↦ ?_) ν
    have hk := (hη_mem (.inr (.inr (.inr (.inl (j, k)))))).1; dsimp only [B] at hk
    have hdiv : 0 < ((j.val : ℝ) + 1) / ((n₂ : ℝ) + 2) := by positivity
    dsimp only [x₂, Fin.cases_succ]
    linarith [show (0 : ℝ) ≤ k.val from Nat.cast_nonneg _,
      show (0 : ℝ) ≤ (n₂ : ℝ) from Nat.cast_nonneg _]
  have hcell (j : Fin n₂) (ν : Fin (n₁ + 1)) : x₂ j ν ∈ knotCell x ν := by
    rw [mem_knotCell_iff]; refine Fin.cases ?_ (fun k ↦ ?_) ν
    · refine ⟨fun k hk ↦ by simp at hk, fun k _ ↦ ?_⟩
      change x₂₀ j < x k
      have hk1 : 2 * (k.val : ℝ) + 1 < x k := (hη_mem (.inr (.inl k))).1
      have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _; linarith [(hx₂₀_range j).2]
    · have hj : 2 * (k.val : ℝ) + 2 + ((j.val : ℝ) + 1) / ((n₂ : ℝ) + 2) < x₂ j k.succ ∧
          x₂ j k.succ < 2 * (k.val : ℝ) + 2 + ((j.val : ℝ) + 2) / ((n₂ : ℝ) + 2) :=
        hη_mem (.inr (.inr (.inr (.inl (j, k)))))
      have hpos : (0 : ℝ) < (n₂ : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < ((j.val : ℝ) + 1) / ((n₂ : ℝ) + 2) := by positivity
      have hdiv_lt : ((j.val : ℝ) + 2) / ((n₂ : ℝ) + 2) < 1 := by
        rw [div_lt_one hpos]; linarith [show (j.val : ℝ) < n₂ by exact_mod_cast j.isLt]
      refine ⟨fun k' hk' ↦ ?_, fun k' hk' ↦ ?_⟩
      · have hle : (k'.val : ℝ) ≤ k.val := by exact_mod_cast Nat.le_of_lt_succ hk'
        have hk'2 : x k' < 2 * (k'.val : ℝ) + 2 := (hη_mem (.inr (.inl k'))).2; linarith [hj.1]
      · have hge : (k.val : ℝ) + 1 ≤ k'.val := by exact_mod_cast hk'
        have hk'1 : 2 * (k'.val : ℝ) + 1 < x k' := (hη_mem (.inr (.inl k'))).1; linarith [hj.2]
  have hdist ν j₁ j₂ (heq : x₂ j₁ ν = x₂ j₂ ν) : j₁ = j₂ := Fin.cases
    (fun h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hη_ind.injective h))))
    (fun _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj
      (hη_ind.injective h)))))).1) ν heq
  have hA₃₀_sign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ j : Fin n₂, Real.sign (A₃₀ j) = s * (-1 : ℝ) ^ (j.val + 1) := ⟨-1, Or.inr rfl, fun j ↦ by
    have hj := hη_mem (.inr (.inr (.inr (.inr (.inl j))))); dsimp only [B] at hj
    by_cases hev : Even (j.val + 1) <;> simp only [hev, ↓reduceIte] at hj
    · rw [Real.sign_of_neg (by linarith [hj.2]), hev.neg_one_pow, mul_one]
    · rw [Real.sign_of_pos (by linarith [hj.1]), (Nat.not_even_iff_odd.mp hev).neg_one_pow]
      ring⟩
  let c₂ := constructedTwoHiddenC2 n₂; let b₂ := constructedTwoHiddenB2 x₂
  let A₂ := constructedTwoHiddenA2 x x₂
  let Q₁₀ : ℝ := 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), A₃₀ j
  let b₃₀ : ℝ := -Q₁₀ * w₀ -
    ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), A₃₀ j * x₂₀ j
  let f₃₀ := twoHiddenNormEval 1 b₃₀ x A₂ A₃₀ c₂ b₂
  have hc₂_sign : IsSignVector c₂ := isSignVector_iff.mpr fun j ↦ by
    rw [show c₂ j = (-1 : ℝ) ^ j.val from constructedTwoHiddenC2_apply n₂ j]
    exact (neg_one_pow_eq_or ℝ j.val).elim (fun h ↦ Or.inr (Or.inr h)) Or.inl
  have hQ₁₀_gt : 2 < Q₁₀ := by
    let j₁ : Fin n₂ := ⟨1, by omega⟩
    have hj₁_mem : j₁ ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by simp [j₁]⟩⟩
    have hle : 1 < ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), -A₃₀ j := by
      have hterm (j : Fin n₂) (hj : j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1))) :
          1 < -A₃₀ j := by
        have hmem := hη_mem (.inr (.inr (.inr (.inr (.inl j))))); dsimp only [B] at hmem
        simp only [(Finset.mem_filter.mp hj).2, ↓reduceIte] at hmem; linarith [hmem.2]
      have hnn : ∀ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)),
          0 ≤ -A₃₀ j := fun j hj ↦ by linarith [hterm j hj]
      calc (1 : ℝ) < -A₃₀ j₁ := hterm j₁ hj₁_mem
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), -A₃₀ j :=
          Finset.single_le_sum hnn hj₁_mem
    have : Q₁₀ = 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), -A₃₀ j := by
      dsimp only [Q₁₀]; rw [Finset.sum_neg_distrib]; ring
    linarith
  have hthm_b := constructedTwoHidden_maximal_breakpoints hn₂ 1 b₃₀ hx hcell hdist hA₃₀_sign
  have hf₃₀_pos {t : ℝ} (ht_lo : -(2 * (n₂ : ℝ) + 2) ≤ t) (ht_hi : t ≤ 2 * (n₁ : ℝ) + 3) :
      2 < f₃₀ t := by
    let R : ℝ := 2 * (n₂ : ℝ) + 2 * (n₁ : ℝ) + 5
    let S_rat : ℝ := R * ((n₂ : ℝ) + 2)
    have hR5 : 5 ≤ R := by
      dsimp only [R]
      linarith [show (0 : ℝ) ≤ n₂ from Nat.cast_nonneg _, show (0 : ℝ) ≤ n₁ from Nat.cast_nonneg _]
    have hS_rat_ge : 1 ≤ S_rat := by dsimp only [S_rat]; nlinarith
    have hprod_le (j : Fin n₂) (ν : Fin (n₁ + 1)) : |knotSlopeProd x x₂ j ν| ≤ S_rat ^ n₁ := by
      rw [abs_knotSlopeProd]
      have hfac (k : Fin n₁) : |(x k - x₂ j k.castSucc) / (x k - x₂ j k.succ)| ≤ S_rat := by
        have hpos_num : 0 < x k - x₂ j k.castSucc :=
          sub_pos.mpr ((mem_knotCell_iff.mp (hcell j k.castSucc)).2 k le_rfl)
        have hnum_le : x k - x₂ j k.castSucc ≤ R := by
          have hk1 := (hη_mem (.inr (.inl k))).2
          have hk_le : (k.val : ℝ) + 1 ≤ n₁ := by exact_mod_cast k.isLt
          have hlo := hx₂_lo j k.castSucc
          dsimp only [R]; linarith [show (0 : ℝ) ≤ (n₂ : ℝ) from Nat.cast_nonneg _]
        have hden_gt : 1 / ((n₂ : ℝ) + 2) < x₂ j k.succ - x k := by
          have h1 := (hη_mem (.inr (.inl k))).2
          have h2 := (hη_mem (.inr (.inr (.inr (.inl (j, k)))))).1
          dsimp only [B] at h1 h2; dsimp only [x₂, Fin.cases_succ]
          have hdiv : 1 / ((n₂ : ℝ) + 2) ≤ ((j.val : ℝ) + 1) / ((n₂ : ℝ) + 2) :=
            div_le_div_of_nonneg_right
              (by linarith [show (0 : ℝ) ≤ (j.val : ℝ) from Nat.cast_nonneg _]) (by positivity)
          linarith
        have hden_pos : 0 < x₂ j k.succ - x k := lt_trans (by positivity) hden_gt
        rw [abs_div, abs_of_pos hpos_num, show |x k - x₂ j k.succ| = x₂ j k.succ - x k from by
          rw [abs_sub_comm, abs_of_pos hden_pos]]
        calc (x k - x₂ j k.castSucc) / (x₂ j k.succ - x k)
            ≤ R / (x₂ j k.succ - x k) := div_le_div_of_nonneg_right hnum_le hden_pos.le
          _ ≤ R / (1 / ((n₂ : ℝ) + 2)) :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) hden_gt.le
          _ = S_rat := by dsimp only [S_rat]; field_simp
      calc (∏ k ∈ Finset.univ.filter (fun k : Fin n₁ ↦ k.val < ν.val),
              |(x k - x₂ j k.castSucc) / (x k - x₂ j k.succ)|)
          ≤ ∏ _ ∈ Finset.univ.filter (fun k : Fin n₁ ↦ k.val < ν.val), S_rat :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hfac k
        _ = S_rat ^ (Finset.univ.filter (fun k : Fin n₁ ↦ k.val < ν.val)).card :=
            Finset.prod_const _
        _ ≤ S_rat ^ n₁ := pow_le_pow_right₀ hS_rat_ge
            ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n₁))
    have hA₃₀_le (j : Fin n₂) : |A₃₀ j| ≤ 2 := by
      have hj := hη_mem (.inr (.inr (.inr (.inr (.inl j))))); dsimp only [B] at hj
      split_ifs at hj <;> [exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩;
        exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩]
    have hα₂_le (j : Fin n₂) (ν : Fin (n₁ + 1)) :
        |twoHiddenSplineAlpha2 x A₂ A₃₀ c₂ b₂ j ν| ≤ 2 * S_rat ^ n₁ := by
      rw [(hthm_b.2.2.1.2 j ν).1, abs_mul, abs_abs]
      exact mul_le_mul (hA₃₀_le j) (hprod_le j ν) (abs_nonneg _) (by positivity)
    have hα₁_le (ℓ : Fin n₁) :
        |twoHiddenSplineAlpha1 x A₂ A₃₀ c₂ b₂ ℓ| ≤ 2 * (n₂ : ℝ) * S_rat ^ (n₁ + 1) := by
      rw [(hthm_b.2.2.2.1 ℓ).1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (j : Fin n₂) :
          |A₃₀ j * ((x₂ j ℓ.succ - x₂ j ℓ.castSucc) / (x ℓ - x₂ j ℓ.succ)) *
              knotSlopeProd x x₂ j ℓ.castSucc| ≤ 2 * S_rat ^ (n₁ + 1) := by
        have hstep_num : |x₂ j ℓ.succ - x₂ j ℓ.castSucc| ≤ R := by
          have hpos : 0 < x₂ j ℓ.succ - x₂ j ℓ.castSucc :=
            sub_pos.mpr (lt_trans ((mem_knotCell_iff.mp (hcell j ℓ.castSucc)).2 ℓ le_rfl)
              ((mem_knotCell_iff.mp (hcell j ℓ.succ)).1 ℓ (Nat.lt_succ_self ℓ.val)))
          rw [abs_of_pos hpos]
          have hhi : x₂ j ℓ.succ < 2 * (n₁ : ℝ) + 3 := by
            have h := (hη_mem (.inr (.inr (.inr (.inl (j, ℓ)))))).2; dsimp only [B] at h
            have hℓ : (ℓ.val : ℝ) + 1 ≤ n₁ := by exact_mod_cast ℓ.isLt
            have hdiv : ((j.val : ℝ) + 2) / ((n₂ : ℝ) + 2) < 1 := by
              rw [div_lt_one (by positivity)]
              linarith [show (j.val : ℝ) < n₂ by exact_mod_cast j.isLt]
            dsimp only [x₂, Fin.cases_succ]; linarith
          have hlo := hx₂_lo j ℓ.castSucc
          dsimp only [R]; linarith
        have hden_gt : 1 / ((n₂ : ℝ) + 2) < x₂ j ℓ.succ - x ℓ := by
          have h1 := (hη_mem (.inr (.inl ℓ))).2
          have h2 := (hη_mem (.inr (.inr (.inr (.inl (j, ℓ)))))).1
          dsimp only [B] at h1 h2; dsimp only [x₂, Fin.cases_succ]
          have hdiv : 1 / ((n₂ : ℝ) + 2) ≤ ((j.val : ℝ) + 1) / ((n₂ : ℝ) + 2) :=
            div_le_div_of_nonneg_right
              (by linarith [show (0 : ℝ) ≤ (j.val : ℝ) from Nat.cast_nonneg _]) (by positivity)
          linarith
        have hden_pos : 0 < x₂ j ℓ.succ - x ℓ := lt_trans (by positivity) hden_gt
        have hratio : |(x₂ j ℓ.succ - x₂ j ℓ.castSucc) / (x ℓ - x₂ j ℓ.succ)| ≤ S_rat := by
          rw [abs_div, show |x ℓ - x₂ j ℓ.succ| = x₂ j ℓ.succ - x ℓ from by
            rw [abs_sub_comm, abs_of_pos hden_pos]]
          calc |x₂ j ℓ.succ - x₂ j ℓ.castSucc| / (x₂ j ℓ.succ - x ℓ)
              ≤ R / (x₂ j ℓ.succ - x ℓ) := div_le_div_of_nonneg_right hstep_num hden_pos.le
            _ ≤ R / (1 / ((n₂ : ℝ) + 2)) :=
                div_le_div_of_nonneg_left (by linarith) (by positivity) hden_gt.le
            _ = S_rat := by dsimp only [S_rat]; field_simp
        rw [abs_mul, abs_mul, pow_succ]
        calc |A₃₀ j| * |(x₂ j ℓ.succ - x₂ j ℓ.castSucc) / (x ℓ - x₂ j ℓ.succ)| *
              |knotSlopeProd x x₂ j ℓ.castSucc|
            ≤ 2 * S_rat * S_rat ^ n₁ := mul_le_mul
              (mul_le_mul (hA₃₀_le j) hratio (abs_nonneg _) (by positivity))
              (hprod_le j ℓ.castSucc) (abs_nonneg _) (by positivity)
          _ = 2 * (S_rat ^ n₁ * S_rat) := by ring
      calc (∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + ℓ.val)),
              |A₃₀ j * ((x₂ j ℓ.succ - x₂ j ℓ.castSucc) / (x ℓ - x₂ j ℓ.succ)) *
                knotSlopeProd x x₂ j ℓ.castSucc|)
          ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + ℓ.val)),
              (2 * S_rat ^ (n₁ + 1)) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ ≤ (n₂ : ℝ) * (2 * S_rat ^ (n₁ + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n₂)
        _ = 2 * (n₂ : ℝ) * S_rat ^ (n₁ + 1) := by ring
    have hrx_le (ℓ : Fin n₁) : relu (t - x ℓ) ≤ R := by
      have hℓ := (hη_mem (.inr (.inl ℓ))).1; dsimp only [B] at hℓ
      have h0 : (0 : ℝ) ≤ ℓ.val := Nat.cast_nonneg _
      rw [relu_eq_max_zero]; exact max_le (by dsimp only [R]; linarith) (by positivity)
    have hrx₂_le (j : Fin n₂) (ν : Fin (n₁ + 1)) : relu (t - x₂ j ν) ≤ R := by
      have hlo := hx₂_lo j ν
      rw [relu_eq_max_zero]; exact max_le (by dsimp only [R]; linarith) (by positivity)
    let M : ℝ := 2 * ((n₁ : ℝ) * (n₂ : ℝ) * S_rat ^ (n₁ + 1) +
      (n₂ : ℝ) * ((n₁ : ℝ) + 1) * S_rat ^ n₁) * R
    have hrest_le : |(∑ ℓ : Fin n₁, twoHiddenSplineAlpha1 x A₂ A₃₀ c₂ b₂ ℓ * relu (t - x ℓ)) +
        (∑ j : Fin n₂, ∑ ν : Fin (n₁ + 1),
          twoHiddenSplineAlpha2 x A₂ A₃₀ c₂ b₂ j ν * relu (t - x₂ j ν))| ≤ M := by
      have hs1_sum : ∑ ℓ : Fin n₁, |twoHiddenSplineAlpha1 x A₂ A₃₀ c₂ b₂ ℓ * relu (t - x ℓ)| ≤
          ∑ _ : Fin n₁, (2 * (n₂ : ℝ) * S_rat ^ (n₁ + 1) * R) :=
        Finset.sum_le_sum fun ℓ _ ↦ by
          rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
          exact mul_le_mul (hα₁_le ℓ) (hrx_le ℓ) (relu_nonneg _) (by positivity)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs1_sum
      have hs1 := (Finset.abs_sum_le_sum_abs _ _).trans hs1_sum
      have hs2_in (j : Fin n₂) :
          ∑ ν : Fin (n₁ + 1), |twoHiddenSplineAlpha2 x A₂ A₃₀ c₂ b₂ j ν * relu (t - x₂ j ν)| ≤
            ((n₁ : ℝ) + 1) * (2 * S_rat ^ n₁ * R) := by
        calc ∑ ν : Fin (n₁ + 1),
              |twoHiddenSplineAlpha2 x A₂ A₃₀ c₂ b₂ j ν * relu (t - x₂ j ν)|
            ≤ ∑ _ : Fin (n₁ + 1), (2 * S_rat ^ n₁ * R) := Finset.sum_le_sum fun ν _ ↦ by
              rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
              exact mul_le_mul (hα₂_le j ν) (hrx₂_le j ν) (relu_nonneg _) (by positivity)
          _ = ((n₁ : ℝ) + 1) * (2 * S_rat ^ n₁ * R) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; rfl
      have hs2_sum : ∑ j : Fin n₂, |∑ ν : Fin (n₁ + 1),
            twoHiddenSplineAlpha2 x A₂ A₃₀ c₂ b₂ j ν * relu (t - x₂ j ν)| ≤
          ∑ _ : Fin n₂, ((n₁ : ℝ) + 1) * (2 * S_rat ^ n₁ * R) :=
        Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans (hs2_in j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs2_sum
      have hs2 := (Finset.abs_sum_le_sum_abs _ _).trans hs2_sum
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ ≤ (n₁ : ℝ) * (2 * (n₂ : ℝ) * S_rat ^ (n₁ + 1) * R) +
            (n₂ : ℝ) * (((n₁ : ℝ) + 1) * (2 * S_rat ^ n₁ * R)) := add_le_add hs1 hs2
        _ = M := by dsimp only [M]; ring
    have hq_eq : twoHiddenSplineQ1 1 A₃₀ c₂ * t + twoHiddenSplineQ0 b₃₀ A₃₀ c₂ b₂ =
        Q₁₀ * (t - w₀) := by
      rw [hthm_b.2.2.2.2.1.1, hthm_b.2.2.2.2.1.2]
      change Q₁₀ * t + (b₃₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)),
        A₃₀ j * x₂₀ j) = Q₁₀ * (t - w₀)
      dsimp only [b₃₀]; ring
    have hw₀_mem := hη_mem (.inr (.inr (.inr (.inr (.inr (.inl ())))))); dsimp only [B] at hw₀_mem
    have htw_gt : 1 + M / 2 < t - w₀ := by
      have : W = 2 * (n₂ : ℝ) + 3 + M / 2 := rfl
      linarith [hw₀_mem.2]
    have hM_nn : 0 ≤ M := by positivity
    have hmul_gt : 2 + M < Q₁₀ * (t - w₀) :=
      calc 2 + M = 2 * (1 + M / 2) := by ring
        _ < Q₁₀ * (t - w₀) := by nlinarith [hQ₁₀_gt, htw_gt]
    have hmo2 : f₃₀ t = _ := hthm_b.2.1 t
    rw [hmo2, add_assoc, hq_eq]; linarith [(abs_le.mp hrest_le).1]
  have hx₃_cell (r' : Fin m) (j : Fin (n₂ + 1)) : x₃_tail r' j ∈ knotCell x₂₀ j := by
    have hr' := hη_mem (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r', j))))))))
    dsimp only [B] at hr'
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hd1 : 0 < ((r'.val : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
    have hd2 : ((r'.val : ℝ) + 2) / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one hm_pos]; linarith [show (r'.val : ℝ) < m by exact_mod_cast r'.isLt]
    rw [mem_knotCell_iff]; refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hs' : (s.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hs
      linarith [(hx₂₀_Ioo s).2, hr'.1]
    · have hs' : (j.val : ℝ) ≤ s.val := by exact_mod_cast hs
      linarith [(hx₂₀_Ioo s).1, hr'.2]
  have hx₃_range (r' : Fin m) (j : Fin (n₂ + 1)) :
      -(2 * (n₂ : ℝ) + 2) < x₃_tail r' j ∧ x₃_tail r' j < -1 := by
    have hr' := hη_mem (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r', j))))))))
    dsimp only [B] at hr'
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have hj_le : (j.val : ℝ) ≤ n₂ := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hd1 : 0 < ((r'.val : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
    have hd2 : ((r'.val : ℝ) + 2) / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [show (r'.val : ℝ) < m by exact_mod_cast r'.isLt]
    exact ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
  let A₃_tail := threeLayerWeight3 x₂ x₃_tail (fun _ ↦ 1)
  let c₃_tail := threeLayerSource3 x₂ x₃_tail (fun _ ↦ 1)
  let b₃_tail := threeLayerBias3 x₂ x₃_tail (fun _ ↦ 1)
  let A₃ : Matrix (Fin (m + 1)) (Fin n₂) ℝ := Matrix.of (Fin.cases A₃₀ A₃_tail)
  let c₃ : Fin (m + 1) → ℝ := Fin.cases 1 c₃_tail
  let b₃ : Fin (m + 1) → ℝ := Fin.cases b₃₀ b₃_tail
  let f₄ := threeHiddenNormEval c₄ b₄ (-x) A₂ c₂ b₂ A₃ a₄ c₃ b₃
  let g : Fin (m + 1) → ℝ → ℝ := fun r t ↦
    relu (twoHiddenNormEval (c₃ r) (b₃ r) x A₂ (A₃ r) c₂ b₂ t)
  have hf₄_sum : f₄ = fun t ↦ c₄ * t + b₄ + ∑ r : Fin (m + 1), a₄ r * g r t := by
    ext t; simp only [f₄, g, threeHiddenNormEval_apply, twoHiddenNormEval_apply,
      Pi.neg_apply, ← sub_eq_add_neg]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 2; ring
  have hg_tail_below (r' : Fin m) {t : ℝ} (ht : t ≤ 1) :
      twoHiddenNormEval (c₃ r'.succ) (b₃ r'.succ) x A₂ (A₃ r'.succ) c₂ b₂ t =
        cplSplineEval 1 (-x₃_tail r' 0) x₂₀ (A₃ r'.succ) t := by
    rw [twoHiddenNormEval_apply, cplSplineEval_apply]
    have htx (k : Fin n₁) : relu (t - x k) = 0 := relu_of_nonpos (by
      linarith [(hη_mem (.inr (.inl k))).1, show (0 : ℝ) ≤ (k.val : ℝ) from Nat.cast_nonneg _])
    have hc_eq : c₃ r'.succ = 1 +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), A₃ r'.succ j := by
      change c₃_tail r' = _; dsimp only [c₃_tail]; rw [threeLayerSource3_def]
      simp only [A₃, Matrix.of_apply]; rfl
    have hb_eq : b₃ r'.succ = -x₃_tail r' 0 -
        ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), A₃ r'.succ j * x₂₀ j := by
      change b₃_tail r' = _; dsimp only [b₃_tail]; rw [threeLayerBias3_def]
      simp only [A₃, Matrix.of_apply, one_mul, x₂, Fin.cases_zero]; rfl
    have hsum_j : (∑ j : Fin n₂, A₃ r'.succ j *
        relu ((∑ k : Fin n₁, A₂ j k * relu (t - x k)) + c₂ j * t + b₂ j)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)),
          A₃ r'.succ j * (-(t - x₂₀ j))) + ∑ j : Fin n₂, A₃ r'.succ j * relu (t - x₂₀ j) := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [htx, mul_zero, Finset.sum_const_zero, zero_add]
      have harg : c₂ j * t + b₂ j = c₂ j * (t - x₂₀ j) := by
        simp only [c₂, b₂, constructedTwoHiddenC2_apply, constructedTwoHiddenB2_apply, x₂,
          Fin.cases_zero]; ring
      rw [harg]; rcases Nat.even_or_odd j.val with hj | hj
      · have h1 : c₂ j = 1 := by
          dsimp only [c₂]; rw [constructedTwoHiddenC2_apply]; exact hj.neg_one_pow
        have hnot : ¬ Even (j.val + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hj
        simp [h1, hnot]
      · have h1 : c₂ j = -1 := by
          dsimp only [c₂]; rw [constructedTwoHiddenC2_apply]; exact hj.neg_one_pow
        have hev : Even (j.val + 1) := hj.add_odd odd_one
        rw [h1, relu_pm_one_mul (-1) (t - x₂₀ j) (Or.inl rfl), mul_add]; simp [hev]
    rw [hc_eq, hb_eq, hsum_j]
    have hfilt : (∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)),
          A₃ r'.succ j * (-(t - x₂₀ j))) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), A₃ r'.succ j * x₂₀ j) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), A₃ r'.succ j) * t := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hf₃₀_below {t : ℝ} (ht : t ≤ -(2 * (n₂ : ℝ) + 2)) : f₃₀ t = Q₁₀ * (t - w₀) := by
    have htx (k : Fin n₁) : relu (t - x k) = 0 := relu_of_nonpos (by
      linarith [(hη_mem (.inr (.inl k))).1, show (0 : ℝ) ≤ (k.val : ℝ) from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ (n₂ : ℝ) from Nat.cast_nonneg _])
    have htx₂ (j : Fin n₂) (ν : Fin (n₁ + 1)) : relu (t - x₂ j ν) = 0 :=
      relu_of_nonpos (by linarith [hx₂_lo j ν])
    have hmo2 : f₃₀ t = _ := hthm_b.2.1 t
    rw [hmo2]; simp_rw [htx, htx₂, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hthm_b.2.2.2.2.1.1, hthm_b.2.2.2.2.1.2]
    change Q₁₀ * t + (b₃₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)),
      A₃₀ j * x₂₀ j) = _
    dsimp only [b₃₀]; ring
  have hf₄_below {t : ℝ} (ht : t ≤ -(2 * (n₂ : ℝ) + 2)) :
      f₄ t = cplSplineEval c₄ b₄ ![w₀] ![a₄ 0 * Q₁₀] t := by
    rw [congrFun hf₄_sum t, Fin.sum_univ_succ]
    have hg0 : g 0 t = Q₁₀ * relu (t - w₀) := by
      dsimp only [g]; change relu (f₃₀ t) = _; rw [hf₃₀_below ht, relu_mul_of_pos (by linarith)]
    have hgt (r' : Fin m) : g r'.succ t = 0 := by
      dsimp only [g]
      rw [hg_tail_below r' (by linarith [show (0 : ℝ) ≤ (n₂ : ℝ) from Nat.cast_nonneg _])]
      rw [cplSplineEval_eq_affine_below 1 (-x₃_tail r' 0) x₂₀ _ fun j ↦
        by linarith [(hx₂₀_range j).1]]
      exact relu_of_nonpos (by linarith [(hx₃_range r' 0).1])
    simp_rw [hg0, hgt, mul_zero, Finset.sum_const_zero, add_zero, cplSplineEval_apply,
      Fin.sum_univ_one, Matrix.cons_val_zero]; ring
  let loc_g : Fin (m + 1) → ℝ → ℝ :=
    Fin.cases f₃₀ fun r'' t ↦ relu (cplSplineEval 1 (-x₃_tail r'' 0) x₂₀ (A₃ r''.succ) t)
  have hf₄_loc_lo {z : ℝ} (hz : z ∈ Set.Ioo (-(2 * (n₂ : ℝ) + 2)) (-1)) :
      f₄ =ᶠ[𝓝 z] fun t ↦ c₄ * t + b₄ + ∑ r : Fin (m + 1), a₄ r * loc_g r t := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
    rw [congrFun hf₄_sum t]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
    refine Fin.cases ?_ (fun r' ↦ ?_) r
    · have hpos := hf₃₀_pos ht.1.le
        (by linarith [ht.2, show (0 : ℝ) ≤ (n₁ : ℝ) from Nat.cast_nonneg _])
      change relu (twoHiddenNormEval (c₃ 0) (b₃ 0) x A₂ (A₃ 0) c₂ b₂ t) = f₃₀ t
      rw [show c₃ 0 = 1 from rfl, show b₃ 0 = b₃₀ from rfl, show A₃ 0 = A₃₀ from by ext j; rfl]
      change relu (f₃₀ t) = f₃₀ t; exact relu_of_nonneg (by linarith [hpos])
    · exact congrArg relu (hg_tail_below r' (by linarith [ht.2]))
  have hf₃₀_top : IsFieldSpline ⊤ f₃₀ := by
    change IsFieldSpline ⊤ (twoHiddenNormEval 1 b₃₀ x A₂ A₃₀ c₂ b₂)
    rw [twoHiddenNormEval_def]
    exact isFieldSpline_twoHidden ⊤ trivial trivial (fun _ ↦ trivial) (fun _ _ ↦ trivial)
      (fun _ ↦ trivial) hc₂_sign (fun _ ↦ trivial)
  have hloc_top : ∀ r : Fin (m + 1), IsFieldSpline ⊤ (loc_g r) :=
    Fin.cases hf₃₀_top fun r'' ↦ by
      dsimp only [loc_g]; rw [Fin.cases_succ]; simp_rw [cplSplineEval_apply]
      exact (isFieldSpline_of_sum ⊤ trivial trivial (fun _ ↦ trivial) (fun _ ↦ trivial)).relu_comp
  have hf₃₀_eq_sum : f₃₀ = fun t ↦ twoHiddenSplineQ1 1 A₃₀ c₂ * t +
      twoHiddenSplineQ0 b₃₀ A₃₀ c₂ b₂ + ∑ i : Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1)),
        Sum.elim (twoHiddenSplineAlpha1 x A₂ A₃₀ c₂ b₂)
          (fun p ↦ twoHiddenSplineAlpha2 x A₂ A₃₀ c₂ b₂ p.1 p.2) i *
          relu (t - Sum.elim x (fun p ↦ x₂ p.1 p.2) i) := by
    ext t; dsimp only [f₃₀]; rw [hthm_b.2.1 t]; dsimp only [c₂, b₂, A₂]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, add_assoc]
  have hz_all_inj :
      Function.Injective (Sum.elim x (fun p : Fin n₂ × Fin (n₁ + 1) ↦ x₂ p.1 p.2)) := by
    rintro (k₁ | p₁) (k₂ | p₂) hab
    · exact congrArg Sum.inl (hx.injective hab)
    · change x k₁ = x₂ p₂.1 p₂.2 at hab
      exact False.elim (knot_notMem_knotCell x p₂.2 k₁ (hab ▸ hcell p₂.1 p₂.2))
    · change x₂ p₁.1 p₁.2 = x k₂ at hab
      exact False.elim (knot_notMem_knotCell x p₁.2 k₂ (hab.symm ▸ hcell p₁.1 p₁.2))
    · by_cases hν : p₁.2 = p₂.2
      · exact congrArg Sum.inr (Prod.ext (hdist p₁.2 p₁.1 p₂.1 (by simpa [hν] using hab)) hν)
      · change x₂ p₁.1 p₁.2 = x₂ p₂.1 p₂.2 at hab
        exact False.elim (Set.disjoint_left.mp (disjoint_knotCell x hν) (hcell p₁.1 p₁.2)
          (hab.symm ▸ hcell p₂.1 p₂.2))
  have hf₄_x₃ (r' : Fin m) (j : Fin (n₂ + 1)) :
      slopeJump f₄ (x₃_tail r' j) = a₄ r'.succ * |prescribedCellSlope 1 x₂₀ (x₃_tail r') j| ∧
      x₃_tail r' j ∈ activeBreakpointSet f₄ := by
    have hev := hf₄_loc_lo (hx₃_range r' j)
    have hcell_open : knotCell x₂₀ j ∈ 𝓝 (x₃_tail r' j) := by
      have hcell_rj := hx₃_cell r' j
      rcases (by omega : j.val = 0 ∨ (0 < j.val ∧ j.val < n₂) ∨ j.val = n₂) with
          hj | ⟨h0, hn⟩ | hj
      · obtain rfl : j = 0 := Fin.ext hj
        rw [knotCell_zero_of_pos (by omega) hx₂₀_mono.monotone]
        exact Iio_mem_nhds ((mem_knotCell_iff.mp hcell_rj).2 ⟨0, by omega⟩ (by simp))
      · rw [knotCell_interior hx₂₀_mono.monotone h0 hn]
        exact Ioo_mem_nhds
          ((mem_knotCell_iff.mp hcell_rj).1 ⟨j.val - 1, by omega⟩ (by simp only; omega))
          ((mem_knotCell_iff.mp hcell_rj).2 ⟨j.val, hn⟩ (by simp))
      · obtain rfl : j = Fin.last n₂ := Fin.ext hj
        rw [knotCell_last_of_pos (by omega) hx₂₀_mono.monotone]
        exact Ioi_mem_nhds
          ((mem_knotCell_iff.mp hcell_rj).1 ⟨n₂ - 1, by omega⟩ (by simp only [Fin.val_last]; omega))
    have hloc_succ (r'' : Fin m) :
        loc_g r''.succ =ᶠ[𝓝 (x₃_tail r' j)]
          fun t ↦ relu (prescribedCellSlope 1 x₂₀ (x₃_tail r'') j * (t - x₃_tail r'' j)) := by
      filter_upwards [hcell_open] with t ht_cell
      dsimp only [loc_g]; rw [Fin.cases_succ]
      rw [cplSplineEval_eq_affine_on_knotCell 1 (-x₃_tail r'' 0) x₂₀ _ j ht_cell]
      have hsi := splineSlope_and_intercept_prescribed 1 (hx₃_cell r'') (A₃ r''.succ) (fun s ↦ by
        rw [show A₃ r''.succ s = threeLayerWeight3 x₂ x₃_tail (fun _ ↦ 1) r'' s from rfl,
          threeLayerWeight3_apply]
        simp only [x₂, Fin.cases_zero]) j
      simp only [mul_one] at hsi; rw [hsi.1, hsi.2]; congr 1; ring
    have hsf₃₀ : slopeJump f₃₀ (x₃_tail r' j) = 0 := by
      let e₂ := Fintype.equivFin (Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1)))
      let z₂ := Sum.elim x (fun p : Fin n₂ × Fin (n₁ + 1) ↦ x₂ p.1 p.2)
      let w₂ := Sum.elim (twoHiddenSplineAlpha1 x A₂ A₃₀ c₂ b₂)
        (fun p : Fin n₂ × Fin (n₁ + 1) ↦ twoHiddenSplineAlpha2 x A₂ A₃₀ c₂ b₂ p.1 p.2)
      have hcpl : f₃₀ = cplSplineEval (twoHiddenSplineQ1 1 A₃₀ c₂)
          (twoHiddenSplineQ0 b₃₀ A₃₀ c₂ b₂) (z₂ ∘ e₂.symm) (w₂ ∘ e₂.symm) := by
        rw [hf₃₀_eq_sum]; ext t; rw [cplSplineEval_apply]
        exact congrArg (_ + ·)
          (Equiv.sum_comp e₂.symm fun i ↦ w₂ i * relu (t - z₂ i)).symm
      rw [hcpl, slopeJump_cplSplineEval]
      have hempty : Finset.univ.filter
          (fun idx : Fin (Fintype.card (Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1)))) ↦
            (z₂ ∘ e₂.symm) idx = x₃_tail r' j) = ∅ := by
        ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Function.comp_apply]
        intro h; rcases he_symm : e₂.symm idx with k | ⟨s, ν⟩
        · rw [he_symm] at h; dsimp only [z₂, Sum.elim_inl] at h
          have hk : 2 * (k.val : ℝ) + 1 < x k := (hη_mem (.inr (.inl k))).1
          have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _; linarith [(hx₃_range r' j).2]
        · rw [he_symm] at h; dsimp only [z₂, Sum.elim_inr] at h
          refine Fin.cases (fun h0 ↦ by
              dsimp only [x₂, Fin.cases_zero] at h0
              exact knot_notMem_knotCell x₂₀ j s (h0 ▸ hx₃_cell r' j))
            (fun k hk_eq ↦ ?_) ν h
          have hk : 2 * (k.val : ℝ) + 2 + ((s.val : ℝ) + 1) / ((n₂ : ℝ) + 2) <
              x₂_succ (s, k) := (hη_mem (.inr (.inr (.inr (.inl (s, k)))))).1
          have hpos : (0 : ℝ) < ((s.val : ℝ) + 1) / ((n₂ : ℝ) + 2) := by positivity
          have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
          dsimp only [x₂, Fin.cases_succ] at hk_eq; linarith [(hx₃_range r' j).2]
      rw [hempty, Finset.sum_empty]
    have hsl_sum : slopeJump f₄ (x₃_tail r' j) =
        a₄ r'.succ * |prescribedCellSlope 1 x₂₀ (x₃_tail r') j| := by
      rw [slopeJump_eq_of_eventuallyEq hev, slopeJump_affine_sum c₄ b₄ a₄ hloc_top,
        Fin.sum_univ_succ]
      have h0 : slopeJump (loc_g 0) (x₃_tail r' j) = 0 := hsf₃₀
      rw [h0, mul_zero, zero_add, Finset.sum_eq_single r']
      · rw [slopeJump_eq_of_eventuallyEq (hloc_succ r'), slopeJump_relu_mul_sub_eq]
      · intro r'' _ hne
        have hxne : x₃_tail r' j ≠ x₃_tail r'' j := fun heq ↦
          hne ((Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj
            (Sum.inr.inj (Sum.inr.inj (hη_ind.injective heq))))))))).1.symm)
        rw [slopeJump_eq_of_eventuallyEq (hloc_succ r''), slopeJump_relu_mul_sub_of_ne hxne,
          mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    refine ⟨hsl_sum, (isActiveBreakpoint_of_eventuallyEq hev).mpr ?_⟩
    rw [activeBreakpoint_affine_sum_iff c₄ b₄ a₄ hloc_top]
    have hsum_eq : (∑ r : Fin (m + 1), a₄ r * slopeJump (loc_g r) (x₃_tail r' j)) =
        slopeJump f₄ (x₃_tail r' j) := by
      rw [slopeJump_eq_of_eventuallyEq hev, slopeJump_affine_sum c₄ b₄ a₄ hloc_top]
    rw [hsum_eq, hsl_sum]
    exact mul_ne_zero
      (by linarith [(hη_mem (.inr (.inr (.inr (.inr (.inr (.inr (.inr r'.succ)))))))).1])
      (abs_ne_zero.mpr (prescribedCellSlope_ne_zero' one_ne_zero (hx₃_cell r') j))
  have hf₄_mem : f₄ ∈ threeHiddenSpace n₁ n₂ (m + 1) := by
    dsimp only [f₄]; rw [threeHiddenNormEval_def]
    exact mem_threeHiddenSpace_iff.mpr ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
  refine ⟨f₄, hf₄_mem, fun hf_res ↦ ?_⟩
  rcases mem_threeHiddenRestrictedSpace_iff.mp hf_res with ⟨θ, c₂', c₃', hc₂', hc₃', hθ_fix, hf_eq⟩
  let F := IntermediateField.adjoin ℚ (Set.range θ)
  have hf_field : IsFieldSpline F f₄ := hf_eq ▸ isFieldSpline_threeHiddenCoordEval θ hc₂' hc₃'
  have hw₀_lt_cut : w₀ < -(2 * (n₂ : ℝ) + 2) := by
    have hw := (hη_mem (.inr (.inr (.inr (.inr (.inr (.inl ()))))))).2; dsimp only [B] at hw
    linarith
  have hc₄_b₄ : c₄ ∈ F ∧ b₄ ∈ F := hf_field.asymptotic_mem (B := w₀) fun t ht ↦ by
    rw [hf₄_below (by linarith), cplSplineEval_eq_affine_below c₄ b₄ _ _ fun idx ↦ by
      fin_cases idx; exact ht.le]
  have hev_w₀ : f₄ =ᶠ[𝓝 w₀] cplSplineEval c₄ b₄ ![w₀] ![a₄ 0 * Q₁₀] := by
    filter_upwards [Iio_mem_nhds hw₀_lt_cut] with t ht
    exact hf₄_below ht.le
  have hw₀_field : w₀ ∈ F := hf_field.activeBreakpoint_mem <|
    (isActiveBreakpoint_of_eventuallyEq hev_w₀).mpr <| by
      rw [activeBreakpointSet_cplSplineEval c₄ b₄ (Function.injective_of_subsingleton _)]
      have ha₄0 : 1 < a₄ 0 := (hη_mem (.inr (.inr (.inr (.inr (.inr (.inr (.inr 0)))))))).1
      exact ⟨0, mul_ne_zero (by linarith) (by linarith), rfl⟩
  have ha₄0_Q₁₀_field : a₄ 0 * Q₁₀ ∈ F := by
    have hj := slopeJump_cplSplineEval_knot c₄ b₄ (Function.injective_of_subsingleton ![w₀])
      ![a₄ 0 * Q₁₀] 0
    simp only [Matrix.cons_val_zero] at hj
    exact (hj ▸ slopeJump_eq_of_eventuallyEq hev_w₀) ▸ hf_field.slopeJump_mem w₀
  have hx₃_field (r' : Fin m) (j : Fin (n₂ + 1)) : x₃_tail r' j ∈ F :=
    hf_field.activeBreakpoint_mem (hf₄_x₃ r' j).2
  have ha₄_succ_field (r' : Fin m) : a₄ r'.succ ∈ F := by
    have h0 := (hf₄_x₃ r' 0).1
    have hp1 : prescribedCellSlope 1 x₂₀ (x₃_tail r') 0 = 1 := by
      rw [prescribedCellSlope_def]; simp
    rw [hp1, abs_one, mul_one] at h0
    exact h0 ▸ hf_field.slopeJump_mem (x₃_tail r' 0)
  have hg_F_rest : ∀ r : Fin (m + 1), IsFieldSpline F_rest (g r) := by
    have hrest (u : RestIdx) : rest u ∈ F_rest :=
      IntermediateField.subset_adjoin ↥K (Set.range rest) ⟨u, rfl⟩
    have hx_R (k : Fin n₁) : x k ∈ F_rest := hrest (.inr (.inl k))
    have hx₂₀_R (j : Fin n₂) : x₂₀ j ∈ F_rest := hrest (.inr (.inr (.inl j)))
    have hx₂_succ_R (j : Fin n₂) (k : Fin n₁) : x₂_succ (j, k) ∈ F_rest :=
      hrest (.inr (.inr (.inr (.inl (j, k)))))
    have hx₂_R (j : Fin n₂) (ν : Fin (n₁ + 1)) : x₂ j ν ∈ F_rest :=
      Fin.cases (hx₂₀_R j) (fun k ↦ hx₂_succ_R j k) ν
    have hA₃₀_R (j : Fin n₂) : A₃₀ j ∈ F_rest := hrest (.inr (.inr (.inr (.inr (.inl j)))))
    have hw₀_R : w₀ ∈ F_rest := hrest (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
    have hx₃_R (r' : Fin m) (j : Fin (n₂ + 1)) : x₃_tail r' j ∈ F_rest :=
      hrest (.inr (.inr (.inr (.inr (.inr (.inr (r', j)))))))
    have hQ₁₀_R : Q₁₀ ∈ F_rest :=
      sub_mem (one_mem F_rest) (sum_mem fun j _ ↦ hA₃₀_R j)
    have hb₃₀_R : b₃₀ ∈ F_rest :=
      sub_mem (mul_mem (neg_mem hQ₁₀_R) hw₀_R)
        (sum_mem fun j _ ↦ mul_mem (hA₃₀_R j) (hx₂₀_R j))
    have hA₂_R (j : Fin n₂) (k : Fin n₁) : A₂ j k ∈ F_rest := by
      have hprod (ν : Fin (n₁ + 1)) : knotSlopeProd x x₂ j ν ∈ F_rest := by
        rw [knotSlopeProd_def]
        exact prod_mem fun ℓ _ ↦ div_mem (sub_mem (hx_R ℓ) (hx₂_R j ℓ.castSucc))
          (sub_mem (hx_R ℓ) (hx₂_R j ℓ.succ))
      have hp : (-1 : ℝ) ^ j.val ∈ F_rest := by
        rcases Nat.even_or_odd j.val with hj | hj
        · rw [hj.neg_one_pow]; exact one_mem F_rest
        · rw [hj.neg_one_pow]; exact neg_mem (one_mem F_rest)
      simp only [A₂, constructedTwoHiddenA2_apply, constructedTwoHiddenMu_def]
      exact sub_mem (mul_mem hp (hprod k.succ)) (mul_mem hp (hprod k.castSucc))
    have hA₃_R (r : Fin (m + 1)) (j : Fin n₂) : A₃ r j ∈ F_rest :=
      Fin.cases hA₃₀_R (fun r' j' ↦ by
        rw [show A₃ r'.succ j' = threeLayerWeight3 x₂ x₃_tail (fun _ ↦ 1) r' j' from rfl,
          threeLayerWeight3_apply]
        simp only [x₂, Fin.cases_zero]
        exact sub_mem (prescribedCellSlope_mem_field F_rest (one_mem F_rest) hx₂₀_R (hx₃_R r') _)
          (prescribedCellSlope_mem_field F_rest (one_mem F_rest) hx₂₀_R (hx₃_R r') _)) r j
    have hc₃_R (r : Fin (m + 1)) : c₃ r ∈ F_rest :=
      Fin.cases (one_mem F_rest) (fun r' ↦ by
        change c₃_tail r' ∈ F_rest; dsimp only [c₃_tail]; rw [threeLayerSource3_def]
        exact add_mem (one_mem F_rest) (sum_mem fun s _ ↦ hA₃_R r'.succ s)) r
    have hb₃_R (r : Fin (m + 1)) : b₃ r ∈ F_rest :=
      Fin.cases hb₃₀_R (fun r' ↦ by
        change b₃_tail r' ∈ F_rest; dsimp only [b₃_tail]; rw [threeLayerBias3_def]
        exact sub_mem (neg_mem (by simpa only [one_mul] using hx₃_R r' 0))
          (sum_mem fun s _ ↦ mul_mem (hA₃_R r'.succ s) (hx₂₀_R s))) r
    have hb₂_R (j : Fin n₂) : b₂ j ∈ F_rest := by
      simp only [b₂, constructedTwoHiddenB2_apply, x₂, Fin.cases_zero]
      rcases Nat.even_or_odd j.val with hj | hj
      · rw [hj.neg_one_pow, mul_one]; exact neg_mem (hx₂₀_R j)
      · rw [hj.neg_one_pow, mul_neg_one, neg_neg]; exact hx₂₀_R j
    intro r; dsimp only [g]; rw [twoHiddenNormEval_def]
    exact (isFieldSpline_twoHidden F_rest (hc₃_R r) (hb₃_R r) (fun k ↦ neg_mem (hx_R k)) hA₂_R
      (hA₃_R r) hc₂_sign hb₂_R).relu_comp
  have hf₃₀_knot_field (z : ℝ) (hz_range : z ∈ Set.Ioo (-(2 * (n₂ : ℝ) + 2)) (2 * (n₁ : ℝ) + 3))
      (hz_jmp : slopeJump f₃₀ z ≠ 0) : z ∈ F := by
    have hev0 : g 0 =ᶠ[𝓝 z] f₃₀ := by
      filter_upwards [Ioo_mem_nhds hz_range.1 hz_range.2] with t ht
      change relu (twoHiddenNormEval (c₃ 0) (b₃ 0) x A₂ (A₃ 0) c₂ b₂ t) = f₃₀ t
      rw [show c₃ 0 = 1 from rfl, show b₃ 0 = b₃₀ from rfl, show A₃ 0 = A₃₀ from by ext j; rfl]
      change relu (f₃₀ t) = f₃₀ t; exact relu_of_nonneg (by linarith [hf₃₀_pos ht.1.le ht.2.le])
    have h0_ne : slopeJump (g 0) z ≠ 0 := by rwa [slopeJump_eq_of_eventuallyEq hev0]
    have hsum_ne := sum_mul_ne_zero_of_algInd ha₄_ind
      (fun r ↦ ⟨⟨slopeJump (g r) z, (hg_F_rest r).slopeJump_mem z⟩, rfl⟩) h0_ne
    refine hf_field.activeBreakpoint_mem ?_
    rw [hf₄_sum, activeBreakpoint_affine_sum_iff c₄ b₄ a₄ hg_F_rest]; exact hsum_ne
  have hx_field (k : Fin n₁) : x k ∈ F := by
    have hk := hη_mem (.inr (.inl k))
    have hk_le : (k.val : ℝ) + 1 ≤ n₁ := by exact_mod_cast k.isLt
    have hrange : x k ∈ Set.Ioo (-(2 * (n₂ : ℝ) + 2)) (2 * (n₁ : ℝ) + 3) :=
      ⟨by linarith [hk.1, show (0 : ℝ) ≤ (k.val : ℝ) from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ (n₂ : ℝ) from Nat.cast_nonneg _], by linarith [hk.2]⟩
    have hjmp : slopeJump f₃₀ (x k) ≠ 0 := by
      change slopeJump f₃₀ (Sum.elim x (fun p : Fin n₂ × Fin (n₁ + 1) ↦ x₂ p.1 p.2) (.inl k)) ≠ 0
      rw [hf₃₀_eq_sum, slopeJump_affine_sum_relu _ _ hz_all_inj _ (.inl k)]
      exact (hthm_b.2.2.2.1 k).2
    exact hf₃₀_knot_field (x k) hrange hjmp
  have hx₂₀_field (j : Fin n₂) : x₂₀ j ∈ F := by
    have hrange : x₂₀ j ∈ Set.Ioo (-(2 * (n₂ : ℝ) + 2)) (2 * (n₁ : ℝ) + 3) :=
      ⟨by linarith [(hx₂₀_range j).1],
       by linarith [(hx₂₀_range j).2, show (0 : ℝ) ≤ (n₁ : ℝ) from Nat.cast_nonneg _]⟩
    have hjmp : slopeJump f₃₀ (x₂₀ j) ≠ 0 := by
      change slopeJump f₃₀
        (Sum.elim x (fun p : Fin n₂ × Fin (n₁ + 1) ↦ x₂ p.1 p.2) (.inr (j, 0))) ≠ 0
      rw [hf₃₀_eq_sum, slopeJump_affine_sum_relu _ _ hz_all_inj _ (.inr (j, 0))]
      exact (hthm_b.2.2.1.2 j 0).2
    exact hf₃₀_knot_field (x₂₀ j) hrange hjmp
  have hx₂_succ_field (j : Fin n₂) (k : Fin n₁) : x₂_succ (j, k) ∈ F := by
    have hj := hη_mem (.inr (.inr (.inr (.inl (j, k))))); dsimp only [B] at hj
    have hpos : (0 : ℝ) < ((j.val : ℝ) + 1) / ((n₂ : ℝ) + 2) := by positivity
    have hlt1 : ((j.val : ℝ) + 2) / ((n₂ : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [show (j.val : ℝ) < n₂ by exact_mod_cast j.isLt]
    have hk_le : (k.val : ℝ) + 1 ≤ n₁ := by exact_mod_cast k.isLt
    have hrange : x₂_succ (j, k) ∈ Set.Ioo (-(2 * (n₂ : ℝ) + 2)) (2 * (n₁ : ℝ) + 3) :=
      ⟨by linarith [hj.1, show (0 : ℝ) ≤ (k.val : ℝ) from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ (n₂ : ℝ) from Nat.cast_nonneg _], by linarith [hj.2]⟩
    have hjmp : slopeJump f₃₀ (x₂_succ (j, k)) ≠ 0 := by
      change slopeJump f₃₀
        (Sum.elim x (fun p : Fin n₂ × Fin (n₁ + 1) ↦ x₂ p.1 p.2) (.inr (j, k.succ))) ≠ 0
      rw [hf₃₀_eq_sum, slopeJump_affine_sum_relu _ _ hz_all_inj _ (.inr (j, k.succ))]
      exact (hthm_b.2.2.1.2 j k.succ).2
    exact hf₃₀_knot_field (x₂_succ (j, k)) hrange hjmp
  have ha₄0_A₃₀_field (j : Fin n₂) : a₄ 0 * A₃₀ j ∈ F := by
    have hloc_tail_F (r'' : Fin m) : IsFieldSpline F (loc_g r''.succ) := by
      have hA₃_F (s : Fin n₂) : A₃ r''.succ s ∈ F := by
        rw [show A₃ r''.succ s = threeLayerWeight3 x₂ x₃_tail (fun _ ↦ 1) r'' s from rfl,
          threeLayerWeight3_apply]
        simp only [x₂, Fin.cases_zero]
        exact sub_mem (prescribedCellSlope_mem_field F (one_mem F) hx₂₀_field (hx₃_field r'') _)
          (prescribedCellSlope_mem_field F (one_mem F) hx₂₀_field (hx₃_field r'') _)
      dsimp only [loc_g]; rw [Fin.cases_succ]; simp_rw [cplSplineEval_apply]
      exact (isFieldSpline_of_sum F (one_mem F) (neg_mem (hx₃_field r'' 0)) hx₂₀_field
        hA₃_F).relu_comp
    have hlo : x₂₀ j ∈ Set.Ioo (-(2 * (n₂ : ℝ) + 2)) (-1) :=
      ⟨by linarith [(hx₂₀_range j).1], by linarith [(hx₂₀_range j).2]⟩
    have hsl := slopeJump_eq_of_eventuallyEq (hf₄_loc_lo hlo)
    rw [slopeJump_affine_sum c₄ b₄ a₄ hloc_top, Fin.sum_univ_succ] at hsl
    have hf₃₀_jmp : slopeJump (loc_g 0) (x₂₀ j) = A₃₀ j := by
      change slopeJump f₃₀
        (Sum.elim x (fun p : Fin n₂ × Fin (n₁ + 1) ↦ x₂ p.1 p.2) (.inr (j, 0))) = A₃₀ j
      rw [hf₃₀_eq_sum, slopeJump_affine_sum_relu _ _ hz_all_inj _ (.inr (j, 0))]
      exact (hthm_b.2.2.1.1 j).1
    rw [hf₃₀_jmp] at hsl
    have htail_F : (∑ r'' : Fin m, a₄ r''.succ * slopeJump (loc_g r''.succ) (x₂₀ j)) ∈ F :=
      sum_mem fun r'' _ ↦ mul_mem (ha₄_succ_field r'') ((hloc_tail_F r'').slopeJump_mem (x₂₀ j))
    have heq : a₄ 0 * A₃₀ j = slopeJump f₄ (x₂₀ j) -
        ∑ r'' : Fin m, a₄ r''.succ * slopeJump (loc_g r''.succ) (x₂₀ j) := by linarith
    rw [heq]; exact sub_mem (hf_field.slopeJump_mem (x₂₀ j)) htail_F
  have ha₄0_field : a₄ 0 ∈ F := by
    have heq : a₄ 0 = a₄ 0 * Q₁₀ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), a₄ 0 * A₃₀ j := by
      rw [← Finset.mul_sum]; dsimp only [Q₁₀]; ring
    rw [heq]; exact add_mem ha₄0_Q₁₀_field (sum_mem fun j _ ↦ ha₄0_A₃₀_field j)
  have hA₃₀_field (j : Fin n₂) : A₃₀ j ∈ F := by
    have ha₄0_gt : 1 < a₄ 0 := (hη_mem (.inr (.inr (.inr (.inr (.inr (.inr (.inr 0)))))))).1
    have hdiv : a₄ 0 * A₃₀ j / a₄ 0 = A₃₀ j := mul_div_cancel_left₀ (A₃₀ j) (by linarith)
    rw [← hdiv]; exact div_mem (ha₄0_A₃₀_field j) ha₄0_field
  have ha₄_field (r : Fin (m + 1)) : a₄ r ∈ F := Fin.cases ha₄0_field ha₄_succ_field r
  have hcard : Fintype.card (ThreeHiddenRealCoord n₁ n₂ (m + 1)) = Fintype.card Idx := by
    rw [card_threeHiddenRealCoord]
    simp only [Idx, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_unique,
      Fintype.card_fin]
    ring
  refine not_forall_mem_adjoin_of_fixed hη_ind hcard (hθ_fix i₀ hi₀) ?_
  rintro (b | k | j | ⟨j, k⟩ | j | ⟨⟩ | ⟨r', j⟩ | r)
  exacts [Bool.casesOn b hc₄_b₄.1 hc₄_b₄.2, hx_field k, hx₂₀_field j, hx₂_succ_field j k,
    hA₃₀_field j, hw₀_field, hx₃_field r' j, ha₄_field r]

/-! ### Theorem 4.6: Three-Hidden-Layer Parameter Independence -/

/-- **Theorem 4.6, Part 2**: For $n_2 \ge 1$ and $n_3 \ge 1$,
the $n_1 + (n_1 + 1) n_2 + (n_2 + 1) n_3 + n_3 + 2$ real parameters of `\label{twol3}` are
independent: fixing any nonempty subset `S` of real coordinates to prescribed values `θ₀` strictly
shrinks $\mathcal{Y}_{n_1,n_2,n_3}$. -/
theorem threeHiddenRestrictedSpace_ssubset {n₁ n₂ n₃ : ℕ} (hn₂ : 1 ≤ n₂) (hn₃ : 1 ≤ n₃)
    {S : Set (ThreeHiddenRealCoord n₁ n₂ n₃)} (hS : S.Nonempty)
    (θ₀ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ) :
    threeHiddenRestrictedSpace n₁ n₂ n₃ S θ₀ ⊂ threeHiddenSpace n₁ n₂ n₃ := by
  refine ⟨threeHiddenRestrictedSpace_subset n₁ n₂ n₃ S θ₀, fun hsup ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n₃ ≠ 0) with ⟨m, rfl⟩
  rcases (by omega : n₂ = 1 ∨ 2 ≤ n₂) with rfl | hn₂_ge
  · exact (exists_threeHidden_notMem_width_one hS θ₀).elim fun _ h ↦ h.2 (hsup h.1)
  · exact (exists_threeHidden_notMem_two_le hn₂_ge hS θ₀).elim fun _ h ↦ h.2 (hsup h.1)

/-- Zero-restriction specialization of **Theorem 4.6**:
fixing any nonempty subset `S` of the $n_1 + (n_1 + 1) n_2 + (n_2 + 1) n_3 + n_3 + 2$ real
parameters of `\label{twol3}` to zero strictly shrinks $\mathcal{Y}_{n_1,n_2,n_3}$ for all
$n_2 \ge 1$ and $n_3 \ge 1$. -/
theorem threeHiddenZeroRestrictedSpace_ssubset {n₁ n₂ n₃ : ℕ} (hn₂ : 1 ≤ n₂) (hn₃ : 1 ≤ n₃)
    {S : Set (ThreeHiddenRealCoord n₁ n₂ n₃)} (hS : S.Nonempty) :
    threeHiddenZeroRestrictedSpace n₁ n₂ n₃ S ⊂ threeHiddenSpace n₁ n₂ n₃ := by
  rw [threeHiddenZeroRestrictedSpace_def]
  exact threeHiddenRestrictedSpace_ssubset hn₂ hn₃ hS 0

end Papers.arxiv_2207_14609
