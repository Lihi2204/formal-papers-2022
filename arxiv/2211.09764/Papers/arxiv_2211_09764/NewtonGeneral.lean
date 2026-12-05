module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rauan Kaldybayev, "A generalization of
   Newton's quadrilateral theorem and an elementary proof of Minthorn's quadrilateral theorem",
   arXiv:2211.09764 (v1), https://arxiv.org/abs/2211.09764v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09764.NewtonNormalized

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# General Newton's Quadrilateral Theorem

Formalizes Theorem 4.3 (`thm:theorem 1`) of Section 4 of `arXiv:2211.09764v1`, together with
existence and uniqueness of the two hidden vertices and the third diagonal midpoint, uniqueness of
the Newton line, and non-vacuity witnesses for both the non-trapezoid and trapezoid cases, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_09764.existsUnique_isHiddenVertex02`
* `Papers.arxiv_2211_09764.existsUnique_isHiddenVertex13`
* `Papers.arxiv_2211_09764.existsUnique_isThirdDiagMidpoint`
* `Papers.arxiv_2211_09764.theorem_1`
* `Papers.arxiv_2211_09764.theorem_1_unique_line`
* `Papers.arxiv_2211_09764.theorem_1_nonvacuous_nonTrapezoid`
* `Papers.arxiv_2211_09764.theorem_1_nonvacuous_trapezoid`

## Source correspondence

`main.tex` (`arXiv:2211.09764v1`):
* `\label{defn:two hidden vertices, third diag midpoint}`: `existsUnique_isHiddenVertex02`,
  `existsUnique_isHiddenVertex13`, `existsUnique_isThirdDiagMidpoint`.
* `\label{thm:theorem 1}`: `theorem_1`, `theorem_1_unique_line`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the paper-level errata note.
-/

public section

open scoped EuclideanGeometry Affine

namespace Papers.arxiv_2211_09764

/-! ### Private Helpers -/

private lemma fin2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma not_isThirdDiagMidpoint_of_isTrapezoid {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (ht : IsTrapezoid Q) (τ : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsThirdDiagMidpoint Q τ := by
  intro h
  rcases isThirdDiagMidpoint_iff.mp h with ⟨p, -, hp, -, -⟩
  exact (isHiddenVertex02_iff.mp hp).1 ht

private lemma theorem_1_pullback
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {Q Q' : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (hQ : Q.map φ.toAffineMap = Q')
    (h : ∃ L' : Set (EuclideanSpace ℝ (Fin 2)),
      IsLine L' ∧
      (midpoint ℝ (Q' 0) (Q' 2) ∈ L' ∧ midpoint ℝ (Q' 1) (Q' 3) ∈ L' ∧
        (¬ IsTrapezoid Q' → ∃ τ, IsThirdDiagMidpoint Q' τ ∧ τ ∈ L') ∧
        ∀ τ, IsThirdDiagMidpoint Q' τ → τ ∈ L') ∧
      (∀ K c, (IsEllipse K ∨ IsHyperbola K) → IsTangentToQuad Q' K → IsCenter K c →
        c ∈ L' ∧ c ≠ midpoint ℝ (Q' 0) (Q' 2) ∧ c ≠ midpoint ℝ (Q' 1) (Q' 3) ∧
          ∀ τ, IsThirdDiagMidpoint Q' τ → c ≠ τ) ∧
      (∀ d ∈ L', d ≠ midpoint ℝ (Q' 0) (Q' 2) → d ≠ midpoint ℝ (Q' 1) (Q' 3) →
        (∀ τ, IsThirdDiagMidpoint Q' τ → d ≠ τ) →
        ∃ K, (IsEllipse K ∨ IsHyperbola K) ∧ IsTangentToQuad Q' K ∧ IsCenter K d)) :
    ∃ L : Set (EuclideanSpace ℝ (Fin 2)),
      IsLine L ∧
      (midpoint ℝ (Q 0) (Q 2) ∈ L ∧ midpoint ℝ (Q 1) (Q 3) ∈ L ∧
        (¬ IsTrapezoid Q → ∃ τ, IsThirdDiagMidpoint Q τ ∧ τ ∈ L) ∧
        ∀ τ, IsThirdDiagMidpoint Q τ → τ ∈ L) ∧
      (∀ K c, (IsEllipse K ∨ IsHyperbola K) → IsTangentToQuad Q K → IsCenter K c →
        c ∈ L ∧ c ≠ midpoint ℝ (Q 0) (Q 2) ∧ c ≠ midpoint ℝ (Q 1) (Q 3) ∧
          ∀ τ, IsThirdDiagMidpoint Q τ → c ≠ τ) ∧
      (∀ d ∈ L, d ≠ midpoint ℝ (Q 0) (Q 2) → d ≠ midpoint ℝ (Q 1) (Q 3) →
        (∀ τ, IsThirdDiagMidpoint Q τ → d ≠ τ) →
        ∃ K, (IsEllipse K ∨ IsHyperbola K) ∧ IsTangentToQuad Q K ∧ IsCenter K d) := by
  obtain ⟨L', hL'line, ⟨hm02', hm13', hτ_ex', hτ_all'⟩, hfwd', hbwd'⟩ := h
  have hQ'v : ∀ i : Fin 4, Q' i = φ (Q i) := fun i ↦ by
    rw [← hQ, Polygon.map_apply]; rfl
  have hm02_eq : φ (midpoint ℝ (Q 0) (Q 2)) = midpoint ℝ (Q' 0) (Q' 2) := by
    rw [midpoint_image_affineEquiv, hQ'v 0, hQ'v 2]
  have hm13_eq : φ (midpoint ℝ (Q 1) (Q 3)) = midpoint ℝ (Q' 1) (Q' 3) := by
    rw [midpoint_image_affineEquiv, hQ'v 1, hQ'v 3]
  have hmem : ∀ x, x ∈ φ.symm '' L' ↔ φ x ∈ L' := fun x ↦
    ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨φ x, hx, by simp⟩⟩
  refine ⟨φ.symm '' L', (isLine_image_affineEquiv_iff φ.symm L').mpr hL'line, ?_, ?_, ?_⟩
  · refine ⟨(hmem _).mpr (hm02_eq.symm ▸ hm02'), (hmem _).mpr (hm13_eq.symm ▸ hm13'), ?_, ?_⟩
    · intro hnt
      have hnt' : ¬ IsTrapezoid Q' := hQ ▸ mt (isTrapezoid_map_iff φ Q).mp hnt
      obtain ⟨τ', hτ', hτ'L⟩ := hτ_ex' hnt'
      refine ⟨φ.symm τ', ?_, ⟨τ', hτ'L, rfl⟩⟩
      rw [← isThirdDiagMidpoint_map_iff φ Q, hQ, AffineEquiv.apply_symm_apply]
      exact hτ'
    · intro τ hτ
      rw [hmem]
      exact hτ_all' (φ τ) (hQ ▸ (isThirdDiagMidpoint_map_iff φ Q τ).mpr hτ)
  · intro K c hEH htan hc
    have hEH' : IsEllipse (φ '' K) ∨ IsHyperbola (φ '' K) :=
      hEH.elim (fun hE ↦ Or.inl ((isEllipse_image_affineEquiv_iff φ K).mpr hE))
        (fun hH ↦ Or.inr ((isHyperbola_image_affineEquiv_iff φ K).mpr hH))
    have htan' : IsTangentToQuad Q' (φ '' K) := hQ ▸ (isTangentToQuad_map_iff φ Q K).mpr htan
    have hc' : IsCenter (φ '' K) (φ c) := (isCenter_image_affineEquiv_iff φ K c).mpr hc
    obtain ⟨hcL', hc02', hc13', hcτ'⟩ := hfwd' (φ '' K) (φ c) hEH' htan' hc'
    refine ⟨(hmem c).mpr hcL', fun heq ↦ hc02' (by rw [heq, hm02_eq]),
      fun heq ↦ hc13' (by rw [heq, hm13_eq]), fun τ hτ heq ↦ ?_⟩
    exact hcτ' (φ τ) (hQ ▸ (isThirdDiagMidpoint_map_iff φ Q τ).mpr hτ) (congrArg φ heq)
  · intro d hdL hd02 hd13 hdτ
    have hdL' : φ d ∈ L' := (hmem d).mp hdL
    have hd02' : φ d ≠ midpoint ℝ (Q' 0) (Q' 2) := fun heq ↦
      hd02 (φ.injective (heq.trans hm02_eq.symm))
    have hd13' : φ d ≠ midpoint ℝ (Q' 1) (Q' 3) := fun heq ↦
      hd13 (φ.injective (heq.trans hm13_eq.symm))
    have hdτ' : ∀ τ', IsThirdDiagMidpoint Q' τ' → φ d ≠ τ' := by
      intro τ' hτ' heq
      have hτ : IsThirdDiagMidpoint Q (φ.symm τ') := by
        rw [← isThirdDiagMidpoint_map_iff φ Q, hQ, AffineEquiv.apply_symm_apply]
        exact hτ'
      exact hdτ (φ.symm τ') hτ (φ.injective (by simpa using heq))
    obtain ⟨K', hEH', htan', hd'⟩ := hbwd' (φ d) hdL' hd02' hd13' hdτ'
    have him : φ '' (φ.symm '' K') = K' := by
      ext x
      simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
        fun hx ↦ ⟨φ.symm x, ⟨x, hx, rfl⟩, by simp⟩⟩
    refine ⟨φ.symm '' K', ?_, ?_, ?_⟩
    · exact hEH'.elim (fun hE ↦ Or.inl ((isEllipse_image_affineEquiv_iff φ.symm K').mpr hE))
        (fun hH ↦ Or.inr ((isHyperbola_image_affineEquiv_iff φ.symm K').mpr hH))
    · rw [← isTangentToQuad_map_iff φ Q (φ.symm '' K'), hQ, him]
      exact htan'
    · have := (isCenter_image_affineEquiv_iff φ.symm K' (φ d)).mpr hd'
      simpa using this

private lemma extSide_coordSwap_stdQuad (s : ℝ) :
    extSide ((stdQuad !₂[s, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) 0 =
      extSide (stdQuad !₂[(1 : ℝ), s]) 3 ∧
    extSide ((stdQuad !₂[s, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) 1 =
      extSide (stdQuad !₂[(1 : ℝ), s]) 2 ∧
    extSide ((stdQuad !₂[s, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) 2 =
      extSide (stdQuad !₂[(1 : ℝ), s]) 1 ∧
    extSide ((stdQuad !₂[s, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) 3 =
      extSide (stdQuad !₂[(1 : ℝ), s]) 0 := by
  have hv0 : ((stdQuad !₂[s, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) 0 = !₂[(0 : ℝ), 0] := by
    rw [Polygon.map_apply]; exact fin2_ext (by simp) (by simp)
  have hv1 : ((stdQuad !₂[s, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) 1 = !₂[(0 : ℝ), 1] := by
    rw [Polygon.map_apply]; exact fin2_ext (by simp) (by simp)
  have hv2 : ((stdQuad !₂[s, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) 2 = !₂[(1 : ℝ), s] := by
    rw [Polygon.map_apply]; exact fin2_ext (by simp) (by simp)
  have hv3 : ((stdQuad !₂[s, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) 3 = !₂[(1 : ℝ), 0] := by
    rw [Polygon.map_apply]; exact fin2_ext (by simp) (by simp)
  have hrot0 : finRotate 4 0 = 1 := by decide
  have hrot1 : finRotate 4 1 = 2 := by decide
  have hrot2 : finRotate 4 2 = 3 := by decide
  have hrot3 : finRotate 4 3 = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [extSide_def, extSide_def, hrot0, hrot3, hv0, hv1, stdQuad_three, stdQuad_zero,
      Set.pair_comm]
  · rw [extSide_def, extSide_def, hrot1, hrot2, hv1, hv2, stdQuad_two, stdQuad_three,
      Set.pair_comm]
  · rw [extSide_def, extSide_def, hrot2, hrot1, hv2, hv3, stdQuad_one, stdQuad_two, Set.pair_comm]
  · rw [extSide_def, extSide_def, hrot3, hrot0, hv3, hv0, stdQuad_zero, stdQuad_one, Set.pair_comm]

private lemma isTangentToQuad_coordSwap_stdQuad_iff (s : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsTangentToQuad ((stdQuad !₂[s, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) K ↔
      IsTangentToQuad (stdQuad !₂[(1 : ℝ), s]) K := by
  obtain ⟨h0, h1, h2, h3⟩ := extSide_coordSwap_stdQuad s
  rw [isTangentToQuad_iff, isTangentToQuad_iff]
  constructor
  · intro h i
    fin_cases i
    · exact h3 ▸ h 3
    · exact h2 ▸ h 2
    · exact h1 ▸ h 1
    · exact h0 ▸ h 0
  · intro h i
    fin_cases i
    · exact h0.symm ▸ h 3
    · exact h1.symm ▸ h 2
    · exact h2.symm ▸ h 1
    · exact h3.symm ▸ h 0

private lemma eq_of_isLine_of_mem_pair {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hL₁ : IsLine L₁) (hL₂ : IsLine L₂)
    (ha₁ : a ∈ L₁) (hb₁ : b ∈ L₁) (ha₂ : a ∈ L₂) (hb₂ : b ∈ L₂) :
    L₁ = L₂ := by
  have heq : ∀ L : Set (EuclideanSpace ℝ (Fin 2)), IsLine L → a ∈ L → b ∈ L →
      L = (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    intro L hL ha hb
    obtain ⟨S, hdim, rfl⟩ := isLine_iff.mp hL
    have hle : affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) ≤ S :=
      affineSpan_le.mpr (Set.pair_subset ha hb)
    have hdir_le : (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).direction ≤
        S.direction := AffineSubspace.direction_le hle
    have hdir_dim : Module.finrank ℝ
        (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub]
      exact finrank_span_singleton (sub_ne_zero.mpr hab.symm)
    have hdir_eq : (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).direction =
        S.direction := Submodule.eq_of_le_of_finrank_eq hdir_le (hdir_dim.trans hdim.symm)
    have hSeq : S = affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have ha' : a ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) :=
        subset_affineSpan ℝ _ (by simp)
      rw [← AffineSubspace.mk'_eq ha, ← AffineSubspace.mk'_eq ha', hdir_eq]
    exact congrArg SetLike.coe hSeq
  exact (heq L₁ hL₁ ha₁ hb₁).trans (heq L₂ hL₂ ha₂ hb₂).symm

/-! ### Existence and Uniqueness of Hidden Vertices and Third Diagonal Midpoint -/

/-- For a non-trapezoid quadrilateral with no three collinear vertices, the first hidden vertex
(intersection of extended sides $0$ and $2$) exists and is unique. -/
theorem existsUnique_isHiddenVertex02 {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hnt : ¬ IsTrapezoid Q) (hnc : NoThreeCollinear Q) :
    ∃! p, IsHiddenVertex02 Q p := by
  obtain ⟨φ, q, hQ⟩ := exists_affineEquiv_stdQuad hnc
  have hnc' : NoThreeCollinear (stdQuad q) := hQ ▸ (noThreeCollinear_map_iff φ Q).mpr hnc
  have hnt' : ¬ IsTrapezoid (stdQuad q) := hQ ▸ mt (isTrapezoid_map_iff φ Q).mp hnt
  refine ⟨φ.symm !₂[q 0 / (1 - q 1), 0], ?_, ?_⟩
  · dsimp only
    rw [← isHiddenVertex02_map_iff φ Q, hQ, AffineEquiv.apply_symm_apply,
      isHiddenVertex02_stdQuad_iff hnc' hnt']
  · intro x hx
    rw [← isHiddenVertex02_map_iff φ Q, hQ, isHiddenVertex02_stdQuad_iff hnc' hnt'] at hx
    exact φ.injective (by simpa using hx)

/-- For a non-trapezoid quadrilateral with no three collinear vertices, the second hidden vertex
(intersection of extended sides $1$ and $3$) exists and is unique. -/
theorem existsUnique_isHiddenVertex13 {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hnt : ¬ IsTrapezoid Q) (hnc : NoThreeCollinear Q) :
    ∃! q, IsHiddenVertex13 Q q := by
  obtain ⟨φ, p, hQ⟩ := exists_affineEquiv_stdQuad hnc
  have hnc' : NoThreeCollinear (stdQuad p) := hQ ▸ (noThreeCollinear_map_iff φ Q).mpr hnc
  have hnt' : ¬ IsTrapezoid (stdQuad p) := hQ ▸ mt (isTrapezoid_map_iff φ Q).mp hnt
  refine ⟨φ.symm !₂[0, p 1 / (1 - p 0)], ?_, ?_⟩
  · dsimp only
    rw [← isHiddenVertex13_map_iff φ Q, hQ, AffineEquiv.apply_symm_apply,
      isHiddenVertex13_stdQuad_iff hnc' hnt']
  · intro x hx
    rw [← isHiddenVertex13_map_iff φ Q, hQ, isHiddenVertex13_stdQuad_iff hnc' hnt'] at hx
    exact φ.injective (by simpa using hx)

/-- For a non-trapezoid quadrilateral with no three collinear vertices, the third diagonal midpoint
exists and is unique. -/
theorem existsUnique_isThirdDiagMidpoint {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hnt : ¬ IsTrapezoid Q) (hnc : NoThreeCollinear Q) :
    ∃! τ, IsThirdDiagMidpoint Q τ := by
  obtain ⟨φ, p, hQ⟩ := exists_affineEquiv_stdQuad hnc
  have hnc' : NoThreeCollinear (stdQuad p) := hQ ▸ (noThreeCollinear_map_iff φ Q).mpr hnc
  have hnt' : ¬ IsTrapezoid (stdQuad p) := hQ ▸ mt (isTrapezoid_map_iff φ Q).mp hnt
  refine ⟨φ.symm !₂[(1 / 2 : ℝ) * (p 0 / (1 - p 1)), (1 / 2 : ℝ) * (p 1 / (1 - p 0))], ?_, ?_⟩
  · dsimp only
    rw [← isThirdDiagMidpoint_map_iff φ Q, hQ, AffineEquiv.apply_symm_apply,
      isThirdDiagMidpoint_stdQuad_iff hnc' hnt']
  · intro x hx
    rw [← isThirdDiagMidpoint_map_iff φ Q, hQ, isThirdDiagMidpoint_stdQuad_iff hnc' hnt'] at hx
    exact φ.injective (by simpa using hx)

/-! ### Theorem 4.3 (`thm:theorem 1`) and Uniqueness of the Newton Line -/

/-- **Theorem 4.3** (`thm:theorem 1`, *The locus of the center of a tangent conic is the Newton
line*): for any non-parallelogram quadrilateral $Q$ with no three collinear vertices, there exists
a line $L$ containing the two diagonal midpoints of $Q$ (and the third diagonal midpoint when $Q$
is not a trapezoid) such that the centers of ellipses and hyperbolas tangent to all four extended
sides of $Q$ are precisely the points of $L$ other than those diagonal midpoints. -/
theorem theorem_1 {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hnp : ¬ IsParallelogram Q) (hnc : NoThreeCollinear Q) :
    ∃ L : Set (EuclideanSpace ℝ (Fin 2)),
      IsLine L ∧
      (midpoint ℝ (Q 0) (Q 2) ∈ L ∧ midpoint ℝ (Q 1) (Q 3) ∈ L ∧
        (¬ IsTrapezoid Q → ∃ τ, IsThirdDiagMidpoint Q τ ∧ τ ∈ L) ∧
        ∀ τ, IsThirdDiagMidpoint Q τ → τ ∈ L) ∧
      (∀ K c, (IsEllipse K ∨ IsHyperbola K) → IsTangentToQuad Q K → IsCenter K c →
        c ∈ L ∧ c ≠ midpoint ℝ (Q 0) (Q 2) ∧ c ≠ midpoint ℝ (Q 1) (Q 3) ∧
          ∀ τ, IsThirdDiagMidpoint Q τ → c ≠ τ) ∧
      (∀ d ∈ L, d ≠ midpoint ℝ (Q 0) (Q 2) → d ≠ midpoint ℝ (Q 1) (Q 3) →
        (∀ τ, IsThirdDiagMidpoint Q τ → d ≠ τ) →
        ∃ K, (IsEllipse K ∨ IsHyperbola K) ∧ IsTangentToQuad Q K ∧ IsCenter K d) := by
  obtain ⟨φ, p, hQ⟩ := exists_affineEquiv_stdQuad hnc
  have hnc' : NoThreeCollinear (stdQuad p) := hQ ▸ (noThreeCollinear_map_iff φ Q).mpr hnc
  have hnp' : ¬ IsParallelogram (stdQuad p) := hQ ▸ mt (isParallelogram_map_iff φ Q).mp hnp
  refine theorem_1_pullback φ hQ ?_
  by_cases htrap : IsTrapezoid (stdQuad p)
  · obtain ⟨hp0, hp1, -⟩ := (noThreeCollinear_stdQuad_iff p).mp hnc'
    have hpor : p 0 = 1 ∨ p 1 = 1 := (isTrapezoid_stdQuad_iff hnc').mp htrap
    have hnotboth : ¬ (p 0 = 1 ∧ p 1 = 1) := mt (isParallelogram_stdQuad_iff hnc').mpr hnp'
    rcases hpor with hp0_1 | hp1_1
    · have hp1_ne1 : p 1 ≠ 1 := fun h ↦ hnotboth ⟨hp0_1, h⟩
      have hpeq : p = !₂[(1 : ℝ), p 1] := fin2_ext (by simp [hp0_1]) (by simp)
      rw [hpeq]
      have htrap1 : IsTrapezoid (stdQuad !₂[(1 : ℝ), p 1]) := hpeq ▸ htrap
      obtain ⟨hLline, ⟨hμL, hνL, hμm, hνm⟩, hfwd, hbwd⟩ :=
        theorem_1_trapezoid_but_not_parallelogram hp1 hp1_ne1
      refine ⟨{x | x 0 = 1 / 2}, hLline, ?_, ?_, ?_⟩
      · refine ⟨hνm ▸ hνL, hμm ▸ hμL, fun hnt ↦ absurd htrap1 hnt,
          fun τ hτ ↦ (not_isThirdDiagMidpoint_of_isTrapezoid htrap1 τ hτ).elim⟩
      · intro K c hEH htan hc
        obtain ⟨hcL, hcμ, hcν⟩ := hfwd K c hEH htan hc
        exact ⟨hcL, hνm ▸ hcν, hμm ▸ hcμ,
          fun τ hτ ↦ (not_isThirdDiagMidpoint_of_isTrapezoid htrap1 τ hτ).elim⟩
      · intro d hdL hd02 hd13 _
        exact hbwd d hdL (hμm.symm ▸ hd13) (hνm.symm ▸ hd02)
    · have hp0_ne1 : p 0 ≠ 1 := fun h ↦ hnotboth ⟨h, hp1_1⟩
      have hpeq : p = !₂[p 0, (1 : ℝ)] := fin2_ext (by simp) (by simp [hp1_1])
      rw [hpeq]
      have htrap1 : IsTrapezoid (stdQuad !₂[p 0, (1 : ℝ)]) := hpeq ▸ htrap
      refine theorem_1_pullback coordSwapEquiv rfl ?_
      have htrap2 : IsTrapezoid ((stdQuad !₂[p 0, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) :=
        (isTrapezoid_map_iff coordSwapEquiv _).mpr htrap1
      obtain ⟨hLline, ⟨hμL, hνL, hμm, hνm⟩, hfwd, hbwd⟩ :=
        theorem_1_trapezoid_but_not_parallelogram hp0 hp0_ne1
      have hm02_eq : midpoint ℝ
          (((stdQuad !₂[p 0, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) 0)
          (((stdQuad !₂[p 0, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) 2) =
          midpoint ℝ (stdQuad !₂[(1 : ℝ), p 0] 0) (stdQuad !₂[(1 : ℝ), p 0] 2) := by
        congr 1 <;> (rw [Polygon.map_apply]; exact fin2_ext (by simp) (by simp))
      have hm13_eq : midpoint ℝ
          (((stdQuad !₂[p 0, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) 1)
          (((stdQuad !₂[p 0, (1 : ℝ)]).map coordSwapEquiv.toAffineMap) 3) =
          midpoint ℝ (stdQuad !₂[(1 : ℝ), p 0] 1) (stdQuad !₂[(1 : ℝ), p 0] 3) := by
        rw [midpoint_comm]
        congr 1 <;> (rw [Polygon.map_apply]; exact fin2_ext (by simp) (by simp))
      refine ⟨{x | x 0 = 1 / 2}, hLline, ?_, ?_, ?_⟩
      · refine ⟨hm02_eq.symm ▸ hνm ▸ hνL, hm13_eq.symm ▸ hμm ▸ hμL,
          fun hnt ↦ absurd htrap2 hnt,
          fun τ hτ ↦ (not_isThirdDiagMidpoint_of_isTrapezoid htrap2 τ hτ).elim⟩
      · intro K c hEH htan hc
        have htan' : IsTangentToQuad (stdQuad !₂[(1 : ℝ), p 0]) K :=
          (isTangentToQuad_coordSwap_stdQuad_iff (p 0) K).mp htan
        obtain ⟨hcL, hcμ, hcν⟩ := hfwd K c hEH htan' hc
        exact ⟨hcL, hm02_eq.symm ▸ hνm ▸ hcν, hm13_eq.symm ▸ hμm ▸ hcμ,
          fun τ hτ ↦ (not_isThirdDiagMidpoint_of_isTrapezoid htrap2 τ hτ).elim⟩
      · intro d hdL hd02 hd13 _
        obtain ⟨K, hEH, htan', hcd⟩ :=
          hbwd d hdL (hμm.symm ▸ hm13_eq ▸ hd13) (hνm.symm ▸ hm02_eq ▸ hd02)
        exact ⟨K, hEH, (isTangentToQuad_coordSwap_stdQuad_iff (p 0) K).mpr htan', hcd⟩
  · obtain ⟨L, hLline, ⟨hμL, hνL, hτL, hμm, hνm, hτm⟩, hfwd, hbwd⟩ :=
      theorem_1_square htrap hnc'
    have hτ_uniq : ∀ τ', IsThirdDiagMidpoint (stdQuad p) τ' →
        τ' = !₂[p 0 / (2 * (1 - p 1)), p 1 / (2 * (1 - p 0))] := by
      intro τ' hτ'
      have h1 := (isThirdDiagMidpoint_stdQuad_iff hnc' htrap τ').mp hτ'
      have h2 := (isThirdDiagMidpoint_stdQuad_iff hnc' htrap _).mp hτm
      exact h1.trans h2.symm
    refine ⟨L, hLline, ?_, ?_, ?_⟩
    · refine ⟨hνm ▸ hνL, hμm ▸ hμL,
        fun _ ↦ ⟨!₂[p 0 / (2 * (1 - p 1)), p 1 / (2 * (1 - p 0))], hτm, hτL⟩,
        fun τ' hτ' ↦ (hτ_uniq τ' hτ').symm ▸ hτL⟩
    · intro K c hEH htan hc
      obtain ⟨hcL, hcμ, hcν, hcτ⟩ := hfwd K c hEH htan hc
      exact ⟨hcL, hνm ▸ hcν, hμm ▸ hcμ, fun τ' hτ' ↦ (hτ_uniq τ' hτ').symm ▸ hcτ⟩
    · intro d hdL hd02 hd13 hdτ
      exact hbwd d hdL (hμm.symm ▸ hd13) (hνm.symm ▸ hd02) (hdτ _ hτm)

/-- Uniqueness of the Newton line in Theorem 4.3: for any non-parallelogram quadrilateral with no
three collinear vertices, the two diagonal midpoints are distinct and hence uniquely determine the
line passing through them. -/
theorem theorem_1_unique_line {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hnp : ¬ IsParallelogram Q) (hnc : NoThreeCollinear Q)
    {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hL₁ : IsLine L₁) (hL₂ : IsLine L₂)
    (h02₁ : midpoint ℝ (Q 0) (Q 2) ∈ L₁) (h13₁ : midpoint ℝ (Q 1) (Q 3) ∈ L₁)
    (h02₂ : midpoint ℝ (Q 0) (Q 2) ∈ L₂) (h13₂ : midpoint ℝ (Q 1) (Q 3) ∈ L₂) :
    L₁ = L₂ := by
  have hne : midpoint ℝ (Q 0) (Q 2) ≠ midpoint ℝ (Q 1) (Q 3) := by
    intro heq
    obtain ⟨φ, p, hQ⟩ := exists_affineEquiv_stdQuad hnc
    have hnc' : NoThreeCollinear (stdQuad p) := hQ ▸ (noThreeCollinear_map_iff φ Q).mpr hnc
    have hnp' : ¬ IsParallelogram (stdQuad p) := hQ ▸ mt (isParallelogram_map_iff φ Q).mp hnp
    have hmid_eq : midpoint ℝ (stdQuad p 0) (stdQuad p 2) =
        midpoint ℝ (stdQuad p 1) (stdQuad p 3) := by
      have h0 : φ (Q 0) = stdQuad p 0 := by rw [← hQ, Polygon.map_apply]; rfl
      have h1 : φ (Q 1) = stdQuad p 1 := by rw [← hQ, Polygon.map_apply]; rfl
      have h2 : φ (Q 2) = stdQuad p 2 := by rw [← hQ, Polygon.map_apply]; rfl
      have h3 : φ (Q 3) = stdQuad p 3 := by rw [← hQ, Polygon.map_apply]; rfl
      rw [← h0, ← h1, ← h2, ← h3, ← midpoint_image_affineEquiv, ← midpoint_image_affineEquiv, heq]
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmid_eq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hmid_eq
    simp only [stdQuad_zero, stdQuad_one, stdQuad_two, stdQuad_three, midpoint_eq_smul_add,
      invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    exact hnp' ((isParallelogram_stdQuad_iff hnc').mpr ⟨by linarith, by linarith⟩)
  exact eq_of_isLine_of_mem_pair hne hL₁ hL₂ h02₁ h13₁ h02₂ h13₂

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for the non-trapezoid case of Theorems 3.1 and 4.3:
`stdQuad !₂[2, 2]` is neither a trapezoid nor a parallelogram and has no three collinear vertices.
-/
theorem theorem_1_nonvacuous_nonTrapezoid :
    ∃ Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      ¬ IsTrapezoid Q ∧ ¬ IsParallelogram Q ∧ NoThreeCollinear Q := by
  refine ⟨stdQuad !₂[(2 : ℝ), 2], ?_⟩
  have hnc : NoThreeCollinear (stdQuad !₂[(2 : ℝ), 2]) := by
    rw [noThreeCollinear_stdQuad_iff]
    norm_num
  refine ⟨?_, ?_, hnc⟩
  · rw [isTrapezoid_stdQuad_iff hnc]
    norm_num
  · rw [isParallelogram_stdQuad_iff hnc]
    norm_num

/-- Non-vacuity witness for the trapezoid (non-parallelogram) case of Theorems 3.2 and 4.3:
`stdQuad !₂[1, 2]` is a trapezoid, is not a parallelogram, and has no three collinear vertices. -/
theorem theorem_1_nonvacuous_trapezoid :
    ∃ Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      IsTrapezoid Q ∧ ¬ IsParallelogram Q ∧ NoThreeCollinear Q := by
  refine ⟨stdQuad !₂[(1 : ℝ), 2], ?_⟩
  have hnc : NoThreeCollinear (stdQuad !₂[(1 : ℝ), 2]) := by
    rw [noThreeCollinear_stdQuad_iff]
    norm_num
  refine ⟨?_, ?_, hnc⟩
  · rw [isTrapezoid_stdQuad_iff hnc]
    left
    simp
  · rw [isParallelogram_stdQuad_iff hnc]
    norm_num

end Papers.arxiv_2211_09764
