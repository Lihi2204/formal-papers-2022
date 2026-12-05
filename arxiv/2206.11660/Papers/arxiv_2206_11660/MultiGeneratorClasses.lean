module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Aguilera, C. Cabrelli, D. Carbajal, V.
   Paternostro, "Frames by orbits of two operators that commute", arXiv:2206.11660,
   https://arxiv.org/abs/2206.11660, DOI: https://doi.org/10.1016/j.acha.2023.04.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11660.ScalarBasicRigidity
public import Papers.arxiv_2206_11660.SingleGeneratorOrbits

/-!
# Multi-Generator Frame Equivalence Classes and Infinite Similarity Quotients

Formalizes the generator sets $\mathcal{V}_I$, the similarity equivalence relation $\sim$,
uniqueness of the equivalence class when $|I| = 1$ (`main.tex:679–686`), and Remark 4.4 parts
(a) and (b) (`\label{rem:final-remark}`, `main.tex:1017–1030`) showing that
infinitely many similarity equivalence classes exist whenever $|I| \ge 2$, from Aguilera, Cabrelli,
Carbajal, and Paternostro, *Frames by orbits of two operators that commute* (`arXiv:2206.11660`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11660.unilateralFrameTupleSet`,
  `Papers.arxiv_2206_11660.bilateralFrameTupleSet`,
  `Papers.arxiv_2206_11660.tupleSimSetoid`,
  `Papers.arxiv_2206_11660.unilateralFrameClassSetoid`,
  `Papers.arxiv_2206_11660.bilateralFrameClassSetoid`: frame-generator tuple sets $\mathcal{V}_I$
  and similarity equivalence relations (`\label{eq:V_n}`, `main.tex:679–686`).
* `Papers.arxiv_2206_11660.subsingleton_quotient_unilateralFrameClassSetoid`,
  `Papers.arxiv_2206_11660.subsingleton_quotient_bilateralFrameClassSetoid`: uniqueness of the
  similarity equivalence class when $|I| = 1$ (`main.tex:684–686`).
* `Papers.arxiv_2206_11660.isUnilateralFrame_snoc_linearComb`,
  `Papers.arxiv_2206_11660.isBilateralFrame_snoc_linearComb`,
  `Papers.arxiv_2206_11660.isUnilateralFrame_pair_smul`,
  `Papers.arxiv_2206_11660.isBilateralFrame_pair_smul`,
  `Papers.arxiv_2206_11660.not_areSimilar_snoc_linearComb`,
  `Papers.arxiv_2206_11660.not_areSimilar_snoc_add_sub`,
  `Papers.arxiv_2206_11660.not_areSimilar_pair_smul`,
  `Papers.arxiv_2206_11660.infinite_quotient_unilateralFrameClassSetoid_finTwo`,
  `Papers.arxiv_2206_11660.infinite_quotient_bilateralFrameClassSetoid_finTwo`,
  `Papers.arxiv_2206_11660.infinite_quotient_unilateralFrameClassSetoid_snoc`,
  `Papers.arxiv_2206_11660.infinite_quotient_bilateralFrameClassSetoid_snoc`:
  multi-generator counterexamples and infinitely many similarity classes.

## Source correspondence

* `main.tex` (`arXiv:2206.11660`):
  * `\label{eq:V_n}` & equivalence relation (L679–686): `unilateralFrameTupleSet`,
    `bilateralFrameTupleSet`, `tupleSimSetoid`, `unilateralFrameClassSetoid`,
    `bilateralFrameClassSetoid`, `subsingleton_quotient_unilateralFrameClassSetoid`,
    `subsingleton_quotient_bilateralFrameClassSetoid`.
  * `\label{rem:final-remark}` (a) `\label{ex:more-classes}` & (b) (L1017–1030):
    `isUnilateralFrame_snoc_linearComb`, `isBilateralFrame_snoc_linearComb`,
    `isUnilateralFrame_pair_smul`, `isBilateralFrame_pair_smul`,
    `not_areSimilar_snoc_linearComb`, `not_areSimilar_snoc_add_sub`,
    `not_areSimilar_pair_smul`, `infinite_quotient_unilateralFrameClassSetoid_finTwo`,
    `infinite_quotient_bilateralFrameClassSetoid_finTwo`,
    `infinite_quotient_unilateralFrameClassSetoid_snoc`,
    `infinite_quotient_bilateralFrameClassSetoid_snoc`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11660

open InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

/-! ### 1. Frame-Tuple Sets, Equivalence Classes, and Uniqueness for `Fin 1` -/

section FrameClassSetoids

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The set $\mathcal{V}_I$ of $I$-indexed generator tuples $\{v_i\}_{i \in I}$ forming a
unilateral frame-tuple for $(T, L)$ (`\label{eq:V_n}`, `main.tex:679–681`). -/
def unilateralFrameTupleSet (I : Type*) (T : H →L[ℂ] H) (hT : IsUnit T)
    (L : H →L[ℂ] H) : Set (I → H) :=
  { v : I → H | IsUnilateralFrame T hT L v }

theorem unilateralFrameTupleSet_def (I : Type*) (T : H →L[ℂ] H) (hT : IsUnit T)
    (L : H →L[ℂ] H) :
    unilateralFrameTupleSet I T hT L = { v : I → H | IsUnilateralFrame T hT L v } := by
  rfl

@[simp, grind =]
theorem mem_unilateralFrameTupleSet_iff {I : Type*} {T : H →L[ℂ] H} {hT : IsUnit T}
    {L : H →L[ℂ] H} {v : I → H} :
    v ∈ unilateralFrameTupleSet I T hT L ↔ IsUnilateralFrame T hT L v :=
  Iff.rfl

/-- The set $\mathcal{V}_I$ of $I$-indexed generator tuples $\{v_i\}_{i \in I}$ forming a
bilateral frame-tuple for $(T, L)$ (`\label{eq:V_n}`, `main.tex:679–681`). -/
def bilateralFrameTupleSet (I : Type*) (T : H →L[ℂ] H) (hT : IsUnit T)
    (L : H →L[ℂ] H) (hL : IsUnit L) : Set (I → H) :=
  { v : I → H | IsBilateralFrame T hT L hL v }

theorem bilateralFrameTupleSet_def (I : Type*) (T : H →L[ℂ] H) (hT : IsUnit T)
    (L : H →L[ℂ] H) (hL : IsUnit L) :
    bilateralFrameTupleSet I T hT L hL = { v : I → H | IsBilateralFrame T hT L hL v } := by
  rfl

@[simp, grind =]
theorem mem_bilateralFrameTupleSet_iff {I : Type*} {T : H →L[ℂ] H} {hT : IsUnit T}
    {L : H →L[ℂ] H} {hL : IsUnit L} {v : I → H} :
    v ∈ bilateralFrameTupleSet I T hT L hL ↔ IsBilateralFrame T hT L hL v :=
  Iff.rfl

/-- The similarity equivalence relation on $I$-indexed generator tuples for fixed $(T, L)$
(`main.tex:682`). -/
def tupleSimSetoid (I : Type*) (T L : H →L[ℂ] H) : Setoid (I → H) where
  r v w := AreSimilar T L v T L w
  iseqv := ⟨AreSimilar.refl T L, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem tupleSimSetoid_rel_iff {I : Type*} {T L : H →L[ℂ] H} {v w : I → H} :
    @Setoid.r _ (tupleSimSetoid I T L) v w ↔ AreSimilar T L v T L w :=
  Iff.rfl

/-- Similarity equivalence relation restricted to unilateral frame-tuples
$\mathcal{V}_I$ (`main.tex:682`). -/
def unilateralFrameClassSetoid (I : Type*) (T : H →L[ℂ] H) (hT : IsUnit T)
    (L : H →L[ℂ] H) : Setoid (unilateralFrameTupleSet I T hT L) where
  r v w := AreSimilar T L v.1 T L w.1
  iseqv := ⟨fun v ↦ AreSimilar.refl T L v.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem unilateralFrameClassSetoid_rel_iff {I : Type*} {T : H →L[ℂ] H} {hT : IsUnit T}
    {L : H →L[ℂ] H} {v w : unilateralFrameTupleSet I T hT L} :
    @Setoid.r _ (unilateralFrameClassSetoid I T hT L) v w ↔ AreSimilar T L v.1 T L w.1 :=
  Iff.rfl

/-- Similarity equivalence relation restricted to bilateral frame-tuples
$\mathcal{V}_I$ (`main.tex:682`). -/
def bilateralFrameClassSetoid (I : Type*) (T : H →L[ℂ] H) (hT : IsUnit T)
    (L : H →L[ℂ] H) (hL : IsUnit L) : Setoid (bilateralFrameTupleSet I T hT L hL) where
  r v w := AreSimilar T L v.1 T L w.1
  iseqv := ⟨fun v ↦ AreSimilar.refl T L v.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem bilateralFrameClassSetoid_rel_iff {I : Type*} {T : H →L[ℂ] H} {hT : IsUnit T}
    {L : H →L[ℂ] H} {hL : IsUnit L} {v w : bilateralFrameTupleSet I T hT L hL} :
    @Setoid.r _ (bilateralFrameClassSetoid I T hT L hL) v w ↔ AreSimilar T L v.1 T L w.1 :=
  Iff.rfl

/-- For $|I| = 1$ and $T L = L T$, there is at most one similarity equivalence class in
$\mathcal{V}_1$ for unilateral frame-tuples (`main.tex:684–686`). -/
theorem subsingleton_quotient_unilateralFrameClassSetoid [CompleteSpace H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} (hComm : Commute T L) :
    Subsingleton (Quotient (unilateralFrameClassSetoid (Fin 1) T hT L)) := by
  refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun v w ↦ Quotient.sound ?_⟩
  have hv_eq : v.1 = fun _ : Fin 1 ↦ v.1 0 := funext fun i ↦ congrArg v.1 (Fin.eq_zero i)
  have hw_eq : w.1 = fun _ : Fin 1 ↦ w.1 0 := funext fun i ↦ congrArg w.1 (Fin.eq_zero i)
  have hv0 : v.1 0 ∈ unilateralFrameSet T hT L := by
    rw [mem_unilateralFrameSet_iff, ← hv_eq]
    exact v.2
  have hw0 : w.1 0 ∈ unilateralFrameSet T hT L := by
    rw [mem_unilateralFrameSet_iff, ← hw_eq]
    exact w.2
  change AreSimilar T L v.1 T L w.1
  rw [hv_eq, hw_eq]
  exact (mem_unilateralFrameSet_iff_areSimilar hComm hw0).mp hv0

/-- For $|I| = 1$ and $T L = L T$, there is at most one similarity equivalence class in
$\mathcal{V}_1$ for bilateral frame-tuples (`main.tex:684–686`). -/
theorem subsingleton_quotient_bilateralFrameClassSetoid [CompleteSpace H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L} (hComm : Commute T L) :
    Subsingleton (Quotient (bilateralFrameClassSetoid (Fin 1) T hT L hL)) := by
  refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun v w ↦ Quotient.sound ?_⟩
  have hv_eq : v.1 = fun _ : Fin 1 ↦ v.1 0 := funext fun i ↦ congrArg v.1 (Fin.eq_zero i)
  have hw_eq : w.1 = fun _ : Fin 1 ↦ w.1 0 := funext fun i ↦ congrArg w.1 (Fin.eq_zero i)
  have hv0 : v.1 0 ∈ bilateralFrameSet T hT L hL := by
    rw [mem_bilateralFrameSet_iff, ← hv_eq]
    exact v.2
  have hw0 : w.1 0 ∈ bilateralFrameSet T hT L hL := by
    rw [mem_bilateralFrameSet_iff, ← hw_eq]
    exact w.2
  change AreSimilar T L v.1 T L w.1
  rw [hv_eq, hw_eq]
  exact (mem_bilateralFrameSet_iff_areSimilar hComm hw0).mp hv0

end FrameClassSetoids

/-! ### 2. Multi-Generator Frame Preservation and Infinitely Many Equivalence Classes -/

section FramePreservation

private def prodSnocEquiv (P : Type*) (n : ℕ) : (P × Fin n) ⊕ P ≃ P × Fin (n + 1) where
  toFun s := match s with
    | Sum.inl q => (q.1, q.2.castSucc)
    | Sum.inr p => (p, Fin.last n)
  invFun q := Fin.lastCases (Sum.inr q.1) (fun i ↦ Sum.inl (q.1, i)) q.2
  left_inv s := by
    rcases s with ⟨p, i⟩ | p <;> simp
  right_inv q := by
    rcases q with ⟨p, r⟩
    induction r using Fin.lastCases with
    | last => simp
    | cast i => simp

private lemma isHilbertFrame_prod_snoc_linearComb
    {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : P → (H →L[ℂ] H)) {n : ℕ} {v : Fin n → H} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (fun q : P × Fin n ↦ M q.1 (v q.2)) A B)
    (i₀ i₁ : Fin n) (a b : ℂ) :
    IsHilbertFrame ℂ
      (fun q : P × Fin (n + 1) ↦ M q.1 (Fin.snoc (α := fun _ ↦ H) v (a • v i₀ + b • v i₁) q.2))
      A ((1 + 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) * B) := by
  rw [isHilbertFrame_iff] at hf ⊢
  rcases hf with ⟨hA, hAB, hf⟩
  have hB0 : 0 ≤ B := hA.le.trans hAB
  refine ⟨hA, le_trans hAB ?_, fun x ↦ ?_⟩
  · nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  · obtain ⟨hs, hlow, hup⟩ := hf x
    let e := prodSnocEquiv P n
    let g : P × Fin (n + 1) → ℝ :=
      fun q ↦ ‖⟪M q.1 (Fin.snoc (α := fun _ ↦ H) v (a • v i₀ + b • v i₁) q.2), x⟫_ℂ‖ ^ 2
    let g₀ : P × Fin n → ℝ := fun q ↦ ‖⟪M q.1 (v q.2), x⟫_ℂ‖ ^ 2
    let g₁ : P → ℝ := fun p ↦ ‖⟪M p (a • v i₀ + b • v i₁), x⟫_ℂ‖ ^ 2
    have hcomp_inl : ∀ q : P × Fin n, g (e (Sum.inl q)) = g₀ q := fun ⟨p, i⟩ ↦ by
      simp [g, g₀, e, prodSnocEquiv, Fin.snoc_castSucc]
    have hcomp_inr : ∀ p : P, g (e (Sum.inr p)) = g₁ p := fun p ↦ by
      simp [g, g₁, e, prodSnocEquiv, Fin.snoc_last]
    have hinj₀ : Function.Injective (fun p : P ↦ (p, i₀)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hinj₁ : Function.Injective (fun p : P ↦ (p, i₁)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hs₀ : Summable (fun p : P ↦ g₀ (p, i₀)) := hs.comp_injective hinj₀
    have hs₁ : Summable (fun p : P ↦ g₀ (p, i₁)) := hs.comp_injective hinj₁
    have hle_pt : ∀ p : P, g₁ p ≤ 2 * (‖a‖ ^ 2 * g₀ (p, i₀) + ‖b‖ ^ 2 * g₀ (p, i₁)) := fun p ↦ by
      have hin : ⟪M p (a • v i₀ + b • v i₁), x⟫_ℂ =
          starRingEnd ℂ a * ⟪M p (v i₀), x⟫_ℂ + starRingEnd ℂ b * ⟪M p (v i₁), x⟫_ℂ := by
        rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left]
      have hnorm : ‖⟪M p (a • v i₀ + b • v i₁), x⟫_ℂ‖ ≤
          ‖a‖ * ‖⟪M p (v i₀), x⟫_ℂ‖ + ‖b‖ * ‖⟪M p (v i₁), x⟫_ℂ‖ := by
        rw [hin]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_conj]
        · rw [norm_mul, Complex.norm_conj]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h2 : (‖a‖ * ‖⟪M p (v i₀), x⟫_ℂ‖ + ‖b‖ * ‖⟪M p (v i₁), x⟫_ℂ‖) ^ 2 ≤
          2 * (‖a‖ ^ 2 * g₀ (p, i₀) + ‖b‖ ^ 2 * g₀ (p, i₁)) := by
        dsimp only [g₀]
        nlinarith [sq_nonneg (‖a‖ * ‖⟪M p (v i₀), x⟫_ℂ‖ - ‖b‖ * ‖⟪M p (v i₁), x⟫_ℂ‖)]
      exact hsq.trans h2
    have hsum_bound : Summable (fun p : P ↦ 2 * (‖a‖ ^ 2 * g₀ (p, i₀) + ‖b‖ ^ 2 * g₀ (p, i₁))) :=
      ((hs₀.mul_left (‖a‖ ^ 2)).add (hs₁.mul_left (‖b‖ ^ 2))).mul_left 2
    have hs_g₁ : Summable g₁ := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_pt hsum_bound
    have hcomp_inl' : (g ∘ e) ∘ Sum.inl = g₀ := funext hcomp_inl
    have hcomp_inr' : (g ∘ e) ∘ Sum.inr = g₁ := funext hcomp_inr
    have hsL : Summable ((g ∘ e) ∘ Sum.inl) := hcomp_inl'.symm ▸ hs
    have hsR : Summable ((g ∘ e) ∘ Sum.inr) := hcomp_inr'.symm ▸ hs_g₁
    have hs_elim : Summable (g ∘ e) := Summable.sum (g ∘ e) hsL hsR
    have hs_g : Summable g := (Equiv.summable_iff e).mp hs_elim
    have htsum_eq : (∑' q : P × Fin (n + 1), g q) = (∑' q : P × Fin n, g₀ q) + ∑' p : P, g₁ p := by
      rw [← Equiv.tsum_eq e g]
      change (∑' c : (P × Fin n) ⊕ P, (g ∘ e) c) = _
      rw [hsL.tsum_sum hsR]
      congr 1
      · exact tsum_congr hcomp_inl
      · exact tsum_congr hcomp_inr
    have hle_sum₀ : (∑' p : P, g₀ (p, i₀)) ≤ ∑' q : P × Fin n, g₀ q :=
      Summable.tsum_le_tsum_of_inj (fun p ↦ (p, i₀)) hinj₀ (fun _ _ ↦ sq_nonneg _)
        (fun _ ↦ le_rfl) hs₀ hs
    have hle_sum₁ : (∑' p : P, g₀ (p, i₁)) ≤ ∑' q : P × Fin n, g₀ q :=
      Summable.tsum_le_tsum_of_inj (fun p ↦ (p, i₁)) hinj₁ (fun _ _ ↦ sq_nonneg _)
        (fun _ ↦ le_rfl) hs₁ hs
    have hg₁_le : (∑' p : P, g₁ p) ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * (B * ‖x‖ ^ 2) := by
      calc ∑' p : P, g₁ p
          ≤ ∑' p : P, 2 * (‖a‖ ^ 2 * g₀ (p, i₀) + ‖b‖ ^ 2 * g₀ (p, i₁)) :=
            hs_g₁.tsum_le_tsum hle_pt hsum_bound
        _ = 2 * (‖a‖ ^ 2 * (∑' p : P, g₀ (p, i₀)) + ‖b‖ ^ 2 * (∑' p : P, g₀ (p, i₁))) := by
            rw [tsum_mul_left, Summable.tsum_add (hs₀.mul_left _) (hs₁.mul_left _),
              tsum_mul_left, tsum_mul_left]
        _ ≤ 2 * (‖a‖ ^ 2 * (B * ‖x‖ ^ 2) + ‖b‖ ^ 2 * (B * ‖x‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two
            · exact mul_le_mul_of_nonneg_left (hle_sum₀.trans hup) (sq_nonneg _)
            · exact mul_le_mul_of_nonneg_left (hle_sum₁.trans hup) (sq_nonneg _)
        _ = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * (B * ‖x‖ ^ 2) := by ring
    refine ⟨hs_g, ?_, ?_⟩
    · rw [htsum_eq]
      exact hlow.trans (le_add_of_nonneg_right (tsum_nonneg fun _ ↦ sq_nonneg _))
    · rw [htsum_eq]
      calc (∑' q : P × Fin n, g₀ q) + ∑' p : P, g₁ p
          ≤ B * ‖x‖ ^ 2 + 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * (B * ‖x‖ ^ 2) := add_le_add hup hg₁_le
        _ = (1 + 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) * B * ‖x‖ ^ 2 := by ring

/-- Adjoining a linear combination $a v_{i_0} + b v_{i_1}$ preserves unilateral frame-tuples
(`\label{rem:final-remark}` (a), (b), `main.tex:1022, 1027`). -/
theorem isUnilateralFrame_snoc_linearComb
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {n : ℕ} {v : Fin n → H}
    (hv : IsUnilateralFrame T hT L v) (i₀ i₁ : Fin n) (a b : ℂ) :
    IsUnilateralFrame T hT L (Fin.snoc (α := fun _ ↦ H) v (a • v i₀ + b • v i₁)) := by
  rcases isUnilateralFrame_iff.mp hv with ⟨A, B, hf⟩
  let M : ℤ × ℕ → (H →L[ℂ] H) := fun p ↦ zpowCLM T hT p.1 ∘L (L ^ p.2)
  let v' : Fin (n + 1) → H := Fin.snoc (α := fun _ ↦ H) v (a • v i₀ + b • v i₁)
  have hf' : IsHilbertFrame ℂ (fun q : (ℤ × ℕ) × Fin n ↦ M q.1 (v q.2)) A B := by
    have heq : (fun q : (ℤ × ℕ) × Fin n ↦ M q.1 (v q.2)) =
        unilateralOrbit T hT L v ∘ (Equiv.prodAssoc ℤ ℕ (Fin n)) := by
      ext ⟨⟨k, j⟩, i⟩
      dsimp only [M]
      rw [Function.comp_apply, Equiv.prodAssoc_apply, unilateralOrbit_apply,
        ContinuousLinearMap.comp_apply]
    rw [heq]
    exact (isHilbertFrame_comp_equiv_iff (Equiv.prodAssoc ℤ ℕ (Fin n))).mpr hf
  have hf'' := isHilbertFrame_prod_snoc_linearComb M hf' i₀ i₁ a b
  have heq' : (fun q : (ℤ × ℕ) × Fin (n + 1) ↦ M q.1 (v' q.2)) =
      unilateralOrbit T hT L v' ∘ (Equiv.prodAssoc ℤ ℕ (Fin (n + 1))) := by
    ext ⟨⟨k, j⟩, i⟩
    dsimp only [M]
    rw [Function.comp_apply, Equiv.prodAssoc_apply, unilateralOrbit_apply,
      ContinuousLinearMap.comp_apply]
  have hf''' : IsHilbertFrame ℂ (unilateralOrbit T hT L v' ∘ (Equiv.prodAssoc ℤ ℕ (Fin (n + 1))))
      A ((1 + 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) * B) := by
    change IsHilbertFrame ℂ (fun q : (ℤ × ℕ) × Fin (n + 1) ↦ M q.1 (v' q.2)) _ _ at hf''
    rwa [heq'] at hf''
  exact isUnilateralFrame_iff.mpr
    ⟨_, _, (isHilbertFrame_comp_equiv_iff (Equiv.prodAssoc ℤ ℕ (Fin (n + 1)))).mp hf'''⟩

/-- Adjoining a linear combination $a v_{i_0} + b v_{i_1}$ preserves bilateral frame-tuples
(`\label{rem:final-remark}` (a), (b)). -/
theorem isBilateralFrame_snoc_linearComb
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L} {n : ℕ} {v : Fin n → H}
    (hv : IsBilateralFrame T hT L hL v) (i₀ i₁ : Fin n) (a b : ℂ) :
    IsBilateralFrame T hT L hL (Fin.snoc (α := fun _ ↦ H) v (a • v i₀ + b • v i₁)) := by
  rcases isBilateralFrame_iff.mp hv with ⟨A, B, hf⟩
  let M : ℤ × ℤ → (H →L[ℂ] H) := fun p ↦ zpowCLM T hT p.1 ∘L zpowCLM L hL p.2
  let v' : Fin (n + 1) → H := Fin.snoc (α := fun _ ↦ H) v (a • v i₀ + b • v i₁)
  have hf' : IsHilbertFrame ℂ (fun q : (ℤ × ℤ) × Fin n ↦ M q.1 (v q.2)) A B := by
    have heq : (fun q : (ℤ × ℤ) × Fin n ↦ M q.1 (v q.2)) =
        bilateralOrbit T hT L hL v ∘ (Equiv.prodAssoc ℤ ℤ (Fin n)) := by
      ext ⟨⟨k, j⟩, i⟩
      dsimp only [M]
      rw [Function.comp_apply, Equiv.prodAssoc_apply, bilateralOrbit_apply,
        ContinuousLinearMap.comp_apply]
    rw [heq]
    exact (isHilbertFrame_comp_equiv_iff (Equiv.prodAssoc ℤ ℤ (Fin n))).mpr hf
  have hf'' := isHilbertFrame_prod_snoc_linearComb M hf' i₀ i₁ a b
  have heq' : (fun q : (ℤ × ℤ) × Fin (n + 1) ↦ M q.1 (v' q.2)) =
      bilateralOrbit T hT L hL v' ∘ (Equiv.prodAssoc ℤ ℤ (Fin (n + 1))) := by
    ext ⟨⟨k, j⟩, i⟩
    dsimp only [M]
    rw [Function.comp_apply, Equiv.prodAssoc_apply, bilateralOrbit_apply,
      ContinuousLinearMap.comp_apply]
  have hf''' : IsHilbertFrame ℂ (bilateralOrbit T hT L hL v' ∘ (Equiv.prodAssoc ℤ ℤ (Fin (n + 1))))
      A ((1 + 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) * B) := by
    change IsHilbertFrame ℂ (fun q : (ℤ × ℤ) × Fin (n + 1) ↦ M q.1 (v' q.2)) _ _ at hf''
    rwa [heq'] at hf''
  exact isBilateralFrame_iff.mpr
    ⟨_, _, (isHilbertFrame_comp_equiv_iff (Equiv.prodAssoc ℤ ℤ (Fin (n + 1)))).mp hf'''⟩

/-- If $v \in \mathcal{V}_1$ is a unilateral frame generator, then $\{v, a v\} \in \mathcal{V}_2$
for every $a \in \mathbb{C}$ (`\label{rem:final-remark}` (b), `main.tex:1027`). -/
theorem isUnilateralFrame_pair_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {v : H}
    (hv : v ∈ unilateralFrameSet T hT L) (a : ℂ) :
    (![v, a • v] : Fin 2 → H) ∈ unilateralFrameTupleSet (Fin 2) T hT L := by
  have hsnoc := isUnilateralFrame_snoc_linearComb (mem_unilateralFrameSet_iff.mp hv) 0 0 a 0
  have heq : Fin.snoc (α := fun _ ↦ H) (fun _ : Fin 1 ↦ v)
      (a • v + (0 : ℂ) • v) = (![v, a • v] : Fin 2 → H) := by
    rw [zero_smul, add_zero]
    ext i
    fin_cases i
    · change Fin.snoc (α := fun _ ↦ H) (fun _ : Fin 1 ↦ v) (a • v) (Fin.castSucc 0) = v
      exact Fin.snoc_castSucc _ _ _
    · change Fin.snoc (α := fun _ ↦ H) (fun _ : Fin 1 ↦ v) (a • v) (Fin.last 1) = a • v
      exact Fin.snoc_last _ _
  rw [mem_unilateralFrameTupleSet_iff]
  simpa only [heq] using hsnoc

/-- If $v \in \mathcal{V}_1$ is a bilateral frame generator, then $\{v, a v\} \in \mathcal{V}_2$
for every $a \in \mathbb{C}$ (`\label{rem:final-remark}` (b), `main.tex:1027`). -/
theorem isBilateralFrame_pair_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L} {v : H}
    (hv : v ∈ bilateralFrameSet T hT L hL) (a : ℂ) :
    (![v, a • v] : Fin 2 → H) ∈ bilateralFrameTupleSet (Fin 2) T hT L hL := by
  have hsnoc := isBilateralFrame_snoc_linearComb (mem_bilateralFrameSet_iff.mp hv) 0 0 a 0
  have heq : Fin.snoc (α := fun _ ↦ H) (fun _ : Fin 1 ↦ v)
      (a • v + (0 : ℂ) • v) = (![v, a • v] : Fin 2 → H) := by
    rw [zero_smul, add_zero]
    ext i
    fin_cases i
    · change Fin.snoc (α := fun _ ↦ H) (fun _ : Fin 1 ↦ v) (a • v) (Fin.castSucc 0) = v
      exact Fin.snoc_castSucc _ _ _
    · change Fin.snoc (α := fun _ ↦ H) (fun _ : Fin 1 ↦ v) (a • v) (Fin.last 1) = a • v
      exact Fin.snoc_last _ _
  rw [mem_bilateralFrameTupleSet_iff]
  simpa only [heq] using hsnoc

end FramePreservation

section NonSimilarityAndInfiniteClasses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two extended tuples `Fin.snoc v (a • v i₀ + b • v i₁)` and `Fin.snoc v (a' • v i₀ + b' • v i₁)`
are never similar when `v i₀, v i₁` are linearly independent and `(a, b) ≠ (a', b')`
(`\label{rem:final-remark}` (a), (b), `main.tex:1021–1028`). -/
theorem not_areSimilar_snoc_linearComb (T L : H →L[ℂ] H) {n : ℕ} (v : Fin n → H)
    {i₀ i₁ : Fin n} (hInd : LinearIndependent ℂ ![v i₀, v i₁]) {a b a' b' : ℂ}
    (hne : (a, b) ≠ (a', b')) :
    ¬ AreSimilar T L (Fin.snoc (α := fun _ ↦ H) v (a • v i₀ + b • v i₁))
        T L (Fin.snoc (α := fun _ ↦ H) v (a' • v i₀ + b' • v i₁)) := by
  intro h
  rcases areSimilar_iff.mp h with ⟨C, hC, -, -⟩
  have hC0 : C (v i₀) = v i₀ := by
    simpa [Fin.snoc_castSucc] using hC i₀.castSucc
  have hC1 : C (v i₁) = v i₁ := by
    simpa [Fin.snoc_castSucc] using hC i₁.castSucc
  have hClast : C (a • v i₀ + b • v i₁) = a' • v i₀ + b' • v i₁ := by
    simpa [Fin.snoc_last] using hC (Fin.last n)
  have hlin : a • v i₀ + b • v i₁ = a' • v i₀ + b' • v i₁ := by
    calc a • v i₀ + b • v i₁
        = a • C (v i₀) + b • C (v i₁) := by rw [hC0, hC1]
      _ = C (a • v i₀ + b • v i₁) := by rw [map_add, map_smul, map_smul]
      _ = a' • v i₀ + b' • v i₁ := hClast
  have hzero : (a - a') • v i₀ + (b - b') • v i₁ = 0 := by
    rw [sub_smul, sub_smul]
    calc a • v i₀ - a' • v i₀ + (b • v i₁ - b' • v i₁)
        = (a • v i₀ + b • v i₁) - (a' • v i₀ + b' • v i₁) := by abel
      _ = 0 := sub_eq_zero.mpr hlin
  have hcoef := (Fintype.linearIndependent_iff.mp hInd) ![a - a', b - b'] (by
    simpa [Fin.sum_univ_two] using hzero)
  exact hne (Prod.ext (sub_eq_zero.mp (hcoef 0)) (sub_eq_zero.mp (hcoef 1)))

/-- **Remark 4.4 (a)** (`\label{ex:more-classes}`, `main.tex:1021–1025`): adjoining $v_{i_0} +
v_{i_1}$ and $v_{i_0} - v_{i_1}$ produces non-similar tuples whenever $\{v_{i_0}, v_{i_1}\}$ is
linearly independent. -/
theorem not_areSimilar_snoc_add_sub (T L : H →L[ℂ] H) {n : ℕ} (v : Fin n → H)
    {i₀ i₁ : Fin n} (hInd : LinearIndependent ℂ ![v i₀, v i₁]) :
    ¬ AreSimilar T L (Fin.snoc (α := fun _ ↦ H) v (v i₀ + v i₁))
        T L (Fin.snoc (α := fun _ ↦ H) v (v i₀ - v i₁)) := by
  have h := not_areSimilar_snoc_linearComb T L v hInd (a := 1) (b := 1) (a' := 1) (b' := -1)
    (by norm_num)
  simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using h

/-- A single unilateral frame generator in a nontrivial Hilbert space cannot be `0`. -/
theorem ne_zero_of_mem_unilateralFrameSet [Nontrivial H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {v : H}
    (hv : v ∈ unilateralFrameSet T hT L) : v ≠ 0 := by
  rintro rfl
  rcases isUnilateralFrame_iff.mp (mem_unilateralFrameSet_iff.mp hv) with ⟨A, B, hf⟩
  rcases isHilbertFrame_iff.mp hf with ⟨hA, _, hf⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hlow := (hf x).2.1
  have horb0 : ∀ p : ℤ × ℕ × Fin 1, unilateralOrbit T hT L (fun _ : Fin 1 ↦ (0 : H)) p = 0 := by
    rintro ⟨k, j, i⟩
    rw [unilateralOrbit_apply, map_zero, map_zero]
  have hzero : ∀ p : ℤ × ℕ × Fin 1,
      ‖⟪unilateralOrbit T hT L (fun _ : Fin 1 ↦ (0 : H)) p, x⟫_ℂ‖ ^ 2 = (0 : ℝ) := fun p ↦ by
    rw [horb0 p, inner_zero_left, norm_zero]
    norm_num
  rw [tsum_congr hzero, tsum_zero] at hlow
  have hpos : 0 < A * ‖x‖ ^ 2 := mul_pos hA (sq_pos_of_pos (norm_pos_iff.mpr hx))
  linarith

/-- A single bilateral frame generator in a nontrivial Hilbert space cannot be `0`. -/
theorem ne_zero_of_mem_bilateralFrameSet [Nontrivial H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L} {v : H}
    (hv : v ∈ bilateralFrameSet T hT L hL) : v ≠ 0 := by
  rintro rfl
  rcases isBilateralFrame_iff.mp (mem_bilateralFrameSet_iff.mp hv) with ⟨A, B, hf⟩
  rcases isHilbertFrame_iff.mp hf with ⟨hA, _, hf⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hlow := (hf x).2.1
  have horb0 : ∀ p : ℤ × ℤ × Fin 1,
      bilateralOrbit T hT L hL (fun _ : Fin 1 ↦ (0 : H)) p = 0 := by
    rintro ⟨k, j, i⟩
    rw [bilateralOrbit_apply, map_zero, map_zero]
  have hzero : ∀ p : ℤ × ℤ × Fin 1,
      ‖⟪bilateralOrbit T hT L hL (fun _ : Fin 1 ↦ (0 : H)) p, x⟫_ℂ‖ ^ 2 = (0 : ℝ) := fun p ↦ by
    rw [horb0 p, inner_zero_left, norm_zero]
    norm_num
  rw [tsum_congr hzero, tsum_zero] at hlow
  have hpos : 0 < A * ‖x‖ ^ 2 := mul_pos hA (sq_pos_of_pos (norm_pos_iff.mpr hx))
  linarith

/-- Pairs `![v, a • v]` and `![v, a' • v]` are never similar when `v ≠ 0` and `a ≠ a'`
(`\label{rem:final-remark}` (b), `main.tex:1027`). -/
theorem not_areSimilar_pair_smul (T L : H →L[ℂ] H) {v : H} (hv : v ≠ 0) {a a' : ℂ}
    (ha : a ≠ a') : ¬ AreSimilar T L (![v, a • v] : Fin 2 → H) T L (![v, a' • v] : Fin 2 → H) := by
  intro h
  rcases areSimilar_iff.mp h with ⟨C, hC, -, -⟩
  have h0 : C v = v := by simpa using hC 0
  have h1 : C (a • v) = a' • v := by simpa using hC 1
  have heq : a • v = a' • v := by
    calc a • v = a • C v := by rw [h0]
      _ = C (a • v) := (map_smul C a v).symm
      _ = a' • v := h1
  have hsub : (a - a') • v = 0 := by rw [sub_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with h | h
  · exact ha (sub_eq_zero.mp h)
  · exact hv h

/-- **Remark 4.4 (b) (unilateral, 2 generators)**: if $\mathcal{H} \neq \{0\}$ and
$\mathcal{V}_1 \neq \emptyset$, there are infinitely many similarity equivalence classes in
$\mathcal{V}_2$ (`main.tex:1027`). -/
theorem infinite_quotient_unilateralFrameClassSetoid_finTwo [Nontrivial H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H}
    (hne : (unilateralFrameTupleSet (Fin 1) T hT L).Nonempty) :
    Infinite (Quotient (unilateralFrameClassSetoid (Fin 2) T hT L)) := by
  obtain ⟨w, hw⟩ := hne
  have hw0 : w 0 ∈ unilateralFrameSet T hT L := by
    rw [mem_unilateralFrameSet_iff]
    have hweq : (fun _ : Fin 1 ↦ w 0) = w := funext fun i ↦ congrArg w (Fin.eq_zero i).symm
    rw [hweq]
    exact mem_unilateralFrameTupleSet_iff.mp hw
  have hnz : w 0 ≠ 0 := ne_zero_of_mem_unilateralFrameSet hw0
  refine Infinite.of_injective (fun k : ℕ ↦
    Quotient.mk (unilateralFrameClassSetoid (Fin 2) T hT L)
      ⟨![w 0, ((k + 1 : ℕ) : ℂ) • w 0], isUnilateralFrame_pair_smul hw0 _⟩) fun k₁ k₂ hk ↦ ?_
  have hrel : AreSimilar T L (![w 0, ((k₁ + 1 : ℕ) : ℂ) • w 0] : Fin 2 → H)
      T L (![w 0, ((k₂ + 1 : ℕ) : ℂ) • w 0] : Fin 2 → H) :=
    (unilateralFrameClassSetoid_rel_iff).mp (Quotient.exact hk)
  by_contra hkne
  have hcast : ((k₁ + 1 : ℕ) : ℂ) ≠ ((k₂ + 1 : ℕ) : ℂ) := by
    exact_mod_cast fun h ↦ hkne (Nat.succ.inj h)
  exact not_areSimilar_pair_smul T L hnz hcast hrel

/-- **Remark 4.4 (b) (bilateral, 2 generators)**: if $\mathcal{H} \neq \{0\}$ and
$\mathcal{V}_1 \neq \emptyset$, there are infinitely many similarity equivalence classes in
$\mathcal{V}_2$ (`main.tex:1027`). -/
theorem infinite_quotient_bilateralFrameClassSetoid_finTwo [Nontrivial H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L}
    (hne : (bilateralFrameTupleSet (Fin 1) T hT L hL).Nonempty) :
    Infinite (Quotient (bilateralFrameClassSetoid (Fin 2) T hT L hL)) := by
  obtain ⟨w, hw⟩ := hne
  have hw0 : w 0 ∈ bilateralFrameSet T hT L hL := by
    rw [mem_bilateralFrameSet_iff]
    have hweq : (fun _ : Fin 1 ↦ w 0) = w := funext fun i ↦ congrArg w (Fin.eq_zero i).symm
    rw [hweq]
    exact mem_bilateralFrameTupleSet_iff.mp hw
  have hnz : w 0 ≠ 0 := ne_zero_of_mem_bilateralFrameSet hw0
  refine Infinite.of_injective (fun k : ℕ ↦
    Quotient.mk (bilateralFrameClassSetoid (Fin 2) T hT L hL)
      ⟨![w 0, ((k + 1 : ℕ) : ℂ) • w 0], isBilateralFrame_pair_smul hw0 _⟩) fun k₁ k₂ hk ↦ ?_
  have hrel : AreSimilar T L (![w 0, ((k₁ + 1 : ℕ) : ℂ) • w 0] : Fin 2 → H)
      T L (![w 0, ((k₂ + 1 : ℕ) : ℂ) • w 0] : Fin 2 → H) :=
    (bilateralFrameClassSetoid_rel_iff).mp (Quotient.exact hk)
  by_contra hkne
  have hcast : ((k₁ + 1 : ℕ) : ℂ) ≠ ((k₂ + 1 : ℕ) : ℂ) := by
    exact_mod_cast fun h ↦ hkne (Nat.succ.inj h)
  exact not_areSimilar_pair_smul T L hnz hcast hrel

/-- **Remark 4.4 (b) (unilateral, `n + 1 ≥ 3` generators)**: if $v \in \mathcal{V}_n$ has two
linearly independent generators, there are infinitely many similarity equivalence classes in
$\mathcal{V}_{n+1}$ (`main.tex:1027`). -/
theorem infinite_quotient_unilateralFrameClassSetoid_snoc
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {n : ℕ} {v : Fin n → H}
    (hv : v ∈ unilateralFrameTupleSet (Fin n) T hT L) {i₀ i₁ : Fin n}
    (hInd : LinearIndependent ℂ ![v i₀, v i₁]) :
    Infinite (Quotient (unilateralFrameClassSetoid (Fin (n + 1)) T hT L)) := by
  refine Infinite.of_injective (fun k : ℕ ↦
    Quotient.mk (unilateralFrameClassSetoid (Fin (n + 1)) T hT L)
      ⟨Fin.snoc (α := fun _ ↦ H) v (((k + 1 : ℕ) : ℂ) • v i₀ + (1 : ℂ) • v i₁),
        mem_unilateralFrameTupleSet_iff.mpr
          (isUnilateralFrame_snoc_linearComb (mem_unilateralFrameTupleSet_iff.mp hv)
            i₀ i₁ _ _)⟩) fun k₁ k₂ hk ↦ ?_
  have hrel := (unilateralFrameClassSetoid_rel_iff).mp (Quotient.exact hk)
  by_contra hkne
  have hpair : (((k₁ + 1 : ℕ) : ℂ), (1 : ℂ)) ≠ (((k₂ + 1 : ℕ) : ℂ), (1 : ℂ)) := by
    intro h
    have h1 : ((k₁ + 1 : ℕ) : ℂ) = ((k₂ + 1 : ℕ) : ℂ) := (Prod.ext_iff.mp h).1
    exact hkne (Nat.succ.inj (Nat.cast_injective h1))
  exact not_areSimilar_snoc_linearComb T L v hInd hpair hrel

/-- **Remark 4.4 (b) (bilateral, `n + 1 ≥ 3` generators)**: if $v \in \mathcal{V}_n$ has two
linearly independent generators, there are infinitely many similarity equivalence classes in
$\mathcal{V}_{n+1}$ (`main.tex:1027`). -/
theorem infinite_quotient_bilateralFrameClassSetoid_snoc
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L} {n : ℕ} {v : Fin n → H}
    (hv : v ∈ bilateralFrameTupleSet (Fin n) T hT L hL) {i₀ i₁ : Fin n}
    (hInd : LinearIndependent ℂ ![v i₀, v i₁]) :
    Infinite (Quotient (bilateralFrameClassSetoid (Fin (n + 1)) T hT L hL)) := by
  refine Infinite.of_injective (fun k : ℕ ↦
    Quotient.mk (bilateralFrameClassSetoid (Fin (n + 1)) T hT L hL)
      ⟨Fin.snoc (α := fun _ ↦ H) v (((k + 1 : ℕ) : ℂ) • v i₀ + (1 : ℂ) • v i₁),
        mem_bilateralFrameTupleSet_iff.mpr
          (isBilateralFrame_snoc_linearComb (mem_bilateralFrameTupleSet_iff.mp hv)
            i₀ i₁ _ _)⟩) fun k₁ k₂ hk ↦ ?_
  have hrel := (bilateralFrameClassSetoid_rel_iff).mp (Quotient.exact hk)
  by_contra hkne
  have hpair : (((k₁ + 1 : ℕ) : ℂ), (1 : ℂ)) ≠ (((k₂ + 1 : ℕ) : ℂ), (1 : ℂ)) := by
    intro h
    have h1 : ((k₁ + 1 : ℕ) : ℂ) = ((k₂ + 1 : ℕ) : ℂ) := (Prod.ext_iff.mp h).1
    exact hkne (Nat.succ.inj (Nat.cast_injective h1))
  exact not_areSimilar_snoc_linearComb T L v hInd hpair hrel

end NonSimilarityAndInfiniteClasses

end Papers.arxiv_2206_11660
