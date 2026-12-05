module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Takeuchi, Shun Watanabe, "Tight
   Exponential Strong Converse for Source Coding Problem With Encoded Side Information",
   arXiv:2209.10275, https://arxiv.org/abs/2209.10275, DOI:
   https://doi.org/10.1109/tit.2025.3529612. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10275.SingleLetterConverse

import PaperLib.InformationTheory.Coding.SupportLemma

/-!
# WAK Network Strong Converse Exponent: Cardinality Reduction and Theorem 2 Converse

Support-lemma cardinality reduction ($|\mathcal{U}| \le |\mathcal{X}||\mathcal{Y}| + 2$) and
non-asymptotic and asymptotic converse bounds $F(R_1, R_2 \mid P_{XY}) \le G(R_1, R_2 \mid P_{XY})$
for the Wyner–Ahlswede–Körner (WAK) source coding problem.

## Main declarations

- `Papers.arxiv_2209_10275.wakStrongConverseExpUnbounded_eq_wakStrongConverseExp`:
  Support-lemma cardinality reduction $|\mathcal{U}| \le |\mathcal{X}||\mathcal{Y}| + 2$.
- `Papers.arxiv_2209_10275.wakStrongConverseExp_le_wakExponentN`:
  non-asymptotic converse $F(R_1, R_2 \mid P_{XY}) \le G^{(n)}(R_1, R_2 \mid P_{X^n Y^n})$.
- `Papers.arxiv_2209_10275.wakStrongConverseExp_le_liminf_wakExponentN`:
  asymptotic liminf converse $F(R_1, R_2 \mid P_{XY}) \le \liminf_{n\to\infty} G^{(n+1)}$.

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Sections V-B and V-C):
  - Section V-C (`\cite[Lemma 15.4]{CK11}`):
    `wakStrongConverseExpUnbounded_eq_wakStrongConverseExp`.
  - Theorem 2 converse (Eqs. (55) and (57), `main.tex:912–924`):
    `wakStrongConverseExp_le_wakExponentN`, `wakStrongConverseExp_le_liminf_wakExponentN`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2209_10275

/-! ### Cardinality reduction (`main.tex` Section V-C) and converse of Theorem 2 -/

section CardinalityAndConverse

private lemma toReal_map_apply_fin {α β : Type*} [Fintype α] [DecidableEq β]
    (P : PMF α) (f : α → β) (b : β) :
    (P.map f b).toReal = ∑ a : α, if b = f a then (P a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ by
      split_ifs <;> [exact P.apply_ne_top a; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : b = f a
  · simp [h]
  · simp [h]

private lemma fiber_entropy_eq_sum_negMulLog {U Z : Type*} [Fintype U] [Fintype Z]
    (Q : PMF (U × Z)) :
    condEntropyBase2 (Q.map Prod.swap) * Real.log 2 =
      ∑ u : U, (Q.map Prod.fst u).toReal *
        ∑ z : Z, Real.negMulLog
          (if (Q.map Prod.fst u).toReal = 0 then 0 else
            (Q (u, z)).toReal / (Q.map Prod.fst u).toReal) := by
  classical
  rw [condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def, pmfEntropyBase_def,
    pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
    ← sub_div, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  have hswap : pmfShannonEntropyReal (Q.map Prod.swap) = pmfShannonEntropyReal Q := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
    refine ((Equiv.prodComm U Z).sum_comp fun w ↦
      Real.negMulLog ((Q.map Prod.swap) w).toReal).symm.trans ?_
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 2
    rw [PMF.map_apply, tsum_eq_single w]
    · simp
    · intro w' hw'
      simp [show w.swap ≠ w'.swap by intro h; exact hw' (Prod.swap_injective h).symm]
  have hsnd : (Q.map Prod.swap).map Prod.snd = Q.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [hswap, hsnd, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, Fintype.sum_prod_type,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hu_marg : (Q.map Prod.fst u).toReal = ∑ z : Z, (Q (u, z)).toReal := by
    rw [toReal_map_apply_fin, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'; simp [hu'.symm]
    · intro h; exact absurd (Finset.mem_univ u) h
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q.map Prod.fst u)) with hu0 | hu_pos
  · have hq0 : ∀ z : Z, (Q (u, z)).toReal = 0 := fun z ↦ by
      have hle : (Q (u, z)).toReal ≤ ∑ z' : Z, (Q (u, z')).toReal :=
        Finset.single_le_sum (f := fun z' : Z ↦ (Q (u, z')).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ z)
      linarith [ENNReal.toReal_nonneg (a := Q (u, z))]
    rw [← hu0, Real.negMulLog_zero]
    simp [hq0]
  · simp only [hu_pos.ne', ↓reduceIte, Finset.mul_sum]
    have hsum_comm :
        (∑ z : Z, Real.negMulLog (Q (u, z)).toReal) - Real.negMulLog (Q.map Prod.fst u).toReal =
          ∑ z : Z, (Real.negMulLog (Q (u, z)).toReal -
            (Q (u, z)).toReal * (-Real.log (Q.map Prod.fst u).toReal)) := by
      have hu_sum : Real.negMulLog (Q.map Prod.fst u).toReal =
          ∑ z : Z, (Q (u, z)).toReal * (-Real.log (Q.map Prod.fst u).toReal) := by
        rw [← Finset.sum_mul, ← hu_marg, Real.negMulLog]; ring
      rw [hu_sum, ← Finset.sum_sub_distrib]
    rw [hsum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q (u, z))) with hq0 | hq_pos
    · simp [← hq0]
    · simp only [Real.negMulLog]
      rw [Real.log_div hq_pos.ne' hu_pos.ne']
      field_simp [hu_pos.ne']
      ring

private lemma pmfShannonEntropyReal_comp_inj {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF α) {f : α → β} (hf : Function.Injective f) :
    pmfShannonEntropyReal (P.map f) = pmfShannonEntropyReal P := by
  classical
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
  have hzero : ∀ b ∈ (Finset.univ : Finset β), b ∉ Finset.univ.image f →
      Real.negMulLog ((P.map f) b).toReal = 0 := by
    intro b _ hb
    have hpb : (P.map f) b = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro a
      simp [show b ≠ f a by intro h; exact hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h.symm⟩)]
    simp [hpb]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hzero,
    Finset.sum_image (fun a₁ _ a₂ _ h ↦ hf h)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 2
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha'; simp [show f a ≠ f a' by intro h; exact ha' (hf h).symm]

private lemma condEntropyBase2_comp_right_inj {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (P : PMF (α × β)) {f : β → γ} (hf : Function.Injective f) :
    condEntropyBase2 (P.map fun p ↦ (p.1, f p.2)) = condEntropyBase2 P := by
  rw [condEntropyBase2_def, condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
    jointEntropyBase2_def, jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def]
  have hf' : Function.Injective (fun p : α × β ↦ (p.1, f p.2)) :=
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (hf h.2)
  have hsnd : (P.map fun p : α × β ↦ (p.1, f p.2)).map Prod.snd = (P.map Prod.snd).map f := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [hsnd, pmfShannonEntropyReal_comp_inj P hf',
    pmfShannonEntropyReal_comp_inj (P.map Prod.snd) hf]

private lemma condEntropy_chain_triple {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (Q : PMF (U × X × Y)) :
    condEntropyBase2 (Q.map fun w ↦ (w.2, w.1)) -
        condEntropyBase2 (Q.map fun w ↦ (w.2.2, w.1)) =
      condEntropyBase2 (Q.map fun w ↦ (w.2.1, (w.1, w.2.2))) := by
  rw [condEntropyBase2_def, condEntropyBase2_def, condEntropyBase2_def,
    jointEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
    jointEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
    pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
    pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def]
  have heq1 : pmfShannonEntropyReal (Q.map fun w ↦ (w.2, w.1)) =
      pmfShannonEntropyReal (Q.map fun w ↦ (w.2.1, (w.1, w.2.2))) := by
    let e₁ : ((X × Y) × U) ≃ (X × (U × Y)) :=
      { toFun := fun p ↦ (p.1.1, (p.2, p.1.2))
        invFun := fun q ↦ ((q.1, q.2.2), q.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hc : (Q.map fun w ↦ (w.2, w.1)).map e₁ =
        Q.map fun w ↦ (w.2.1, (w.1, w.2.2)) := by
      rw [PMF.map_comp]; rfl
    rw [← hc, pmfShannonEntropyReal_comp_inj _ e₁.injective]
  have heq2 : (Q.map fun w ↦ (w.2, w.1)).map Prod.snd = Q.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have heq3 : (Q.map fun w ↦ (w.2.2, w.1)).map Prod.snd = Q.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have heq4 : pmfShannonEntropyReal (Q.map fun w ↦ (w.2.2, w.1)) =
      pmfShannonEntropyReal ((Q.map fun w ↦ (w.2.1, (w.1, w.2.2))).map Prod.snd) := by
    have hc : (Q.map fun w ↦ (w.2.2, w.1)).map Prod.swap =
        (Q.map fun w ↦ (w.2.1, (w.1, w.2.2))).map Prod.snd := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [← hc, pmfShannonEntropyReal_comp_inj _ Prod.swap_injective]
  rw [heq1, heq2, heq3, heq4]
  ring

private noncomputable def supportCondFunc {X Y : Type*} [Fintype X] [Fintype Y] :
    Fin 3 → (X × Y → ℝ) → ℝ
  | ⟨0, _⟩, q =>
    (∑ xy : X × Y, Real.negMulLog (q xy)) - ∑ y : Y, Real.negMulLog (∑ x : X, q (x, y))
  | ⟨1, _⟩, q => ∑ x : X, Real.negMulLog (∑ y : Y, q (x, y))
  | ⟨2, _⟩, q => ∑ y : Y, Real.negMulLog (∑ x : X, q (x, y))

private lemma supportCondFunc_continuous {X Y : Type*} [Fintype X] [Fintype Y] (j : Fin 3) :
    Continuous (supportCondFunc (X := X) (Y := Y) j) := by
  fin_cases j
  · change Continuous fun q : X × Y → ℝ ↦
      (∑ xy : X × Y, Real.negMulLog (q xy)) - ∑ y : Y, Real.negMulLog (∑ x : X, q (x, y))
    fun_prop
  · change Continuous fun q : X × Y → ℝ ↦ ∑ x : X, Real.negMulLog (∑ y : Y, q (x, y))
    fun_prop
  · change Continuous fun q : X × Y → ℝ ↦ ∑ y : Y, Real.negMulLog (∑ x : X, q (x, y))
    fun_prop

private lemma supportCondFunc_eval_zero {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (Q : PMF (U × X × Y)) :
    (∑ u : U, (Q.map Prod.fst u).toReal *
      supportCondFunc 0 (fun xy ↦ if (Q.map Prod.fst u).toReal = 0 then 0 else
        (Q (u, xy)).toReal / (Q.map Prod.fst u).toReal)) =
      condEntropyBase2 (Q.map fun w ↦ (w.2.1, (w.1, w.2.2))) * Real.log 2 := by
  classical
  have h1 := fiber_entropy_eq_sum_negMulLog Q
  have h2 := fiber_entropy_eq_sum_negMulLog (Q.map fun w ↦ (w.1, w.2.2))
  have hswap1 : Q.map Prod.swap = (Q.map fun w ↦ (w.2, w.1)) := rfl
  have hswap2 : (Q.map fun w ↦ (w.1, w.2.2)).map Prod.swap =
      (Q.map fun w ↦ (w.2.2, w.1)) := by
    rw [PMF.map_comp]; rfl
  have hfst2 : (Q.map fun w ↦ (w.1, w.2.2)).map Prod.fst = Q.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [hswap1] at h1
  rw [hswap2, hfst2] at h2
  rw [← condEntropy_chain_triple Q, sub_mul, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← mul_sub]
  congr 1
  dsimp [supportCondFunc]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  by_cases hu : (Q.map Prod.fst u).toReal = 0
  · simp only [hu, ↓reduceIte]
    exact Finset.sum_const_zero
  · simp only [hu, ↓reduceIte, ← Finset.sum_div]
    congr 1
    rw [toReal_map_apply_fin, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · simp only [Prod.mk.injEq, true_and, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy'.symm]
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro u' _ hu'; simp [hu'.symm]
    · intro h; exact absurd (Finset.mem_univ u) h

private lemma supportCondFunc_eval_one {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (Q : PMF (U × X × Y)) :
    (∑ u : U, (Q.map Prod.fst u).toReal *
      supportCondFunc 1 (fun xy ↦ if (Q.map Prod.fst u).toReal = 0 then 0 else
        (Q (u, xy)).toReal / (Q.map Prod.fst u).toReal)) =
      condEntropyBase2 (Q.map fun w ↦ (w.2.1, w.1)) * Real.log 2 := by
  classical
  have h1 := fiber_entropy_eq_sum_negMulLog (Q.map fun w ↦ (w.1, w.2.1))
  have hswap1 : (Q.map fun w ↦ (w.1, w.2.1)).map Prod.swap =
      (Q.map fun w ↦ (w.2.1, w.1)) := by
    rw [PMF.map_comp]; rfl
  have hfst1 : (Q.map fun w ↦ (w.1, w.2.1)).map Prod.fst = Q.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [hswap1, hfst1] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  dsimp [supportCondFunc]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  by_cases hu : (Q.map Prod.fst u).toReal = 0
  · simp only [hu, ↓reduceIte]
    exact Finset.sum_const_zero
  · simp only [hu, ↓reduceIte, ← Finset.sum_div]
    congr 1
    rw [toReal_map_apply_fin, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · simp only [Prod.mk.injEq, true_and, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; simp [hx'.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro u' _ hu'; simp [hu'.symm]
    · intro h; exact absurd (Finset.mem_univ u) h

private lemma supportCondFunc_eval_two {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (Q : PMF (U × X × Y)) :
    (∑ u : U, (Q.map Prod.fst u).toReal *
      supportCondFunc 2 (fun xy ↦ if (Q.map Prod.fst u).toReal = 0 then 0 else
        (Q (u, xy)).toReal / (Q.map Prod.fst u).toReal)) =
      condEntropyBase2 (Q.map fun w ↦ (w.2.2, w.1)) * Real.log 2 := by
  classical
  have h1 := fiber_entropy_eq_sum_negMulLog (Q.map fun w ↦ (w.1, w.2.2))
  have hswap1 : (Q.map fun w ↦ (w.1, w.2.2)).map Prod.swap =
      (Q.map fun w ↦ (w.2.2, w.1)) := by
    rw [PMF.map_comp]; rfl
  have hfst1 : (Q.map fun w ↦ (w.1, w.2.2)).map Prod.fst = Q.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [hswap1, hfst1] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  dsimp [supportCondFunc]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  by_cases hu : (Q.map Prod.fst u).toReal = 0
  · simp only [hu, ↓reduceIte]
    exact Finset.sum_const_zero
  · simp only [hu, ↓reduceIte, ← Finset.sum_div]
    congr 1
    rw [toReal_map_apply_fin, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · simp only [Prod.mk.injEq, true_and, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy'.symm]
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro u' _ hu'; simp [hu'.symm]
    · intro h; exact absurd (Finset.mem_univ u) h

private lemma jointMutualInfoBase2_swap_uy {W X Y : Type*}
    [Fintype W] [Fintype Y] (Q : PMF (W × X × Y)) :
    jointMutualInfoBase2 (Q.map fun w ↦ (w.1, w.2.2)) =
      jointMutualInfoBase2 (Q.map fun w ↦ (w.2.2, w.1)) := by
  let eW : (W × Y) ≃ (Y × W) := Equiv.prodComm W Y
  have hsnd : (Q.map fun w ↦ (w.1, w.2.2)).map Prod.snd =
      (Q.map fun w ↦ (w.2.2, w.1)).map Prod.fst := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have hfst : (Q.map fun w ↦ (w.1, w.2.2)).map Prod.fst =
      (Q.map fun w ↦ (w.2.2, w.1)).map Prod.snd := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have hj : jointEntropyBase2 (Q.map fun w ↦ (w.1, w.2.2)) =
      jointEntropyBase2 (Q.map fun w ↦ (w.2.2, w.1)) := by
    rw [jointEntropyBase2_def, jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def,
      Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def]
    congr 1
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
    refine Eq.trans ?_ (eW.sum_comp fun p ↦
      Real.negMulLog ((Q.map fun w ↦ (w.2.2, w.1)) p).toReal)
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 2
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun w ↦ ?_
    have hp : (p = (w.1, w.2.2)) = (eW p = (w.2.2, w.1)) := propext (by
      simp [eW, Prod.ext_iff, and_comm])
    rw [hp]
  rw [jointMutualInfoBase2_def, jointMutualInfoBase2_def, hsnd, hfst, hj]; ring

private lemma exists_reduced_aux_pmf_step {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂) (P_red : PMF (Fin m₁ × X × Y))
    (PUXY : PMF (U × X × Y)) (hP_red_snd : P_red.map Prod.snd = PUXY.map Prod.snd)
    (h_red_0 : condEntropyBase2 (P_red.map fun w ↦ (w.2.1, (w.1, w.2.2))) =
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, (w.1, w.2.2))))
    (h_red_1 : condEntropyBase2 (P_red.map fun w ↦ (w.2.1, w.1)) =
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)))
    (h_red_2 : condEntropyBase2 (P_red.map fun w ↦ (w.2.2, w.1)) =
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.2, w.1))) :
    ∃ PUXY' : PMF (Fin m₂ × X × Y),
      PUXY'.map Prod.snd = PUXY.map Prod.snd ∧
      condEntropyBase2 (PUXY'.map fun w ↦ (w.2.1, w.1)) =
        condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ∧
      condMutualInfoBase2 PUXY' = condMutualInfoBase2 PUXY ∧
      jointMutualInfoBase2 (PUXY'.map fun w ↦ (w.1, w.2.2)) =
        jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) := by
  let PUXY' : PMF (Fin m₂ × X × Y) := P_red.map fun w ↦ (e w.1, w.2)
  have hPUXY'_snd : PUXY'.map Prod.snd = PUXY.map Prod.snd := by
    dsimp only [PUXY']; rw [PMF.map_comp]; exact hP_red_snd
  have h_congr_1 : condEntropyBase2 (PUXY'.map fun w ↦ (w.2.1, w.1)) =
      condEntropyBase2 (P_red.map fun w ↦ (w.2.1, w.1)) := by
    dsimp only [PUXY']; rw [PMF.map_comp]
    have hcomp : ((fun w : Fin m₂ × X × Y ↦ (w.2.1, w.1)) ∘
        fun w : Fin m₁ × X × Y ↦ (e w.1, w.2)) =
        (fun p : X × Fin m₁ ↦ (p.1, e p.2)) ∘
          (fun w : Fin m₁ × X × Y ↦ (w.2.1, w.1)) := rfl
    rw [hcomp, ← PMF.map_comp]
    exact condEntropyBase2_comp_right_inj
      (P := P_red.map fun w ↦ (w.2.1, w.1)) (f := fun u ↦ e u) (fun _ _ h ↦ e.injective h)
  have h_congr_0 : condEntropyBase2 (PUXY'.map fun w ↦ (w.2.1, (w.1, w.2.2))) =
      condEntropyBase2 (P_red.map fun w ↦ (w.2.1, (w.1, w.2.2))) := by
    dsimp only [PUXY']; rw [PMF.map_comp]
    have hcomp : ((fun w : Fin m₂ × X × Y ↦ (w.2.1, (w.1, w.2.2))) ∘
        fun w : Fin m₁ × X × Y ↦ (e w.1, w.2)) =
        (fun p : X × Fin m₁ × Y ↦ (p.1, (e p.2.1, p.2.2))) ∘
          (fun w : Fin m₁ × X × Y ↦ (w.2.1, (w.1, w.2.2))) := rfl
    rw [hcomp, ← PMF.map_comp]
    exact condEntropyBase2_comp_right_inj
      (P := P_red.map fun w ↦ (w.2.1, (w.1, w.2.2)))
      (f := fun p : Fin m₁ × Y ↦ (e p.1, p.2))
      (fun ⟨u₁, y₁⟩ ⟨u₂, y₂⟩ h ↦ Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  have h_congr_2 : condEntropyBase2 (PUXY'.map fun w ↦ (w.2.2, w.1)) =
      condEntropyBase2 (P_red.map fun w ↦ (w.2.2, w.1)) := by
    dsimp only [PUXY']; rw [PMF.map_comp]
    have hcomp : ((fun w : Fin m₂ × X × Y ↦ (w.2.2, w.1)) ∘
        fun w : Fin m₁ × X × Y ↦ (e w.1, w.2)) =
        (fun p : Y × Fin m₁ ↦ (p.1, e p.2)) ∘
          (fun w : Fin m₁ × X × Y ↦ (w.2.2, w.1)) := rfl
    rw [hcomp, ← PMF.map_comp]
    exact condEntropyBase2_comp_right_inj
      (P := P_red.map fun w ↦ (w.2.2, w.1)) (f := fun u ↦ e u) (fun _ _ h ↦ e.injective h)
  refine ⟨PUXY', hPUXY'_snd, h_congr_1.trans h_red_1, ?_, ?_⟩
  · rw [condMutualInfoBase2_def, condMutualInfoBase2_def, hPUXY'_snd, h_congr_0, h_red_0]
  · rw [jointMutualInfoBase2_swap_uy PUXY', jointMutualInfoBase2_swap_uy PUXY,
      jointMutualInfoBase2_eq_fst_sub_cond, jointMutualInfoBase2_eq_fst_sub_cond,
      h_congr_2, h_red_2]
    congr 1
    have h1 : (PUXY'.map fun w ↦ (w.2.2, w.1)).map Prod.fst =
        (PUXY'.map Prod.snd).map Prod.snd := by
      rw [PMF.map_comp (p := PUXY'), PMF.map_comp (p := PUXY')]; rfl
    have h2 : (PUXY.map fun w ↦ (w.2.2, w.1)).map Prod.fst =
        (PUXY.map Prod.snd).map Prod.snd := by rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [h1, h2, hPUXY'_snd]

private lemma exists_reduced_aux_pmf {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (PUXY : PMF (U × X × Y)) :
    ∃ PUXY' : PMF (Fin (Fintype.card X * Fintype.card Y + 2) × X × Y),
      PUXY'.map Prod.snd = PUXY.map Prod.snd ∧
      condEntropyBase2 (PUXY'.map fun w ↦ (w.2.1, w.1)) =
        condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ∧
      condMutualInfoBase2 PUXY' = condMutualInfoBase2 PUXY ∧
      jointMutualInfoBase2 (PUXY'.map fun w ↦ (w.1, w.2.2)) =
        jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨w₀, _⟩ := PUXY.support_nonempty
  have : Nonempty X := ⟨w₀.2.1⟩
  have : Nonempty Y := ⟨w₀.2.2⟩
  have hcard_pos : 1 ≤ Fintype.card (X × Y) := Fintype.card_pos
  obtain ⟨P_red, hP_red_snd, hg_eq⟩ :=
    PaperLib.InformationTheory.exists_joint_pmf_support_representation
      PUXY 3 (by omega) supportCondFunc supportCondFunc_continuous
  have hdim : Fintype.card (X × Y) - 1 + 3 = Fintype.card X * Fintype.card Y + 2 := by
    have hprod : Fintype.card (X × Y) = Fintype.card X * Fintype.card Y := Fintype.card_prod X Y
    omega
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let P_fin : PMF (Fin (Fintype.card U) × X × Y) := PUXY.map fun w ↦ (eU w.1, w.2)
  have h_fin_0 : condEntropyBase2 (P_fin.map fun w ↦ (w.2.1, (w.1, w.2.2))) =
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, (w.1, w.2.2))) := by
    dsimp only [P_fin]; rw [PMF.map_comp]
    have hcomp : ((fun w : Fin (Fintype.card U) × X × Y ↦ (w.2.1, (w.1, w.2.2))) ∘
        fun w : U × X × Y ↦ (eU w.1, w.2)) =
        (fun p : X × U × Y ↦ (p.1, (eU p.2.1, p.2.2))) ∘
          (fun w : U × X × Y ↦ (w.2.1, (w.1, w.2.2))) := rfl
    rw [hcomp, ← PMF.map_comp]
    exact condEntropyBase2_comp_right_inj
      (P := PUXY.map fun w ↦ (w.2.1, (w.1, w.2.2)))
      (f := fun p : U × Y ↦ (eU p.1, p.2))
      (fun ⟨u₁, y₁⟩ ⟨u₂, y₂⟩ h ↦ Prod.ext (eU.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  have h_fin_1 : condEntropyBase2 (P_fin.map fun w ↦ (w.2.1, w.1)) =
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) := by
    dsimp only [P_fin]; rw [PMF.map_comp]
    have hcomp : ((fun w : Fin (Fintype.card U) × X × Y ↦ (w.2.1, w.1)) ∘
        fun w : U × X × Y ↦ (eU w.1, w.2)) =
        (fun p : X × U ↦ (p.1, eU p.2)) ∘ (fun w : U × X × Y ↦ (w.2.1, w.1)) := rfl
    rw [hcomp, ← PMF.map_comp]
    exact condEntropyBase2_comp_right_inj
      (P := PUXY.map fun w ↦ (w.2.1, w.1)) (f := fun u ↦ eU u) (fun _ _ h ↦ eU.injective h)
  have h_fin_2 : condEntropyBase2 (P_fin.map fun w ↦ (w.2.2, w.1)) =
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.2, w.1)) := by
    dsimp only [P_fin]; rw [PMF.map_comp]
    have hcomp : ((fun w : Fin (Fintype.card U) × X × Y ↦ (w.2.2, w.1)) ∘
        fun w : U × X × Y ↦ (eU w.1, w.2)) =
        (fun p : Y × U ↦ (p.1, eU p.2)) ∘ (fun w : U × X × Y ↦ (w.2.2, w.1)) := rfl
    rw [hcomp, ← PMF.map_comp]
    exact condEntropyBase2_comp_right_inj
      (P := PUXY.map fun w ↦ (w.2.2, w.1)) (f := fun u ↦ eU u) (fun _ _ h ↦ eU.injective h)
  have h_sum_fin : ∀ j : Fin 3,
      (∑ i : Fin (Fintype.card U), (P_fin.map Prod.fst i).toReal *
        supportCondFunc j (fun xy ↦ if (P_fin.map Prod.fst i).toReal = 0 then 0 else
          (P_fin (i, xy)).toReal / (P_fin.map Prod.fst i).toReal)) =
      (∑ u : U, (PUXY.map Prod.fst u).toReal *
        supportCondFunc j (fun xy ↦ if (PUXY.map Prod.fst u).toReal = 0 then 0 else
          (PUXY (u, xy)).toReal / (PUXY.map Prod.fst u).toReal)) := fun j ↦ by
    refine (eU.sum_comp (fun i ↦ (P_fin.map Prod.fst i).toReal *
      supportCondFunc j (fun xy ↦ if (P_fin.map Prod.fst i).toReal = 0 then 0 else
        (P_fin (i, xy)).toReal / (P_fin.map Prod.fst i).toReal))).symm.trans ?_
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfst_eq : (P_fin.map Prod.fst) (eU u) = (PUXY.map Prod.fst) u := by
      dsimp only [P_fin]
      rw [PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [eU.apply_eq_iff_eq]
    have hxy_eq : ∀ xy : X × Y, P_fin (eU u, xy) = PUXY (u, xy) := fun xy ↦ by
      dsimp only [P_fin]
      rw [PMF.map_apply, tsum_eq_single (u, xy)]
      · simp
      · intro w hw
        have hne : (eU u, xy) ≠ (eU w.1, w.2) := fun h ↦
          hw (Prod.ext (eU.injective (Prod.mk.inj h).1).symm (Prod.mk.inj h).2.symm)
        simp [hne]
    simp_rw [hfst_eq, hxy_eq]
  have h_red_0 : condEntropyBase2 (P_red.map fun w ↦ (w.2.1, (w.1, w.2.2))) =
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, (w.1, w.2.2))) := by
    have hmul := ((supportCondFunc_eval_zero P_red).symm.trans (hg_eq ⟨0, by omega⟩)).trans
      ((h_sum_fin ⟨0, by omega⟩).symm.trans (supportCondFunc_eval_zero P_fin))
    exact (mul_right_cancel₀ hlog2_pos.ne' hmul).trans h_fin_0
  have h_red_1 : condEntropyBase2 (P_red.map fun w ↦ (w.2.1, w.1)) =
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) := by
    have hmul := ((supportCondFunc_eval_one P_red).symm.trans (hg_eq ⟨1, by omega⟩)).trans
      ((h_sum_fin ⟨1, by omega⟩).symm.trans (supportCondFunc_eval_one P_fin))
    exact (mul_right_cancel₀ hlog2_pos.ne' hmul).trans h_fin_1
  have h_red_2 : condEntropyBase2 (P_red.map fun w ↦ (w.2.2, w.1)) =
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.2, w.1)) := by
    have hmul := ((supportCondFunc_eval_two P_red).symm.trans (hg_eq ⟨2, by omega⟩)).trans
      ((h_sum_fin ⟨2, by omega⟩).symm.trans (supportCondFunc_eval_two P_fin))
    exact (mul_right_cancel₀ hlog2_pos.ne' hmul).trans h_fin_2
  exact exists_reduced_aux_pmf_step (finCongr hdim) P_red PUXY hP_red_snd h_red_0 h_red_1 h_red_2

/-- Cardinality reduction (`main.tex` Section V-C, via `exists_joint_pmf_support_representation`):
minimizing `wakStrongConverseObj` over all finite auxiliary alphabets $\mathrm{Fin}\,m$ equals
minimizing over $\mathrm{Fin}\,(|\mathcal{X}||\mathcal{Y}| + 2)$. -/
theorem wakStrongConverseExpUnbounded_eq_wakStrongConverseExp {X Y : Type*}
    [Fintype X] [Fintype Y] (R₁ R₂ : ℝ) (P : PMF (X × Y)) :
    wakStrongConverseExpUnbounded R₁ R₂ P = wakStrongConverseExp R₁ R₂ P := by
  let m₀ := Fintype.card X * Fintype.card Y + 2
  rw [wakStrongConverseExpUnbounded_def, wakStrongConverseExp_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨PUXY, hsupp, hR₁, hv⟩ ↦ ⟨m₀, PUXY, hsupp, hR₁, hv⟩⟩
  rintro ⟨m, PUXY, hsupp, hR₁, rfl⟩
  obtain ⟨PUXY', hsnd, hHXU, hcmi, hmi⟩ := exists_reduced_aux_pmf PUXY
  have hsupp' : ∀ (x : X) (y : Y), (PUXY'.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0 := by
    rw [hsnd]; exact hsupp
  refine ⟨PUXY', hsupp', hHXU.le.trans hR₁, ?_⟩
  rw [wakStrongConverseObj_def, wakStrongConverseObj_def,
    klDiv_joint_condMarg_eq_add_condMutualInfo PUXY' P hsupp',
    klDiv_joint_condMarg_eq_add_condMutualInfo PUXY P hsupp, hsnd, hcmi, hmi]

private lemma condEntropyBase2_le_logb_card_fiber {X Y : Type*} [Fintype X] [Fintype Y]
    (Q : PMF (X × Y)) (M : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter fun x : X ↦ Q (x, y) ≠ 0).card ≤ M) :
    condEntropyBase2 Q ≤ Real.logb 2 M := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [condEntropyBase2_eq_condEntropyReal_div_log_two, Real.logb]
  refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
  rw [condEntropyReal_def]
  have hy_bound : ∀ y : Y,
      (∑ x : X, Real.negMulLog (Q.toMeasure.real {(x, y)}) -
        Real.negMulLog (Q.toMeasure.snd.real {y})) ≤
        (Q.toMeasure.snd.real {y}) * Real.log M := fun y ↦ by
    have hsnd_y : Q.toMeasure.snd.real {y} = ∑ x : X, (Q (x, y)).toReal := by
      rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
        show Prod.snd ⁻¹' ({y} : Set Y) =
          ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
          ext ⟨x', y'⟩; simp [eq_comm],
        ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
        Finset.sum_product_right, Finset.sum_singleton]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hxy_real : ∀ x : X, Q.toMeasure.real {(x, y)} = (Q (x, y)).toReal := fun x ↦ by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp_rw [hxy_real, hsnd_y]
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) ↦
        ENNReal.toReal_nonneg (a := Q (x, y))) with hsum0 | hsum_pos
    · have hq0 : ∀ x : X, (Q (x, y)).toReal = 0 := fun x ↦ by
        have hle := Finset.single_le_sum (fun x' _ ↦ ENNReal.toReal_nonneg (a := Q (x', y)))
          (Finset.mem_univ x)
        linarith [ENNReal.toReal_nonneg (a := Q (x, y))]
      simp [hq0]
    · let S := Finset.univ.filter fun x : X ↦ Q (x, y) ≠ 0
      have hS_ne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hall0 : ∀ x : X, (Q (x, y)).toReal = 0 := fun x ↦ by
          have hx : Q (x, y) = 0 := by
            by_contra hne
            have hmem : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
            rw [hemp] at hmem
            exact Finset.notMem_empty x hmem
          simp [hx]
        have hsum_z : ∑ x : X, (Q (x, y)).toReal = 0 := Finset.sum_eq_zero fun x _ ↦ hall0 x
        linarith
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
      have hsum_S : ∑ x ∈ S, (Q (x, y)).toReal = ∑ x : X, (Q (x, y)).toReal :=
        Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
          have hq : Q (x, y) = 0 := by
            by_contra hne
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
          simp [hq]
      have hsum_negMulLog : ∑ x : X, Real.negMulLog (Q (x, y)).toReal =
          ∑ x ∈ S, Real.negMulLog (Q (x, y)).toReal :=
        (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
          have hq : Q (x, y) = 0 := by
            by_contra hne
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
          simp [hq]).symm
      rw [hsum_negMulLog, ← hsum_S]
      set c := ∑ x ∈ S, (Q (x, y)).toReal
      have hjensen := Real.concaveOn_negMulLog.le_map_sum
        (t := S) (w := fun _ ↦ (S.card : ℝ)⁻¹) (p := fun x ↦ (Q (x, y)).toReal)
        (fun _ _ ↦ inv_nonneg.mpr hS_pos.le)
        (by simp [hS_ne.card_pos.ne'])
        (fun _ _ ↦ Set.mem_Ici.mpr ENNReal.toReal_nonneg)
      simp only [smul_eq_mul, ← Finset.mul_sum, Real.negMulLog, mul_neg,
        neg_mul] at hjensen
      have hmul := mul_le_mul_of_nonneg_left hjensen hS_pos.le
      rw [Finset.mul_sum, Finset.mul_sum] at hmul
      simp only [mul_neg, ← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul] at hmul
      have hcard_le : Real.log (S.card : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log hS_pos (Nat.cast_le.mpr (hfib y))
      have hc_pos : 0 < c := by linarith [hsum_S]
      have hc_le : c * Real.log (S.card : ℝ) ≤ c * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_le hc_pos.le
      have hsum_neg_eq : (∑ x ∈ S, -((Q (x, y)).toReal * Real.log (Q (x, y)).toReal)) =
          ∑ x ∈ S, Real.negMulLog (Q (x, y)).toReal := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [Real.negMulLog]
      have hneg_c : -(c * Real.log c) = Real.negMulLog c := by simp [Real.negMulLog]
      have harg_one : (S.card : ℝ) * ∑ i ∈ S, (S.card : ℝ)⁻¹ * (Q (i, y)).toReal = c := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul]
      have harg_inv : ∑ i ∈ S, (S.card : ℝ)⁻¹ * (Q (i, y)).toReal = (S.card : ℝ)⁻¹ * c := by
        rw [← Finset.mul_sum]
      rw [harg_one, harg_inv] at hmul
      have hsum_rhs : -((c * Real.log ((S.card : ℝ)⁻¹ * c))) =
          -(c * Real.log c) + c * Real.log (S.card : ℝ) := by
        rw [Real.log_mul (inv_ne_zero hS_pos.ne') hc_pos.ne', Real.log_inv]; ring
      linarith [hmul, hc_le, hsum_rhs, hsum_neg_eq, hneg_c]
  calc
    ∑ y : Y, ∑ x : X, Q.toMeasure.real {(x, y)} *
        Real.log (Q.toMeasure.snd.real {y} / Q.toMeasure.real {(x, y)})
      = ∑ y : Y, (∑ x : X, Real.negMulLog (Q.toMeasure.real {(x, y)}) -
          Real.negMulLog (Q.toMeasure.snd.real {y})) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hsnd_y : Q.toMeasure.snd.real {y} = ∑ x : X, Q.toMeasure.real {(x, y)} := by
          rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
            show Prod.snd ⁻¹' ({y} : Set Y) =
              ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
              ext ⟨x', y'⟩; simp [eq_comm],
            ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
            Finset.sum_product_right, Finset.sum_singleton]
          rfl
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q.toMeasure.snd {y})) with hy0 | hy_pos
        · have hyr0 : Q.toMeasure.snd.real {y} = 0 := hy0.symm
          have hx0 : ∀ x : X, Q.toMeasure.real {(x, y)} = 0 := fun x ↦ by
            have hle := Finset.single_le_sum (f := fun x' : X ↦ Q.toMeasure.real {(x', y)})
              (fun x' _ ↦ ENNReal.toReal_nonneg (a := Q.toMeasure {(x', y)})) (Finset.mem_univ x)
            have hnn : 0 ≤ Q.toMeasure.real {(x, y)} := ENNReal.toReal_nonneg
            linarith
          simp [hyr0, hx0]
        · have hy_sum : Real.negMulLog (Q.toMeasure.snd.real {y}) =
              ∑ x : X, Q.toMeasure.real {(x, y)} * (-Real.log (Q.toMeasure.snd.real {y})) := by
            rw [← Finset.sum_mul, ← hsnd_y, Real.negMulLog]; ring
          rw [hy_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rcases eq_or_lt_of_le
            (ENNReal.toReal_nonneg (a := Q.toMeasure {(x, y)})) with hx0 | hx_pos
          · have hxr0 : Q.toMeasure.real {(x, y)} = 0 := hx0.symm
            simp [hxr0]
          · have hyr_pos : 0 < Q.toMeasure.snd.real {y} := hy_pos
            have hxr_pos : 0 < Q.toMeasure.real {(x, y)} := hx_pos
            simp only [Real.negMulLog]
            rw [Real.log_div hyr_pos.ne' hxr_pos.ne']
            ring
    _ ≤ ∑ y : Y, (Q.toMeasure.snd.real {y}) * Real.log M :=
        Finset.sum_le_sum fun y _ ↦ hy_bound y
    _ = (∑ y : Y, Q.toMeasure.snd.real {y}) * Real.log M := (Finset.sum_mul _ _ _).symm
    _ = Real.log M := by
        have hsum_real :
            (∑ y : Y, Q.toMeasure.snd.real {y}) = (∑ y : Y, Q.toMeasure.snd {y}).toReal := by
          simp_rw [Measure.real]
          exact (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _).symm
        have huniv : (∑ y : Y, Q.toMeasure.snd {y}) = Q.toMeasure.snd Set.univ := by
          rw [sum_measure_singleton]; simp
        rw [hsum_real, huniv, measure_univ, ENNReal.toReal_one, one_mul]

/-- Non-asymptotic converse bound (Eq. (55), `main.tex:912–913`): for any block length `n ≥ 1` and
nonnegative rates `0 ≤ R₁, 0 ≤ R₂`,
$F(R_1, R_2 \mid P_{XY}) \le G^{(n)}(R_1, R_2 \mid P_{X^n Y^n})$. -/
theorem wakStrongConverseExp_le_wakExponentN {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {n : ℕ} (hn : 1 ≤ n) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (P : PMF (X × Y)) :
    wakStrongConverseExp R₁ R₂ P ≤ wakExponentN n R₁ R₂ P := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Pn : PMF ((Fin n → X) × (Fin n → Y)) :=
    (PMF.pi (fun _ : Fin n ↦ P)).map fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
  let e : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
    { toFun := fun z i ↦ (z.1 i, z.2 i)
      invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hPn_apply : ∀ z : (Fin n → X) × (Fin n → Y), Pn z = PMF.pi (fun _ : Fin n ↦ P) (e z) := by
    intro z
    dsimp only [Pn]
    rw [PMF.map_apply, tsum_eq_single (e z)]
    · simp [e]
    · intro w hw
      have hne : z ≠ (fun i ↦ (w i).1, fun i ↦ (w i).2) := by
        intro h
        apply hw
        funext i
        have h1 : z.1 i = (w i).1 := congrFun (congrArg Prod.fst h) i
        have h2 : z.2 i = (w i).2 := congrFun (congrArg Prod.snd h) i
        exact Prod.ext h1.symm h2.symm
      simp [hne]
  have hne : {v : ℝ | ∃ (M₁ M₂ : ℕ) (C : WAKCode X Y n M₁ M₂),
      0 < M₁ ∧ 0 < M₂ ∧
      (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) ∧
      (M₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) ∧
      0 < wakCorrectProb P C ∧
      v = (-1 / (n : ℝ)) * Real.logb 2 (wakCorrectProb P C)}.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := P.support_nonempty
    let C₀ : WAKCode X Y n 1 1 :=
      { enc₁ := fun _ ↦ 0
        enc₂ := fun _ ↦ 0
        dec := fun _ _ ↦ w₀.1 }
    have hmem₀ : (fun _ : Fin n ↦ w₀.1, fun _ : Fin n ↦ w₀.2) ∈ wakCorrectSet C₀ := by
      rw [wakCorrectSet_def]; simp [C₀]
    have hc_pos : 0 < wakCorrectProb P C₀ := by
      rw [wakCorrectProb_def]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hmem₀)
      rw [PMF.pi_apply, ENNReal.toReal_prod]
      exact Finset.prod_pos fun _ _ ↦ ENNReal.toReal_pos hw₀ (PMF.apply_ne_top _ _)
    refine ⟨(-1 / (n : ℝ)) * Real.logb 2 (wakCorrectProb P C₀), 1, 1, C₀,
      Nat.one_pos, Nat.one_pos, ?_, ?_, hc_pos, rfl⟩
    · simp only [Nat.cast_one]
      exact Real.one_le_rpow one_le_two (mul_nonneg hn_pos.le hR₁)
    · simp only [Nat.cast_one]
      exact Real.one_le_rpow one_le_two (mul_nonneg hn_pos.le hR₂)
  rw [wakExponentN_def]
  refine le_csInf hne ?_
  rintro v ⟨M₁, M₂, C, hM₁, hM₂, hM₁_rate, hM₂_rate, hc_pos, rfl⟩
  let E := wakCorrectSet C
  have hE_sum : ∑ z ∈ E, (Pn z).toReal = wakCorrectProb P C := by
    rw [wakCorrectProb_def]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [hPn_apply]; rfl
  have hE_pos : 0 < ∑ z ∈ E, (Pn z).toReal := hE_sum.symm ▸ hc_pos
  let Q := condEventPMF Pn E hE_pos
  have hQ_supp : ∀ z, Q z ≠ 0 → PMF.pi (fun _ : Fin n ↦ P) (e z) ≠ 0 := by
    intro z hz
    rw [← hPn_apply]
    exact (condEventPMF_support Pn E hE_pos hz).2
  have hkl_Q : klDivBase2 (Q.map e) (PMF.pi (fun _ : Fin n ↦ P)) =
      -Real.logb 2 (wakCorrectProb P C) := by
    have hmap : klDivBase2 (Q.map e) (PMF.pi (fun _ : Fin n ↦ P)) = klDivBase2 Q Pn := by
      rw [klDivBase2_eq_sum, klDivBase2_eq_sum,
        ← e.sum_comp fun w ↦ ((Q.map e) w).toReal *
          Real.logb 2 (((Q.map e) w).toReal / (PMF.pi (fun _ : Fin n ↦ P) w).toReal)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hPn_apply]
      congr 2
      · rw [PMF.map_apply, tsum_eq_single z]
        · simp
        · intro z' hz'; simp [show e z ≠ e z' by intro h; exact hz' (e.injective h).symm]
      · congr 1
        rw [PMF.map_apply, tsum_eq_single z]
        · simp
        · intro z' hz'; simp [show e z ≠ e z' by intro h; exact hz' (e.injective h).symm]
    rw [hmap, klDivBase2_condEventPMF_eq, hE_sum]
  obtain ⟨m, PUXY, _, hPUXY_supp, h_HXU, h_ineq1, h_ineq2⟩ :=
    exists_singleLetter_of_joint_sideInfo hn hM₂ P Q hQ_supp C.enc₂
  have h_HX_M₂ : condEntropyBase2 (Q.map fun z ↦ (z.1, C.enc₂ z.2)) ≤ Real.logb 2 M₁ := by
    refine condEntropyBase2_le_logb_card_fiber _ M₁ fun m₂ ↦ ?_
    have hsub :
        (Finset.univ.filter fun x : Fin n → X ↦ (Q.map fun z ↦ (z.1, C.enc₂ z.2)) (x, m₂) ≠ 0) ⊆
        Finset.univ.image (fun m₁ : Fin M₁ ↦ C.dec (m₁, m₂)) := by
      intro x hx
      have hne0 := (Finset.mem_filter.mp hx).2
      rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff] at hne0
      push Not at hne0
      obtain ⟨z, hz⟩ := hne0
      split_ifs at hz with hp
      · obtain ⟨hzE, _⟩ := condEventPMF_support Pn E hE_pos hz
        have hdec : C.dec (C.enc₁ z.1, C.enc₂ z.2) = z.1 := by
          have hzE' : z ∈ wakCorrectSet C := hzE
          rw [wakCorrectSet_def] at hzE'
          exact (Finset.mem_filter.mp hzE').2
        have hxm : x = C.dec (C.enc₁ z.1, m₂) := by
          have hp1 : x = z.1 := (Prod.mk.inj hp).1
          have hp2 : m₂ = C.enc₂ z.2 := (Prod.mk.inj hp).2
          rw [hp1, hp2, hdec]
        exact Finset.mem_image.mpr ⟨C.enc₁ z.1, Finset.mem_univ _, hxm.symm⟩
      · exact absurd rfl hz
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hlogM₁ : Real.logb 2 M₁ / (n : ℝ) ≤ R₁ := by
    rw [div_le_iff₀ hn_pos, mul_comm]
    calc
      Real.logb 2 M₁ ≤ Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) * R₁)) :=
        (Real.logb_le_logb one_lt_two (Nat.cast_pos.mpr hM₁)
          (lt_of_lt_of_le (Nat.cast_pos.mpr hM₁) hM₁_rate)).mpr hM₁_rate
      _ = (n : ℝ) * R₁ := Real.logb_rpow zero_lt_two one_lt_two.ne'
  have hlogM₂ : Real.logb 2 M₂ / (n : ℝ) ≤ R₂ := by
    rw [div_le_iff₀ hn_pos, mul_comm]
    calc
      Real.logb 2 M₂ ≤ Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) * R₂)) :=
        (Real.logb_le_logb one_lt_two (Nat.cast_pos.mpr hM₂)
          (lt_of_lt_of_le (Nat.cast_pos.mpr hM₂) hM₂_rate)).mpr hM₂_rate
      _ = (n : ℝ) * R₂ := Real.logb_rpow zero_lt_two one_lt_two.ne'
  have hR₁_cond : condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁ :=
    h_HXU.trans ((div_le_div_of_nonneg_right h_HX_M₂ hn_pos.le).trans hlogM₁)
  have hobj_le :
      wakStrongConverseObj PUXY P R₂ ≤ (-1 / (n : ℝ)) * Real.logb 2 (wakCorrectProb P C) := by
    rw [wakStrongConverseObj_def, klDiv_joint_condMarg_eq_add_condMutualInfo PUXY P hPUXY_supp]
    have hdiv_eq : klDivBase2 (Q.map e) (PMF.pi (fun _ : Fin n ↦ P)) / (n : ℝ) =
        (-1 / (n : ℝ)) * Real.logb 2 (wakCorrectProb P C) := by
      rw [hkl_Q]; ring
    rcases le_total (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂) 0 with hle | hge
    · rw [max_eq_right hle, add_zero]
      exact h_ineq1.trans_eq hdiv_eq
    · rw [max_eq_left hge]
      have hmi_le : jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂ ≤
          jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - Real.logb 2 M₂ / (n : ℝ) := by
        linarith [hlogM₂]
      linarith [h_ineq2.trans_eq hdiv_eq]
  rw [← wakStrongConverseExpUnbounded_eq_wakStrongConverseExp, wakStrongConverseExpUnbounded_def]
  have hbdd_unb : BddBelow {v : ℝ | ∃ (m : ℕ) (PUXY : PMF (Fin m × X × Y)),
      (∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
      v = wakStrongConverseObj PUXY P R₂} := by
    refine ⟨0, ?_⟩
    rintro w ⟨m', Q', hsupp', _, rfl⟩
    exact wakStrongConverseObj_nonneg Q' P R₂ hsupp'
  exact (csInf_le hbdd_unb ⟨m, PUXY, hPUXY_supp, hR₁_cond, rfl⟩).trans hobj_le

/-- Finite-blocklength WAK exponent is nonnegative for `n ≥ 1`. -/
lemma wakExponentN_nonneg {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    {n : ℕ} (hn : 1 ≤ n) (R₁ R₂ : ℝ) (P : PMF (X × Y)) :
    0 ≤ wakExponentN n R₁ R₂ P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [wakExponentN_def]
  refine Real.sInf_nonneg ?_
  rintro v ⟨M₁, M₂, C, _, _, _, _, hpc, rfl⟩
  have hlog : Real.logb 2 (wakCorrectProb P C) ≤ 0 :=
    Real.logb_nonpos one_lt_two hpc.le (wakCorrectProb_le_one P C)
  exact mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn_pos.le) hlog

/-- Non-asymptotic exponential strong converse bound (Eq. (55), `main.tex:912–913`): for any
block length `n ≥ 1`, nonnegative rates `0 ≤ R₁, 0 ≤ R₂`, and any code `C : WAKCode X Y n M₁ M₂`
satisfying `M₁ ≤ 2^{n R₁}` and `M₂ ≤ 2^{n R₂}` (`0 < M₁, 0 < M₂`),
$P_{\mathrm{c}}(C \mid P_{X^n Y^n}) \le 2^{-n F(R_1, R_2 \mid P_{XY})}$. -/
theorem wakCorrectProb_le_exp_neg_mul_wakStrongConverseExp {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {n M₁ M₂ : ℕ} (hn : 1 ≤ n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hM₁_rate : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁))
    (hM₂_rate : (M₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂))
    (P : PMF (X × Y)) (C : WAKCode X Y n M₁ M₂) :
    wakCorrectProb P C ≤ (2 : ℝ) ^ (-(n : ℝ) * wakStrongConverseExp R₁ R₂ P) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le (wakCorrectProb_nonneg P C) with hpc0 | hpc_pos
  · rw [← hpc0]; exact (Real.rpow_pos_of_pos zero_lt_two _).le
  · have hbdd : BddBelow {v : ℝ | ∃ (M₁' M₂' : ℕ) (C' : WAKCode X Y n M₁' M₂'),
        0 < M₁' ∧ 0 < M₂' ∧
        (M₁' : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) ∧
        (M₂' : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) ∧
        0 < wakCorrectProb P C' ∧
        v = (-1 / (n : ℝ)) * Real.logb 2 (wakCorrectProb P C')} := by
      refine ⟨0, ?_⟩
      rintro v ⟨M₁', M₂', C', _, _, _, _, hcp', rfl⟩
      have hlog : Real.logb 2 (wakCorrectProb P C') ≤ 0 := by
        rw [← Real.logb_one (b := 2)]
        exact (Real.logb_le_logb one_lt_two hcp' one_pos).mpr (wakCorrectProb_le_one P C')
      have hdiv : (-1 / (n : ℝ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hn_pos.le
      have hprod : 0 ≤ (-1 / (n : ℝ)) * Real.logb 2 (wakCorrectProb P C') :=
        mul_nonneg_of_nonpos_of_nonpos hdiv hlog
      exact hprod
    have hF_le : wakStrongConverseExp R₁ R₂ P ≤
        (-1 / (n : ℝ)) * Real.logb 2 (wakCorrectProb P C) :=
      (wakStrongConverseExp_le_wakExponentN hn hR₁ hR₂ P).trans
        (csInf_le hbdd ⟨M₁, M₂, C, hM₁, hM₂, hM₁_rate, hM₂_rate, hpc_pos, rfl⟩)
    have hlog_le : Real.logb 2 (wakCorrectProb P C) ≤
        -(n : ℝ) * wakStrongConverseExp R₁ R₂ P := by
      have hmul := mul_le_mul_of_nonneg_left hF_le hn_pos.le
      have hrew : (n : ℝ) * ((-1 / (n : ℝ)) * Real.logb 2 (wakCorrectProb P C)) =
          -Real.logb 2 (wakCorrectProb P C) := by
        field_simp [hn_pos.ne']
      linarith
    calc
      wakCorrectProb P C = (2 : ℝ) ^ Real.logb 2 (wakCorrectProb P C) :=
        (Real.rpow_logb zero_lt_two one_lt_two.ne' hpc_pos).symm
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) * wakStrongConverseExp R₁ R₂ P) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hlog_le

/-- Asymptotic $\liminf$ converse bound (Theorem 2, Eq. (57), `main.tex:924`): for
nonnegative rates `0 ≤ R₁, 0 ≤ R₂`,
$F(R_1, R_2 \mid P_{XY}) \le \liminf_{n\to\infty} G^{(n+1)}(R_1, R_2 \mid P_{X^{n+1} Y^{n+1}})$. -/
theorem wakStrongConverseExp_le_liminf_wakExponentN {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (P : PMF (X × Y)) :
    wakStrongConverseExp R₁ R₂ P ≤
      Filter.liminf (fun n ↦ wakExponentN (n + 1) R₁ R₂ P) Filter.atTop := by
  classical
  refine Filter.le_liminf_of_le ?_ (Filter.Eventually.of_forall fun n ↦
    wakStrongConverseExp_le_wakExponentN (Nat.succ_pos n) hR₁ hR₂ P)
  obtain ⟨w₀, hw₀⟩ := P.support_nonempty
  have hp0_pos : 0 < (P w₀).toReal := ENNReal.toReal_pos hw₀ (PMF.apply_ne_top P w₀)
  refine Filter.isCoboundedUnder_ge_of_le atTop (x := -Real.logb 2 (P w₀).toReal) fun n ↦ ?_
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  let Cn : WAKCode X Y (n + 1) 1 1 :=
    { enc₁ := fun _ ↦ 0
      enc₂ := fun _ ↦ 0
      dec := fun _ _ ↦ w₀.1 }
  have hmemn : (fun _ : Fin (n + 1) ↦ w₀.1, fun _ : Fin (n + 1) ↦ w₀.2) ∈ wakCorrectSet Cn := by
    rw [wakCorrectSet_def]; simp [Cn]
  have hcpn_ge : (P w₀).toReal ^ (n + 1) ≤ wakCorrectProb P Cn := by
    rw [wakCorrectProb_def]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hmemn)
    rw [PMF.pi_apply, ENNReal.toReal_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, le_refl]
  have hcpn_pos : 0 < wakCorrectProb P Cn := lt_of_lt_of_le (pow_pos hp0_pos _) hcpn_ge
  have hbdd : BddBelow {v : ℝ | ∃ (M₁ M₂ : ℕ) (C : WAKCode X Y (n + 1) M₁ M₂),
      0 < M₁ ∧ 0 < M₂ ∧
      (M₁ : ℝ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R₁) ∧
      (M₂ : ℝ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R₂) ∧
      0 < wakCorrectProb P C ∧
      v = (-1 / ((n + 1 : ℕ) : ℝ)) * Real.logb 2 (wakCorrectProb P C)} := by
    refine ⟨0, ?_⟩
    rintro v ⟨_, _, C', _, _, _, _, hcp', rfl⟩
    exact mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn_pos.le)
      (Real.logb_nonpos one_lt_two hcp'.le (wakCorrectProb_le_one P C'))
  have hm1_rate : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R₁) := by
    simpa only [Nat.cast_one] using Real.one_le_rpow one_le_two (mul_nonneg hn_pos.le hR₁)
  have hm2_rate : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R₂) := by
    simpa only [Nat.cast_one] using Real.one_le_rpow one_le_two (mul_nonneg hn_pos.le hR₂)
  have hinf_le : wakExponentN (n + 1) R₁ R₂ P ≤
      (-1 / ((n + 1 : ℕ) : ℝ)) * Real.logb 2 (wakCorrectProb P Cn) := by
    rw [wakExponentN_def]
    exact csInf_le hbdd ⟨1, 1, Cn, Nat.one_pos, Nat.one_pos, hm1_rate, hm2_rate, hcpn_pos, rfl⟩
  have hlog_ge : ((n + 1 : ℕ) : ℝ) * Real.logb 2 (P w₀).toReal ≤
      Real.logb 2 (wakCorrectProb P Cn) := by
    have h1 : Real.logb 2 ((P w₀).toReal ^ (n + 1)) ≤ Real.logb 2 (wakCorrectProb P Cn) :=
      (Real.logb_le_logb one_lt_two (pow_pos hp0_pos _) hcpn_pos).mpr hcpn_ge
    rwa [Real.logb_pow] at h1
  have hbound : (-1 / ((n + 1 : ℕ) : ℝ)) * Real.logb 2 (wakCorrectProb P Cn) ≤
      -Real.logb 2 (P w₀).toReal := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hn_pos.le)
    have hrew1 : (((n + 1 : ℕ) : ℝ)⁻¹) * (((n + 1 : ℕ) : ℝ) * Real.logb 2 (P w₀).toReal) =
        Real.logb 2 (P w₀).toReal := by
      field_simp [hn_pos.ne']
    have hrew2 : (-1 / ((n + 1 : ℕ) : ℝ)) * Real.logb 2 (wakCorrectProb P Cn) =
        -((((n + 1 : ℕ) : ℝ)⁻¹) * Real.logb 2 (wakCorrectProb P Cn)) := by
      ring
    linarith
  exact hinf_le.trans hbound

end CardinalityAndConverse

end Papers.arxiv_2209_10275
