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

public import Papers.arxiv_2209_10275.Direct

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Non-Encoded Side Information Strong Converse Exponent (Corollary 3)

Formalization of Section III-B of Takeuchi and Watanabe (`arXiv:2209.10275`):

- **Corollary 3**: When the side-information rate satisfies
  $R_2 \ge \log_2 |\mathcal{Y}|$ and $0 \le R_1$, the WAK strong converse exponent reduces to the
  non-encoded side information exponent
  $$G(R_1, R_2 \mid P_{XY}) = F_{\mathrm{NE}}(R_1 \mid P_{XY}) =
    \inf_{P_{\tilde{X}\tilde{Y}}} \{ D(P_{\tilde{X}\tilde{Y}} \Vert P_{XY}) +
    |H(\tilde{X} \mid \tilde{Y}) - R_1|^+ \}.$$

## Main declarations

- `Papers.arxiv_2209_10275.wakNonEncodedExp`: Non-encoded side information exponent
  $F_{\mathrm{NE}}(R_1 \mid P_{XY})$.
- `Papers.arxiv_2209_10275.wakNonEncodedExp_def`: definitional unfolding of
  `wakNonEncodedExp`.
- `Papers.arxiv_2209_10275.tendsto_wakExponentN_wakNonEncodedExp`: convergence
  $\lim_{n \to \infty} G^{(n)}(R_1, R_2 \mid P_{X^n Y^n}) = F_{\mathrm{NE}}(R_1 \mid P_{XY})$
  for $R_2 \ge \log_2 |\mathcal{Y}|$.
- `Papers.arxiv_2209_10275.wakExponent_eq_wakNonEncodedExp`: Corollary 3 (Eq. (8)).

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Section III-B):
  - Eq. (7) (`main.tex:408`) & Corollary 3 (Eq. (8), `main.tex:413–418`): `wakNonEncodedExp`,
    `tendsto_wakExponentN_wakNonEncodedExp`, `wakExponent_eq_wakNonEncodedExp`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory

namespace Papers.arxiv_2209_10275

/-! ### Non-Encoded Side Information Exponent (Corollary 3) -/

section NonEncodedSideInfo

private lemma toReal_map_apply_eq_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (P : PMF α) (f : α → β) (b : β) :
    (P.map f b).toReal = ∑ a : α, if f a = b then (P a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ by
      split_ifs <;> [exact P.apply_ne_top a; exact ENNReal.zero_ne_top])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : b = f a
  · simp [h]
  · simp [h, eq_comm]

/-- Strong converse exponent for source coding with non-encoded side information (Eq. (7),
`main.tex:408`):
$$F_{\mathrm{NE}}(R_1 \mid P_{XY}) =
\inf_{P_{\tilde{X}\tilde{Y}} \in \mathcal{P}(\mathcal{X} \times \mathcal{Y})}
\left\{ D(P_{\tilde{X}\tilde{Y}} \Vert P_{XY}) +
|H(\tilde{X} \mid \tilde{Y}) - R_1|^+ \right\}.$$ -/
def wakNonEncodedExp {X Y : Type*} [Fintype X] [Fintype Y]
    (R₁ : ℝ) (P : PMF (X × Y)) : ℝ :=
  sInf {v : ℝ | ∃ (PXY' : PMF (X × Y)),
    (∀ (x : X) (y : Y), PXY' (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
    v = klDivBase2 PXY' P + max (condEntropyBase2 PXY' - R₁) 0}

/-- Definitional unfolding of `wakNonEncodedExp`. -/
lemma wakNonEncodedExp_def {X Y : Type*} [Fintype X] [Fintype Y]
    (R₁ : ℝ) (P : PMF (X × Y)) :
    wakNonEncodedExp R₁ P = sInf {v : ℝ | ∃ (PXY' : PMF (X × Y)),
      (∀ (x : X) (y : Y), PXY' (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
      v = klDivBase2 PXY' P + max (condEntropyBase2 PXY' - R₁) 0} := rfl

private lemma wakNonEncodedExp_bddBelow {X Y : Type*} [Fintype X] [Fintype Y]
    (R₁ : ℝ) (P : PMF (X × Y)) :
    BddBelow {v : ℝ | ∃ (PXY' : PMF (X × Y)),
      (∀ (x : X) (y : Y), PXY' (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
      v = klDivBase2 PXY' P + max (condEntropyBase2 PXY' - R₁) 0} := by
  refine ⟨0, ?_⟩
  rintro v ⟨PXY', hsupp, rfl⟩
  have hkl := klDivBase2_nonneg PXY' P fun w hw ↦ hsupp w.1 w.2 hw
  have hmax : 0 ≤ max (condEntropyBase2 PXY' - R₁) 0 := le_max_right _ _
  linarith

private lemma pmfShannonEntropyReal_comp_inj_ne {α β : Type*} [Fintype α] [Fintype β]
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
      split_ifs with heq
      · exact absurd heq (fun h ↦ hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h.symm⟩))
      · rfl
    simp [hpb]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hzero,
    Finset.sum_image (fun a₁ _ a₂ _ h ↦ hf h)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 2
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha'
    split_ifs with heq
    · exact absurd heq (fun h ↦ ha' (hf h).symm)
    · rfl

private lemma condEntropyBase2_comp_right_inj_ne {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (P : PMF (α × β)) {f : β → γ} (hf : Function.Injective f) :
    condEntropyBase2 (P.map fun p ↦ (p.1, f p.2)) = condEntropyBase2 P := by
  rw [condEntropyBase2_def, condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
    jointEntropyBase2_def, jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def]
  have hf' : Function.Injective (fun p : α × β ↦ (p.1, f p.2)) :=
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (hf (Prod.mk.inj h).2)
  have hsnd : (P.map fun p : α × β ↦ (p.1, f p.2)).map Prod.snd = (P.map Prod.snd).map f := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [hsnd, pmfShannonEntropyReal_comp_inj_ne P hf',
    pmfShannonEntropyReal_comp_inj_ne (P.map Prod.snd) hf]

private lemma condEntropyBase2_triple_le_fst {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (PUXY : PMF (U × X × Y)) :
    condEntropyBase2 (PUXY.map fun z ↦ (z.2.1, (z.1, z.2.2))) ≤
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) := by
  have hcmi := condMutualInfoBase2_nonneg (PUXY.map fun z ↦ (z.2.2, z.2.1, z.1))
  rw [condMutualInfoBase2_def] at hcmi
  have h1 : (PUXY.map fun z ↦ (z.2.2, z.2.1, z.1)).map Prod.snd =
      PUXY.map fun w ↦ (w.2.1, w.1) := by
    rw [PMF.map_comp]; rfl
  have h2 : (PUXY.map fun z ↦ (z.2.2, z.2.1, z.1)).map (fun w ↦ (w.2.1, (w.1, w.2.2))) =
      (PUXY.map fun z ↦ (z.2.1, (z.1, z.2.2))).map fun p ↦ (p.1, p.2.swap) := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [h1, h2, condEntropyBase2_comp_right_inj_ne _ Prod.swap_injective] at hcmi
  linarith

private lemma condEntropyBase2_det_emb_eq_zero {m : ℕ} {X Y : Type*} [Fintype X]
    (P : PMF (X × Y)) (emb : X → Fin m) (hemb : Function.Injective emb) :
    condEntropyBase2 ((P.map fun xy : X × Y ↦ (emb xy.1, xy)).map fun w ↦ (w.2.1, w.1)) = 0 := by
  have hcomp : (P.map fun xy : X × Y ↦ (emb xy.1, xy)).map (fun w ↦ (w.2.1, w.1)) =
      (P.map Prod.fst).map fun x : X ↦ (x, emb x) := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have hsnd : ((P.map Prod.fst).map fun x : X ↦ (x, emb x)).map Prod.snd =
      (P.map Prod.fst).map emb := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, condEntropyBase2_def, hsnd, jointEntropyBase2_def, jointEntropyBase2_def,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
    pmfShannonEntropyReal_comp_inj_ne (P.map Prod.fst) (fun x₁ x₂ h ↦ (Prod.mk.inj h).1),
    pmfShannonEntropyReal_comp_inj_ne (P.map Prod.fst) hemb,
    sub_self]

private lemma wakNonEncodedExp_le_wakStrongConverseExp {X Y : Type*} [Fintype X] [Fintype Y]
    {R₁ : ℝ} (hR₁ : 0 ≤ R₁) (R₂ : ℝ) (P : PMF (X × Y)) :
    wakNonEncodedExp R₁ P ≤ wakStrongConverseExp R₁ R₂ P := by
  classical
  rw [wakStrongConverseExp_def]
  refine le_csInf ?_ ?_
  · obtain ⟨w₀, _⟩ := P.support_nonempty
    have : Nonempty Y := ⟨w₀.2⟩
    have hY_pos : 1 ≤ Fintype.card Y := Fintype.card_pos
    let emb : X → Fin (Fintype.card X * Fintype.card Y + 2) := fun x ↦
      ⟨(Fintype.equivFin X x).1, by
        have hx := (Fintype.equivFin X x).2
        nlinarith⟩
    have hemb : Function.Injective emb := fun x₁ x₂ h ↦
      (Fintype.equivFin X).injective (Fin.ext (Fin.mk.inj h))
    let P₀ : PMF (Fin (Fintype.card X * Fintype.card Y + 2) × X × Y) :=
      P.map fun xy ↦ (emb xy.1, xy)
    have hP₀_snd : P₀.map Prod.snd = P := by
      dsimp only [P₀]; rw [PMF.map_comp]; exact PMF.map_id P
    refine ⟨wakStrongConverseObj P₀ P R₂, P₀, fun x y hxy ↦ by rwa [hP₀_snd] at hxy, ?_, rfl⟩
    rw [condEntropyBase2_det_emb_eq_zero P emb hemb]
    exact hR₁
  · rintro v ⟨PUXY, hsupp, hHXU, rfl⟩
    have hobj : klDivBase2 (PUXY.map Prod.snd) P +
        max (condEntropyBase2 (PUXY.map Prod.snd) - R₁) 0 ≤
        wakStrongConverseObj PUXY P R₂ := by
      rw [wakStrongConverseObj_def, klDiv_joint_condMarg_eq_add_condMutualInfo PUXY P hsupp]
      have hcmi : condEntropyBase2 (PUXY.map Prod.snd) - R₁ ≤ condMutualInfoBase2 PUXY := by
        have hle := condEntropyBase2_triple_le_fst PUXY
        rw [condMutualInfoBase2_def]
        linarith
      have hmax1 : max (condEntropyBase2 (PUXY.map Prod.snd) - R₁) 0 ≤ condMutualInfoBase2 PUXY :=
        max_le hcmi (condMutualInfoBase2_nonneg PUXY)
      have hmax2 : 0 ≤ max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂) 0 :=
        le_max_right _ _
      linarith
    exact (csInf_le (wakNonEncodedExp_bddBelow R₁ P)
      ⟨PUXY.map Prod.snd, hsupp, rfl⟩).trans hobj

private noncomputable def bernoulliBoolPMF_ne (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal lam else ENNReal.ofReal (1 - lam))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hlam0 (sub_nonneg.mpr hlam1), add_sub_cancel, ENNReal.ofReal_one])

private noncomputable def splitSideInfoPMF {X Y : Type*}
    (PXY' : PMF (X × Y)) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    PMF ((Option X × Y) × X × Y) :=
  (bernoulliBoolPMF_ne lam hlam0 hlam1).bind fun b ↦
    PXY'.map fun xy ↦ ((if b then some xy.1 else none, xy.2), xy)

private lemma splitSideInfoPMF_snd {X Y : Type*}
    (PXY' : PMF (X × Y)) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (splitSideInfoPMF PXY' lam hlam0 hlam1).map Prod.snd = PXY' := by
  dsimp only [splitSideInfoPMF]
  rw [PMF.map_bind]
  have hbranch : ∀ b : Bool,
      ((PXY'.map fun xy : X × Y ↦ ((if b then some xy.1 else none, xy.2), xy)).map Prod.snd) =
        PXY' := fun b ↦ by
    rw [PMF.map_comp]; exact PMF.map_id PXY'
  simp_rw [hbranch]
  exact PMF.bind_const _ _

private lemma splitSideInfoPMF_map_eval {X Y Z : Type*}
    (PXY' : PMF (X × Y)) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (f : (Option X × Y) × X × Y → Z) (z : Z) :
    (((splitSideInfoPMF PXY' lam hlam0 hlam1).map f) z).toReal =
      lam * ((PXY'.map fun xy : X × Y ↦ f ((some xy.1, xy.2), xy)) z).toReal +
        (1 - lam) * ((PXY'.map fun xy : X × Y ↦ f ((none, xy.2), xy)) z).toReal := by
  dsimp only [splitSideInfoPMF]
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [bernoulliBoolPMF_ne, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true,
    PMF.map_comp]
  rw [ENNReal.toReal_add
    (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlam1)]
  rfl

private lemma splitSideInfoPMF_condEntropy {X Y : Type*} [Fintype X] [Fintype Y]
    (PXY' : PMF (X × Y)) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    condEntropyBase2 ((splitSideInfoPMF PXY' lam hlam0 hlam1).map fun w ↦ (w.2.1, w.1)) =
      (1 - lam) * condEntropyBase2 PXY' := by
  classical
  let P₀ := splitSideInfoPMF PXY' lam hlam0 hlam1
  have h_u_some : ∀ (x : X) (y : Y),
      ((P₀.map Prod.fst) (some x, y)).toReal = lam * (PXY' (x, y)).toReal := fun x y ↦ by
    rw [splitSideInfoPMF_map_eval]
    dsimp only
    have htrue : (PXY'.map fun xy : X × Y ↦ (some xy.1, xy.2)) (some x, y) = PXY' (x, y) := by
      rw [PMF.map_apply, tsum_eq_single (x, y)]
      · simp
      · intro xy' hxy'
        split_ifs with heq
        · exact absurd heq (fun h ↦
            hxy' (Prod.ext (Option.some.inj (Prod.mk.inj h).1).symm (Prod.mk.inj h).2.symm))
        · rfl
    have hfalse : (PXY'.map fun xy : X × Y ↦ (none, xy.2)) (some x, y) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro xy'; simp
    rw [htrue, hfalse, ENNReal.toReal_zero, mul_zero, add_zero]
  have h_u_none : ∀ y : Y,
      ((P₀.map Prod.fst) (none, y)).toReal =
        (1 - lam) * ((PXY'.map Prod.snd) y).toReal := fun y ↦ by
    rw [splitSideInfoPMF_map_eval]
    have htrue : (PXY'.map fun xy : X × Y ↦ ((some xy.1, xy.2), xy).1) (none, y) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro xy'; simp
    have hfalse : ((PXY'.map fun xy : X × Y ↦ (((none : Option X), xy.2), xy).1) (none, y)).toReal =
        ((PXY'.map Prod.snd) y).toReal := by
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      congr 1; refine Finset.sum_congr rfl fun xy _ ↦ ?_; simp [Prod.ext_iff]
    rw [htrue, ENNReal.toReal_zero, mul_zero, zero_add, hfalse]
  have h_xu_some : ∀ (x x' : X) (y : Y),
      ((P₀.map fun w ↦ (w.2.1, w.1)) (x, (some x', y))).toReal =
        if x' = x then lam * (PXY' (x, y)).toReal else 0 := fun x x' y ↦ by
    rw [splitSideInfoPMF_map_eval]
    dsimp only
    have hfalse : (PXY'.map fun xy : X × Y ↦ (xy.1, (none, xy.2))) (x, (some x', y)) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro xy'; simp
    have htrue :
        ((PXY'.map fun xy : X × Y ↦ (xy.1, (some xy.1, xy.2))) (x, (some x', y))).toReal =
          if x' = x then (PXY' (x, y)).toReal else 0 := by
      by_cases hxx : x' = x
      · subst hxx
        simp only [↓reduceIte]
        rw [PMF.map_apply, tsum_eq_single (x', y)]
        · simp
        · intro xy' hxy'
          split_ifs with heq
          · exact absurd heq (fun h ↦
              hxy' (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj (Prod.mk.inj h).2).2.symm))
          · rfl
      · simp only [hxx, ↓reduceIte]
        have h0 : (PXY'.map fun xy : X × Y ↦ (xy.1, (some xy.1, xy.2))) (x, (some x', y)) = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]; intro xy'
          split_ifs with heq
          · have h1 := (Prod.mk.inj heq).1
            have h2 := Option.some.inj (Prod.mk.inj (Prod.mk.inj heq).2).1
            exact absurd (h2.trans h1.symm) hxx
          · rfl
        simp [h0]
    rw [hfalse, ENNReal.toReal_zero, mul_zero, add_zero, htrue]
    split_ifs <;> ring
  have h_xu_none : ∀ (x : X) (y : Y),
      ((P₀.map fun w ↦ (w.2.1, w.1)) (x, (none, y))).toReal =
        (1 - lam) * (PXY' (x, y)).toReal := fun x y ↦ by
    rw [splitSideInfoPMF_map_eval]
    have htrue : (PXY'.map fun xy : X × Y ↦
        (((some xy.1, xy.2), xy).2.1, ((some xy.1, xy.2), xy).1)) (x, (none, y)) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro xy'; simp
    have hfalse : (PXY'.map fun xy : X × Y ↦
        ((((none : Option X), xy.2), xy).2.1, (((none : Option X), xy.2), xy).1))
          (x, (none, y)) = PXY' (x, y) := by
      rw [PMF.map_apply, tsum_eq_single (x, y)]
      · simp
      · intro xy' hxy'
        split_ifs with heq
        · exact absurd heq (fun h ↦
            hxy' (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj (Prod.mk.inj h).2).2.symm))
        · rfl
    rw [htrue, ENNReal.toReal_zero, mul_zero, zero_add, hfalse]
  have hnegMul : ∀ (a p : ℝ), 0 ≤ a → 0 ≤ p →
      Real.negMulLog (a * p) = a * Real.negMulLog p + Real.negMulLog a * p := fun a p ha hp ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · rcases eq_or_lt_of_le hp with rfl | hp_pos
      · simp
      · simp only [Real.negMulLog]
        rw [Real.log_mul ha_pos.ne' hp_pos.ne']
        ring
  have htot_xy : ∑ x : X, ∑ y : Y, (PXY' (x, y)).toReal = 1 :=
    (Fintype.sum_prod_type (f := fun xy : X × Y ↦ (PXY' xy).toReal)).symm.trans
      PXY'.sum_toReal_eq_one
  have h_HU : pmfShannonEntropyReal (P₀.map Prod.fst) =
      Real.negMulLog lam + Real.negMulLog (1 - lam) +
        lam * pmfShannonEntropyReal PXY' +
        (1 - lam) * pmfShannonEntropyReal (PXY'.map Prod.snd) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_option]
    simp_rw [h_u_some, h_u_none,
      hnegMul lam _ hlam0 ENNReal.toReal_nonneg,
      hnegMul (1 - lam) _ (by linarith) ENNReal.toReal_nonneg,
      Finset.sum_add_distrib, ← Finset.mul_sum,
      htot_xy, (PXY'.map Prod.snd).sum_toReal_eq_one, mul_one]
    have h1 : (∑ x : X, ∑ y : Y, Real.negMulLog (PXY' (x, y)).toReal) =
        pmfShannonEntropyReal PXY' := by
      rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    have h2 : (∑ y : Y, Real.negMulLog ((PXY'.map Prod.snd) y).toReal) =
        pmfShannonEntropyReal (PXY'.map Prod.snd) := by
      rw [pmfShannonEntropyReal_def]
    rw [h1, h2]
    ring
  have h_HXU : pmfShannonEntropyReal (P₀.map fun w ↦ (w.2.1, w.1)) =
      Real.negMulLog lam + Real.negMulLog (1 - lam) +
        lam * pmfShannonEntropyReal PXY' + (1 - lam) * pmfShannonEntropyReal PXY' := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_option, h_xu_some, h_xu_none,
      Finset.sum_add_distrib]
    have h_some_part : (∑ x : X, ∑ x' : X, ∑ y : Y,
        Real.negMulLog (if x' = x then lam * (PXY' (x, y)).toReal else 0)) =
        lam * pmfShannonEntropyReal PXY' + Real.negMulLog lam := by
      have hsingle : ∀ x : X,
          (∑ x' : X, ∑ y : Y, Real.negMulLog (if x' = x then lam * (PXY' (x, y)).toReal else 0)) =
            ∑ y : Y, Real.negMulLog (lam * (PXY' (x, y)).toReal) := fun x ↦ by
        rw [Finset.sum_eq_single x]
        · simp
        · intro x' _ hx'; simp [hx']
        · intro h; exact absurd (Finset.mem_univ x) h
      simp_rw [hsingle, hnegMul lam _ hlam0 ENNReal.toReal_nonneg, Finset.sum_add_distrib,
        ← Finset.mul_sum, htot_xy, mul_one]
      have h1 : (∑ x : X, ∑ y : Y, Real.negMulLog (PXY' (x, y)).toReal) =
          pmfShannonEntropyReal PXY' := by
        rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
      rw [h1]
    have h_none_part : (∑ x : X, ∑ y : Y, Real.negMulLog ((1 - lam) * (PXY' (x, y)).toReal)) =
        (1 - lam) * pmfShannonEntropyReal PXY' + Real.negMulLog (1 - lam) := by
      simp_rw [hnegMul (1 - lam) _ (by linarith) ENNReal.toReal_nonneg, Finset.sum_add_distrib,
        ← Finset.mul_sum, htot_xy, mul_one]
      have h1 : (∑ x : X, ∑ y : Y, Real.negMulLog (PXY' (x, y)).toReal) =
          pmfShannonEntropyReal PXY' := by
        rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
      rw [h1]
    rw [h_some_part, h_none_part]
    ring
  have hm_snd : ((P₀.map fun w ↦ (w.2.1, w.1)).map Prod.snd) = P₀.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [condEntropyBase2_def, hm_snd, jointEntropyBase2_def, jointEntropyBase2_def,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, h_HXU, h_HU,
    condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def]
  ring

private lemma nonEncoded_case_le {X Y : Type*} [Fintype X] [Fintype Y]
    {m : ℕ} (e : Y ≃ Fin m) {R₁ R₂ : ℝ} (hR₂ : Real.logb 2 (Fintype.card Y : ℝ) ≤ R₂)
    (P PXY' : PMF (X × Y)) (hsupp : ∀ (x : X) (y : Y), PXY' (x, y) ≠ 0 → P (x, y) ≠ 0)
    (hHR : condEntropyBase2 PXY' ≤ R₁) :
    wakStrongConverseExpUnbounded R₁ R₂ P ≤
      klDivBase2 PXY' P + max (condEntropyBase2 PXY' - R₁) 0 := by
  let PUXY₀ : PMF (Fin m × X × Y) := PXY'.map fun xy ↦ (e xy.2, xy)
  have hPUXY₀_snd : PUXY₀.map Prod.snd = PXY' := by
    dsimp only [PUXY₀]; rw [PMF.map_comp]; exact PMF.map_id PXY'
  have h_HXU : condEntropyBase2 (PUXY₀.map fun w ↦ (w.2.1, w.1)) = condEntropyBase2 PXY' := by
    have hmap : PUXY₀.map (fun w ↦ (w.2.1, w.1)) = PXY'.map fun xy ↦ (xy.1, e xy.2) := by
      dsimp only [PUXY₀]; rw [PMF.map_comp]; rfl
    rw [hmap, condEntropyBase2_comp_right_inj_ne PXY' e.injective]
  have h_HXUY : condEntropyBase2 (PUXY₀.map fun z ↦ (z.2.1, (z.1, z.2.2))) =
      condEntropyBase2 PXY' := by
    have hmap : PUXY₀.map (fun z ↦ (z.2.1, (z.1, z.2.2))) =
        PXY'.map fun xy ↦ (xy.1, (e xy.2, xy.2)) := by
      dsimp only [PUXY₀]; rw [PMF.map_comp]; rfl
    rw [hmap]
    exact condEntropyBase2_comp_right_inj_ne PXY' (f := fun y : Y ↦ (e y, y))
      fun _ _ h ↦ (Prod.mk.inj h).2
  have h_cmi : condMutualInfoBase2 PUXY₀ = 0 := by
    rw [condMutualInfoBase2_def, hPUXY₀_snd, h_HXUY, sub_self]
  have h_mi : jointMutualInfoBase2 (PUXY₀.map fun w ↦ (w.1, w.2.2)) ≤ R₂ :=
    (jointMutualInfoBase2_le_logb_card_right _).trans hR₂
  have hobj : wakStrongConverseObj PUXY₀ P R₂ =
      klDivBase2 PXY' P + max (condEntropyBase2 PXY' - R₁) 0 := by
    rw [wakStrongConverseObj_def,
      klDiv_joint_condMarg_eq_add_condMutualInfo PUXY₀ P (fun x y h ↦ by
        rw [hPUXY₀_snd] at h; exact hsupp x y h),
      hPUXY₀_snd, h_cmi, max_eq_right (sub_nonpos.mpr h_mi),
      max_eq_right (sub_nonpos.mpr hHR), add_zero]
  have hbdd : BddBelow {v : ℝ | ∃ (m' : ℕ) (Q' : PMF (Fin m' × X × Y)),
      (∀ (x : X) (y : Y), (Q'.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
      condEntropyBase2 (Q'.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
      v = wakStrongConverseObj Q' P R₂} := by
    refine ⟨0, ?_⟩
    rintro w ⟨m', Q', hsupp', _, rfl⟩
    exact wakStrongConverseObj_nonneg Q' P R₂ hsupp'
  have hmem : wakStrongConverseObj PUXY₀ P R₂ ∈
      {v : ℝ | ∃ (m' : ℕ) (Q' : PMF (Fin m' × X × Y)),
        (∀ (x : X) (y : Y), (Q'.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
        condEntropyBase2 (Q'.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
        v = wakStrongConverseObj Q' P R₂} :=
    ⟨m, PUXY₀, fun x y h ↦ by rw [hPUXY₀_snd] at h; exact hsupp x y h,
      h_HXU.le.trans hHR, rfl⟩
  rw [wakStrongConverseExpUnbounded_def]
  exact (csInf_le hbdd hmem).trans_eq hobj

private lemma nonEncoded_case_gt {X Y : Type*} [Fintype X] [Fintype Y]
    {m : ℕ} (e : (Option X × Y) ≃ Fin m) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR₂ : Real.logb 2 (Fintype.card Y : ℝ) ≤ R₂)
    (P PXY' : PMF (X × Y)) (hsupp : ∀ (x : X) (y : Y), PXY' (x, y) ≠ 0 → P (x, y) ≠ 0)
    (hRH : R₁ < condEntropyBase2 PXY') :
    wakStrongConverseExpUnbounded R₁ R₂ P ≤
      klDivBase2 PXY' P + max (condEntropyBase2 PXY' - R₁) 0 := by
  classical
  let H := condEntropyBase2 PXY'
  have hH_pos : 0 < H := lt_of_le_of_lt hR₁ hRH
  have hH_ne : condEntropyBase2 PXY' ≠ 0 := hH_pos.ne'
  let lam := 1 - R₁ / H
  have hlam0 : 0 ≤ lam := by
    dsimp only [lam]
    have hdiv : R₁ / H ≤ 1 := (div_le_one hH_pos).mpr hRH.le
    linarith
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]
    have hdiv : 0 ≤ R₁ / H := div_nonneg hR₁ hH_pos.le
    linarith
  let P_raw := splitSideInfoPMF PXY' lam hlam0 hlam1
  let PUXY₀ : PMF (Fin m × X × Y) := P_raw.map fun w ↦ (e w.1, w.2)
  have hPUXY₀_snd : PUXY₀.map Prod.snd = PXY' := by
    dsimp only [PUXY₀]; rw [PMF.map_comp]
    exact splitSideInfoPMF_snd PXY' lam hlam0 hlam1
  have h_HXU : condEntropyBase2 (PUXY₀.map fun w ↦ (w.2.1, w.1)) = R₁ := by
    have hmap : PUXY₀.map (fun w : Fin m × X × Y ↦ (w.2.1, w.1)) =
        (P_raw.map fun w : (Option X × Y) × X × Y ↦ (w.2.1, w.1)).map
          fun p : X × (Option X × Y) ↦ (p.1, e p.2) := by
      dsimp only [PUXY₀]; rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hmap, condEntropyBase2_comp_right_inj_ne _ e.injective,
      splitSideInfoPMF_condEntropy PXY' lam hlam0 hlam1]
    dsimp only [lam, H]
    field_simp [hH_ne]
    ring
  have h_HXUY : condEntropyBase2 (PUXY₀.map fun z ↦ (z.2.1, (z.1, z.2.2))) = R₁ := by
    let g : Fin m → Fin m × Y := fun u ↦ (u, (e.symm u).2)
    have hg : Function.Injective g := fun u₁ u₂ h ↦ (Prod.mk.inj h).1
    have hsupp_eq : ∀ z : Fin m × X × Y, PUXY₀ z ≠ 0 → z.2.2 = (e.symm z.1).2 := by
      intro z hz
      dsimp only [PUXY₀, P_raw, splitSideInfoPMF] at hz
      rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff] at hz
      push Not at hz
      obtain ⟨w, hw⟩ := hz
      split_ifs at hw with heq
      · have hw1 : z.1 = e w.1 := (Prod.mk.inj heq).1
        have hw2 : z.2 = w.2 := (Prod.mk.inj heq).2
        rw [ne_eq, PMF.bind_apply, tsum_eq_zero_iff] at hw
        push Not at hw
        obtain ⟨b, hb⟩ := hw
        rw [ne_eq, mul_eq_zero, PMF.map_apply, tsum_eq_zero_iff] at hb
        push Not at hb
        obtain ⟨xy, hxy⟩ := hb.2
        by_cases hweq : w = ((if b = true then some xy.1 else none, xy.2), xy)
        · have hy_eq : w.1.2 = w.2.2 := by
            have h1 := (Prod.mk.inj hweq).1
            have h2 := (Prod.mk.inj hweq).2
            rw [h1, h2]
          simp [hw1, hw2, hy_eq]
        · simp [hweq] at hxy
      · exact absurd rfl hw
    have hmap_eq : PUXY₀.map (fun z ↦ (z.2.1, (z.1, z.2.2))) =
        (PUXY₀.map fun w ↦ (w.2.1, w.1)).map fun p ↦ (p.1, g p.2) := by
      ext ⟨x, u, y⟩
      conv_rhs => rw [PMF.map_comp]
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : PUXY₀ z = 0
      · simp [hz]
      · have hyz := hsupp_eq z hz
        have heqv : (z.2.1, (z.1, z.2.2)) = (x, (u, y)) ↔
            (z.2.1, g z.1) = (x, (u, y)) := by
          dsimp only [g]
          simp [Prod.ext_iff, hyz]
        simp only [Function.comp_apply, eq_comm (a := (x, u, y)), heqv]
    rw [hmap_eq, condEntropyBase2_comp_right_inj_ne _ hg, h_HXU]
  have h_cmi : condMutualInfoBase2 PUXY₀ = condEntropyBase2 PXY' - R₁ := by
    rw [condMutualInfoBase2_def, hPUXY₀_snd, h_HXUY]
  have h_mi : jointMutualInfoBase2 (PUXY₀.map fun w ↦ (w.1, w.2.2)) ≤ R₂ :=
    (jointMutualInfoBase2_le_logb_card_right _).trans hR₂
  have hobj : wakStrongConverseObj PUXY₀ P R₂ =
      klDivBase2 PXY' P + max (condEntropyBase2 PXY' - R₁) 0 := by
    rw [wakStrongConverseObj_def,
      klDiv_joint_condMarg_eq_add_condMutualInfo PUXY₀ P (fun x y h ↦ by
        rw [hPUXY₀_snd] at h; exact hsupp x y h),
      hPUXY₀_snd, h_cmi, max_eq_right (sub_nonpos.mpr h_mi),
      max_eq_left (sub_nonneg.mpr hRH.le), add_zero]
  have hbdd : BddBelow {v : ℝ | ∃ (m' : ℕ) (Q' : PMF (Fin m' × X × Y)),
      (∀ (x : X) (y : Y), (Q'.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
      condEntropyBase2 (Q'.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
      v = wakStrongConverseObj Q' P R₂} := by
    refine ⟨0, ?_⟩
    rintro w ⟨m', Q', hsupp', _, rfl⟩
    exact wakStrongConverseObj_nonneg Q' P R₂ hsupp'
  have hmem : wakStrongConverseObj PUXY₀ P R₂ ∈
      {v : ℝ | ∃ (m' : ℕ) (Q' : PMF (Fin m' × X × Y)),
        (∀ (x : X) (y : Y), (Q'.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
        condEntropyBase2 (Q'.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
        v = wakStrongConverseObj Q' P R₂} :=
    ⟨m, PUXY₀, fun x y h ↦ by rw [hPUXY₀_snd] at h; exact hsupp x y h,
      h_HXU.le, rfl⟩
  rw [wakStrongConverseExpUnbounded_def]
  exact (csInf_le hbdd hmem).trans_eq hobj

private lemma wakStrongConverseExp_le_wakNonEncodedExp {X Y : Type*} [Fintype X] [Fintype Y]
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : Real.logb 2 (Fintype.card Y : ℝ) ≤ R₂)
    (P : PMF (X × Y)) :
    wakStrongConverseExp R₁ R₂ P ≤ wakNonEncodedExp R₁ P := by
  classical
  rw [← wakStrongConverseExpUnbounded_eq_wakStrongConverseExp, wakNonEncodedExp_def]
  refine le_csInf ⟨klDivBase2 P P + max (condEntropyBase2 P - R₁) 0, P, fun _ _ h ↦ h, rfl⟩ ?_
  rintro v ⟨PXY', hsupp, rfl⟩
  rcases le_or_gt (condEntropyBase2 PXY') R₁ with hHR | hRH
  · exact nonEncoded_case_le (Fintype.equivFin Y) hR₂ P PXY' hsupp hHR
  · exact nonEncoded_case_gt (Fintype.equivFin (Option X × Y)) hR₁ hR₂ P PXY' hsupp hRH

/-- **Corollary 3 convergence** (Eq. (8), `main.tex:288, 416`):
When the side-information rate satisfies $R_2 \ge \log_2 |\mathcal{Y}|$ and $0 \le R_1$,
$$\lim_{n \to \infty} G^{(n)}(R_1, R_2 \mid P_{X^n Y^n}) = F_{\mathrm{NE}}(R_1 \mid P_{XY}).$$ -/
theorem tendsto_wakExponentN_wakNonEncodedExp {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR₂ : Real.logb 2 (Fintype.card Y : ℝ) ≤ R₂) (P : PMF (X × Y)) :
    Filter.Tendsto (fun n ↦ wakExponentN (n + 1) R₁ R₂ P) Filter.atTop
      (nhds (wakNonEncodedExp R₁ P)) := by
  obtain ⟨w₀, _⟩ := P.support_nonempty
  have : Nonempty Y := ⟨w₀.2⟩
  have hY_ge1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hR₂_nn : 0 ≤ R₂ := (Real.logb_nonneg one_lt_two hY_ge1).trans hR₂
  have heq : wakStrongConverseExp R₁ R₂ P = wakNonEncodedExp R₁ P :=
    le_antisymm
      (wakStrongConverseExp_le_wakNonEncodedExp hR₁ hR₂ P)
      (wakNonEncodedExp_le_wakStrongConverseExp hR₁ R₂ P)
  rw [← heq]
  exact tendsto_wakExponentN_wakStrongConverseExp hR₁ hR₂_nn P

/-- **Corollary 3** (Eq. (8), `main.tex:416`):
When the side-information rate satisfies $R_2 \ge \log_2 |\mathcal{Y}|$ and $0 \le R_1$,
the WAK strong converse exponent coincides with the non-encoded side information exponent:
$$G(R_1, R_2 \mid P_{XY}) = F_{\mathrm{NE}}(R_1 \mid P_{XY}).$$ -/
theorem wakExponent_eq_wakNonEncodedExp {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR₂ : Real.logb 2 (Fintype.card Y : ℝ) ≤ R₂) (P : PMF (X × Y)) :
    wakExponent R₁ R₂ P = wakNonEncodedExp R₁ P := by
  rw [wakExponent_def]
  exact (tendsto_wakExponentN_wakNonEncodedExp hR₁ hR₂ P).limUnder_eq

end NonEncodedSideInfo

end Papers.arxiv_2209_10275
