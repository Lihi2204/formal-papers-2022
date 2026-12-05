module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.SecondDualSingularity
public import Papers.arxiv_2204_03677.MacdonaldRuijsenaars
import all Papers.arxiv_2204_03677.MacdonaldRuijsenaars

/-!
# Second Dual Difference Operator $\mathcal{D}_2$: Factor Lists and Residue Cancellation

This module proves, under standard Lean axioms, hyperplane residue cancellation
(`SatisfiesResidueCondAt`) for the second dual difference operator `ag2SecondDualOp ω m` of Feigin
and Vrabec across all reduced positive $G_2$ roots and $c \in \mathbb{C}$, together with the
signed Weyl-group factor-list toolkit used for both residue cancellation and off-axiomatics.

## Main declarations

* `posRootVec`, `listProdRatFactor`, `applyRootPerm`, `list4b0`, `list2b0`, `list2a0`: positive
  $G_2$ root indexing, rational factor-list evaluation, signed Weyl-permutation action, and
  factor-list expansions of `ag2SecondCoeff ω m` across `twoAG2Shifts ω`.
* `restrHyperplane_ag2SecondCoeff_eq_zero_of_list`: hyperplane vanishing criterion for
  `ag2SecondCoeff ω m` from a non-pole, matching-zero factor list.
* `satisfiesResidueCondAt_ag2SecondCoeff_ag2Beta_zero`,
  `satisfiesResidueCondAt_ag2SecondCoeff_ag2Alpha_zero`,
  `satisfiesResidueCondAt_ag2SecondCoeff`: hyperplane residue cancellation along $\beta_1$,
  $\alpha_1$, and all reduced positive $G_2$ roots.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 6 (, lines 1136–1204):

* Lines 1147–1204: `satisfiesResidueCondAt_ag2SecondCoeff_ag2Beta_zero`,
  `satisfiesResidueCondAt_ag2SecondCoeff_ag2Alpha_zero`,
  `satisfiesResidueCondAt_ag2SecondCoeff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03677

/-! ### 1. Positive-Root Factor Lists and Signed Weyl Permutations -/

section FactorListsAndWeyl

/-- Indexed positive $G_2$ roots: `0, 1, 2 ↦ ag2Alpha ω j` and `3, 4, 5 ↦ ag2Beta ω j`. -/
noncomputable def posRootVec (ω : ℂ) : Fin 6 → (Fin 2 → ℂ)
  | 0 => ag2Alpha ω 0
  | 1 => ag2Alpha ω 1
  | 2 => ag2Alpha ω 2
  | 3 => ag2Beta ω 0
  | 4 => ag2Beta ω 1
  | 5 => ag2Beta ω 2

theorem posRootVec_def (ω : ℂ) :
    posRootVec ω = fun k ↦ match k with
      | 0 => ag2Alpha ω 0 | 1 => ag2Alpha ω 1 | 2 => ag2Alpha ω 2
      | 3 => ag2Beta ω 0 | 4 => ag2Beta ω 1 | 5 => ag2Beta ω 2 := by
  funext k; fin_cases k <;> rfl

@[simp] theorem posRootVec_zero (ω : ℂ) : posRootVec ω 0 = ag2Alpha ω 0 := by rfl
@[simp] theorem posRootVec_three (ω : ℂ) : posRootVec ω 3 = ag2Beta ω 0 := by rfl

private lemma posRootVec_ne_zero {ω : ℂ} (hω : ω ≠ 0) (k : Fin 6) : posRootVec ω k ≠ 0 :=
  ne_zero_of_bilinPair_self_ne_zero <| by
    fin_cases k <;> first
      | exact bilinPair_ag2Alpha_self_ne_zero hω _
      | exact bilinPair_ag2Beta_self_ne_zero hω _

theorem posRootVec_mem_reducedPosRoots {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (k : Fin 6) : posRootVec ω k ∈ (ag2Config ω hω m hm).reducedPosRoots := by
  rw [ag2Config_reducedPosRoots, mem_g2PosRoots]
  fin_cases k
  · exact Or.inl (mem_g2LongPosRoots.mpr ⟨0, rfl⟩)
  · exact Or.inl (mem_g2LongPosRoots.mpr ⟨1, rfl⟩)
  · exact Or.inl (mem_g2LongPosRoots.mpr ⟨2, rfl⟩)
  · exact Or.inr (mem_g2ShortPosRoots.mpr ⟨0, rfl⟩)
  · exact Or.inr (mem_g2ShortPosRoots.mpr ⟨1, rfl⟩)
  · exact Or.inr (mem_g2ShortPosRoots.mpr ⟨2, rfl⟩)

/-- Product of normalized rational linear factors `ratLinFactor` encoded by triples
`(k, r, z)` representing `(⟨α_k, ·⟩ - z α_k^2) / (⟨α_k, ·⟩ - r α_k^2)`. -/
noncomputable def listProdRatFactor (ω : ℂ) (M : List (Fin 6 × ℚ × ℚ)) : RatFuncn 2 :=
  (M.map fun x ↦ ratLinFactor (posRootVec ω x.1)
    (((x.2.2 - x.2.1 : ℚ) : ℂ) * bilinPair (posRootVec ω x.1) (posRootVec ω x.1))
    ((x.2.1 : ℂ) * bilinPair (posRootVec ω x.1) (posRootVec ω x.1))).prod

private noncomputable def listNumPoly (ω : ℂ) (M : List (Fin 6 × ℚ × ℚ)) :
    MvPolynomial (Fin 2) ℂ :=
  (M.map fun x ↦ affineLinearForm (posRootVec ω x.1)
    ((x.2.2 : ℂ) * bilinPair (posRootVec ω x.1) (posRootVec ω x.1))).prod

private noncomputable def listDenPoly (ω : ℂ) (M : List (Fin 6 × ℚ × ℚ)) :
    MvPolynomial (Fin 2) ℂ :=
  (M.map fun x ↦ affineLinearForm (posRootVec ω x.1)
    ((x.2.1 : ℂ) * bilinPair (posRootVec ω x.1) (posRootVec ω x.1))).prod

private noncomputable def evalPosForm (ω A B : ℂ) : Fin 6 → ℚ → ℂ
  | 0, q => A - (q : ℂ) * (3 * ω ^ 2)
  | 1, q => (1 / 2 : ℂ) * A - (3 / 2 : ℂ) * B - (q : ℂ) * (3 * ω ^ 2)
  | 2, q => (1 / 2 : ℂ) * A + (3 / 2 : ℂ) * B - (q : ℂ) * (3 * ω ^ 2)
  | 3, q => B - (q : ℂ) * ω ^ 2
  | 4, q => (1 / 2 : ℂ) * A + (1 / 2 : ℂ) * B - (q : ℂ) * ω ^ 2
  | 5, q => (1 / 2 : ℂ) * A - (1 / 2 : ℂ) * B - (q : ℂ) * ω ^ 2

private lemma eval_affineLinearForm_posRootVec (ω : ℂ) (k : Fin 6) (q : ℚ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z
      (affineLinearForm (posRootVec ω k)
        ((q : ℂ) * bilinPair (posRootVec ω k) (posRootVec ω k))) =
      evalPosForm ω (bilinPair (ag2Alpha ω 0) z) (bilinPair (ag2Beta ω 0) z) k q := by
  rw [eval_affineLinearForm]
  fin_cases k <;>
    simp [posRootVec, evalPosForm, bilinPair_ag2Alpha_one_eq_AB, bilinPair_ag2Alpha_two_eq_AB,
      bilinPair_ag2Beta_one_eq_AB, bilinPair_ag2Beta_two_eq_AB]

private lemma eval_listNumPoly (ω : ℂ) (M : List (Fin 6 × ℚ × ℚ)) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (listNumPoly ω M) =
      (M.map fun x ↦
        evalPosForm ω (bilinPair (ag2Alpha ω 0) z) (bilinPair (ag2Beta ω 0) z) x.1 x.2.2).prod := by
  rw [listNumPoly, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ ↦ eval_affineLinearForm_posRootVec ω x.1 x.2.2 z

private lemma eval_listDenPoly (ω : ℂ) (M : List (Fin 6 × ℚ × ℚ)) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (listDenPoly ω M) =
      (M.map fun x ↦
        evalPosForm ω (bilinPair (ag2Alpha ω 0) z) (bilinPair (ag2Beta ω 0) z) x.1 x.2.1).prod := by
  rw [listDenPoly, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ ↦ eval_affineLinearForm_posRootVec ω x.1 x.2.1 z

/-- Action of a signed root permutation `σ : Fin 6 → Fin 6 × Bool` on a factor list. -/
def applyRootPerm (σ : Fin 6 → Fin 6 × Bool) (M : List (Fin 6 × ℚ × ℚ)) :
    List (Fin 6 × ℚ × ℚ) :=
  M.map fun x ↦
    let p := σ x.1
    if p.2 then (p.1, x.2.1, x.2.2) else (p.1, -x.2.1, -x.2.2)

theorem applyRootPerm_def (σ : Fin 6 → Fin 6 × Bool) (M : List (Fin 6 × ℚ × ℚ)) :
    applyRootPerm σ M = M.map fun x ↦
      if (σ x.1).2 then ((σ x.1).1, x.2.1, x.2.2) else ((σ x.1).1, -x.2.1, -x.2.2) := by
  rfl

private lemma ratMapLinearEquiv_listProdRatFactor {ω : ℂ}
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hw_ip : ∀ u v : Fin 2 → ℂ, bilinPair (w u) (w v) = bilinPair u v)
    (σ : Fin 6 → Fin 6 × Bool)
    (hσ : ∀ k : Fin 6, w (posRootVec ω k) =
      if (σ k).2 then posRootVec ω (σ k).1 else -posRootVec ω (σ k).1)
    (M : List (Fin 6 × ℚ × ℚ)) :
    ratMapLinearEquiv w (listProdRatFactor ω M) =
      listProdRatFactor ω (applyRootPerm σ M) := by
  rw [listProdRatFactor, listProdRatFactor, applyRootPerm, map_list_prod, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun x _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [ratMapLinearEquiv_ratLinFactor hw_ip, hσ x.1]
  have hsq : bilinPair (posRootVec ω x.1) (posRootVec ω x.1) =
      bilinPair (posRootVec ω (σ x.1).1) (posRootVec ω (σ x.1).1) := by
    have hw := hw_ip (posRootVec ω x.1) (posRootVec ω x.1)
    rw [hσ x.1] at hw
    cases h : (σ x.1).2
    · rw [h] at hw
      simp only [Bool.false_eq_true, ite_false, bilinPair_neg_left, bilinPair_neg_right,
        neg_neg] at hw
      exact hw.symm
    · rw [h] at hw
      simp only [ite_true] at hw
      exact hw.symm
  cases h : (σ x.1).2
  · simp only [ite_false, Bool.false_eq_true]
    rw [ratLinFactor_neg_left, hsq]
    congr 1 <;> · push_cast; ring
  · simp only [ite_true, hsq]

private def splitPole (k₀ : Fin 6) (r : ℚ) :
    List (Fin 6 × ℚ × ℚ) → Option (ℚ × List (Fin 6 × ℚ × ℚ))
  | [] => none
  | hd :: tl =>
    if hd.1 = k₀ ∧ hd.2.1 = r then some (hd.2.2, tl)
    else (splitPole k₀ r tl).map fun res ↦ (res.1, hd :: res.2)

private lemma mul_ratLinFactor_clear_head {n : ℕ} {γ : Fin n → ℂ} (hγ : γ ≠ 0)
    (q₁ q₂ : ℂ) (Fxs Dxs : RatFuncn n) :
    (ratLinFactor γ (q₂ - q₁) q₁ * Fxs) *
        (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm γ q₁) * Dxs) =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm γ q₂) * (Fxs * Dxs) := by
  have hD_ne : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm γ q₁) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affineLinearForm_ne_zero hγ _)
  rw [ratLinFactor_eq_div hγ, add_sub_cancel]
  set N := algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm γ q₂)
  set D := algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm γ q₁)
  calc (N / D * Fxs) * (D * Dxs) = (N * (D / D)) * (Fxs * Dxs) := by ring
    _ = N * (Fxs * Dxs) := by rw [div_self hD_ne, mul_one]

private lemma listProdRatFactor_mul_denPoly {ω : ℂ} (hω : ω ≠ 0) (L : List (Fin 6 × ℚ × ℚ)) :
    listProdRatFactor ω L * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (listDenPoly ω L) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (listNumPoly ω L) := by
  induction L with
  | nil => simp [listProdRatFactor, listDenPoly, listNumPoly]
  | cons y xs ixs =>
    have hdiff : ((y.2.2 - y.2.1 : ℚ) : ℂ) * bilinPair (posRootVec ω y.1) (posRootVec ω y.1) =
        (y.2.2 : ℂ) * bilinPair (posRootVec ω y.1) (posRootVec ω y.1) -
          (y.2.1 : ℂ) * bilinPair (posRootVec ω y.1) (posRootVec ω y.1) := by push_cast; ring
    simp only [listProdRatFactor, listDenPoly, listNumPoly, List.map_cons, List.prod_cons,
      map_mul] at ixs ⊢
    rw [hdiff, mul_ratLinFactor_clear_head (posRootVec_ne_zero hω y.1), ixs]

private lemma listProdRatFactor_mul_splitPole {ω : ℂ} (hω : ω ≠ 0) (k₀ : Fin 6) (r : ℚ)
    (M M' : List (Fin 6 × ℚ × ℚ)) (q₀ : ℚ) (hsplit : splitPole k₀ r M = some (q₀, M')) :
    listProdRatFactor ω M * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
        (affineLinearForm (posRootVec ω k₀)
          ((r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀)) * listDenPoly ω M') =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (listNumPoly ω M) := by
  induction M generalizing M' with
  | nil => simp [splitPole] at hsplit
  | cons hd tl ih =>
    dsimp only [splitPole] at hsplit
    split_ifs at hsplit with hhit
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsplit)
      obtain ⟨h1, h2⟩ := hhit
      have htl := listProdRatFactor_mul_denPoly hω tl
      have hdiff : ((hd.2.2 - r : ℚ) : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀) =
          (hd.2.2 : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀) -
            (r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀) := by push_cast; ring
      simp only [listProdRatFactor, listDenPoly, listNumPoly, List.map_cons, List.prod_cons,
        map_mul, h1, h2] at htl ⊢
      rw [hdiff, mul_ratLinFactor_clear_head (posRootVec_ne_zero hω k₀), htl]
    · rcases hopt : splitPole k₀ r tl with _ | ⟨q₁, rest⟩
      · simp [hopt] at hsplit
      · simp only [hopt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsplit
        obtain ⟨rfl, rfl⟩ := hsplit
        have ihtl := ih rest hopt
        have hdiff : ((hd.2.2 - hd.2.1 : ℚ) : ℂ) *
            bilinPair (posRootVec ω hd.1) (posRootVec ω hd.1) =
            (hd.2.2 : ℂ) * bilinPair (posRootVec ω hd.1) (posRootVec ω hd.1) -
              (hd.2.1 : ℂ) * bilinPair (posRootVec ω hd.1) (posRootVec ω hd.1) := by
          push_cast; ring
        simp only [listProdRatFactor, listDenPoly, listNumPoly, List.map_cons, List.prod_cons,
          map_mul] at ihtl ⊢
        have hperm : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
            (affineLinearForm (posRootVec ω k₀)
              ((r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀))) *
            (algebraMap _ _ (affineLinearForm (posRootVec ω hd.1)
              ((hd.2.1 : ℂ) * bilinPair (posRootVec ω hd.1) (posRootVec ω hd.1))) *
             algebraMap _ _ (rest.map fun x ↦ affineLinearForm (posRootVec ω x.1)
              ((x.2.1 : ℂ) * bilinPair (posRootVec ω x.1) (posRootVec ω x.1))).prod) =
            algebraMap _ _ (affineLinearForm (posRootVec ω hd.1)
              ((hd.2.1 : ℂ) * bilinPair (posRootVec ω hd.1) (posRootVec ω hd.1))) *
            (algebraMap _ _ (affineLinearForm (posRootVec ω k₀)
              ((r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀))) *
             algebraMap _ _ (rest.map fun x ↦ affineLinearForm (posRootVec ω x.1)
              ((x.2.1 : ℂ) * bilinPair (posRootVec ω x.1) (posRootVec ω x.1))).prod) := by ring
        rw [hperm, hdiff, mul_ratLinFactor_clear_head (posRootVec_ne_zero hω hd.1), ihtl]

private lemma posRootVec_injective {ω : ℂ} (hω : ω ≠ 0) :
    Function.Injective (posRootVec ω) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only [posRootVec] at hij
  all_goals first
    | rfl
    | exact absurd hij ((ag2Alpha_injective hω).ne (by decide))
    | exact absurd hij ((ag2Beta_injective hω).ne (by decide))
    | exact absurd (congrArg (fun v ↦ bilinPair v v) hij) (by
        simp only [bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self]
        intro h; exact pow_ne_zero 2 hω (by linear_combination h / 2))
    | exact absurd (congrArg (fun v ↦ bilinPair v v) hij) (by
        simp only [bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self]
        intro h; exact pow_ne_zero 2 hω (by linear_combination -h / 2))

private lemma not_dvd_affineLinearForm_posRootVec {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {k₀ k₁ : Fin 6} {r₁ r₂ : ℚ} (hne : k₁ ≠ k₀ ∨ r₂ ≠ r₁) :
    ¬ (affineLinearForm (posRootVec ω k₀)
        ((r₁ : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀)) ∣
      affineLinearForm (posRootVec ω k₁)
        ((r₂ : ℂ) * bilinPair (posRootVec ω k₁) (posRootVec ω k₁))) := by
  let cfg := ag2Config ω hω m hm
  have hk₀_red := posRootVec_mem_reducedPosRoots hω hm k₀
  have hk₁_red := posRootVec_mem_reducedPosRoots hω hm k₁
  have hp := prime_affineLinearForm (posRootVec_ne_zero hω k₀)
    ((r₁ : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀))
  intro hd
  have hassoc := hp.irreducible.associated_of_dvd
    (prime_affineLinearForm (posRootVec_ne_zero hω k₁) _).irreducible hd
  refine not_associated_affineLinearForm_of_mem_reducedPosRoots (cfg := cfg)
    (q₁ := (posRootVec ω k₀, (r₁ : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀)))
    (q₂ := (posRootVec ω k₁, (r₂ : ℂ) * bilinPair (posRootVec ω k₁) (posRootVec ω k₁)))
    hk₀_red hk₁_red ?_ hassoc
  intro heq
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  have hk_eq : k₀ = k₁ := posRootVec_injective hω h1
  subst hk_eq
  have hni := cfg.nonisotropic (posRootVec ω k₀)
    (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hk₀_red))
  have hrc : (r₁ : ℂ) = (r₂ : ℂ) := mul_right_cancel₀ hni h2
  rcases hne with hne1 | hne2
  · exact hne1 rfl
  · exact hne2 (Rat.cast_injective hrc).symm

private lemma not_dvd_listDenPoly {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (k₀ : Fin 6) (r : ℚ) (M' : List (Fin 6 × ℚ × ℚ))
    (hno : ∀ x ∈ M', x.1 ≠ k₀ ∨ x.2.1 ≠ r) :
    ¬ (affineLinearForm (posRootVec ω k₀)
        ((r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀)) ∣
      listDenPoly ω M') := by
  have hp := prime_affineLinearForm (posRootVec_ne_zero hω k₀)
    ((r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀))
  induction M' with
  | nil => exact hp.not_dvd_one
  | cons x tl ih =>
    simp only [listDenPoly, List.map_cons, List.prod_cons]
    exact hp.not_dvd_mul
      (not_dvd_affineLinearForm_posRootVec hω hm (hno x List.mem_cons_self))
      (ih fun y hy ↦ hno y (List.mem_cons_of_mem x hy))

private lemma mul_splitPole_clear_term {ω : ℂ} (hω : ω ≠ 0) (k₀ : Fin 6) (r : ℚ) (κ : ℂ)
    {f : RatFuncn 2} {M M' N : List (Fin 6 × ℚ × ℚ)} {q : ℚ}
    (hf : f = algebraMap ℂ (RatFuncn 2) κ * listProdRatFactor ω M)
    (hsplit : splitPole k₀ r M = some (q, M')) :
    f * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
        (affineLinearForm (posRootVec ω k₀)
          ((r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀)) *
          (listDenPoly ω M' * listDenPoly ω N)) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
        (MvPolynomial.C κ * listNumPoly ω M * listDenPoly ω N) := by
  set L := affineLinearForm (posRootVec ω k₀)
    ((r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀))
  have hclear := listProdRatFactor_mul_splitPole hω k₀ r M M' q hsplit
  rw [hf, show L * (listDenPoly ω M' * listDenPoly ω N) =
    (L * listDenPoly ω M') * listDenPoly ω N by ring, map_mul]
  calc (algebraMap ℂ (RatFuncn 2) κ * listProdRatFactor ω M) *
        (algebraMap _ _ (L * listDenPoly ω M') * algebraMap _ _ (listDenPoly ω N))
      = algebraMap ℂ (RatFuncn 2) κ *
          (listProdRatFactor ω M * algebraMap _ _ (L * listDenPoly ω M')) *
          algebraMap _ _ (listDenPoly ω N) := by ring
    _ = algebraMap ℂ (RatFuncn 2) κ * algebraMap _ _ (listNumPoly ω M) *
          algebraMap _ _ (listDenPoly ω N) := by rw [hclear]
    _ = algebraMap _ _ (MvPolynomial.C κ * listNumPoly ω M * listDenPoly ω N) := by
          simp [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2),
            MvPolynomial.algebraMap_eq]

private lemma hyperplaneResidue_add_eq_zero_of_lists {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (k₀ : Fin 6) (r : ℚ) (κ₁ κ₂ : ℂ)
    {f₁ f₂ : RatFuncn 2} {M₁ M₂ M₁' M₂' : List (Fin 6 × ℚ × ℚ)} {q₁ q₂ : ℚ}
    (hf₁ : f₁ = algebraMap ℂ (RatFuncn 2) κ₁ * listProdRatFactor ω M₁)
    (hf₂ : f₂ = algebraMap ℂ (RatFuncn 2) κ₂ * listProdRatFactor ω M₂)
    (hsplit₁ : splitPole k₀ r M₁ = some (q₁, M₁'))
    (hsplit₂ : splitPole k₀ r M₂ = some (q₂, M₂'))
    (hno₁ : ∀ x ∈ M₁', x.1 ≠ k₀ ∨ x.2.1 ≠ r)
    (hno₂ : ∀ x ∈ M₂', x.1 ≠ k₀ ∨ x.2.1 ≠ r)
    (hvan : ∀ z : Fin 2 → ℂ,
      bilinPair (posRootVec ω k₀) z =
        (r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀) →
      κ₁ * (M₁.map fun x ↦ evalPosForm ω (bilinPair (ag2Alpha ω 0) z)
              (bilinPair (ag2Beta ω 0) z) x.1 x.2.2).prod *
            (M₂'.map fun x ↦ evalPosForm ω (bilinPair (ag2Alpha ω 0) z)
              (bilinPair (ag2Beta ω 0) z) x.1 x.2.1).prod +
      κ₂ * (M₂.map fun x ↦ evalPosForm ω (bilinPair (ag2Alpha ω 0) z)
              (bilinPair (ag2Beta ω 0) z) x.1 x.2.2).prod *
            (M₁'.map fun x ↦ evalPosForm ω (bilinPair (ag2Alpha ω 0) z)
              (bilinPair (ag2Beta ω 0) z) x.1 x.2.1).prod = 0) :
    hyperplaneResidue (posRootVec ω k₀)
      ((r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀)) (f₁ + f₂) = 0 := by
  have hk_ni : bilinPair (posRootVec ω k₀) (posRootVec ω k₀) ≠ 0 := by
    fin_cases k₀ <;> first
      | exact bilinPair_ag2Alpha_self_ne_zero hω _
      | exact bilinPair_ag2Beta_self_ne_zero hω _
  have hL_prime := prime_affineLinearForm (posRootVec_ne_zero hω k₀)
    ((r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀))
  have hQ_ndvd : ¬ (affineLinearForm (posRootVec ω k₀)
      ((r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀)) ∣
      listDenPoly ω M₁' * listDenPoly ω M₂') :=
    hL_prime.not_dvd_mul (not_dvd_listDenPoly hω hm k₀ r M₁' hno₁)
      (not_dvd_listDenPoly hω hm k₀ r M₂' hno₂)
  let P_poly : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C κ₁ * listNumPoly ω M₁ * listDenPoly ω M₂' +
      MvPolynomial.C κ₂ * listNumPoly ω M₂ * listDenPoly ω M₁'
  have hc₁ := mul_splitPole_clear_term hω k₀ r κ₁ (N := M₂') hf₁ hsplit₁
  have hc₂ := mul_splitPole_clear_term hω k₀ r κ₂ (N := M₁') hf₂ hsplit₂
  rw [mul_comm (listDenPoly ω M₂') (listDenPoly ω M₁')] at hc₂
  have hclear : (f₁ + f₂) * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
      (affineLinearForm (posRootVec ω k₀)
        ((r : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀)) *
        (listDenPoly ω M₁' * listDenPoly ω M₂')) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P_poly := by
    rw [add_mul, hc₁, hc₂, map_add]
  refine (hyperplaneResidue_eq_zero_iff_forall_eval_eq_zero hk_ni _ hQ_ndvd hclear).mpr ?_
  intro z hz
  simp only [P_poly, map_add, map_mul, MvPolynomial.eval_C, eval_listNumPoly, eval_listDenPoly]
  exact hvan z hz

/-- Hyperplane vanishing criterion for `ag2SecondCoeff ω m τ` from a factor-list representation
with no pole at `(k₀, t)` and a matching zero factor `(k₀, r₀, t) ∈ M`. -/
theorem restrHyperplane_ag2SecondCoeff_eq_zero_of_list {ω : ℂ} (hω : ω ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) (k₀ : Fin 6) (t : ℕ) (κ : ℂ) {τ : Fin 2 → ℂ} (M : List (Fin 6 × ℚ × ℚ))
    (hτ : ag2SecondCoeff ω m τ = algebraMap ℂ (RatFuncn 2) κ * listProdRatFactor ω M)
    (hno : ∀ x ∈ M, x.1 ≠ k₀ ∨ x.2.1 ≠ (t : ℚ))
    (hzero : ∃ r₀ : ℚ, (k₀, r₀, (t : ℚ)) ∈ M) :
    restrHyperplane (posRootVec ω k₀)
      ((t : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀)) (ag2SecondCoeff ω m τ) = 0 := by
  have hk_ni : bilinPair (posRootVec ω k₀) (posRootVec ω k₀) ≠ 0 := by
    fin_cases k₀ <;> first
      | exact bilinPair_ag2Alpha_self_ne_zero hω _
      | exact bilinPair_ag2Beta_self_ne_zero hω _
  have hndvd := not_dvd_listDenPoly hω hm k₀ (t : ℚ) M hno
  have hden_ne : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (listDenPoly ω M) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
  have hclear : ag2SecondCoeff ω m τ *
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (listDenPoly ω M) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.C κ * listNumPoly ω M) := by
    rw [hτ, mul_assoc, listProdRatFactor_mul_denPoly hω M, map_mul,
      IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2),
      MvPolynomial.algebraMap_eq]
  have ha_eq : ag2SecondCoeff ω m τ =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.C κ * listNumPoly ω M) /
        algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (listDenPoly ω M) :=
    (eq_div_iff hden_ne).mpr hclear
  have hndvd' : ¬ (affineLinearForm (posRootVec ω k₀)
      ((t : ℂ) * bilinPair (posRootVec ω k₀) (posRootVec ω k₀)) ∣ listDenPoly ω M) := by
    simpa using hndvd
  rw [ha_eq, restrHyperplane_div_eq_zero_iff hk_ni _ hndvd']
  obtain ⟨r₀, hmem⟩ := hzero
  refine dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.mpr ⟨(k₀, r₀, (t : ℚ)), hmem, ?_⟩)) _
  simp

/-- Signed permutation induced by $s_{\beta_1}$ on the six positive $G_2$ roots. -/
def perm_sB0 : Fin 6 → Fin 6 × Bool
  | 0 => (0, true) | 1 => (2, true) | 2 => (1, true)
  | 3 => (3, false) | 4 => (5, true) | 5 => (4, true)

/-- Signed permutation induced by $s_{\alpha_1}$ on the six positive $G_2$ roots. -/
def perm_sA0 : Fin 6 → Fin 6 × Bool
  | 0 => (0, false) | 1 => (2, false) | 2 => (1, false)
  | 3 => (3, true) | 4 => (5, false) | 5 => (4, false)

/-- Signed permutation induced by $s_{\beta_1} s_{\alpha_2}$ on the six positive $G_2$ roots. -/
def perm_wBA : Fin 6 → Fin 6 × Bool
  | 0 => (1, true) | 1 => (2, false) | 2 => (0, true)
  | 3 => (4, true) | 4 => (5, true) | 5 => (3, false)

/-- Signed permutation induced by $s_{\alpha_1} s_{\alpha_2}$ on the six positive $G_2$ roots. -/
def perm_wAA : Fin 6 → Fin 6 × Bool
  | 0 => (1, false) | 1 => (2, true) | 2 => (0, false)
  | 3 => (4, false) | 4 => (5, false) | 5 => (3, true)

private def perm_wA10 : Fin 6 → Fin 6 × Bool
  | 0 => (2, false) | 1 => (0, false) | 2 => (1, true)
  | 3 => (5, true) | 4 => (3, false) | 5 => (4, false)

theorem perm_sB0_def : perm_sB0 = fun k ↦ match k with
  | 0 => (0, true) | 1 => (2, true) | 2 => (1, true)
  | 3 => (3, false) | 4 => (5, true) | 5 => (4, true) := by
  funext k; fin_cases k <;> rfl

theorem perm_sA0_def : perm_sA0 = fun k ↦ match k with
  | 0 => (0, false) | 1 => (2, false) | 2 => (1, false)
  | 3 => (3, true) | 4 => (5, false) | 5 => (4, false) := by
  funext k; fin_cases k <;> rfl

theorem perm_wBA_def : perm_wBA = fun k ↦ match k with
  | 0 => (1, true) | 1 => (2, false) | 2 => (0, true)
  | 3 => (4, true) | 4 => (5, true) | 5 => (3, false) := by
  funext k; fin_cases k <;> rfl

theorem perm_wAA_def : perm_wAA = fun k ↦ match k with
  | 0 => (1, false) | 1 => (2, true) | 2 => (0, false)
  | 3 => (4, false) | 4 => (5, false) | 5 => (3, true) := by
  funext k; fin_cases k <;> rfl

theorem sB0_mem_weylGroup {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    orthoReflectEquiv (ag2Beta ω 0) (bilinPair_ag2Beta_self_ne_zero hω 0) ∈
      weylGroup (ag2Config ω hω m hm) :=
  orthoReflectEquiv_mem_weylGroup_of_mem_reducedPosRoots (posRootVec_mem_reducedPosRoots hω hm 3)

theorem sA0_mem_weylGroup {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    orthoReflectEquiv (ag2Alpha ω 0) (bilinPair_ag2Alpha_self_ne_zero hω 0) ∈
      weylGroup (ag2Config ω hω m hm) :=
  orthoReflectEquiv_mem_weylGroup_of_mem_reducedPosRoots (posRootVec_mem_reducedPosRoots hω hm 0)

private lemma sA1_mem_weylGroup {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    orthoReflectEquiv (ag2Alpha ω 1) (bilinPair_ag2Alpha_self_ne_zero hω 1) ∈
      weylGroup (ag2Config ω hω m hm) :=
  orthoReflectEquiv_mem_weylGroup_of_mem_reducedPosRoots (posRootVec_mem_reducedPosRoots hω hm 1)

private lemma sB0_posRootVec {ω : ℂ} (hω : ω ≠ 0) (k : Fin 6) :
    orthoReflectEquiv (ag2Beta ω 0) (bilinPair_ag2Beta_self_ne_zero hω 0) (posRootVec ω k) =
      if (perm_sB0 k).2 then posRootVec ω (perm_sB0 k).1 else -posRootVec ω (perm_sB0 k).1 := by
  fin_cases k <;> simp [posRootVec, perm_sB0, orthoReflect_ag2Beta_zero_self hω,
    orthoReflect_ag2Beta_zero_ag2Alpha_one hω, orthoReflect_ag2Beta_zero_ag2Alpha_two hω,
    orthoReflect_ag2Beta_zero_ag2Beta_one hω, orthoReflect_ag2Beta_zero_ag2Beta_two hω]

private lemma sA0_posRootVec {ω : ℂ} (hω : ω ≠ 0) (k : Fin 6) :
    orthoReflectEquiv (ag2Alpha ω 0) (bilinPair_ag2Alpha_self_ne_zero hω 0) (posRootVec ω k) =
      if (perm_sA0 k).2 then posRootVec ω (perm_sA0 k).1 else -posRootVec ω (perm_sA0 k).1 := by
  fin_cases k <;> simp [posRootVec, perm_sA0, orthoReflect_ag2Alpha_zero_self hω,
    orthoReflect_ag2Alpha_zero_ag2Alpha_one hω, orthoReflect_ag2Alpha_zero_ag2Alpha_two hω,
    orthoReflect_ag2Alpha_zero_ag2Beta_one hω, orthoReflect_ag2Alpha_zero_ag2Beta_two hω]

private lemma sA1_posRootVec {ω : ℂ} (hω : ω ≠ 0) (k : Fin 6) :
    orthoReflectEquiv (ag2Alpha ω 1) (bilinPair_ag2Alpha_self_ne_zero hω 1) (posRootVec ω k) =
      match k with
      | 0 => posRootVec ω 2 | 1 => -posRootVec ω 1 | 2 => posRootVec ω 0
      | 3 => posRootVec ω 5 | 4 => posRootVec ω 4 | 5 => posRootVec ω 3 := by
  fin_cases k <;> simp [posRootVec, orthoReflect_self (bilinPair_ag2Alpha_self_ne_zero hω 1),
    orthoReflect_ag2Alpha_one_ag2Alpha_zero hω,
    orthoReflect_ag2Alpha_one_ag2Alpha_two hω, orthoReflect_ag2Alpha_one_ag2Beta_zero hω,
    orthoReflect_ag2Alpha_one_ag2Beta_one, orthoReflect_ag2Alpha_one_ag2Beta_two hω]

private lemma wBA_posRootVec {ω : ℂ} (hω : ω ≠ 0) (k : Fin 6) :
    (orthoReflectEquiv (ag2Beta ω 0) (bilinPair_ag2Beta_self_ne_zero hω 0) *
      orthoReflectEquiv (ag2Alpha ω 1) (bilinPair_ag2Alpha_self_ne_zero hω 1)) (posRootVec ω k) =
      if (perm_wBA k).2 then posRootVec ω (perm_wBA k).1 else -posRootVec ω (perm_wBA k).1 := by
  rw [mul_apply_eq_comp]
  fin_cases k <;>
    simp only [sA1_posRootVec hω, map_neg, sB0_posRootVec hω, perm_wBA, perm_sB0,
      ite_true, ite_false, Bool.false_eq_true]

private lemma wAA_posRootVec {ω : ℂ} (hω : ω ≠ 0) (k : Fin 6) :
    (orthoReflectEquiv (ag2Alpha ω 0) (bilinPair_ag2Alpha_self_ne_zero hω 0) *
      orthoReflectEquiv (ag2Alpha ω 1) (bilinPair_ag2Alpha_self_ne_zero hω 1)) (posRootVec ω k) =
      if (perm_wAA k).2 then posRootVec ω (perm_wAA k).1 else -posRootVec ω (perm_wAA k).1 := by
  rw [mul_apply_eq_comp]
  fin_cases k <;>
    simp only [sA1_posRootVec hω, map_neg, sA0_posRootVec hω, perm_wAA, perm_sA0,
      ite_true, ite_false, Bool.false_eq_true, neg_neg]

private lemma wA10_posRootVec {ω : ℂ} (hω : ω ≠ 0) (k : Fin 6) :
    (orthoReflectEquiv (ag2Alpha ω 1) (bilinPair_ag2Alpha_self_ne_zero hω 1) *
      orthoReflectEquiv (ag2Alpha ω 0) (bilinPair_ag2Alpha_self_ne_zero hω 0)) (posRootVec ω k) =
      if (perm_wA10 k).2 then posRootVec ω (perm_wA10 k).1
      else -posRootVec ω (perm_wA10 k).1 := by
  rw [mul_apply_eq_comp]
  fin_cases k <;>
    simp only [sA0_posRootVec hω, map_neg, sA1_posRootVec hω, perm_wA10, perm_sA0,
      ite_true, ite_false, Bool.false_eq_true, neg_neg]

/-- Factor list of `ag2SecondCoeff ω m ((4 : ℂ) • ag2Beta ω 0)`. -/
def list4b0 (m : ℕ) : List (Fin 6 × ℚ × ℚ) :=
  [ (1, 0, -(m : ℚ)), (1, 1, 1 - (m : ℚ)), (2, 0, (m : ℚ)), (2, -1, (m : ℚ) - 1),
    (4, 0, 3 * (m : ℚ) + 2), (4, -1, 3 * (m : ℚ) - 1),
    (5, 0, -(3 * (m : ℚ) + 2)), (5, 1, -(3 * (m : ℚ) - 1)),
    (3, 0, 3 * (m : ℚ) + 2), (3, -1, 3 * (m : ℚ) - 1),
    (3, -2, 3 * (m : ℚ)), (3, -3, 3 * (m : ℚ) - 3) ]

/-- Factor list of `ag2SecondCoeff ω m ((2 : ℂ) • ag2Beta ω 0)`. -/
def list2b0 (m : ℕ) : List (Fin 6 × ℚ × ℚ) :=
  [ (0, 1, 5 / 3), (0, -1, -(5 / 3)), (1, 0, -(m : ℚ)), (2, 0, (m : ℚ)),
    (4, 0, 3 * (m : ℚ) + 2), (4, -2, -(3 * (m : ℚ) + 2)), (4, 1, 3 * (m : ℚ)),
    (5, 0, -(3 * (m : ℚ) + 2)), (5, 2, 3 * (m : ℚ) + 2), (5, -1, -(3 * (m : ℚ))),
    (3, 0, 3 * (m : ℚ) + 2), (3, -1, 3 * (m : ℚ) - 1), (3, -3, -7), (3, 1, 5) ]

/-- Factor list of `ag2SecondCoeff ω m ((2 : ℂ) • ag2Alpha ω 0)`. -/
def list2a0 (m : ℕ) : List (Fin 6 × ℚ × ℚ) :=
  [ (4, 0, 3 * (m : ℚ) + 2), (4, -1, 3 * (m : ℚ)), (4, -2, 3 * (m : ℚ) - 2),
    (5, 0, 3 * (m : ℚ) + 2), (5, -1, 3 * (m : ℚ)), (5, -2, 3 * (m : ℚ) - 2),
    (3, 1, 7), (3, -1, -7),
    (1, 0, (m : ℚ)), (2, 0, (m : ℚ)), (0, 0, (m : ℚ)), (0, -1, (m : ℚ) - 1) ]

theorem list4b0_def (m : ℕ) : list4b0 m =
  [ (1, 0, -(m : ℚ)), (1, 1, 1 - (m : ℚ)), (2, 0, (m : ℚ)), (2, -1, (m : ℚ) - 1),
    (4, 0, 3 * (m : ℚ) + 2), (4, -1, 3 * (m : ℚ) - 1),
    (5, 0, -(3 * (m : ℚ) + 2)), (5, 1, -(3 * (m : ℚ) - 1)),
    (3, 0, 3 * (m : ℚ) + 2), (3, -1, 3 * (m : ℚ) - 1),
    (3, -2, 3 * (m : ℚ)), (3, -3, 3 * (m : ℚ) - 3) ] := by rfl

theorem list2b0_def (m : ℕ) : list2b0 m =
  [ (0, 1, 5 / 3), (0, -1, -(5 / 3)), (1, 0, -(m : ℚ)), (2, 0, (m : ℚ)),
    (4, 0, 3 * (m : ℚ) + 2), (4, -2, -(3 * (m : ℚ) + 2)), (4, 1, 3 * (m : ℚ)),
    (5, 0, -(3 * (m : ℚ) + 2)), (5, 2, 3 * (m : ℚ) + 2), (5, -1, -(3 * (m : ℚ))),
    (3, 0, 3 * (m : ℚ) + 2), (3, -1, 3 * (m : ℚ) - 1), (3, -3, -7), (3, 1, 5) ] := by rfl

theorem list2a0_def (m : ℕ) : list2a0 m =
  [ (4, 0, 3 * (m : ℚ) + 2), (4, -1, 3 * (m : ℚ)), (4, -2, 3 * (m : ℚ) - 2),
    (5, 0, 3 * (m : ℚ) + 2), (5, -1, 3 * (m : ℚ)), (5, -2, 3 * (m : ℚ) - 2),
    (3, 1, 7), (3, -1, -7),
    (1, 0, (m : ℚ)), (2, 0, (m : ℚ)), (0, 0, (m : ℚ)), (0, -1, (m : ℚ) - 1) ] := by rfl

theorem coeff_4b0_eq_listProd {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ag2SecondCoeff ω m ((4 : ℂ) • ag2Beta ω 0) =
      algebraMap ℂ (RatFuncn 2) (8 * ω ^ 2) * listProdRatFactor ω (list4b0 m) := by
  rw [ag2SecondCoeff_four_smul_ag2Beta_zero_eq_listProd hω m,
    ag2SecondLambda_four_smul_ag2Beta hω, bilinPair_ag2Beta_self]
  congr 1
  simp only [listProdRatFactor, list4b0, posRootVec, List.map_cons, List.map_nil]
  push_cast
  rfl

theorem coeff_2b0_eq_listProd {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ag2SecondCoeff ω m ((2 : ℂ) • ag2Beta ω 0) =
      algebraMap ℂ (RatFuncn 2) (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2) *
        listProdRatFactor ω (list2b0 m) := by
  rw [ag2SecondCoeff_two_smul_ag2Beta_zero_eq_ratListProd hω m,
    ag2SecondLambda_two_smul_ag2Beta hω, bilinPair_ag2Beta_self]
  rfl

theorem coeff_2a0_eq_listProd {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ag2SecondCoeff ω m ((2 : ℂ) • ag2Alpha ω 0) =
      algebraMap ℂ (RatFuncn 2) ((m : ℂ) * (m + 1 : ℂ) * (3 * ω ^ 2)) *
        listProdRatFactor ω (list2a0 m) := by
  rw [ag2SecondCoeff_two_smul_ag2Alpha_zero_eq_listProd hω m,
    ag2SecondLambda_two_smul_ag2Alpha hω, bilinPair_ag2Alpha_self]
  congr 1
  simp only [listProdRatFactor, list2a0, posRootVec, List.map_cons, List.map_nil]
  norm_num

private lemma coeff_weyl_eq {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup (ag2Config ω hω m hm))
    (σ : Fin 6 → Fin 6 × Bool)
    (hσ : ∀ k : Fin 6, w (posRootVec ω k) =
      if (σ k).2 then posRootVec ω (σ k).1 else -posRootVec ω (σ k).1)
    {τ₀ τ : Fin 2 → ℂ} (hτ : w τ₀ = τ) {κ : ℂ} {M : List (Fin 6 × ℚ × ℚ)}
    (hτ₀ : ag2SecondCoeff ω m τ₀ = algebraMap ℂ (RatFuncn 2) κ * listProdRatFactor ω M) :
    ag2SecondCoeff ω m τ =
      algebraMap ℂ (RatFuncn 2) κ * listProdRatFactor ω (applyRootPerm σ M) := by
  rw [← hτ, ← ratMapLinearEquiv_ag2SecondCoeff hω m hm hw, hτ₀, map_mul, AlgEquiv.commutes,
    ratMapLinearEquiv_listProdRatFactor (bilinPair_weylGroup hw) σ hσ]

private lemma coeff_neg_four_smul_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ag2SecondCoeff ω m (-((4 : ℂ) • ag2Beta ω 0)) =
      algebraMap ℂ (RatFuncn 2) (8 * ω ^ 2) *
        listProdRatFactor ω (applyRootPerm perm_sB0 (list4b0 m)) :=
  coeff_weyl_eq hω hm (sB0_mem_weylGroup hω hm) perm_sB0 (sB0_posRootVec hω)
    (by rw [map_smul, orthoReflectEquiv_apply, orthoReflect_ag2Beta_zero_self hω, smul_neg])
    (coeff_4b0_eq_listProd hω m)

theorem coeff_four_smul_ag2Beta_one {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ag2SecondCoeff ω m ((4 : ℂ) • ag2Beta ω 1) =
      algebraMap ℂ (RatFuncn 2) (8 * ω ^ 2) *
        listProdRatFactor ω (applyRootPerm perm_wBA (list4b0 m)) :=
  coeff_weyl_eq hω hm (mul_mem (sB0_mem_weylGroup hω hm) (sA1_mem_weylGroup hω hm))
    perm_wBA (wBA_posRootVec hω)
    (by rw [map_smul, mul_apply_eq_comp, orthoReflectEquiv_apply, orthoReflectEquiv_apply,
      orthoReflect_ag2Alpha_one_ag2Beta_zero hω, orthoReflect_ag2Beta_zero_ag2Beta_two hω])
    (coeff_4b0_eq_listProd hω m)

private lemma coeff_neg_four_smul_ag2Beta_one {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ag2SecondCoeff ω m (-((4 : ℂ) • ag2Beta ω 1)) =
      algebraMap ℂ (RatFuncn 2) (8 * ω ^ 2) *
        listProdRatFactor ω (applyRootPerm perm_wAA (list4b0 m)) :=
  coeff_weyl_eq hω hm (mul_mem (sA0_mem_weylGroup hω hm) (sA1_mem_weylGroup hω hm))
    perm_wAA (wAA_posRootVec hω)
    (by rw [map_smul, mul_apply_eq_comp, orthoReflectEquiv_apply, orthoReflectEquiv_apply,
      orthoReflect_ag2Alpha_one_ag2Beta_zero hω, orthoReflect_ag2Alpha_zero_ag2Beta_two hω,
      smul_neg])
    (coeff_4b0_eq_listProd hω m)

private lemma coeff_neg_two_smul_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ag2SecondCoeff ω m (-((2 : ℂ) • ag2Beta ω 0)) =
      algebraMap ℂ (RatFuncn 2) (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2) *
        listProdRatFactor ω (applyRootPerm perm_sB0 (list2b0 m)) :=
  coeff_weyl_eq hω hm (sB0_mem_weylGroup hω hm) perm_sB0 (sB0_posRootVec hω)
    (by rw [map_smul, orthoReflectEquiv_apply, orthoReflect_ag2Beta_zero_self hω, smul_neg])
    (coeff_2b0_eq_listProd hω m)

theorem coeff_two_smul_ag2Beta_one {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ag2SecondCoeff ω m ((2 : ℂ) • ag2Beta ω 1) =
      algebraMap ℂ (RatFuncn 2) (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2) *
        listProdRatFactor ω (applyRootPerm perm_wBA (list2b0 m)) :=
  coeff_weyl_eq hω hm (mul_mem (sB0_mem_weylGroup hω hm) (sA1_mem_weylGroup hω hm))
    perm_wBA (wBA_posRootVec hω)
    (by rw [map_smul, mul_apply_eq_comp, orthoReflectEquiv_apply, orthoReflectEquiv_apply,
      orthoReflect_ag2Alpha_one_ag2Beta_zero hω, orthoReflect_ag2Beta_zero_ag2Beta_two hω])
    (coeff_2b0_eq_listProd hω m)

theorem coeff_neg_two_smul_ag2Beta_one {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ag2SecondCoeff ω m (-((2 : ℂ) • ag2Beta ω 1)) =
      algebraMap ℂ (RatFuncn 2) (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2) *
        listProdRatFactor ω (applyRootPerm perm_wAA (list2b0 m)) :=
  coeff_weyl_eq hω hm (mul_mem (sA0_mem_weylGroup hω hm) (sA1_mem_weylGroup hω hm))
    perm_wAA (wAA_posRootVec hω)
    (by rw [map_smul, mul_apply_eq_comp, orthoReflectEquiv_apply, orthoReflectEquiv_apply,
      orthoReflect_ag2Alpha_one_ag2Beta_zero hω, orthoReflect_ag2Alpha_zero_ag2Beta_two hω,
      smul_neg])
    (coeff_2b0_eq_listProd hω m)

private lemma coeff_neg_two_smul_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ag2SecondCoeff ω m (-((2 : ℂ) • ag2Alpha ω 0)) =
      algebraMap ℂ (RatFuncn 2) ((m : ℂ) * (m + 1 : ℂ) * (3 * ω ^ 2)) *
        listProdRatFactor ω (applyRootPerm perm_sA0 (list2a0 m)) :=
  coeff_weyl_eq hω hm (sA0_mem_weylGroup hω hm) perm_sA0 (sA0_posRootVec hω)
    (by rw [map_smul, orthoReflectEquiv_apply, orthoReflect_ag2Alpha_zero_self hω, smul_neg])
    (coeff_2a0_eq_listProd hω m)

theorem coeff_two_smul_ag2Alpha_one {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ag2SecondCoeff ω m ((2 : ℂ) • ag2Alpha ω 1) =
      algebraMap ℂ (RatFuncn 2) ((m : ℂ) * (m + 1 : ℂ) * (3 * ω ^ 2)) *
        listProdRatFactor ω (applyRootPerm perm_wBA (list2a0 m)) :=
  coeff_weyl_eq hω hm (mul_mem (sB0_mem_weylGroup hω hm) (sA1_mem_weylGroup hω hm))
    perm_wBA (wBA_posRootVec hω)
    (by rw [map_smul, mul_apply_eq_comp, orthoReflectEquiv_apply, orthoReflectEquiv_apply,
      orthoReflect_ag2Alpha_one_ag2Alpha_zero hω, orthoReflect_ag2Beta_zero_ag2Alpha_two hω])
    (coeff_2a0_eq_listProd hω m)

theorem coeff_neg_two_smul_ag2Alpha_one {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ag2SecondCoeff ω m (-((2 : ℂ) • ag2Alpha ω 1)) =
      algebraMap ℂ (RatFuncn 2) ((m : ℂ) * (m + 1 : ℂ) * (3 * ω ^ 2)) *
        listProdRatFactor ω (applyRootPerm perm_wAA (list2a0 m)) :=
  coeff_weyl_eq hω hm (mul_mem (sA0_mem_weylGroup hω hm) (sA1_mem_weylGroup hω hm))
    perm_wAA (wAA_posRootVec hω)
    (by rw [map_smul, mul_apply_eq_comp, orthoReflectEquiv_apply, orthoReflectEquiv_apply,
      orthoReflect_ag2Alpha_one_ag2Alpha_zero hω, orthoReflect_ag2Alpha_zero_ag2Alpha_two hω,
      smul_neg])
    (coeff_2a0_eq_listProd hω m)

private lemma coeff_neg_two_smul_ag2Alpha_two {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ag2SecondCoeff ω m (-((2 : ℂ) • ag2Alpha ω 2)) =
      algebraMap ℂ (RatFuncn 2) ((m : ℂ) * (m + 1 : ℂ) * (3 * ω ^ 2)) *
        listProdRatFactor ω (applyRootPerm perm_wA10 (list2a0 m)) :=
  coeff_weyl_eq hω hm (mul_mem (sA1_mem_weylGroup hω hm) (sA0_mem_weylGroup hω hm))
    perm_wA10 (wA10_posRootVec hω)
    (by rw [map_smul, mul_apply_eq_comp, orthoReflectEquiv_apply, orthoReflectEquiv_apply,
      orthoReflect_ag2Alpha_zero_self hω, orthoReflect_neg,
      orthoReflect_ag2Alpha_one_ag2Alpha_zero hω, smul_neg])
    (coeff_2a0_eq_listProd hω m)

end FactorListsAndWeyl

/-! ### 2. Residue Cancellation along $\beta_1$, $\alpha_1$, and $G_2$ Weyl Orbits -/

section ResidueCancellation

private def noPole (k₀ : Fin 6) (r : ℚ) : List (Fin 6 × ℚ × ℚ) → Bool
  | [] => true
  | hd :: tl => (hd.1 != k₀ || hd.2.1 != r) && noPole k₀ r tl

private lemma forall_of_noPole {k₀ : Fin 6} {r : ℚ} {M : List (Fin 6 × ℚ × ℚ)}
    (h : noPole k₀ r M = true) : ∀ x ∈ M, x.1 ≠ k₀ ∨ x.2.1 ≠ r := by
  induction M with
  | nil => simp
  | cons hd tl ih =>
    simp only [noPole, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

/-- Exhaustive 18-case decomposition of `twoAG2Shifts ω`. -/
theorem mem_twoAG2Shifts_cases {ω : ℂ} {τ : Fin 2 → ℂ} (hτ : τ ∈ twoAG2Shifts ω) :
    τ = (4 : ℂ) • ag2Beta ω 0 ∨ τ = -((4 : ℂ) • ag2Beta ω 0) ∨
    τ = (4 : ℂ) • ag2Beta ω 1 ∨ τ = -((4 : ℂ) • ag2Beta ω 1) ∨
    τ = (4 : ℂ) • ag2Beta ω 2 ∨ τ = -((4 : ℂ) • ag2Beta ω 2) ∨
    τ = (2 : ℂ) • ag2Beta ω 0 ∨ τ = -((2 : ℂ) • ag2Beta ω 0) ∨
    τ = (2 : ℂ) • ag2Beta ω 1 ∨ τ = -((2 : ℂ) • ag2Beta ω 1) ∨
    τ = (2 : ℂ) • ag2Beta ω 2 ∨ τ = -((2 : ℂ) • ag2Beta ω 2) ∨
    τ = (2 : ℂ) • ag2Alpha ω 0 ∨ τ = -((2 : ℂ) • ag2Alpha ω 0) ∨
    τ = (2 : ℂ) • ag2Alpha ω 1 ∨ τ = -((2 : ℂ) • ag2Alpha ω 1) ∨
    τ = (2 : ℂ) • ag2Alpha ω 2 ∨ τ = -((2 : ℂ) • ag2Alpha ω 2) := by
  rcases mem_twoAG2Shifts_iff_orbits.mp hτ with h4 | h2s | h2l
  · obtain ⟨j, hj | hj⟩ := mem_g2ShortRoots.mp h4
    · have hτj : τ = (4 : ℂ) • ag2Beta ω j := by rw [← hj, smul_smul]; norm_num
      rw [hτj]; fin_cases j <;> simp
    · have hτj : τ = -((4 : ℂ) • ag2Beta ω j) := by
        calc τ = (4 : ℂ) • ((1 / 4 : ℂ) • τ) := by rw [smul_smul]; norm_num
          _ = (4 : ℂ) • (-ag2Beta ω j) := by rw [hj]
          _ = -((4 : ℂ) • ag2Beta ω j) := smul_neg _ _
      rw [hτj]; fin_cases j <;> simp
  · obtain ⟨j, hj | hj⟩ := mem_g2ShortRoots.mp h2s
    · have hτj : τ = (2 : ℂ) • ag2Beta ω j := by rw [← hj, smul_smul]; norm_num
      rw [hτj]; fin_cases j <;> simp
    · have hτj : τ = -((2 : ℂ) • ag2Beta ω j) := by
        calc τ = (2 : ℂ) • ((1 / 2 : ℂ) • τ) := by rw [smul_smul]; norm_num
          _ = (2 : ℂ) • (-ag2Beta ω j) := by rw [hj]
          _ = -((2 : ℂ) • ag2Beta ω j) := smul_neg _ _
      rw [hτj]; fin_cases j <;> simp
  · obtain ⟨j, hj | hj⟩ := mem_g2LongRoots.mp h2l
    · have hτj : τ = (2 : ℂ) • ag2Alpha ω j := by rw [← hj, smul_smul]; norm_num
      rw [hτj]; fin_cases j <;> simp
    · have hτj : τ = -((2 : ℂ) • ag2Alpha ω j) := by
        calc τ = (2 : ℂ) • ((1 / 2 : ℂ) • τ) := by rw [smul_smul]; norm_num
          _ = (2 : ℂ) • (-ag2Alpha ω j) := by rw [hj]
          _ = -((2 : ℂ) • ag2Alpha ω j) := smul_neg _ _
      rw [hτj]; fin_cases j <;> simp

private lemma bilinPair_twoAG2Shifts_self {ω : ℂ} {v : Fin 2 → ℂ} (hv : v ∈ twoAG2Shifts ω) :
    ∃ N : ℕ, (N = 4 ∨ N = 12 ∨ N = 16) ∧ bilinPair v v = (N : ℂ) * ω ^ 2 := by
  rcases mem_twoAG2Shifts_iff_orbits.mp hv with h4 | h2s | h2l
  · refine ⟨16, Or.inr (Or.inr rfl), ?_⟩
    have h := bilinPair_self_of_mem_g2ShortRoots h4
    rw [bilinPair_smul_left, bilinPair_smul_right] at h
    linear_combination 16 * h
  · refine ⟨4, Or.inl rfl, ?_⟩
    have h := bilinPair_self_of_mem_g2ShortRoots h2s
    rw [bilinPair_smul_left, bilinPair_smul_right] at h
    linear_combination 4 * h
  · refine ⟨12, Or.inr (Or.inl rfl), ?_⟩
    have h := bilinPair_self_of_mem_g2LongRoots h2l
    rw [bilinPair_smul_left, bilinPair_smul_right] at h
    linear_combination 4 * h

private lemma int_quad_solve (N K b : ℤ) (hK : 1 ≤ K) (hN : 4 ≤ N) (hb : -4 ≤ b)
    {z : ℤ} (hz1 : 1 ≤ z)
    {M : ℕ} (hM : M = 4 ∨ M = 12 ∨ M = 16)
    (hMeq : (M : ℤ) = N + 4 * K * z * b + 4 * K * z ^ 2) :
    z ∈ ([1, 2, 3, 4] : List ℤ) := by
  have hle16 : (M : ℤ) ≤ 16 := by omega
  have hz_ub : z ≤ 4 := by
    by_contra h5
    have hz5 : 5 ≤ z := by omega
    have hzb1 : 1 ≤ z + b := by omega
    have h4K : 4 ≤ 4 * K := by omega
    have h4Kz : 20 ≤ 4 * K * z := by nlinarith
    have hprod : 20 ≤ 4 * K * z * (z + b) := by nlinarith
    nlinarith
  have hcases : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  simpa using hcases

private lemma inSingularitySet_pos_real_finset {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {α τ : Fin 2 → ℂ} (hα_red : α ∈ (ag2Config ω hω m hm).reducedPosRoots)
    {r : ℝ} (hr : 0 < r)
    (hmem : (α, (r : ℂ)) ∈ singularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ)
    (hne : partnerShift α τ (r : ℂ) ≠ 0)
    (N K : ℕ) (b : ℤ) (hK : 1 ≤ K) (hN : 4 ≤ N) (hb_ge : -4 ≤ b)
    (hb : bilinPair τ (coroot ((2 : ℂ) • α)) = (b : ℂ))
    (hτ2 : bilinPair τ τ = (N : ℂ) * ω ^ 2)
    (hα2 : bilinPair α α = (K : ℂ) * ω ^ 2) :
    ∃ z : ℤ, z ∈ ([1, 2, 3, 4] : List ℤ) ∧ r = (z : ℝ) ∧ z + b ≠ 0 ∧
      (N : ℤ) + 4 * (K : ℤ) * z * b + 4 * (K : ℤ) * z ^ 2 ∈ ([4, 12, 16] : List ℤ) := by
  obtain ⟨_, hlam, ⟨s, hs, hs_eq⟩⟩ := mem_singularitySet.mp hmem
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun hs0 ↦
    (isWeylInvariantAxiomatics_ag2Config hω m hm).1 α hα_red (hs0 ▸ hs)
  obtain ⟨z, hrz, hzb⟩ : ∃ z : ℤ, r = (z : ℝ) ∧ z + b ≠ 0 := by
    rcases hs_eq with hpos | hneg
    · have hre := congrArg Complex.re hpos
      simp only [Complex.add_re, Complex.ofReal_re, hb, Complex.intCast_re,
        Complex.natCast_re] at hre
      refine ⟨(s : ℤ) - b, by push_cast; linarith, by omega⟩
    · have hre := congrArg Complex.re hneg
      simp only [Complex.add_re, Complex.ofReal_re, hb, Complex.intCast_re, Complex.neg_re,
        Complex.natCast_re] at hre
      refine ⟨-(s : ℤ) - b, by push_cast; linarith, by omega⟩
  have hz1 : 1 ≤ z := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := hrz ▸ hr
    have hz_int : 0 < z := Int.cast_pos.mp hz_pos
    omega
  obtain ⟨M, hM, hMeq⟩ := bilinPair_twoAG2Shifts_self (hlam.resolve_left hne)
  have hα_ni : bilinPair α α ≠ 0 := (ag2Config ω hω m hm).nonisotropic α
    ((ag2Config ω hω m hm).posRoots_subset_roots
      ((ag2Config ω hω m hm).reducedPosRoots_subset_posRoots hα_red))
  have hατ : bilinPair α τ = (b : ℂ) * bilinPair α α := by
    rw [bilinPair_comm]
    refine (div_eq_iff hα_ni).mp ?_
    rwa [← bilinPair_coroot_two_smul]
  have hps : bilinPair (partnerShift α τ (r : ℂ)) (partnerShift α τ (r : ℂ)) =
      (((N : ℤ) + 4 * (K : ℤ) * z * b + 4 * (K : ℤ) * z ^ 2 : ℤ) : ℂ) * ω ^ 2 := by
    rw [partnerShift_def, bilinPair_sub_left, bilinPair_sub_right, bilinPair_sub_right,
      bilinPair_orthoReflect hα_ni, bilinPair_smul_left, bilinPair_smul_right,
      bilinPair_smul_right, bilinPair_smul_left, bilinPair_comm (orthoReflect α τ) α,
      bilinPair_orthoReflect_self_left hα_ni, hατ, hτ2, hα2, hrz]
    push_cast
    ring
  rw [hps] at hMeq
  have hMeq' : ((M : ℤ) : ℂ) * ω ^ 2 =
      (((N : ℤ) + 4 * (K : ℤ) * z * b + 4 * (K : ℤ) * z ^ 2 : ℤ) : ℂ) * ω ^ 2 := by
    simpa using hMeq.symm
  have hM_int : (M : ℤ) = (N : ℤ) + 4 * (K : ℤ) * z * b + 4 * (K : ℤ) * z ^ 2 :=
    Int.cast_injective (α := ℂ) (mul_right_cancel₀ (pow_ne_zero 2 hω) hMeq')
  have hz_mem := int_quad_solve (N : ℤ) (K : ℤ) b (by omega) (by omega) hb_ge hz1 hM hM_int
  refine ⟨z, hz_mem, hrz, hzb, ?_⟩
  rw [← hM_int]
  rcases hM with rfl | rfl | rfl <;> simp

private lemma quad_elim {r : ℝ} {K N : ℕ} {b : ℤ} {S : List ℤ}
    (h : ∃ z : ℤ, z ∈ ([1, 2, 3, 4] : List ℤ) ∧ r = (z : ℝ) ∧ z + b ≠ 0 ∧
      (N : ℤ) + 4 * (K : ℤ) * z * b + 4 * (K : ℤ) * z ^ 2 ∈ ([4, 12, 16] : List ℤ))
    (honly : ∀ z ∈ ([1, 2, 3, 4] : List ℤ), z + b ≠ 0 →
      (N : ℤ) + 4 * (K : ℤ) * z * b + 4 * (K : ℤ) * z ^ 2 ∈ ([4, 12, 16] : List ℤ) → z ∈ S) :
    ∃ z ∈ S, r = (z : ℝ) := by
  rcases h with ⟨z, hz, rfl, hzb, hM⟩
  exact ⟨z, honly z hz hzb hM, rfl⟩

private lemma coroot2_ag2Beta_zero_im {ω : ℂ} (hω : ω ≠ 0) {τ : Fin 2 → ℂ}
    (hτ : τ ∈ twoAG2Shifts ω) :
    (bilinPair τ (coroot ((2 : ℂ) • ag2Beta ω 0))).im = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_twoAG2Shifts.mp hτ
  obtain ⟨a, b, rfl⟩ := mem_lattice_of_mem_ag2Roots hu
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have heq : bilinPair ((2 : ℂ) • ((a : ℂ) • ag2Beta ω 0 + (b : ℂ) • ag2Alpha ω 1))
      (coroot ((2 : ℂ) • ag2Beta ω 0)) = ((2 * a - 3 * b : ℤ) : ℂ) := by
    rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_add_left, bilinPair_smul_left,
      bilinPair_smul_left, bilinPair_ag2Beta_self, bilinPair_ag2Alpha_one_ag2Beta_zero]
    field_simp [hsq]; push_cast; ring
  rw [heq, Complex.intCast_im]

private lemma coroot2_ag2Alpha_zero_im {ω : ℂ} (hω : ω ≠ 0) {τ : Fin 2 → ℂ}
    (hτ : τ ∈ twoAG2Shifts ω) :
    (bilinPair τ (coroot ((2 : ℂ) • ag2Alpha ω 0))).im = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_twoAG2Shifts.mp hτ
  obtain ⟨a, b, rfl⟩ := mem_lattice_of_mem_ag2Roots hu
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have heq : bilinPair ((2 : ℂ) • ((a : ℂ) • ag2Beta ω 0 + (b : ℂ) • ag2Alpha ω 1))
      (coroot ((2 : ℂ) • ag2Alpha ω 0)) = (b : ℂ) := by
    rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_add_left, bilinPair_smul_left,
      bilinPair_smul_left, bilinPair_ag2Beta_ag2Alpha_same, bilinPair_comm (ag2Alpha ω 1),
      bilinPair_ag2Alpha_zero_one, bilinPair_ag2Alpha_self]
    field_simp [hsq]; ring
  rw [heq, Complex.intCast_im]

private lemma mem_singularitySet_ag2Beta_zero_pos {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ : Fin 2 → ℂ} (hτ : τ ∈ twoAG2Shifts ω) {r : ℝ} (hr : 0 < r)
    (hmem : (ag2Beta ω 0, (r : ℂ)) ∈ singularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ)
    (hne : partnerShift (ag2Beta ω 0) τ (r : ℂ) ≠ 0) :
    (r = 3 ∧ (τ = -((4 : ℂ) • ag2Beta ω 0) ∨ τ = -((2 : ℂ) • ag2Beta ω 0))) ∨
    (r = 2 ∧ (τ = -((2 : ℂ) • ag2Beta ω 1) ∨ τ = -((2 : ℂ) • ag2Alpha ω 2) ∨
              τ = (2 : ℂ) • ag2Beta ω 2 ∨ τ = (2 : ℂ) • ag2Alpha ω 1)) ∨
    (r = 1 ∧ (τ = -((4 : ℂ) • ag2Beta ω 0) ∨ τ = (2 : ℂ) • ag2Beta ω 0 ∨
              τ = -((4 : ℂ) • ag2Beta ω 1) ∨ τ = -((2 : ℂ) • ag2Alpha ω 0) ∨
              τ = (4 : ℂ) • ag2Beta ω 2 ∨ τ = (2 : ℂ) • ag2Alpha ω 0 ∨
              τ = (2 : ℂ) • ag2Beta ω 1 ∨ τ = (2 : ℂ) • ag2Alpha ω 1 ∨
              τ = -((2 : ℂ) • ag2Beta ω 2) ∨ τ = -((2 : ℂ) • ag2Alpha ω 2))) := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hα_red := posRootVec_mem_reducedPosRoots hω hm 3
  have hα2 : bilinPair (ag2Beta ω 0) (ag2Beta ω 0) = (1 : ℕ) * ω ^ 2 := by
    simp [bilinPair_ag2Beta_self]
  have q : ∀ (S : List ℤ) (N : ℕ) (b : ℤ), 4 ≤ N → -4 ≤ b →
      bilinPair τ (coroot ((2 : ℂ) • ag2Beta ω 0)) = (b : ℂ) →
      bilinPair τ τ = (N : ℂ) * ω ^ 2 →
      (∀ z ∈ ([1, 2, 3, 4] : List ℤ), z + b ≠ 0 →
        (N : ℤ) + 4 * (1 : ℕ) * z * b + 4 * (1 : ℕ) * z ^ 2 ∈ ([4, 12, 16] : List ℤ) →
        z ∈ S) →
      ∃ z ∈ S, r = (z : ℝ) := fun S N b hN hb_ge hb hτ2 honly ↦
    quad_elim (inSingularitySet_pos_real_finset hω hm hα_red hr hmem hne N 1 b le_rfl hN hb_ge
      hb hτ2 hα2) honly
  rcases mem_twoAG2Shifts_cases hτ with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_neg_right,
      bilinPair_smul_left, bilinPair_smul_right, bilinPair_ag2Beta_self, bilinPair_ag2Alpha_self,
      bilinPair_comm (ag2Beta ω 1) (ag2Beta ω 0), bilinPair_comm (ag2Beta ω 2) (ag2Beta ω 0),
      bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_zero_two, bilinPair_ag2Alpha_ag2Beta_same,
      bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Alpha_two_ag2Beta_zero] at q
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 16 4 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨z, hz, rfl⟩ := q [1, 3] 16 (-4) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    rcases (by simpa using hz : z = 1 ∨ z = 3) with rfl | rfl
    · right; right; exact ⟨by norm_num, Or.inl rfl⟩
    · left; exact ⟨by norm_num, Or.inl rfl⟩
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 16 2 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨z, hz, rfl⟩ := q [1] 16 (-2) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    obtain rfl : z = 1 := by simpa using hz
    right; right; exact ⟨by norm_num, by simp only [true_or, or_true]⟩
  · obtain ⟨z, hz, rfl⟩ := q [1] 16 (-2) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    obtain rfl : z = 1 := by simpa using hz
    right; right; exact ⟨by norm_num, by simp only [true_or, or_true]⟩
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 16 2 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨z, hz, rfl⟩ := q [1] 4 2 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    obtain rfl : z = 1 := by simpa using hz
    right; right; exact ⟨by norm_num, Or.inr (Or.inl rfl)⟩
  · obtain ⟨z, hz, rfl⟩ := q [3] 4 (-2) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    obtain rfl : z = 3 := by simpa using hz
    left; exact ⟨by norm_num, Or.inr rfl⟩
  · obtain ⟨z, hz, rfl⟩ := q [1] 4 1 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    obtain rfl : z = 1 := by simpa using hz
    right; right; exact ⟨by norm_num, by simp only [true_or, or_true]⟩
  · obtain ⟨z, hz, rfl⟩ := q [2] 4 (-1) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    obtain rfl : z = 2 := by simpa using hz
    right; left; exact ⟨by norm_num, Or.inl rfl⟩
  · obtain ⟨z, hz, rfl⟩ := q [2] 4 (-1) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    obtain rfl : z = 2 := by simpa using hz
    right; left; exact ⟨by norm_num, by simp only [true_or, or_true]⟩
  · obtain ⟨z, hz, rfl⟩ := q [1] 4 1 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    obtain rfl : z = 1 := by simpa using hz
    right; right; exact ⟨by norm_num, by simp only [true_or, or_true]⟩
  · obtain ⟨z, hz, rfl⟩ := q [1] 12 0 (by norm_num) (by norm_num)
      (by simp) (by push_cast; ring) (by decide)
    obtain rfl : z = 1 := by simpa using hz
    right; right; exact ⟨by norm_num, by simp only [true_or, or_true]⟩
  · obtain ⟨z, hz, rfl⟩ := q [1] 12 0 (by norm_num) (by norm_num)
      (by simp) (by push_cast; ring) (by decide)
    obtain rfl : z = 1 := by simpa using hz
    right; right; exact ⟨by norm_num, by simp only [true_or, or_true]⟩
  · obtain ⟨z, hz, rfl⟩ := q [1, 2] 12 (-3) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    rcases (by simpa using hz : z = 1 ∨ z = 2) with rfl | rfl
    · right; right; exact ⟨by norm_num, by simp only [true_or, or_true]⟩
    · right; left; exact ⟨by norm_num, by simp only [or_true]⟩
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 12 3 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 12 3 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨z, hz, rfl⟩ := q [1, 2] 12 (-3) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    rcases (by simpa using hz : z = 1 ∨ z = 2) with rfl | rfl
    · right; right; exact ⟨by norm_num, by simp only [or_true]⟩
    · right; left; exact ⟨by norm_num, by simp only [true_or, or_true]⟩

private lemma mem_singularitySet_ag2Alpha_zero_pos {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ : Fin 2 → ℂ} (hτ : τ ∈ twoAG2Shifts ω) {r : ℝ} (hr : 0 < r)
    (hmem : (ag2Alpha ω 0, (r : ℂ)) ∈ singularitySet (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts τ)
    (hne : partnerShift (ag2Alpha ω 0) τ (r : ℂ) ≠ 0) :
    r = 1 ∧ (τ = -((4 : ℂ) • ag2Beta ω 1) ∨ τ = -((2 : ℂ) • ag2Beta ω 0) ∨
             τ = -((4 : ℂ) • ag2Beta ω 2) ∨ τ = (2 : ℂ) • ag2Beta ω 0) := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hα_red := posRootVec_mem_reducedPosRoots hω hm 0
  have hα2 : bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0) = (3 : ℕ) * ω ^ 2 := by
    simp [bilinPair_ag2Alpha_self]
  have q : ∀ (S : List ℤ) (N : ℕ) (b : ℤ), 4 ≤ N → -4 ≤ b →
      bilinPair τ (coroot ((2 : ℂ) • ag2Alpha ω 0)) = (b : ℂ) →
      bilinPair τ τ = (N : ℂ) * ω ^ 2 →
      (∀ z ∈ ([1, 2, 3, 4] : List ℤ), z + b ≠ 0 →
        (N : ℤ) + 4 * (3 : ℕ) * z * b + 4 * (3 : ℕ) * z ^ 2 ∈ ([4, 12, 16] : List ℤ) →
        z ∈ S) →
      ∃ z ∈ S, r = (z : ℝ) := fun S N b hN hb_ge hb hτ2 honly ↦
    quad_elim (inSingularitySet_pos_real_finset hω hm hα_red hr hmem hne N 3 b (by norm_num) hN
      hb_ge hb hτ2 hα2) honly
  rcases mem_twoAG2Shifts_cases hτ with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_neg_right,
      bilinPair_smul_left, bilinPair_smul_right, bilinPair_ag2Beta_self, bilinPair_ag2Alpha_self,
      bilinPair_comm (ag2Beta ω 0) (ag2Alpha ω 0), bilinPair_comm (ag2Beta ω 1) (ag2Alpha ω 0),
      bilinPair_comm (ag2Beta ω 2) (ag2Alpha ω 0), bilinPair_comm (ag2Alpha ω 1) (ag2Alpha ω 0),
      bilinPair_comm (ag2Alpha ω 2) (ag2Alpha ω 0), bilinPair_ag2Alpha_zero_one,
      bilinPair_ag2Alpha_zero_two, bilinPair_ag2Alpha_ag2Beta_same,
      bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Alpha_zero_ag2Beta_two] at q
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 16 0 (by norm_num) (by norm_num)
      (by simp) (by push_cast; ring) (by decide)
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 16 0 (by norm_num) (by norm_num)
      (by simp) (by push_cast; ring) (by decide)
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 16 2 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨z, hz, rfl⟩ := q [1] 16 (-2) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    obtain rfl : z = 1 := by simpa using hz
    exact ⟨by norm_num, Or.inl rfl⟩
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 16 2 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨z, hz, rfl⟩ := q [1] 16 (-2) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
    obtain rfl : z = 1 := by simpa using hz
    exact ⟨by norm_num, Or.inr (Or.inr (Or.inl rfl))⟩
  · obtain ⟨z, hz, rfl⟩ := q [1] 4 0 (by norm_num) (by norm_num)
      (by simp) (by push_cast; ring) (by decide)
    obtain rfl : z = 1 := by simpa using hz
    exact ⟨by norm_num, Or.inr (Or.inr (Or.inr rfl))⟩
  · obtain ⟨z, hz, rfl⟩ := q [1] 4 0 (by norm_num) (by norm_num)
      (by simp) (by push_cast; ring) (by decide)
    obtain rfl : z = 1 := by simpa using hz
    exact ⟨by norm_num, Or.inr (Or.inl rfl)⟩
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 4 1 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 4 (-1) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 4 1 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 4 (-1) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 12 2 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 12 (-2) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 12 1 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 12 (-1) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 12 1 (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)
  · obtain ⟨_, ⟨⟩, _⟩ := q [] 12 (-1) (by norm_num) (by norm_num)
      (by field_simp [hsq]; norm_num) (by push_cast; ring) (by decide)

private def restList (k₀ : Fin 6) (r : ℚ) (M : List (Fin 6 × ℚ × ℚ)) :
    List (Fin 6 × ℚ × ℚ) :=
  match splitPole k₀ r M with
  | some (_, tl) => tl
  | none => []

private lemma hyperplaneResidue_add_eq_zero_of_split {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (k₀ : Fin 6) (r : ℚ) (α : Fin 2 → ℂ) (hα : posRootVec ω k₀ = α) (c : ℂ) (hc : (r : ℂ) = c)
    (κ₁ κ₂ : ℂ) {f₁ f₂ : RatFuncn 2} (M₁ M₂ : List (Fin 6 × ℚ × ℚ))
    (hf₁ : f₁ = algebraMap ℂ (RatFuncn 2) κ₁ * listProdRatFactor ω M₁)
    (hf₂ : f₂ = algebraMap ℂ (RatFuncn 2) κ₂ * listProdRatFactor ω M₂)
    (hs₁ : (splitPole k₀ r M₁).isSome = true)
    (hs₂ : (splitPole k₀ r M₂).isSome = true)
    (hno₁ : noPole k₀ r (restList k₀ r M₁) = true)
    (hno₂ : noPole k₀ r (restList k₀ r M₂) = true)
    (hvan : ∀ z : Fin 2 → ℂ, bilinPair α z = c * bilinPair α α →
      κ₁ * (M₁.map fun x ↦ evalPosForm ω (bilinPair (ag2Alpha ω 0) z)
              (bilinPair (ag2Beta ω 0) z) x.1 x.2.2).prod *
            ((restList k₀ r M₂).map fun x ↦ evalPosForm ω (bilinPair (ag2Alpha ω 0) z)
              (bilinPair (ag2Beta ω 0) z) x.1 x.2.1).prod +
      κ₂ * (M₂.map fun x ↦ evalPosForm ω (bilinPair (ag2Alpha ω 0) z)
              (bilinPair (ag2Beta ω 0) z) x.1 x.2.2).prod *
            ((restList k₀ r M₁).map fun x ↦ evalPosForm ω (bilinPair (ag2Alpha ω 0) z)
              (bilinPair (ag2Beta ω 0) z) x.1 x.2.1).prod = 0) :
    hyperplaneResidue α (c * bilinPair α α) (f₁ + f₂) = 0 := by
  subst hα hc
  cases h1 : splitPole k₀ r M₁ with
  | none => simp [h1] at hs₁
  | some p₁ =>
    cases h2 : splitPole k₀ r M₂ with
    | none => simp [h2] at hs₂
    | some p₂ =>
      have hr₁ : restList k₀ r M₁ = p₁.2 := by simp [restList, h1]
      have hr₂ : restList k₀ r M₂ = p₂.2 := by simp [restList, h2]
      rw [hr₁] at hno₁ hvan
      rw [hr₂] at hno₂ hvan
      exact hyperplaneResidue_add_eq_zero_of_lists hω hm k₀ r κ₁ κ₂ hf₁ hf₂ h1 h2
        (forall_of_noPole hno₁) (forall_of_noPole hno₂) hvan

private lemma hyperplaneResidue_neg_4b0_neg_2b0 {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    hyperplaneResidue (ag2Beta ω 0) (3 * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (ag2SecondCoeff ω m (-((4 : ℂ) • ag2Beta ω 0)) +
        ag2SecondCoeff ω m (-((2 : ℂ) • ag2Beta ω 0))) = 0 := by
  refine hyperplaneResidue_add_eq_zero_of_split hω hm 3 3 (ag2Beta ω 0) rfl 3 (by norm_num)
    (8 * ω ^ 2) (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2)
    (applyRootPerm perm_sB0 (list4b0 m)) (applyRootPerm perm_sB0 (list2b0 m))
    (coeff_neg_four_smul_ag2Beta_zero hω hm) (coeff_neg_two_smul_ag2Beta_zero hω hm)
    (by norm_num [splitPole, applyRootPerm, list4b0, perm_sB0])
    (by norm_num [splitPole, applyRootPerm, list2b0, perm_sB0])
    (by norm_num [restList, splitPole, noPole, applyRootPerm, list4b0, perm_sB0, bne_iff_ne])
    (by norm_num [restList, splitPole, noPole, applyRootPerm, list2b0, perm_sB0, bne_iff_ne])
    fun z hz ↦ ?_
  have hB : bilinPair (ag2Beta ω 0) z = 3 * ω ^ 2 := by simpa [bilinPair_ag2Beta_self] using hz
  simp only [restList, splitPole, applyRootPerm, list4b0, list2b0, perm_sB0,
    hB, evalPosForm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num; ring

private lemma hyperplaneResidue_neg_2b1_neg_2a2 {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    hyperplaneResidue (ag2Beta ω 0) (2 * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (ag2SecondCoeff ω m (-((2 : ℂ) • ag2Beta ω 1)) +
        ag2SecondCoeff ω m (-((2 : ℂ) • ag2Alpha ω 2))) = 0 := by
  refine hyperplaneResidue_add_eq_zero_of_split hω hm 3 2 (ag2Beta ω 0) rfl 2 (by norm_num)
    (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2) ((m : ℂ) * (m + 1 : ℂ) * (3 * ω ^ 2))
    (applyRootPerm perm_wAA (list2b0 m)) (applyRootPerm perm_wA10 (list2a0 m))
    (coeff_neg_two_smul_ag2Beta_one hω hm) (coeff_neg_two_smul_ag2Alpha_two hω hm)
    (by norm_num [splitPole, applyRootPerm, list2b0, perm_wAA])
    (by norm_num [splitPole, applyRootPerm, list2a0, perm_wA10])
    (by norm_num [restList, splitPole, noPole, applyRootPerm, list2b0, perm_wAA, bne_iff_ne])
    (by norm_num [restList, splitPole, noPole, applyRootPerm, list2a0, perm_wA10, bne_iff_ne])
    fun z hz ↦ ?_
  have hB : bilinPair (ag2Beta ω 0) z = 2 * ω ^ 2 := by simpa [bilinPair_ag2Beta_self] using hz
  simp only [restList, splitPole, applyRootPerm, list2b0, list2a0, perm_wAA, perm_wA10,
    hB, evalPosForm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num; ring

private lemma hyperplaneResidue_neg_4b0_2b0 {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    hyperplaneResidue (ag2Beta ω 0) (1 * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (ag2SecondCoeff ω m (-((4 : ℂ) • ag2Beta ω 0)) +
        ag2SecondCoeff ω m ((2 : ℂ) • ag2Beta ω 0)) = 0 := by
  refine hyperplaneResidue_add_eq_zero_of_split hω hm 3 1 (ag2Beta ω 0) rfl 1 (by norm_num)
    (8 * ω ^ 2) (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2)
    (applyRootPerm perm_sB0 (list4b0 m)) (list2b0 m)
    (coeff_neg_four_smul_ag2Beta_zero hω hm) (coeff_2b0_eq_listProd hω m)
    (by norm_num [splitPole, applyRootPerm, list4b0, perm_sB0])
    (by norm_num [splitPole, list2b0])
    (by norm_num [restList, splitPole, noPole, applyRootPerm, list4b0, perm_sB0, bne_iff_ne])
    (by norm_num [restList, splitPole, noPole, list2b0, bne_iff_ne])
    fun z hz ↦ ?_
  have hB : bilinPair (ag2Beta ω 0) z = 1 * ω ^ 2 := by simpa [bilinPair_ag2Beta_self] using hz
  simp only [restList, splitPole, applyRootPerm, list4b0, list2b0, perm_sB0,
    hB, evalPosForm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num; ring

private lemma hyperplaneResidue_neg_4b1_neg_2a0 {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    hyperplaneResidue (ag2Beta ω 0) (1 * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (ag2SecondCoeff ω m (-((4 : ℂ) • ag2Beta ω 1)) +
        ag2SecondCoeff ω m (-((2 : ℂ) • ag2Alpha ω 0))) = 0 := by
  refine hyperplaneResidue_add_eq_zero_of_split hω hm 3 1 (ag2Beta ω 0) rfl 1 (by norm_num)
    (8 * ω ^ 2) ((m : ℂ) * (m + 1 : ℂ) * (3 * ω ^ 2))
    (applyRootPerm perm_wAA (list4b0 m)) (applyRootPerm perm_sA0 (list2a0 m))
    (coeff_neg_four_smul_ag2Beta_one hω hm) (coeff_neg_two_smul_ag2Alpha_zero hω hm)
    (by norm_num [splitPole, applyRootPerm, list4b0, perm_wAA])
    (by norm_num [splitPole, applyRootPerm, list2a0, perm_sA0])
    (by norm_num [restList, splitPole, noPole, applyRootPerm, list4b0, perm_wAA, bne_iff_ne])
    (by norm_num [restList, splitPole, noPole, applyRootPerm, list2a0, perm_sA0, bne_iff_ne])
    fun z hz ↦ ?_
  have hB : bilinPair (ag2Beta ω 0) z = 1 * ω ^ 2 := by simpa [bilinPair_ag2Beta_self] using hz
  simp only [restList, splitPole, applyRootPerm, list4b0, list2a0, perm_wAA, perm_sA0,
    hB, evalPosForm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num; ring

private lemma hyperplaneResidue_2b1_2a1 {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    hyperplaneResidue (ag2Beta ω 0) (1 * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (ag2SecondCoeff ω m ((2 : ℂ) • ag2Beta ω 1) +
        ag2SecondCoeff ω m ((2 : ℂ) • ag2Alpha ω 1)) = 0 := by
  refine hyperplaneResidue_add_eq_zero_of_split hω hm 3 1 (ag2Beta ω 0) rfl 1 (by norm_num)
    (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2) ((m : ℂ) * (m + 1 : ℂ) * (3 * ω ^ 2))
    (applyRootPerm perm_wBA (list2b0 m)) (applyRootPerm perm_wBA (list2a0 m))
    (coeff_two_smul_ag2Beta_one hω hm) (coeff_two_smul_ag2Alpha_one hω hm)
    (by norm_num [splitPole, applyRootPerm, list2b0, perm_wBA])
    (by norm_num [splitPole, applyRootPerm, list2a0, perm_wBA])
    (by norm_num [restList, splitPole, noPole, applyRootPerm, list2b0, perm_wBA, bne_iff_ne])
    (by norm_num [restList, splitPole, noPole, applyRootPerm, list2a0, perm_wBA, bne_iff_ne])
    fun z hz ↦ ?_
  have hB : bilinPair (ag2Beta ω 0) z = 1 * ω ^ 2 := by simpa [bilinPair_ag2Beta_self] using hz
  simp only [restList, splitPole, applyRootPerm, list2b0, list2a0, perm_wBA,
    hB, evalPosForm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num; ring

private lemma hyperplaneResidue_neg_4b1_neg_2b0_alpha {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    hyperplaneResidue (ag2Alpha ω 0) (1 * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
      (ag2SecondCoeff ω m (-((4 : ℂ) • ag2Beta ω 1)) +
        ag2SecondCoeff ω m (-((2 : ℂ) • ag2Beta ω 0))) = 0 := by
  refine hyperplaneResidue_add_eq_zero_of_split hω hm 0 1 (ag2Alpha ω 0) rfl 1 (by norm_num)
    (8 * ω ^ 2) (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2)
    (applyRootPerm perm_wAA (list4b0 m)) (applyRootPerm perm_sB0 (list2b0 m))
    (coeff_neg_four_smul_ag2Beta_one hω hm) (coeff_neg_two_smul_ag2Beta_zero hω hm)
    (by norm_num [splitPole, applyRootPerm, list4b0, perm_wAA])
    (by norm_num [splitPole, applyRootPerm, list2b0, perm_sB0])
    (by norm_num [restList, splitPole, noPole, applyRootPerm, list4b0, perm_wAA, bne_iff_ne])
    (by norm_num [restList, splitPole, noPole, applyRootPerm, list2b0, perm_sB0, bne_iff_ne])
    fun z hz ↦ ?_
  have hA : bilinPair (ag2Alpha ω 0) z = 3 * ω ^ 2 := by simpa [bilinPair_ag2Alpha_self] using hz
  simp only [restList, splitPole, applyRootPerm, list4b0, list2b0, perm_wAA, perm_sB0,
    hA, evalPosForm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num; ring

private lemma residue_pair_symm {ω : ℂ} {m : ℕ}
    {α μ₁ μ₂ : Fin 2 → ℂ} (hα_ni : bilinPair α α ≠ 0) {c : ℂ}
    (hp : partnerShift α μ₁ c = μ₂)
    (hres : hyperplaneResidue α (c * bilinPair α α)
      (ag2SecondCoeff ω m μ₁ + ag2SecondCoeff ω m μ₂) = 0)
    (τ : Fin 2 → ℂ) (hτ : τ = μ₁ ∨ τ = μ₂) :
    hyperplaneResidue α (c * bilinPair α α)
      (ag2SecondCoeff ω m τ + ag2SecondCoeff ω m (partnerShift α τ c)) = 0 := by
  rcases hτ with h1 | h2
  · rw [h1, hp]; exact hres
  · have hp' : partnerShift α μ₂ c = μ₁ := by rw [← hp, partnerShift_partnerShift hα_ni]
    rw [h2, hp', add_comm]
    exact hres

private lemma residue_pair_weyl_symm {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {α μ₁ μ₂ : Fin 2 → ℂ} (hα_ni : bilinPair α α ≠ 0) (hα_pos : α ∈ (ag2Config ω hω m hm).posRoots)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup (ag2Config ω hω m hm))
    (hwα : w α = α) {c : ℂ}
    (hμ₁ : μ₁ ∈ twoAG2Shifts ω) (hμ₂ : μ₂ ∈ twoAG2Shifts ω)
    (hp : partnerShift α μ₁ c = μ₂)
    (hres : hyperplaneResidue α (c * bilinPair α α)
      (ag2SecondCoeff ω m μ₁ + ag2SecondCoeff ω m μ₂) = 0)
    (τ : Fin 2 → ℂ) (hτ : τ = w μ₁ ∨ τ = w μ₂) :
    hyperplaneResidue α (c * bilinPair α α)
      (ag2SecondCoeff ω m τ + ag2SecondCoeff ω m (partnerShift α τ c)) = 0 := by
  have habs : absRoot (ag2Config ω hω m hm) (w α) = α := by
    rw [hwα, absRoot_of_mem_posRoots hα_pos]
  have hsgn : rootSign (ag2Config ω hω m hm) (w α) = 1 := by
    rw [hwα, rootSign_of_mem_posRoots hα_pos]
  have hwp : partnerShift α (w μ₁) c = w μ₂ := by
    have h := partnerShift_weylGroup hw α μ₁ c
    simpa [habs, hsgn, hp] using h
  have hwres : hyperplaneResidue α (c * bilinPair α α)
      (ag2SecondCoeff ω m (w μ₁) + ag2SecondCoeff ω m (w μ₂)) = 0 := by
    have h := hyperplaneResidue_add_weylGroup_eq_zero (satisfiesSymmetryCond_ag2SecondCoeff hω m hm)
      hw α c hμ₁ hμ₂ hres
    simpa [habs, hsgn] using h
  exact residue_pair_symm hα_ni hwp hwres τ hτ

/-- Residue cancellation along the hyperplanes $\langle \beta_1, z \rangle = r \beta_1^2$ for all
real `r > 0`. -/
theorem satisfiesResidueCondAt_ag2SecondCoeff_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    SatisfiesResidueCondAt (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2SecondCoeff ω m) (ag2Beta ω 0) (r : ℂ) := by
  intro τ hτ hmem hlam_ne
  have hβ_ni := bilinPair_ag2Beta_self_ne_zero hω 0
  have hβ_pos : ag2Beta ω 0 ∈ (ag2Config ω hω m hm).posRoots :=
    (ag2Config ω hω m hm).reducedPosRoots_subset_posRoots (posRootVec_mem_reducedPosRoots hω hm 3)
  let sα := orthoReflectEquiv (ag2Alpha ω 0) (bilinPair_ag2Alpha_self_ne_zero hω 0)
  have hsα_mem : sα ∈ weylGroup (ag2Config ω hω m hm) := sA0_mem_weylGroup hω hm
  have hsα_β0 : sα (ag2Beta ω 0) = ag2Beta ω 0 := orthoReflect_ag2Alpha_zero_ag2Beta_zero ω
  have hps_4b0_3 : partnerShift (ag2Beta ω 0) (-((4 : ℂ) • ag2Beta ω 0)) 3 =
      -((2 : ℂ) • ag2Beta ω 0) := by
    rw [partnerShift_def, orthoReflect_neg, orthoReflect_smul, orthoReflect_ag2Beta_zero_self hω]
    ext k; fin_cases k <;> simp; ring
  have hps_4b0_1 : partnerShift (ag2Beta ω 0) (-((4 : ℂ) • ag2Beta ω 0)) 1 =
      (2 : ℂ) • ag2Beta ω 0 := by
    rw [partnerShift_def, orthoReflect_neg, orthoReflect_smul, orthoReflect_ag2Beta_zero_self hω]
    ext k; fin_cases k <;> simp; ring
  have hps_2b1_2 : partnerShift (ag2Beta ω 0) (-((2 : ℂ) • ag2Beta ω 1)) 2 =
      -((2 : ℂ) • ag2Alpha ω 2) := by
    rw [partnerShift_def, orthoReflect_neg, orthoReflect_smul,
      orthoReflect_ag2Beta_zero_ag2Beta_one hω]
    ext k; fin_cases k <;> simp; ring
  have hps_4b1_1 : partnerShift (ag2Beta ω 0) (-((4 : ℂ) • ag2Beta ω 1)) 1 =
      -((2 : ℂ) • ag2Alpha ω 0) := by
    rw [partnerShift_def, orthoReflect_neg, orthoReflect_smul,
      orthoReflect_ag2Beta_zero_ag2Beta_one hω]
    ext k; fin_cases k <;> simp <;> ring
  have hps_2b1_1 : partnerShift (ag2Beta ω 0) ((2 : ℂ) • ag2Beta ω 1) 1 =
      (2 : ℂ) • ag2Alpha ω 1 := by
    rw [partnerShift_def, orthoReflect_smul, orthoReflect_ag2Beta_zero_ag2Beta_one hω]
    ext k; fin_cases k <;> simp; ring
  have hsα_n4b1 : sα (-((4 : ℂ) • ag2Beta ω 1)) = (4 : ℂ) • ag2Beta ω 2 := by
    rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
      orthoReflect_ag2Alpha_zero_ag2Beta_one hω, smul_neg, neg_neg]
  have hsα_n2a0 : sα (-((2 : ℂ) • ag2Alpha ω 0)) = (2 : ℂ) • ag2Alpha ω 0 := by
    rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
      orthoReflect_ag2Alpha_zero_self hω, smul_neg, neg_neg]
  have hsα_n2b1 : sα (-((2 : ℂ) • ag2Beta ω 1)) = (2 : ℂ) • ag2Beta ω 2 := by
    rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
      orthoReflect_ag2Alpha_zero_ag2Beta_one hω, smul_neg, neg_neg]
  have hsα_n2a2 : sα (-((2 : ℂ) • ag2Alpha ω 2)) = (2 : ℂ) • ag2Alpha ω 1 := by
    rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
      orthoReflect_ag2Alpha_zero_ag2Alpha_two hω, smul_neg, neg_neg]
  have hsα_2b1 : sα ((2 : ℂ) • ag2Beta ω 1) = -((2 : ℂ) • ag2Beta ω 2) := by
    rw [orthoReflectEquiv_apply, orthoReflect_smul, orthoReflect_ag2Alpha_zero_ag2Beta_one hω,
      smul_neg]
  have hsα_2a1 : sα ((2 : ℂ) • ag2Alpha ω 1) = -((2 : ℂ) • ag2Alpha ω 2) := by
    rw [orthoReflectEquiv_apply, orthoReflect_smul, orthoReflect_ag2Alpha_zero_ag2Alpha_one hω,
      smul_neg]
  rcases mem_singularitySet_ag2Beta_zero_pos hω hm hτ hr hmem hlam_ne with
    ⟨rfl, hcases⟩ | ⟨rfl, hcases⟩ | ⟨rfl, hcases⟩
  · simp only [Complex.ofReal_ofNat]
    exact residue_pair_symm hβ_ni hps_4b0_3
      (by simpa using hyperplaneResidue_neg_4b0_neg_2b0 hω m hm) τ hcases
  · simp only [Complex.ofReal_ofNat]
    rcases hcases with h | h | h | h
    · exact residue_pair_symm hβ_ni hps_2b1_2
        (by simpa using hyperplaneResidue_neg_2b1_neg_2a2 hω m hm) τ (Or.inl h)
    · exact residue_pair_symm hβ_ni hps_2b1_2
        (by simpa using hyperplaneResidue_neg_2b1_neg_2a2 hω m hm) τ (Or.inr h)
    · exact residue_pair_weyl_symm hω hm hβ_ni hβ_pos hsα_mem hsα_β0
        (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 1) (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 2)
        hps_2b1_2 (by simpa using hyperplaneResidue_neg_2b1_neg_2a2 hω m hm) τ
        (Or.inl (h.trans hsα_n2b1.symm))
    · exact residue_pair_weyl_symm hω hm hβ_ni hβ_pos hsα_mem hsα_β0
        (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 1) (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 2)
        hps_2b1_2 (by simpa using hyperplaneResidue_neg_2b1_neg_2a2 hω m hm) τ
        (Or.inr (h.trans hsα_n2a2.symm))
  · simp only [Complex.ofReal_one]
    rcases hcases with h | h | h | h | h | h | h | h | h | h
    · exact residue_pair_symm hβ_ni hps_4b0_1
        (by simpa using hyperplaneResidue_neg_4b0_2b0 hω m hm) τ (Or.inl h)
    · exact residue_pair_symm hβ_ni hps_4b0_1
        (by simpa using hyperplaneResidue_neg_4b0_2b0 hω m hm) τ (Or.inr h)
    · exact residue_pair_symm hβ_ni hps_4b1_1
        (by simpa using hyperplaneResidue_neg_4b1_neg_2a0 hω m hm) τ (Or.inl h)
    · exact residue_pair_symm hβ_ni hps_4b1_1
        (by simpa using hyperplaneResidue_neg_4b1_neg_2a0 hω m hm) τ (Or.inr h)
    · exact residue_pair_weyl_symm hω hm hβ_ni hβ_pos hsα_mem hsα_β0
        (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 1) (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 0)
        hps_4b1_1 (by simpa using hyperplaneResidue_neg_4b1_neg_2a0 hω m hm) τ
        (Or.inl (h.trans hsα_n4b1.symm))
    · exact residue_pair_weyl_symm hω hm hβ_ni hβ_pos hsα_mem hsα_β0
        (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 1) (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 0)
        hps_4b1_1 (by simpa using hyperplaneResidue_neg_4b1_neg_2a0 hω m hm) τ
        (Or.inr (h.trans hsα_n2a0.symm))
    · exact residue_pair_symm hβ_ni hps_2b1_1
        (by simpa using hyperplaneResidue_2b1_2a1 hω m hm) τ (Or.inl h)
    · exact residue_pair_symm hβ_ni hps_2b1_1
        (by simpa using hyperplaneResidue_2b1_2a1 hω m hm) τ (Or.inr h)
    · exact residue_pair_weyl_symm hω hm hβ_ni hβ_pos hsα_mem hsα_β0
        (two_smul_ag2Beta_mem_twoAG2Shifts ω 1) (two_smul_ag2Alpha_mem_twoAG2Shifts ω 1)
        hps_2b1_1 (by simpa using hyperplaneResidue_2b1_2a1 hω m hm) τ
        (Or.inl (h.trans hsα_2b1.symm))
    · exact residue_pair_weyl_symm hω hm hβ_ni hβ_pos hsα_mem hsα_β0
        (two_smul_ag2Beta_mem_twoAG2Shifts ω 1) (two_smul_ag2Alpha_mem_twoAG2Shifts ω 1)
        hps_2b1_1 (by simpa using hyperplaneResidue_2b1_2a1 hω m hm) τ
        (Or.inr (h.trans hsα_2a1.symm))

/-- Residue cancellation along the hyperplanes $\langle \alpha_1, z \rangle = r \alpha_1^2$ for
all real `r > 0`. -/
theorem satisfiesResidueCondAt_ag2SecondCoeff_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    SatisfiesResidueCondAt (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2SecondCoeff ω m) (ag2Alpha ω 0) (r : ℂ) := by
  intro τ hτ hmem hlam_ne
  have hα_ni := bilinPair_ag2Alpha_self_ne_zero hω 0
  have hα_pos : ag2Alpha ω 0 ∈ (ag2Config ω hω m hm).posRoots :=
    (ag2Config ω hω m hm).reducedPosRoots_subset_posRoots (posRootVec_mem_reducedPosRoots hω hm 0)
  let sβ := orthoReflectEquiv (ag2Beta ω 0) (bilinPair_ag2Beta_self_ne_zero hω 0)
  have hsβ_mem : sβ ∈ weylGroup (ag2Config ω hω m hm) := sB0_mem_weylGroup hω hm
  have hsβ_α0 : sβ (ag2Alpha ω 0) = ag2Alpha ω 0 := orthoReflect_ag2Beta_zero_ag2Alpha_zero ω
  have hps_4b1_1 : partnerShift (ag2Alpha ω 0) (-((4 : ℂ) • ag2Beta ω 1)) 1 =
      -((2 : ℂ) • ag2Beta ω 0) := by
    rw [partnerShift_def, orthoReflect_neg, orthoReflect_smul,
      orthoReflect_ag2Alpha_zero_ag2Beta_one hω]
    ext k; fin_cases k <;> simp <;> ring
  have hsβ_n4b1 : sβ (-((4 : ℂ) • ag2Beta ω 1)) = -((4 : ℂ) • ag2Beta ω 2) := by
    rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
      orthoReflect_ag2Beta_zero_ag2Beta_one hω]
  have hsβ_n2b0 : sβ (-((2 : ℂ) • ag2Beta ω 0)) = (2 : ℂ) • ag2Beta ω 0 := by
    rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
      orthoReflect_ag2Beta_zero_self hω, smul_neg, neg_neg]
  obtain ⟨rfl, hcases⟩ := mem_singularitySet_ag2Alpha_zero_pos hω hm hτ hr hmem hlam_ne
  simp only [Complex.ofReal_one]
  rcases hcases with h | h | h | h
  · exact residue_pair_symm hα_ni hps_4b1_1
      (by simpa using hyperplaneResidue_neg_4b1_neg_2b0_alpha hω m hm) τ (Or.inl h)
  · exact residue_pair_symm hα_ni hps_4b1_1
      (by simpa using hyperplaneResidue_neg_4b1_neg_2b0_alpha hω m hm) τ (Or.inr h)
  · exact residue_pair_weyl_symm hω hm hα_ni hα_pos hsβ_mem hsβ_α0
      (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 1) (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 0)
      hps_4b1_1 (by simpa using hyperplaneResidue_neg_4b1_neg_2b0_alpha hω m hm) τ
      (Or.inl (h.trans hsβ_n4b1.symm))
  · exact residue_pair_weyl_symm hω hm hα_ni hα_pos hsβ_mem hsβ_α0
      (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 1) (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 0)
      hps_4b1_1 (by simpa using hyperplaneResidue_neg_4b1_neg_2b0_alpha hω m hm) τ
      (Or.inr (h.trans hsβ_n2b0.symm))

/-- Global residue cancellation for `ag2SecondCoeff ω m` on all hyperplanes
$\langle \alpha, z \rangle = c \alpha^2$ (`α ∈ (ag2Config ω hω m hm).reducedPosRoots`,
`c : ℂ`). -/
theorem satisfiesResidueCondAt_ag2SecondCoeff {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {α : Fin 2 → ℂ} (hα : α ∈ (ag2Config ω hω m hm).reducedPosRoots) (c : ℂ) :
    SatisfiesResidueCondAt (ag2Config ω hω m hm) (twoAG2Shifts ω)
      (ag2Config ω hω m hm).axiomShifts (ag2SecondCoeff ω m) α c := by
  have hα_pos : α ∈ (ag2Config ω hω m hm).posRoots :=
    (ag2Config ω hω m hm).reducedPosRoots_subset_posRoots hα
  rw [ag2Config_reducedPosRoots, mem_g2PosRoots] at hα
  rcases hα with hL | hS
  · obtain ⟨j, rfl⟩ := mem_g2LongPosRoots.mp hL
    obtain ⟨w, hw, hw_eq⟩ := exists_weylGroup_ag2Alpha_zero hω m hm
      (mem_g2LongRoots.mpr ⟨j, Or.inl rfl⟩)
    have hres := satisfiesResidueCondAt_orbit_of_pos_real
      (isWeylInvariantConfig_ag2Config hω m hm) (isWeylInvariantShifts_twoAG2Shifts hω m hm)
      (isWeylInvariantAxiomatics_ag2Config hω m hm).2
      (satisfiesSingularityCond_ag2SecondCoeff hω m hm)
      (satisfiesSymmetryCond_ag2SecondCoeff hω m hm)
      (posRootVec_mem_reducedPosRoots hω hm 0)
      (fun _ hτ ↦ coroot2_ag2Alpha_zero_im hω hτ)
      (fun _ hr ↦ satisfiesResidueCondAt_ag2SecondCoeff_ag2Alpha_zero hω m hm hr) hw c
    change SatisfiesResidueCondAt _ _ _ _
      (absRoot (ag2Config ω hω m hm) (w (ag2Alpha ω 0))) c at hres
    rwa [hw_eq, absRoot_of_mem_posRoots hα_pos] at hres
  · obtain ⟨j, rfl⟩ := mem_g2ShortPosRoots.mp hS
    obtain ⟨w, hw, hw_eq⟩ := exists_weylGroup_ag2Beta_zero hω m hm
      (mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩)
    have hres := satisfiesResidueCondAt_orbit_of_pos_real
      (isWeylInvariantConfig_ag2Config hω m hm) (isWeylInvariantShifts_twoAG2Shifts hω m hm)
      (isWeylInvariantAxiomatics_ag2Config hω m hm).2
      (satisfiesSingularityCond_ag2SecondCoeff hω m hm)
      (satisfiesSymmetryCond_ag2SecondCoeff hω m hm)
      (posRootVec_mem_reducedPosRoots hω hm 3)
      (fun _ hτ ↦ coroot2_ag2Beta_zero_im hω hτ)
      (fun _ hr ↦ satisfiesResidueCondAt_ag2SecondCoeff_ag2Beta_zero hω m hm hr) hw c
    change SatisfiesResidueCondAt _ _ _ _
      (absRoot (ag2Config ω hω m hm) (w (ag2Beta ω 0))) c at hres
    rwa [hw_eq, absRoot_of_mem_posRoots hα_pos] at hres

end ResidueCancellation

end Papers.arxiv_2204_03677
