module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v1), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.Additivity
public import Papers.arxiv_2204_10982.IGDecomposition
public import Papers.arxiv_2204_10982.RedundantInfo

/-!
# Superadditivity and Non-Additivity of Information Decompositions

Formalizes the superadditivity, non-additivity, and i.i.d.-sequence additivity analysis of
$I_{\MMI}$, $I_{\min}$, $I_{\red}$, $I_{\dep}$, and $I_{\IG}$ from Section 4 of
`arXiv:2204.10982v1` under standard
Lean axioms.

## Source correspondence
- `CAD-PID.tex` (Section 4 ,
  ).

## Formalization Notes
- For $I_{\dep}$, additivity of $I_{P_{Y-S-Z}}(S; Y \mid Z)$ and $I_{P_\Delta}(S; Y \mid Z)$
  makes $UI_{\dep} = \min\{I_{P_{Y-S-Z}}(S; Y \mid Z), I_{P_\Delta}(S; Y \mid Z)\}$
  superadditive (`isTripleSuperadditive_uIYDep`, `isTripleSuperadditive_uIZDep`) and therefore
  makes $SI_{\dep} = I(S; Y) - UI_{\dep}(S; Y \setminus Z)$ and $CI_{\dep}$ *subadditive*
  (`isTripleSubadditive_sIDep`, `isTripleSubadditive_cIDep`), rather than superadditive.
- In the proof for $I_{\IG}$, the quantity equal to $\min_{t \in \mathbb{R}} D(P \Vert P^{(t)})$
  is $CI_{\IG}(S; Y, Z)$ (`cIIG`), from which superadditivity of $SI_{\IG}$ follows via the
  additive co-information identity $SI_{\IG} = I(S; Y) - I(S; Y \mid Z) + CI_{\IG}$.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982
universe u

section Helpers

private lemma sum_ulift {α : Type*} [Fintype α] (f : ULift.{u} α → ℝ) :
    (∑ x : ULift.{u} α, f x) = ∑ a : α, f (ULift.up a) :=
  (Equiv.ulift.symm.sum_comp f).symm

private lemma subadditive_of_sub_superadditive
    {U M S_I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hM : IsTripleAdditive.{u} M) (hS : IsTripleSuperadditive.{u} S_I)
    (hU : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
      U P = M P - S_I P) : IsTripleSubadditive.{u} U :=
  (isTripleSubadditive_iff _).2 fun P₁ P₂ ↦ by
    linarith [hU P₁, hU P₂, hU (tripleProd P₁ P₂),
      (isTripleAdditive_iff _).1 hM P₁ P₂, (isTripleSuperadditive_iff _).1 hS P₁ P₂]

private lemma superadditive_cI_of_sI
    {C S_I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hS : IsTripleSuperadditive.{u} S_I)
    (hC : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
      C P = miSYZ P - miSY P - miSZ P + S_I P) : IsTripleSuperadditive.{u} C :=
  (isTripleSuperadditive_iff _).2 fun P₁ P₂ ↦ by
    linarith [hC P₁, hC P₂, hC (tripleProd P₁ P₂), miSYZ_tripleProd P₁ P₂, miSY_tripleProd P₁ P₂,
      miSZ_tripleProd P₁ P₂, (isTripleSuperadditive_iff _).1 hS P₁ P₂]

private lemma not_additive_of_sub
    {U M S_I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hM : IsTripleAdditive.{u} M) (hS : ¬ IsTripleAdditive.{u} S_I)
    (hU : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
      U P = M P - S_I P) : ¬ IsTripleAdditive.{u} U := fun hadd ↦
  hS ((isTripleAdditive_iff _).2 fun P₁ P₂ ↦ by
    linarith [(isTripleAdditive_iff _).1 hadd P₁ P₂, (isTripleAdditive_iff _).1 hM P₁ P₂,
      hU P₁, hU P₂, hU (tripleProd P₁ P₂)])

private lemma not_additive_cI_of_sI
    {C S_I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hS : ¬ IsTripleAdditive.{u} S_I)
    (hC : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
      C P = miSYZ P - miSY P - miSZ P + S_I P) : ¬ IsTripleAdditive.{u} C := fun hadd ↦
  hS ((isTripleAdditive_iff _).2 fun P₁ P₂ ↦ by
    linarith [(isTripleAdditive_iff _).1 hadd P₁ P₂, hC P₁, hC P₂, hC (tripleProd P₁ P₂),
      miSYZ_tripleProd P₁ P₂, miSY_tripleProd P₁ P₂, miSZ_tripleProd P₁ P₂])

private lemma iidAdditive_of_sub
    {U M S_I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hM : IsTripleAdditive.{u} M) (hS : IsTripleIIDAdditive.{u} S_I)
    (hU : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
      U P = M P - S_I P) : IsTripleIIDAdditive.{u} U :=
  (isTripleIIDAdditive_iff _).2 fun P ↦ by
    linarith [hU P, hU (tripleProd P P), (isTripleAdditive_iff _).1 hM P P,
      (isTripleIIDAdditive_iff _).1 hS P]

private lemma not_iidAdditive_of_sub
    {U M S_I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hM : IsTripleAdditive.{u} M) (hS : ¬ IsTripleIIDAdditive.{u} S_I)
    (hU : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
      U P = M P - S_I P) : ¬ IsTripleIIDAdditive.{u} U := fun hiid ↦
  hS ((isTripleIIDAdditive_iff _).2 fun P ↦ by
    linarith [(isTripleIIDAdditive_iff _).1 hiid P, (isTripleAdditive_iff _).1 hM P P,
      hU P, hU (tripleProd P P)])

/-- Full-support binary distribution where `S` is uniform, `Y` matches `S` with probability `3/4`,
and `Z` is independent uniform (`markovSYZ = P`, `I(S; Z) = 0 < I(S; Y)`). -/
private def igWitness : PMF (ULift.{u} Bool × ULift.{u} Bool × ULift.{u} Bool) :=
  pmfOfReal (fun x ↦ if x.1.down = x.2.1.down then (3 / 16 : ℝ) else 1 / 16)
    (fun _ ↦ by split_ifs <;> norm_num)
    (by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, sum_ulift, Fintype.sum_bool]
        norm_num)

private lemma isFullSupport_igWitness : IsFullSupport igWitness.{u} := fun x ↦ by
  rw [igWitness, prob_pmfOfReal]; split_ifs <;> norm_num
private lemma prob_margS_igWitness (s : ULift.{u} Bool) : prob (margS igWitness) s = 1 / 2 := by
  rw [prob_margS]; simp_rw [igWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_bool]
  rcases s with ⟨bs⟩; cases bs <;> norm_num
private lemma prob_margY_igWitness (y : ULift.{u} Bool) : prob (margY igWitness) y = 1 / 2 := by
  rw [prob_margY]; simp_rw [igWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_bool]
  rcases y with ⟨by_⟩; cases by_ <;> norm_num
private lemma prob_margZ_igWitness (z : ULift.{u} Bool) : prob (margZ igWitness) z = 1 / 2 := by
  rw [prob_margZ]; simp_rw [igWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_bool]
  rcases z with ⟨bz⟩; cases bz <;> norm_num
private lemma prob_margSY_igWitness (s y : ULift.{u} Bool) :
    prob (margSY igWitness) (s, y) = if s.down = y.down then 3 / 8 else 1 / 8 := by
  rw [prob_margSY]; simp_rw [igWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_bool]
  rcases s with ⟨bs⟩; rcases y with ⟨by_⟩; cases bs <;> cases by_ <;> norm_num
private lemma prob_margSZ_igWitness (s z : ULift.{u} Bool) :
    prob (margSZ igWitness) (s, z) = 1 / 4 := by
  rw [prob_margSZ]; simp_rw [igWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_bool]
  rcases s with ⟨bs⟩; rcases z with ⟨bz⟩; cases bs <;> cases bz <;> norm_num
private lemma prob_margYZ_igWitness (y z : ULift.{u} Bool) :
    prob (margYZ igWitness) (y, z) = 1 / 4 := by
  rw [prob_margYZ]; simp_rw [igWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_bool]
  rcases y with ⟨by_⟩; rcases z with ⟨bz⟩; cases by_ <;> cases bz <;> norm_num

private lemma specificInfoSY_igWitness_pos (s : ULift.{u} Bool) :
    0 < specificInfoSY igWitness s := by
  have heq : specificInfoSY igWitness s =
      (3 / 4 : ℝ) * Real.log (3 / 2) - (1 / 4 : ℝ) * Real.log 2 := by
    rw [specificInfoSY_def, sum_ulift, Fintype.sum_bool]
    simp only [prob_margSY_igWitness, prob_margS_igWitness, prob_margY_igWitness]
    have h1 : (3 / 8 : ℝ) / (1 / 2 * (1 / 2)) = 3 / 2 := by norm_num
    have h2 : (1 / 8 : ℝ) / (1 / 2 * (1 / 2)) = 2⁻¹ := by norm_num
    rcases s with ⟨b⟩; cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      h1, h2, Real.log_inv] <;> ring
  have h27 : (0 : ℝ) < Real.log (27 / 16) := Real.log_pos (by norm_num)
  have hlog : Real.log (27 / 16) = 3 * Real.log (3 / 2) - Real.log 2 := by
    rw [show (27 / 16 : ℝ) = (3 / 2 : ℝ) ^ (3 : ℕ) / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  linarith

private lemma specificInfoSZ_igWitness (s : ULift.{u} Bool) : specificInfoSZ igWitness s = 0 := by
  rw [specificInfoSZ_def, specificInfoSY_def, sum_ulift, Fintype.sum_bool]
  simp only [margSY_swapYZ, margS_swapYZ, margY_swapYZ, prob_margSZ_igWitness,
    prob_margS_igWitness, prob_margZ_igWitness]; norm_num

private lemma miSZ_lt_miSY_igWitness : miSZ igWitness.{u} < miSY igWitness.{u} := by
  have hsz : miSZ igWitness.{u} = 0 := by
    rw [← sum_prob_mul_specificInfoSZ]; simp [specificInfoSZ_igWitness]
  rw [hsz, ← sum_prob_mul_specificInfoSY, sum_ulift, Fintype.sum_bool, prob_margS_igWitness,
    prob_margS_igWitness]
  linarith [specificInfoSY_igWitness_pos (ULift.up true),
    specificInfoSY_igWitness_pos (ULift.up false)]

end Helpers

/-! ### Superadditivity, non-additivity, and i.i.d. additivity of `I_MMI` -/

section MMISuperadditivity

/-- Shared information `SI_MMI` is superadditive on independent products. -/
theorem isTripleSuperadditive_sIMMI :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIMMI) :=
  isTripleSuperadditive_min isTripleAdditive_miSY.isTripleSuperadditive
    isTripleAdditive_miSZ.isTripleSuperadditive

/-- Unique information `UI_MMI(S; Y \ Z)` is subadditive on independent products. -/
theorem isTripleSubadditive_uIYMMI :
    IsTripleSubadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYMMI) :=
  subadditive_of_sub_superadditive isTripleAdditive_miSY isTripleSuperadditive_sIMMI uIYMMI_def

/-- Unique information `UI_MMI(S; Z \ Y)` is subadditive on independent products. -/
theorem isTripleSubadditive_uIZMMI :
    IsTripleSubadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZMMI) :=
  subadditive_of_sub_superadditive isTripleAdditive_miSZ isTripleSuperadditive_sIMMI uIZMMI_def

/-- Complementary information `CI_MMI` is superadditive on independent products. -/
theorem isTripleSuperadditive_cIMMI :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIMMI) :=
  superadditive_cI_of_sI isTripleSuperadditive_sIMMI cIMMI_def

/-- Shared information `SI_MMI` is not additive on independent products. -/
theorem not_isTripleAdditive_sIMMI :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIMMI) :=
  not_isTripleAdditive_min_of_crossing isTripleAdditive_miSY.isTripleSuperadditive
    isTripleAdditive_miSZ.isTripleSuperadditive (swapYZ igWitness.{u}) igWitness.{u}
    (by simpa only [miSY_swapYZ, miSZ_swapYZ] using miSZ_lt_miSY_igWitness)
    miSZ_lt_miSY_igWitness

/-- Unique information `UI_MMI(S; Y \ Z)` is not additive on independent products. -/
theorem not_isTripleAdditive_uIYMMI :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYMMI) :=
  not_additive_of_sub isTripleAdditive_miSY not_isTripleAdditive_sIMMI uIYMMI_def

/-- Unique information `UI_MMI(S; Z \ Y)` is not additive on independent products. -/
theorem not_isTripleAdditive_uIZMMI :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZMMI) :=
  not_additive_of_sub isTripleAdditive_miSZ not_isTripleAdditive_sIMMI uIZMMI_def

/-- Complementary information `CI_MMI` is not additive on independent products. -/
theorem not_isTripleAdditive_cIMMI :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIMMI) :=
  not_additive_cI_of_sI not_isTripleAdditive_sIMMI cIMMI_def

/-- Shared information `SI_MMI` is additive on i.i.d. pairs. -/
theorem isTripleIIDAdditive_sIMMI :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIMMI) :=
  (isTripleIIDAdditive_iff _).2 fun P ↦ by
    rw [sIMMI_def, sIMMI_def, miSY_tripleProd, miSZ_tripleProd,
      show miSY P + miSY P = 2 * miSY P by ring, show miSZ P + miSZ P = 2 * miSZ P by ring,
      ← mul_min_of_nonneg _ _ (by norm_num)]

/-- Unique information `UI_MMI(S; Y \ Z)` is additive on i.i.d. pairs. -/
theorem isTripleIIDAdditive_uIYMMI :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYMMI) :=
  iidAdditive_of_sub isTripleAdditive_miSY isTripleIIDAdditive_sIMMI uIYMMI_def

/-- Unique information `UI_MMI(S; Z \ Y)` is additive on i.i.d. pairs. -/
theorem isTripleIIDAdditive_uIZMMI :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZMMI) :=
  iidAdditive_of_sub isTripleAdditive_miSZ isTripleIIDAdditive_sIMMI uIZMMI_def

/-- Complementary information `CI_MMI` is additive on i.i.d. pairs. -/
theorem isTripleIIDAdditive_cIMMI :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIMMI) :=
  (isTripleIIDAdditive_iff _).2 fun P ↦ by
    rw [cIMMI_def, cIMMI_def, miSYZ_tripleProd, miSY_tripleProd, miSZ_tripleProd,
      (isTripleIIDAdditive_iff _).1 isTripleIIDAdditive_sIMMI P]; ring

end MMISuperadditivity

/-! ### Superadditivity, non-additivity, and i.i.d. non-additivity of `I_min` -/

section MinSuperadditivity

/-- Pointwise additivity of specific information `I(S = s; Y)` on positive-mass outcomes of an
independent product distribution. -/
theorem specificInfoSY_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Finite S₁] [Fintype Y₁] [Finite S₂] [Fintype Y₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) {s₁ : S₁} {s₂ : S₂}
    (hs₁ : 0 < prob (margS P₁) s₁) (hs₂ : 0 < prob (margS P₂) s₂) :
    specificInfoSY (tripleProd P₁ P₂) (s₁, s₂) = specificInfoSY P₁ s₁ + specificInfoSY P₂ s₂ := by
  let _ := Fintype.ofFinite S₁; let _ := Fintype.ofFinite S₂
  rw [specificInfoSY_def, specificInfoSY_def, specificInfoSY_def, Fintype.sum_prod_type]
  have hsum_y1 : ∑ y₁ : Y₁, prob (margSY P₁) (s₁, y₁) / prob (margS P₁) s₁ = 1 := by
    rw [← Finset.sum_div, ← prob_map_fst (margSY P₁) s₁, margSY_fst P₁, div_self hs₁.ne']
  have hsum_y2 : ∑ y₂ : Y₂, prob (margSY P₂) (s₂, y₂) / prob (margS P₂) s₂ = 1 := by
    rw [← Finset.sum_div, ← prob_map_fst (margSY P₂) s₂, margSY_fst P₂, div_self hs₂.ne']
  have hterm (y₁ : Y₁) (y₂ : Y₂) :
      (prob (margSY (tripleProd P₁ P₂)) ((s₁, s₂), (y₁, y₂)) /
          prob (margS (tripleProd P₁ P₂)) (s₁, s₂)) *
        Real.log (prob (margSY (tripleProd P₁ P₂)) ((s₁, s₂), (y₁, y₂)) /
          (prob (margS (tripleProd P₁ P₂)) (s₁, s₂) *
            prob (margY (tripleProd P₁ P₂)) (y₁, y₂))) =
      (prob (margSY P₂) (s₂, y₂) / prob (margS P₂) s₂) *
        ((prob (margSY P₁) (s₁, y₁) / prob (margS P₁) s₁) *
          Real.log (prob (margSY P₁) (s₁, y₁) / (prob (margS P₁) s₁ * prob (margY P₁) y₁))) +
      (prob (margSY P₁) (s₁, y₁) / prob (margS P₁) s₁) *
        ((prob (margSY P₂) (s₂, y₂) / prob (margS P₂) s₂) *
          Real.log (prob (margSY P₂) (s₂, y₂) / (prob (margS P₂) s₂ * prob (margY P₂) y₂))) := by
    rw [margSY_tripleProd, prob_pairProd, margS_tripleProd, prob_prod,
      margY_tripleProd, prob_prod]
    by_cases hsy₁ : prob (margSY P₁) (s₁, y₁) = 0; · simp [hsy₁]
    by_cases hsy₂ : prob (margSY P₂) (s₂, y₂) = 0; · simp [hsy₂]
    have hsy₁_pos : 0 < prob (margSY P₁) (s₁, y₁) :=
      lt_of_le_of_ne (prob_nonneg _ _) (Ne.symm hsy₁)
    have hsy₂_pos : 0 < prob (margSY P₂) (s₂, y₂) :=
      lt_of_le_of_ne (prob_nonneg _ _) (Ne.symm hsy₂)
    have hy₁_pos : 0 < prob (margY P₁) y₁ := by
      rw [← margSY_snd P₁]; exact lt_of_lt_of_le hsy₁_pos (prob_le_prob_map_snd (margSY P₁) s₁ y₁)
    have hy₂_pos : 0 < prob (margY P₂) y₂ := by
      rw [← margSY_snd P₂]; exact lt_of_lt_of_le hsy₂_pos (prob_le_prob_map_snd (margSY P₂) s₂ y₂)
    rw [mul_div_mul_comm, mul_mul_mul_comm (prob (margS P₁) s₁), mul_div_mul_comm,
      Real.log_mul (div_pos hsy₁_pos (mul_pos hs₁ hy₁_pos)).ne'
        (div_pos hsy₂_pos (mul_pos hs₂ hy₂_pos)).ne']; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun y₁ y₂ ↦
    (prob (margSY P₂) (s₂, y₂) / prob (margS P₂) s₂) *
      ((prob (margSY P₁) (s₁, y₁) / prob (margS P₁) s₁) *
        Real.log (prob (margSY P₁) (s₁, y₁) / (prob (margS P₁) s₁ * prob (margY P₁) y₁))))]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_y1, hsum_y2, one_mul]

/-- Pointwise additivity of specific information `I(S = s; Z)` on positive-mass outcomes of an
independent product distribution. -/
theorem specificInfoSZ_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Finite S₁] [Fintype Z₁] [Finite S₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) {s₁ : S₁} {s₂ : S₂}
    (hs₁ : 0 < prob (margS P₁) s₁) (hs₂ : 0 < prob (margS P₂) s₂) :
    specificInfoSZ (tripleProd P₁ P₂) (s₁, s₂) = specificInfoSZ P₁ s₁ + specificInfoSZ P₂ s₂ := by
  rw [specificInfoSZ_def, swapYZ_tripleProd, specificInfoSY_tripleProd (swapYZ P₁) (swapYZ P₂)
    (by rwa [margS_swapYZ]) (by rwa [margS_swapYZ]), ← specificInfoSZ_def, ← specificInfoSZ_def]

private lemma sIMin_term_tripleProd_ge {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Finite S₁] [Fintype Y₁] [Fintype Z₁] [Finite S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) (s₁ : S₁) (s₂ : S₂) :
    prob (margS P₁) s₁ * prob (margS P₂) s₂ *
        (min (specificInfoSY P₁ s₁) (specificInfoSZ P₁ s₁) +
          min (specificInfoSY P₂ s₂) (specificInfoSZ P₂ s₂)) ≤
      prob (margS (tripleProd P₁ P₂)) (s₁, s₂) *
        min (specificInfoSY (tripleProd P₁ P₂) (s₁, s₂))
          (specificInfoSZ (tripleProd P₁ P₂) (s₁, s₂)) := by
  rw [margS_tripleProd, prob_prod]
  rcases (prob_nonneg (margS P₁) s₁).eq_or_lt with hs₁0 | hs₁; · simp [← hs₁0]
  rcases (prob_nonneg (margS P₂) s₂).eq_or_lt with hs₂0 | hs₂; · simp [← hs₂0]
  rw [specificInfoSY_tripleProd P₁ P₂ hs₁ hs₂, specificInfoSZ_tripleProd P₁ P₂ hs₁ hs₂]
  exact mul_le_mul_of_nonneg_left
    (le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
      (add_le_add (min_le_right _ _) (min_le_right _ _))) (mul_pos hs₁ hs₂).le

private lemma sIMin_add_eq_sum_prod {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    sIMin P₁ + sIMin P₂ = ∑ x : S₁ × S₂,
      prob (margS P₁) x.1 * prob (margS P₂) x.2 *
        (min (specificInfoSY P₁ x.1) (specificInfoSZ P₁ x.1) +
          min (specificInfoSY P₂ x.2) (specificInfoSZ P₂ x.2)) := by
  rw [Fintype.sum_prod_type]; simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : (∑ a : S₁, ∑ b : S₂, prob (margS P₁) a * prob (margS P₂) b *
      min (specificInfoSY P₁ a) (specificInfoSZ P₁ a)) = sIMin P₁ := by
    rw [sIMin_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [mul_right_comm (prob (margS P₁) a) (prob (margS P₂) _), ← Finset.mul_sum,
      sum_prob_eq_one, mul_one]
  have h2 : (∑ a : S₁, ∑ b : S₂, prob (margS P₁) a * prob (margS P₂) b *
      min (specificInfoSY P₂ b) (specificInfoSZ P₂ b)) = sIMin P₂ := by
    rw [Finset.sum_comm, sIMin_def]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.sum_mul, sum_prob_eq_one, one_mul]
  rw [h1, h2]

/-- Pointwise inequality `SI_min(P₁) + SI_min(P₂) ≤ SI_min(P₁ ⊗ P₂)`. -/
theorem sIMin_tripleProd_ge {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    sIMin P₁ + sIMin P₂ ≤ sIMin (tripleProd P₁ P₂) := by
  rw [sIMin_add_eq_sum_prod, sIMin_def]
  exact Finset.sum_le_sum fun x _ ↦ sIMin_term_tripleProd_ge P₁ P₂ x.1 x.2

/-- Shared information `SI_min` is superadditive on independent products. -/
theorem isTripleSuperadditive_sIMin :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIMin) :=
  (isTripleSuperadditive_iff _).2 fun P₁ P₂ ↦ sIMin_tripleProd_ge P₁ P₂

/-- Unique information `UI_min(S; Y \ Z)` is subadditive on independent products. -/
theorem isTripleSubadditive_uIYMin :
    IsTripleSubadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYMin) :=
  subadditive_of_sub_superadditive isTripleAdditive_miSY isTripleSuperadditive_sIMin uIYMin_def

/-- Unique information `UI_min(S; Z \ Y)` is subadditive on independent products. -/
theorem isTripleSubadditive_uIZMin :
    IsTripleSubadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZMin) :=
  subadditive_of_sub_superadditive isTripleAdditive_miSZ isTripleSuperadditive_sIMin uIZMin_def

/-- Complementary information `CI_min` is superadditive on independent products. -/
theorem isTripleSuperadditive_cIMin :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIMin) :=
  superadditive_cI_of_sI isTripleSuperadditive_sIMin cIMin_def

/-- Strict superadditivity of `SI_min` whenever positive-mass source states cross in specific
information. -/
theorem sIMin_tripleProd_gt_of_crossing {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) {s₁ : S₁} {s₂ : S₂}
    (hs₁ : 0 < prob (margS P₁) s₁) (hs₂ : 0 < prob (margS P₂) s₂)
    (hc₁ : specificInfoSY P₁ s₁ < specificInfoSZ P₁ s₁)
    (hc₂ : specificInfoSZ P₂ s₂ < specificInfoSY P₂ s₂) :
    sIMin P₁ + sIMin P₂ < sIMin (tripleProd P₁ P₂) := by
  rw [sIMin_add_eq_sum_prod, sIMin_def]
  refine Finset.sum_lt_sum (fun x _ ↦ sIMin_term_tripleProd_ge P₁ P₂ x.1 x.2)
    ⟨(s₁, s₂), Finset.mem_univ _, ?_⟩
  dsimp only
  rw [margS_tripleProd, prob_prod, specificInfoSY_tripleProd P₁ P₂ hs₁ hs₂,
    specificInfoSZ_tripleProd P₁ P₂ hs₁ hs₂, min_eq_left hc₁.le, min_eq_right hc₂.le]
  exact mul_lt_mul_of_pos_left (lt_min (by linarith) (by linarith)) (mul_pos hs₁ hs₂)

/-- Shared information `SI_min` is not additive on independent products. -/
theorem not_isTripleAdditive_sIMin :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIMin) := by
  rw [isTripleAdditive_iff]; intro hadd
  let P₁ := swapYZ igWitness.{u}; let P₂ := igWitness.{u}
  let s₀ : ULift.{u} Bool := ULift.up false
  have hs₁ : 0 < prob (margS P₁) s₀ := by rw [margS_swapYZ, prob_margS_igWitness]; norm_num
  have hs₂ : 0 < prob (margS P₂) s₀ := by rw [prob_margS_igWitness]; norm_num
  have hc₁ : specificInfoSY P₁ s₀ < specificInfoSZ P₁ s₀ := by
    simp only [P₁, specificInfoSY_swapYZ, specificInfoSZ_swapYZ, specificInfoSZ_igWitness]
    exact specificInfoSY_igWitness_pos s₀
  have hc₂ : specificInfoSZ P₂ s₀ < specificInfoSY P₂ s₀ := by
    simp only [P₂, specificInfoSZ_igWitness]; exact specificInfoSY_igWitness_pos s₀
  linarith [sIMin_tripleProd_gt_of_crossing P₁ P₂ hs₁ hs₂ hc₁ hc₂, hadd P₁ P₂]

/-- Unique information `UI_min(S; Y \ Z)` is not additive on independent products. -/
theorem not_isTripleAdditive_uIYMin :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYMin) :=
  not_additive_of_sub isTripleAdditive_miSY not_isTripleAdditive_sIMin uIYMin_def

/-- Unique information `UI_min(S; Z \ Y)` is not additive on independent products. -/
theorem not_isTripleAdditive_uIZMin :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZMin) :=
  not_additive_of_sub isTripleAdditive_miSZ not_isTripleAdditive_sIMin uIZMin_def

/-- Complementary information `CI_min` is not additive on independent products. -/
theorem not_isTripleAdditive_cIMin :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIMin) :=
  not_additive_cI_of_sI not_isTripleAdditive_sIMin cIMin_def

/-- Single distribution on `(Bool ⊕ Bool) × Option Bool × Option Bool` whose specific informations
cross across source states (`inl` favors `Y`, `inr` favors `Z`), disproving i.i.d. additivity of
`I_min`. -/
private def minIIDWitness :
    PMF (ULift.{u} (Bool ⊕ Bool) × ULift.{u} (Option Bool) × ULift.{u} (Option Bool)) :=
  pmfOfReal
    (fun x ↦ match x.1.down, x.2.1.down, x.2.2.down with
      | Sum.inl b₁, some b₂, none => if b₁ = b₂ then (1 / 4 : ℝ) else 0
      | Sum.inr b₁, none, some b₂ => if b₁ = b₂ then (1 / 4 : ℝ) else 0
      | _, _, _ => 0)
    (fun ⟨⟨s⟩, ⟨y⟩, ⟨z⟩⟩ ↦ by cases s <;> cases y <;> cases z <;> simp <;> split_ifs <;> norm_num)
    (by rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, sum_ulift, Fintype.sum_sum_type,
          Fintype.sum_option, Fintype.sum_bool]; norm_num)

private lemma prob_margS_minIIDWitness (s : ULift.{u} (Bool ⊕ Bool)) :
    prob (margS minIIDWitness) s = 1 / 4 := by
  rw [prob_margS]; simp_rw [minIIDWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_option,
    Fintype.sum_bool]; rcases s with ⟨b | b⟩ <;> cases b <;> norm_num
private lemma prob_margY_minIIDWitness (y : ULift.{u} (Option Bool)) :
    prob (margY minIIDWitness) y = match y.down with | none => 1 / 2 | some _ => 1 / 4 := by
  rw [prob_margY]; simp_rw [minIIDWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_sum_type,
    Fintype.sum_option, Fintype.sum_bool]; rcases y with ⟨_ | b⟩; · norm_num
  cases b <;> norm_num
private lemma prob_margZ_minIIDWitness (z : ULift.{u} (Option Bool)) :
    prob (margZ minIIDWitness) z = match z.down with | none => 1 / 2 | some _ => 1 / 4 := by
  rw [prob_margZ]; simp_rw [minIIDWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_sum_type,
    Fintype.sum_option, Fintype.sum_bool]; rcases z with ⟨_ | b⟩; · norm_num
  cases b <;> norm_num
private lemma prob_margSY_minIIDWitness
    (s : ULift.{u} (Bool ⊕ Bool)) (y : ULift.{u} (Option Bool)) :
    prob (margSY minIIDWitness) (s, y) = match s.down, y.down with
      | Sum.inl b₁, some b₂ => if b₁ = b₂ then 1 / 4 else 0
      | Sum.inr _, none => 1 / 4 | _, _ => 0 := by
  rw [prob_margSY]; simp_rw [minIIDWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_option,
    Fintype.sum_bool]; rcases s with ⟨b₁ | b₁⟩ <;> rcases y with ⟨_ | b₂⟩ <;> cases b₁
  all_goals try cases b₂
  all_goals norm_num
private lemma prob_margSZ_minIIDWitness
    (s : ULift.{u} (Bool ⊕ Bool)) (z : ULift.{u} (Option Bool)) :
    prob (margSZ minIIDWitness) (s, z) = match s.down, z.down with
      | Sum.inl _, none => 1 / 4
      | Sum.inr b₁, some b₂ => if b₁ = b₂ then 1 / 4 else 0 | _, _ => 0 := by
  rw [prob_margSZ]; simp_rw [minIIDWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_option,
    Fintype.sum_bool]; rcases s with ⟨b₁ | b₁⟩ <;> rcases z with ⟨_ | b₂⟩ <;> cases b₁
  all_goals try cases b₂
  all_goals norm_num

/-- Shared information `SI_min` is not additive on i.i.d. pairs
(`SI_min(P ⊗ P) ≠ 2 SI_min(P)`). -/
theorem not_isTripleIIDAdditive_sIMin :
    ¬ IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIMin) := by
  rw [isTripleIIDAdditive_iff]; intro hiid
  let P := minIIDWitness.{u}
  let s₁ : ULift.{u} (Bool ⊕ Bool) := ULift.up (Sum.inl false)
  let s₂ : ULift.{u} (Bool ⊕ Bool) := ULift.up (Sum.inr false)
  have hs₁ : 0 < prob (margS P) s₁ := by rw [prob_margS_minIIDWitness]; norm_num
  have hs₂ : 0 < prob (margS P) s₂ := by rw [prob_margS_minIIDWitness]; norm_num
  have hsy_s₁ : specificInfoSY P s₁ = Real.log 4 := by
    rw [specificInfoSY_def, sum_ulift, Fintype.sum_option, Fintype.sum_bool]
    simp only [P, s₁, prob_margSY_minIIDWitness, prob_margS_minIIDWitness,
      prob_margY_minIIDWitness]; norm_num
  have hsz_s₁ : specificInfoSZ P s₁ = Real.log 2 := by
    rw [specificInfoSZ_def, specificInfoSY_def, sum_ulift, Fintype.sum_option, Fintype.sum_bool]
    simp only [P, s₁, margSY_swapYZ, margS_swapYZ, margY_swapYZ, prob_margSZ_minIIDWitness,
      prob_margS_minIIDWitness, prob_margZ_minIIDWitness]; norm_num
  have hsy_s₂ : specificInfoSY P s₂ = Real.log 2 := by
    rw [specificInfoSY_def, sum_ulift, Fintype.sum_option, Fintype.sum_bool]
    simp only [P, s₂, prob_margSY_minIIDWitness, prob_margS_minIIDWitness,
      prob_margY_minIIDWitness]; norm_num
  have hsz_s₂ : specificInfoSZ P s₂ = Real.log 4 := by
    rw [specificInfoSZ_def, specificInfoSY_def, sum_ulift, Fintype.sum_option, Fintype.sum_bool]
    simp only [P, s₂, margSY_swapYZ, margS_swapYZ, margY_swapYZ, prob_margSZ_minIIDWitness,
      prob_margS_minIIDWitness, prob_margZ_minIIDWitness]; norm_num
  have hlt : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith [hiid P, sIMin_tripleProd_gt_of_crossing P P hs₂ hs₁
    (by rw [hsy_s₂, hsz_s₂]; exact hlt) (by rw [hsz_s₁, hsy_s₁]; exact hlt)]

/-- Unique information `UI_min(S; Y \ Z)` is not additive on i.i.d. pairs. -/
theorem not_isTripleIIDAdditive_uIYMin :
    ¬ IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYMin) :=
  not_iidAdditive_of_sub isTripleAdditive_miSY not_isTripleIIDAdditive_sIMin uIYMin_def

/-- Unique information `UI_min(S; Z \ Y)` is not additive on i.i.d. pairs. -/
theorem not_isTripleIIDAdditive_uIZMin :
    ¬ IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZMin) :=
  not_iidAdditive_of_sub isTripleAdditive_miSZ not_isTripleIIDAdditive_sIMin uIZMin_def

/-- Complementary information `CI_min` is not additive on i.i.d. pairs. -/
theorem not_isTripleIIDAdditive_cIMin :
    ¬ IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIMin) := by
  rw [isTripleIIDAdditive_iff]; intro hiid
  refine not_isTripleIIDAdditive_sIMin ((isTripleIIDAdditive_iff _).2 fun P ↦ ?_)
  linarith [hiid P, cIMin_def P, cIMin_def (tripleProd P P), miSYZ_tripleProd P P,
    miSY_tripleProd P P, miSZ_tripleProd P P]

end MinSuperadditivity

/-! ### Superadditivity, non-additivity, and i.i.d. additivity of `I_red` -/

section RedSuperadditivity

private lemma condSgivenY_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Finite Y₁] [Fintype S₂] [Finite Y₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) {y₁ : Y₁} {y₂ : Y₂}
    (hy₁ : 0 < prob (margY P₁) y₁) (hy₂ : 0 < prob (margY P₂) y₂)
    (hy12 : 0 < prob (margY (tripleProd P₁ P₂)) (y₁, y₂)) :
    condSgivenY (tripleProd P₁ P₂) (y₁, y₂) hy12 =
      (condSgivenY P₁ y₁ hy₁).prod (condSgivenY P₂ y₂ hy₂) :=
  pmf_ext_prob fun ⟨s₁, s₂⟩ ↦ by
    rw [prob_condSgivenY, prob_prod, prob_condSgivenY, prob_condSgivenY, margSY_tripleProd,
      prob_pairProd, margY_tripleProd, prob_prod, mul_div_mul_comm]

private lemma prod_mem_convCondZ_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)} {Q₁ : PMF S₁} {Q₂ : PMF S₂}
    (hQ₁ : Q₁ ∈ convCondZ P₁) (hQ₂ : Q₂ ∈ convCondZ P₂) :
    Q₁.prod Q₂ ∈ convCondZ (tripleProd P₁ P₂) := by
  obtain ⟨w₁, hw₁0, hw₁1, hw₁z, hQ₁prob⟩ := hQ₁
  obtain ⟨w₂, hw₂0, hw₂1, hw₂z, hQ₂prob⟩ := hQ₂
  refine ⟨fun z ↦ w₁ z.1 * w₂ z.2, fun z ↦ mul_nonneg (hw₁0 z.1) (hw₂0 z.2), ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hw₁1, hw₂1, mul_one]
  · rintro ⟨z₁, z₂⟩ hz0; rw [margZ_tripleProd, prob_prod, mul_eq_zero] at hz0
    rcases hz0 with hz₁ | hz₂; · simp [hw₁z z₁ hz₁]
    simp [hw₂z z₂ hz₂]
  · rintro ⟨s₁, s₂⟩
    rw [prob_prod, hQ₁prob s₁, hQ₂prob s₂, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_congr rfl fun z₂ _ ↦ ?_
    rw [margSZ_tripleProd, prob_pairProd, margZ_tripleProd, prob_prod, mul_div_mul_comm]; ring

private lemma projDivSYZ_tripleProd_le {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Finite Y₁] [Fintype Z₁] [Fintype S₂] [Finite Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) {y₁ : Y₁} {y₂ : Y₂}
    (hy₁ : 0 < prob (margY P₁) y₁) (hy₂ : 0 < prob (margY P₂) y₂)
    (hy12 : 0 < prob (margY (tripleProd P₁ P₂)) (y₁, y₂)) :
    projDivSYZ (tripleProd P₁ P₂) (y₁, y₂) hy12 ≤
      projDivSYZ P₁ y₁ hy₁ + projDivSYZ P₂ y₂ hy₂ := by
  obtain ⟨Q₁, hQ₁conv, hQ₁ac, hQ₁eq⟩ := exists_isMin_projDivSYZ P₁ y₁ hy₁
  obtain ⟨Q₂, hQ₂conv, hQ₂ac, hQ₂eq⟩ := exists_isMin_projDivSYZ P₂ y₂ hy₂
  have hac12 : ∀ s : S₁ × S₂, prob (Q₁.prod Q₂) s = 0 →
      prob (condSgivenY (tripleProd P₁ P₂) (y₁, y₂) hy12) s = 0 := by
    rintro ⟨s₁, s₂⟩ hs0; rw [condSgivenY_tripleProd P₁ P₂ hy₁ hy₂ hy12, prob_prod]
    rw [prob_prod, mul_eq_zero] at hs0
    rcases hs0 with hs₁ | hs₂; · simp [hQ₁ac s₁ hs₁]
    simp [hQ₂ac s₂ hs₂]
  refine (projDivSYZ_le_klDivReal (tripleProd P₁ P₂) (y₁, y₂) hy12
    (prod_mem_convCondZ_tripleProd hQ₁conv hQ₂conv) hac12).trans_eq ?_
  rw [condSgivenY_tripleProd P₁ P₂ hy₁ hy₂ hy12, klDivReal_prod _ _ _ _ hQ₁ac hQ₂ac, hQ₁eq, hQ₂eq]

private lemma projDivSYZ_tripleProd_ge {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Finite Y₁] [Fintype Z₁] [Fintype S₂] [Finite Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) {y₁ : Y₁} {y₂ : Y₂}
    (hy₁ : 0 < prob (margY P₁) y₁) (hy₂ : 0 < prob (margY P₂) y₂)
    (hy12 : 0 < prob (margY (tripleProd P₁ P₂)) (y₁, y₂)) :
    projDivSYZ P₁ y₁ hy₁ + projDivSYZ P₂ y₂ hy₂ ≤
      projDivSYZ (tripleProd P₁ P₂) (y₁, y₂) hy12 := by
  obtain ⟨Q₁, hQ₁conv, hQ₁ac, hQ₁eq⟩ := exists_isMin_projDivSYZ P₁ y₁ hy₁
  obtain ⟨Q₂, hQ₂conv, hQ₂ac, hQ₂eq⟩ := exists_isMin_projDivSYZ P₂ y₂ hy₂
  have hp12_eq := condSgivenY_tripleProd P₁ P₂ hy₁ hy₂ hy12
  have hac12 : ∀ s : S₁ × S₂, prob (Q₁.prod Q₂) s = 0 →
      prob (condSgivenY (tripleProd P₁ P₂) (y₁, y₂) hy12) s = 0 := by
    rintro ⟨s₁, s₂⟩ hs0; rw [hp12_eq, prob_prod]
    rw [prob_prod, mul_eq_zero] at hs0
    rcases hs0 with hs₁ | hs₂
    · rw [hQ₁ac s₁ hs₁, zero_mul]
    · rw [hQ₂ac s₂ hs₂, mul_zero]
  have hkl_prod : klDivReal (condSgivenY (tripleProd P₁ P₂) (y₁, y₂) hy12) (Q₁.prod Q₂) =
      projDivSYZ P₁ y₁ hy₁ + projDivSYZ P₂ y₂ hy₂ := by
    rw [hp12_eq, klDivReal_prod _ _ _ _ hQ₁ac hQ₂ac, hQ₁eq, hQ₂eq]
  obtain ⟨R, hRconv, hRac, hReq⟩ := exists_isMin_projDivSYZ (tripleProd P₁ P₂) (y₁, y₂) hy12
  rw [← hReq, ← hkl_prod]
  refine klDivReal_le_of_sum_prob_div_le_one hac12 hRac ?_
  obtain ⟨w, hw0, hw1, hwz, hRprob⟩ := hRconv
  let f₁ : S₁ → Z₁ → ℝ := fun s₁ z₁ ↦
    prob (condSgivenY P₁ y₁ hy₁) s₁ *
      ((prob (margSZ P₁) (s₁, z₁) / prob (margZ P₁) z₁) / prob Q₁ s₁)
  let f₂ : S₂ → Z₂ → ℝ := fun s₂ z₂ ↦
    prob (condSgivenY P₂ y₂ hy₂) s₂ *
      ((prob (margSZ P₂) (s₂, z₂) / prob (margZ P₂) z₂) / prob Q₂ s₂)
  have hsum_eq : ∑ s : S₁ × S₂,
      prob (condSgivenY (tripleProd P₁ P₂) (y₁, y₂) hy12) s *
        (prob R s / prob (Q₁.prod Q₂) s) =
      ∑ z : Z₁ × Z₂, w z * ((∑ s₁ : S₁, f₁ s₁ z.1) * (∑ s₂ : S₂, f₂ s₂ z.2)) := by
    calc ∑ s : S₁ × S₂,
          prob (condSgivenY (tripleProd P₁ P₂) (y₁, y₂) hy12) s *
            (prob R s / prob (Q₁.prod Q₂) s)
        = ∑ s : S₁ × S₂, ∑ z : Z₁ × Z₂, w z * (f₁ s.1 z.1 * f₂ s.2 z.2) := by
          refine Finset.sum_congr rfl fun ⟨s₁, s₂⟩ _ ↦ ?_
          rw [hp12_eq, prob_prod, prob_prod, hRprob (s₁, s₂), div_eq_mul_inv,
            Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ⟨z₁, z₂⟩ _ ↦ ?_
          dsimp [f₁, f₂]
          rw [margSZ_tripleProd, prob_pairProd, margZ_tripleProd, prob_prod]
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = ∑ z : Z₁ × Z₂, ∑ s : S₁ × S₂, w z * (f₁ s.1 z.1 * f₂ s.2 z.2) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [← Finset.mul_sum, Fintype.sum_prod_type]; dsimp only; rw [← Finset.sum_mul_sum]
  rw [hsum_eq]
  calc ∑ z : Z₁ × Z₂, w z * ((∑ s₁ : S₁, f₁ s₁ z.1) * (∑ s₂ : S₂, f₂ s₂ z.2))
      ≤ ∑ z : Z₁ × Z₂, w z := by
        refine Finset.sum_le_sum fun ⟨z₁, z₂⟩ _ ↦ ?_
        rcases eq_or_lt_of_le (hw0 (z₁, z₂)) with hwz0 | hwz_pos
        · simp [← hwz0]
        · have hz12_ne : prob (margZ (tripleProd P₁ P₂)) (z₁, z₂) ≠ 0 :=
            fun hz0 ↦ hwz_pos.ne' (hwz (z₁, z₂) hz0)
          rw [margZ_tripleProd, prob_prod] at hz12_ne
          have hz₁_pos : 0 < prob (margZ P₁) z₁ :=
            lt_of_le_of_ne (prob_nonneg _ _) (Ne.symm (left_ne_zero_of_mul hz12_ne))
          have hz₂_pos : 0 < prob (margZ P₂) z₂ :=
            lt_of_le_of_ne (prob_nonneg _ _) (Ne.symm (right_ne_zero_of_mul hz12_ne))
          have hA1_le : ∑ s₁ : S₁, f₁ s₁ z₁ ≤ 1 :=
            sum_condSgivenY_div_le_one_of_isMin_projDivSYZ P₁ hy₁ hQ₁conv hQ₁ac hQ₁eq hz₁_pos
          have hA2_le : ∑ s₂ : S₂, f₂ s₂ z₂ ≤ 1 :=
            sum_condSgivenY_div_le_one_of_isMin_projDivSYZ P₂ hy₂ hQ₂conv hQ₂ac hQ₂eq hz₂_pos
          have hA2_nn : 0 ≤ ∑ s₂ : S₂, f₂ s₂ z₂ :=
            Finset.sum_nonneg fun s₂ _ ↦ mul_nonneg (prob_nonneg _ _)
              (div_nonneg (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _)) (prob_nonneg _ _))
          have hprod_le : (∑ s₁ : S₁, f₁ s₁ z₁) * (∑ s₂ : S₂, f₂ s₂ z₂) ≤ 1 := by
            simpa only [one_mul] using mul_le_mul hA1_le hA2_le hA2_nn zero_le_one
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod_le hwz_pos.le
    _ = 1 := hw1

/-- Convex-hull KL projection `projDivSYZ` is additive on positive-mass outcomes of an
independent product distribution. -/
theorem projDivSYZ_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Finite Y₁] [Fintype Z₁] [Fintype S₂] [Finite Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) {y₁ : Y₁} {y₂ : Y₂}
    (hy₁ : 0 < prob (margY P₁) y₁) (hy₂ : 0 < prob (margY P₂) y₂)
    (hy12 : 0 < prob (margY (tripleProd P₁ P₂)) (y₁, y₂)) :
    projDivSYZ (tripleProd P₁ P₂) (y₁, y₂) hy12 =
      projDivSYZ P₁ y₁ hy₁ + projDivSYZ P₂ y₂ hy₂ :=
  le_antisymm (projDivSYZ_tripleProd_le P₁ P₂ hy₁ hy₂ hy12)
    (projDivSYZ_tripleProd_ge P₁ P₂ hy₁ hy₂ hy12)

/-- Deficit `deltaRedY` is additive on independent products. -/
theorem deltaRedY_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    deltaRedY (tripleProd P₁ P₂) = deltaRedY P₁ + deltaRedY P₂ := by
  have hrhs : deltaRedY P₁ + deltaRedY P₂ = ∑ y₁ : Y₁, ∑ y₂ : Y₂,
      (prob (margY P₂) y₂ *
          (if hy₁ : 0 < prob (margY P₁) y₁ then
            prob (margY P₁) y₁ * projDivSYZ P₁ y₁ hy₁ else 0) +
        prob (margY P₁) y₁ *
          (if hy₂ : 0 < prob (margY P₂) y₂ then
            prob (margY P₂) y₂ * projDivSYZ P₂ y₂ hy₂ else 0)) := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ y₁ : Y₁, ∑ y₂ : Y₂, prob (margY P₂) y₂ *
        (if hy₁ : 0 < prob (margY P₁) y₁ then
          prob (margY P₁) y₁ * projDivSYZ P₁ y₁ hy₁ else 0)) = deltaRedY P₁ := by
      rw [Finset.sum_comm, deltaRedY_eq_sum]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_prob_eq_one, one_mul]
    have h2 : (∑ y₁ : Y₁, ∑ y₂ : Y₂, prob (margY P₁) y₁ *
        (if hy₂ : 0 < prob (margY P₂) y₂ then
          prob (margY P₂) y₂ * projDivSYZ P₂ y₂ hy₂ else 0)) = deltaRedY P₂ := by
      rw [deltaRedY_eq_sum]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_prob_eq_one, one_mul]
    rw [h1, h2]
  rw [deltaRedY_eq_sum, Fintype.sum_prod_type, hrhs]
  refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
  by_cases hy₁ : 0 < prob (margY P₁) y₁
  · by_cases hy₂ : 0 < prob (margY P₂) y₂
    · have hy12 : 0 < prob (margY (tripleProd P₁ P₂)) (y₁, y₂) := by
        rw [margY_tripleProd, prob_prod]; exact mul_pos hy₁ hy₂
      simp only [hy₁, hy₂, hy12, ↓reduceDIte, projDivSYZ_tripleProd P₁ P₂ hy₁ hy₂ hy12]
      rw [show prob (margY (tripleProd P₁ P₂)) (y₁, y₂) =
        prob (margY P₁) y₁ * prob (margY P₂) y₂ by rw [margY_tripleProd, prob_prod]]
      ring
    · have hy₂0 : prob (margY P₂) y₂ = 0 := le_antisymm (not_lt.1 hy₂) (prob_nonneg _ _)
      have hy12 : ¬ 0 < prob (margY (tripleProd P₁ P₂)) (y₁, y₂) := by
        rw [margY_tripleProd, prob_prod, hy₂0, mul_zero]; exact lt_irrefl 0
      simp only [hy₁, hy₂, hy12, ↓reduceDIte]; simp [hy₂0]
  · have hy₁0 : prob (margY P₁) y₁ = 0 := le_antisymm (not_lt.1 hy₁) (prob_nonneg _ _)
    have hy12 : ¬ 0 < prob (margY (tripleProd P₁ P₂)) (y₁, y₂) := by
      rw [margY_tripleProd, prob_prod, hy₁0, zero_mul]; exact lt_irrefl 0
    simp only [hy₁, hy12, ↓reduceDIte]; simp [hy₁0]

/-- Deficit `deltaRedY` is subadditive on independent products. -/
theorem deltaRedY_tripleProd_le {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    deltaRedY (tripleProd P₁ P₂) ≤ deltaRedY P₁ + deltaRedY P₂ :=
  (deltaRedY_tripleProd P₁ P₂).le

/-- Deficit `deltaRedY` is additive as a triple functional. -/
theorem isTripleAdditive_deltaRedY :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ deltaRedY) :=
  (isTripleAdditive_iff _).2 fun P₁ P₂ ↦ deltaRedY_tripleProd P₁ P₂

/-- Deficit `deltaRedY` is subadditive as a triple functional. -/
theorem isTripleSubadditive_deltaRedY :
    IsTripleSubadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ deltaRedY) :=
  (isTripleSubadditive_iff _).2 fun P₁ P₂ ↦ deltaRedY_tripleProd_le P₁ P₂

/-- Directional redundant information `I_S(Y ↘ Z)` is additive on independent products. -/
theorem isTripleAdditive_iSYZ :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ iSYZ) :=
  (isTripleAdditive_iff _).2 fun P₁ P₂ ↦ by
    linarith [deltaRedY_def P₁, deltaRedY_def P₂, deltaRedY_def (tripleProd P₁ P₂),
      deltaRedY_tripleProd P₁ P₂, miSY_tripleProd P₁ P₂]

/-- Directional redundant information `I_S(Z ↘ Y)` is additive on independent products. -/
theorem isTripleAdditive_iSZY :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ iSZY) :=
  (isTripleAdditive_iff _).2 fun P₁ P₂ ↦ by
    rw [iSZY_def, iSZY_def, iSZY_def, swapYZ_tripleProd]
    exact (isTripleAdditive_iff _).1 isTripleAdditive_iSYZ (swapYZ P₁) (swapYZ P₂)

/-- Directional redundant information `I_S(Y ↘ Z)` is superadditive on independent products. -/
theorem isTripleSuperadditive_iSYZ :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ iSYZ) :=
  isTripleAdditive_iSYZ.isTripleSuperadditive

/-- Directional redundant information `I_S(Z ↘ Y)` is superadditive on independent products. -/
theorem isTripleSuperadditive_iSZY :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ iSZY) :=
  isTripleAdditive_iSZY.isTripleSuperadditive

/-- Shared information `SI_red` is superadditive on independent products. -/
theorem isTripleSuperadditive_sIRed :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIRed) :=
  isTripleSuperadditive_min isTripleSuperadditive_iSYZ isTripleSuperadditive_iSZY

/-- Unique information `UI_red(S; Y \ Z)` is subadditive on independent products. -/
theorem isTripleSubadditive_uIYRed :
    IsTripleSubadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYRed) :=
  subadditive_of_sub_superadditive isTripleAdditive_miSY isTripleSuperadditive_sIRed uIYRed_def

/-- Unique information `UI_red(S; Z \ Y)` is subadditive on independent products. -/
theorem isTripleSubadditive_uIZRed :
    IsTripleSubadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZRed) :=
  subadditive_of_sub_superadditive isTripleAdditive_miSZ isTripleSuperadditive_sIRed uIZRed_def

/-- Complementary information `CI_red` is superadditive on independent products. -/
theorem isTripleSuperadditive_cIRed :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIRed) :=
  superadditive_cI_of_sI isTripleSuperadditive_sIRed cIRed_def

/-- Binary distribution where `S` is uniform, `Y = S`, and `Z` matches `S` with probability `3/4`,
yielding `I_S(Z ↘ Y) < I_S(Y ↘ Z)`. -/
private def redCrossingWitness : PMF (ULift.{u} Bool × ULift.{u} Bool × ULift.{u} Bool) :=
  pmfOfReal
    (fun x ↦ if x.1.down = x.2.1.down then
      if x.1.down = x.2.2.down then (3 / 8 : ℝ) else 1 / 8 else 0)
    (fun _ ↦ by split_ifs <;> norm_num)
    (by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, sum_ulift, Fintype.sum_bool]
        norm_num)

private lemma prob_margS_redCrossingWitness (s : ULift.{u} Bool) :
    prob (margS redCrossingWitness) s = 1 / 2 := by
  rw [prob_margS]; simp_rw [redCrossingWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_bool]
  rcases s with ⟨b⟩; cases b <;> norm_num
private lemma prob_margY_redCrossingWitness (y : ULift.{u} Bool) :
    prob (margY redCrossingWitness) y = 1 / 2 := by
  rw [prob_margY]; simp_rw [redCrossingWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_bool]
  rcases y with ⟨b⟩; cases b <;> norm_num
private lemma prob_margZ_redCrossingWitness (z : ULift.{u} Bool) :
    prob (margZ redCrossingWitness) z = 1 / 2 := by
  rw [prob_margZ]; simp_rw [redCrossingWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_bool]
  rcases z with ⟨b⟩; cases b <;> norm_num
private lemma prob_margSY_redCrossingWitness (s y : ULift.{u} Bool) :
    prob (margSY redCrossingWitness) (s, y) = if s.down = y.down then 1 / 2 else 0 := by
  rw [prob_margSY]; simp_rw [redCrossingWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_bool]
  rcases s with ⟨bs⟩; rcases y with ⟨by_⟩; cases bs <;> cases by_ <;> norm_num
private lemma prob_margSZ_redCrossingWitness (s z : ULift.{u} Bool) :
    prob (margSZ redCrossingWitness) (s, z) = if s.down = z.down then 3 / 8 else 1 / 8 := by
  rw [prob_margSZ]; simp_rw [redCrossingWitness, prob_pmfOfReal, sum_ulift, Fintype.sum_bool]
  rcases s with ⟨bs⟩; rcases z with ⟨bz⟩; cases bs <;> cases bz <;> norm_num

private lemma miSY_redCrossingWitness : miSY redCrossingWitness.{u} = Real.log 2 := by
  rw [miSY_def, mutualInfo_eq_klDiv_prod, Fintype.sum_prod_type]
  simp_rw [margSY_fst, margSY_snd, sum_ulift, Fintype.sum_bool, prob_margSY_redCrossingWitness,
    prob_margS_redCrossingWitness, prob_margY_redCrossingWitness]
  have h : (1 / 2 : ℝ) / (1 / 2 * (1 / 2)) = 2 := by norm_num
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, h]; ring

private lemma miSZ_redCrossingWitness :
    miSZ redCrossingWitness.{u} = (3 / 4 : ℝ) * Real.log (3 / 2) - (1 / 4 : ℝ) * Real.log 2 := by
  rw [miSZ_def, mutualInfo_eq_klDiv_prod, Fintype.sum_prod_type]
  simp_rw [margSZ_fst, margSZ_snd, sum_ulift, Fintype.sum_bool, prob_margSZ_redCrossingWitness,
    prob_margS_redCrossingWitness, prob_margZ_redCrossingWitness]
  have h1 : (3 / 8 : ℝ) / (1 / 2 * (1 / 2)) = 3 / 2 := by norm_num
  have h2 : (1 / 8 : ℝ) / (1 / 2 * (1 / 2)) = 2⁻¹ := by norm_num
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, h1, h2, Real.log_inv]; ring

private lemma deltaRedY_redCrossingWitness_le :
    deltaRedY redCrossingWitness.{u} ≤ Real.log (4 / 3) := by
  have hproj : ∀ (y : ULift.{u} Bool) (hy : 0 < prob (margY redCrossingWitness.{u}) y),
      projDivSYZ redCrossingWitness.{u} y hy ≤ Real.log (4 / 3) := fun y hy ↦ by
    have hz : 0 < prob (margZ redCrossingWitness.{u}) y := by
      rw [prob_margZ_redCrossingWitness]; norm_num
    let Q := condSgivenZ redCrossingWitness.{u} y hz
    have hQconv : Q ∈ convCondZ redCrossingWitness.{u} := by
      refine ⟨fun z ↦ if z = y then 1 else 0, fun _ ↦ by dsimp only; split_ifs <;> norm_num, ?_,
        fun _ hz0 ↦ absurd hz0 (by rw [prob_margZ_redCrossingWitness]; norm_num),
        fun _ ↦ by simp [Q, prob_condSgivenZ]⟩
      rw [sum_ulift, Fintype.sum_bool]; rcases y with ⟨b⟩; cases b <;> simp [ULift.ext_iff]
    have hQac : ∀ s : ULift.{u} Bool, prob Q s = 0 →
        prob (condSgivenY redCrossingWitness.{u} y hy) s = 0 := fun s hs0 ↦
      absurd hs0 (by rw [prob_condSgivenZ, prob_margSZ_redCrossingWitness,
        prob_margZ_redCrossingWitness]; split_ifs <;> norm_num : 0 < prob Q s).ne'
    refine (projDivSYZ_le_klDivReal redCrossingWitness.{u} y hy hQconv hQac).trans_eq ?_
    rw [klDivReal_def, sum_ulift, Fintype.sum_bool]
    simp only [Q, prob_condSgivenY, prob_condSgivenZ, prob_margSY_redCrossingWitness,
      prob_margY_redCrossingWitness, prob_margSZ_redCrossingWitness,
      prob_margZ_redCrossingWitness]
    rcases y with ⟨b⟩; cases b <;> norm_num
  rw [deltaRedY_eq_sum, sum_ulift, Fintype.sum_bool]
  have hyF : 0 < prob (margY redCrossingWitness.{u}) (ULift.up false) := by
    rw [prob_margY_redCrossingWitness]; norm_num
  have hyT : 0 < prob (margY redCrossingWitness.{u}) (ULift.up true) := by
    rw [prob_margY_redCrossingWitness]; norm_num
  have hmF := mul_le_mul_of_nonneg_left (hproj (ULift.up false) hyF) hyF.le
  have hmT := mul_le_mul_of_nonneg_left (hproj (ULift.up true) hyT) hyT.le
  simp only [hyF, hyT, ↓reduceDIte]
  have hpFT : prob (margY redCrossingWitness.{u}) (ULift.up true) * Real.log (4 / 3) +
      prob (margY redCrossingWitness.{u}) (ULift.up false) * Real.log (4 / 3) =
      Real.log (4 / 3) := by
    rw [prob_margY_redCrossingWitness, prob_margY_redCrossingWitness]; ring
  linarith

private lemma iSZY_lt_iSYZ_redCrossingWitness :
    iSZY redCrossingWitness.{u} < iSYZ redCrossingWitness.{u} := by
  let P := redCrossingWitness.{u}
  have hiSZY : iSZY P ≤ (3 / 4 : ℝ) * Real.log (3 / 2) - (1 / 4 : ℝ) * Real.log 2 := by
    have hnn := deltaRedY_nonneg (swapYZ P)
    rw [deltaRedY_def, miSY_swapYZ, ← iSZY_def, miSZ_redCrossingWitness] at hnn; linarith
  have hiSYZ : Real.log (3 / 2) ≤ iSYZ P := by
    have hlog : Real.log 2 - Real.log (4 / 3) = Real.log (3 / 2) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith [deltaRedY_redCrossingWitness_le.{u}, deltaRedY_def P, miSY_redCrossingWitness.{u}]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2),
    Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Shared information `SI_red` is not additive on independent products. -/
theorem not_isTripleAdditive_sIRed :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIRed) :=
  not_isTripleAdditive_min_of_crossing isTripleSuperadditive_iSYZ isTripleSuperadditive_iSZY
    (swapYZ redCrossingWitness.{u}) redCrossingWitness.{u}
    (by simpa only [iSYZ_swapYZ, iSZY_swapYZ] using iSZY_lt_iSYZ_redCrossingWitness)
    iSZY_lt_iSYZ_redCrossingWitness

/-- Unique information `UI_red(S; Y \ Z)` is not additive on independent products. -/
theorem not_isTripleAdditive_uIYRed :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYRed) :=
  not_additive_of_sub isTripleAdditive_miSY not_isTripleAdditive_sIRed uIYRed_def

/-- Unique information `UI_red(S; Z \ Y)` is not additive on independent products. -/
theorem not_isTripleAdditive_uIZRed :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZRed) :=
  not_additive_of_sub isTripleAdditive_miSZ not_isTripleAdditive_sIRed uIZRed_def

/-- Complementary information `CI_red` is not additive on independent products. -/
theorem not_isTripleAdditive_cIRed :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIRed) :=
  not_additive_cI_of_sI not_isTripleAdditive_sIRed cIRed_def

/-- Shared information `SI_red` is additive on i.i.d. pairs. -/
theorem isTripleIIDAdditive_sIRed :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIRed) :=
  (isTripleIIDAdditive_iff _).2 fun P ↦ by
    rw [sIRed_def, sIRed_def, (isTripleAdditive_iff _).1 isTripleAdditive_iSYZ P P,
      (isTripleAdditive_iff _).1 isTripleAdditive_iSZY P P,
      show iSYZ P + iSYZ P = 2 * iSYZ P by ring,
      show iSZY P + iSZY P = 2 * iSZY P by ring, ← mul_min_of_nonneg _ _ (by norm_num)]

/-- Unique information `UI_red(S; Y \ Z)` is additive on i.i.d. pairs. -/
theorem isTripleIIDAdditive_uIYRed :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYRed) :=
  iidAdditive_of_sub isTripleAdditive_miSY isTripleIIDAdditive_sIRed uIYRed_def

/-- Unique information `UI_red(S; Z \ Y)` is additive on i.i.d. pairs. -/
theorem isTripleIIDAdditive_uIZRed :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZRed) :=
  iidAdditive_of_sub isTripleAdditive_miSZ isTripleIIDAdditive_sIRed uIZRed_def

/-- Complementary information `CI_red` is additive on i.i.d. pairs. -/
theorem isTripleIIDAdditive_cIRed :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIRed) :=
  (isTripleIIDAdditive_iff _).2 fun P ↦ by
    rw [cIRed_def, cIRed_def, miSYZ_tripleProd, miSY_tripleProd, miSZ_tripleProd,
      (isTripleIIDAdditive_iff _).1 isTripleIIDAdditive_sIRed P]; ring

end RedSuperadditivity

/-! ### Repaired superadditivity/subadditivity and i.i.d. additivity of `I_dep` -/

section DepSubadditivity

/-- Conditional-independence coupling `P_{Y-S-Z}` commutes with independent products. -/
theorem condIndepTriple_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    condIndepTriple (tripleProd P₁ P₂) =
      tripleProd (condIndepTriple P₁) (condIndepTriple P₂) :=
  pmf_ext_prob fun ⟨⟨s₁, s₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩ ↦ by
    rw [prob_condIndepTriple, prob_tripleProd, prob_condIndepTriple, prob_condIndepTriple,
      margSY_tripleProd, prob_pairProd, margSZ_tripleProd, prob_pairProd, margS_tripleProd,
      prob_prod, mul_mul_mul_comm (prob (margSY P₁) (s₁, y₁)), mul_div_mul_comm]

private lemma tripleProd_mem_delta2Set {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    {P₁ Q₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ Q₂ : PMF (S₂ × Y₂ × Z₂)}
    (hQ₁ : Q₁ ∈ delta2Set P₁) (hQ₂ : Q₂ ∈ delta2Set P₂) :
    tripleProd Q₁ Q₂ ∈ delta2Set (tripleProd P₁ P₂) := by
  have hd := tripleProd_mem_deltaSet (delta2Set_subset_deltaSet hQ₁)
    (delta2Set_subset_deltaSet hQ₂)
  exact ⟨hd.1, hd.2, by rw [margYZ_tripleProd, margYZ_tripleProd, hQ₁.2.2, hQ₂.2.2]⟩

private lemma tripleProjFst_mem_delta2Set {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)}
    {Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))} (hQ : Q ∈ delta2Set (tripleProd P₁ P₂)) :
    tripleProjFst Q ∈ delta2Set P₁ := by
  have hd := tripleProjFst_mem_deltaSet (delta2Set_subset_deltaSet hQ)
  refine ⟨hd.1, hd.2, ?_⟩
  rw [margYZ_tripleProjFst, hQ.2.2, margYZ_tripleProd, pairProd_def, PMF.map_comp]
  exact prod_map_fst (margYZ P₁) (margYZ P₂)

private lemma tripleProjSnd_mem_delta2Set {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)}
    {Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))} (hQ : Q ∈ delta2Set (tripleProd P₁ P₂)) :
    tripleProjSnd Q ∈ delta2Set P₂ := by
  have hd := tripleProjSnd_mem_deltaSet (delta2Set_subset_deltaSet hQ)
  refine ⟨hd.1, hd.2, ?_⟩
  rw [margYZ_tripleProjSnd, hQ.2.2, margYZ_tripleProd, pairProd_def, PMF.map_comp]
  exact prod_map_snd (margYZ P₁) (margYZ P₂)

private lemma entropy_le_tripleProj_add {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (R : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) :
    entropy R ≤ entropy (tripleProjFst R) + entropy (tripleProjSnd R) := by
  let e : ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂)) ≃ (S₁ × Y₁ × Z₁) × (S₂ × Y₂ × Z₂) :=
    ⟨fun x ↦ ((x.1.1, x.2.1.1, x.2.2.1), (x.1.2, x.2.1.2, x.2.2.2)),
     fun y ↦ ((y.1.1, y.2.1), (y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let M := R.map e
  have hfst : M.map Prod.fst = tripleProjFst R := by rw [tripleProjFst_def, PMF.map_comp]; rfl
  have hsnd : M.map Prod.snd = tripleProjSnd R := by rw [tripleProjSnd_def, PMF.map_comp]; rfl
  have hent : entropy M = entropy R := by
    rw [entropy_def, entropy_def]
    exact (Fintype.sum_bijective e e.bijective _ _ fun x ↦ by
      rw [prob_map_injective R e.injective x]).symm
  have hmi := mutualInfo_nonneg M
  rw [mutualInfo_def, hfst, hsnd, hent] at hmi; linarith

/-- Maximum-entropy pairwise-marginal coupling `P_Δ` commutes with independent products. -/
theorem pDelta_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    pDelta (tripleProd P₁ P₂) = tripleProd (pDelta P₁) (pDelta P₂) := by
  refine pDelta_eq_of_isMax
    (tripleProd_mem_delta2Set (pDelta_mem_delta2Set P₁) (pDelta_mem_delta2Set P₂)) fun R hR ↦ ?_
  rw [entropy_tripleProd]
  exact (entropy_le_tripleProj_add R).trans
    (add_le_add (entropy_le_entropy_pDelta (tripleProjFst_mem_delta2Set hR))
      (entropy_le_entropy_pDelta (tripleProjSnd_mem_delta2Set hR)))

/-- Additivity of `I_{P_{Y-S-Z}}(S; Y | Z)` on independent products. -/
theorem isTripleAdditive_cmiSYZ_condIndepTriple :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] P ↦
      cmiSYZ (condIndepTriple P)) :=
  (isTripleAdditive_iff _).2 fun P₁ P₂ ↦ by rw [condIndepTriple_tripleProd, cmiSYZ_tripleProd]

/-- Additivity of `I_{P_Δ}(S; Y | Z)` on independent products. -/
theorem isTripleAdditive_cmiSYZ_pDelta :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] P ↦
      cmiSYZ (pDelta P)) :=
  (isTripleAdditive_iff _).2 fun P₁ P₂ ↦ by rw [pDelta_tripleProd, cmiSYZ_tripleProd]

/-- Additivity of `I_{P_{Y-S-Z}}(S; Z | Y)` on independent products. -/
theorem isTripleAdditive_cmiSZY_condIndepTriple :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] P ↦
      cmiSZY (condIndepTriple P)) :=
  (isTripleAdditive_iff _).2 fun P₁ P₂ ↦ by rw [condIndepTriple_tripleProd, cmiSZY_tripleProd]

/-- Additivity of `I_{P_Δ}(S; Z | Y)` on independent products. -/
theorem isTripleAdditive_cmiSZY_pDelta :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] P ↦
      cmiSZY (pDelta P)) :=
  (isTripleAdditive_iff _).2 fun P₁ P₂ ↦ by rw [pDelta_tripleProd, cmiSZY_tripleProd]

/-- Unique information `UI_dep(S; Y \ Z)` is superadditive on independent products. -/
theorem isTripleSuperadditive_uIYDep :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYDep) :=
  isTripleSuperadditive_min isTripleAdditive_cmiSYZ_condIndepTriple.isTripleSuperadditive
    isTripleAdditive_cmiSYZ_pDelta.isTripleSuperadditive

/-- Unique information `UI_dep(S; Z \ Y)` is superadditive on independent products. -/
theorem isTripleSuperadditive_uIZDep :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZDep) :=
  isTripleSuperadditive_min isTripleAdditive_cmiSZY_condIndepTriple.isTripleSuperadditive
    isTripleAdditive_cmiSZY_pDelta.isTripleSuperadditive

/-- Shared information `SI_dep` is subadditive on independent products. -/
theorem isTripleSubadditive_sIDep :
    IsTripleSubadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIDep) :=
  subadditive_of_sub_superadditive isTripleAdditive_miSY isTripleSuperadditive_uIYDep sIDep_def

/-- Complementary information `CI_dep` is subadditive on independent products. -/
theorem isTripleSubadditive_cIDep :
    IsTripleSubadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIDep) :=
  subadditive_of_sub_superadditive isTripleAdditive_cmiSYZ isTripleSuperadditive_uIYDep cIDep_def

/-- Unique information `UI_dep(S; Y \ Z)` is additive on i.i.d. pairs. -/
theorem isTripleIIDAdditive_uIYDep :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYDep) :=
  (isTripleIIDAdditive_iff _).2 fun P ↦ by
    rw [uIYDep_def, uIYDep_def, condIndepTriple_tripleProd, pDelta_tripleProd, cmiSYZ_tripleProd,
      cmiSYZ_tripleProd,
      show cmiSYZ (condIndepTriple P) + cmiSYZ (condIndepTriple P) =
        2 * cmiSYZ (condIndepTriple P) by ring,
      show cmiSYZ (pDelta P) + cmiSYZ (pDelta P) = 2 * cmiSYZ (pDelta P) by ring,
      ← mul_min_of_nonneg _ _ (by norm_num)]

/-- Unique information `UI_dep(S; Z \ Y)` is additive on i.i.d. pairs. -/
theorem isTripleIIDAdditive_uIZDep :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZDep) :=
  (isTripleIIDAdditive_iff _).2 fun P ↦ by
    rw [← uIYDep_swapYZ, ← uIYDep_swapYZ, swapYZ_tripleProd]
    exact (isTripleIIDAdditive_iff _).1 isTripleIIDAdditive_uIYDep (swapYZ P)

/-- Shared information `SI_dep` is additive on i.i.d. pairs. -/
theorem isTripleIIDAdditive_sIDep :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIDep) :=
  iidAdditive_of_sub isTripleAdditive_miSY isTripleIIDAdditive_uIYDep sIDep_def

/-- Complementary information `CI_dep` is additive on i.i.d. pairs. -/
theorem isTripleIIDAdditive_cIDep :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIDep) :=
  iidAdditive_of_sub isTripleAdditive_cmiSYZ isTripleIIDAdditive_uIYDep cIDep_def

end DepSubadditivity

/-! ### Superadditivity, non-additivity, and i.i.d. additivity of `I_IG` on full support -/

section IGSuperadditivity

private lemma igWeight_apply {S Y Z : Type*} (P : PMF (S × Y × Z)) (t : ℝ)
    (s : S) (y : Y) (z : Z) :
    igWeight P t (s, y, z) = prob (margYZ P) (y, z) *
      (prob (margSY P) (s, y) / prob (margY P) y) ^ t *
      (prob (margSZ P) (s, z) / prob (margZ P) z) ^ (1 - t) := rfl

private lemma igNorm_apply {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) (t : ℝ) :
    igNorm P t = ∑ x : S × Y × Z, igWeight P t x := rfl

private def tripleSwapEquiv (S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*) :
    (S₁ × Y₁ × Z₁) × (S₂ × Y₂ × Z₂) ≃ (S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂) :=
  ⟨fun x ↦ ((x.1.1, x.2.1), (x.1.2.1, x.2.2.1), (x.1.2.2, x.2.2.2)),
   fun y ↦ ((y.1.1, y.2.1.1, y.2.2.1), (y.1.2, y.2.1.2, y.2.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma igWeight_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) (t : ℝ)
    (s₁ : S₁) (s₂ : S₂) (y₁ : Y₁) (y₂ : Y₂) (z₁ : Z₁) (z₂ : Z₂) :
    igWeight (tripleProd P₁ P₂) t ((s₁, s₂), (y₁, y₂), (z₁, z₂)) =
      igWeight P₁ t (s₁, y₁, z₁) * igWeight P₂ t (s₂, y₂, z₂) := by
  rw [igWeight_apply, igWeight_apply, igWeight_apply, margYZ_tripleProd, prob_pairProd,
    margSY_tripleProd, prob_pairProd, margY_tripleProd, prob_prod, margSZ_tripleProd,
    prob_pairProd, margZ_tripleProd, prob_prod, mul_div_mul_comm, mul_div_mul_comm,
    Real.mul_rpow (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
      (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _)),
    Real.mul_rpow (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
      (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _))]; ring

private lemma igNorm_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) (t : ℝ) :
    igNorm (tripleProd P₁ P₂) t = igNorm P₁ t * igNorm P₂ t := by
  let e := tripleSwapEquiv S₁ Y₁ Z₁ S₂ Y₂ Z₂
  rw [igNorm_apply, igNorm_apply, igNorm_apply, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type (fun p : (S₁ × Y₁ × Z₁) × (S₂ × Y₂ × Z₂) ↦
      igWeight P₁ t p.1 * igWeight P₂ t p.2)]
  exact (Fintype.sum_bijective e e.bijective _ _ fun ⟨⟨s₁, y₁, z₁⟩, ⟨s₂, y₂, z₂⟩⟩ ↦
    (igWeight_tripleProd P₁ P₂ t s₁ s₂ y₁ y₂ z₁ z₂).symm).symm

/-- The exponential geodesic family `P^{(t)}` tensorizes across independent products on
full-support distributions. -/
theorem igCurve_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)}
    (h₁ : IsFullSupport P₁) (h₂ : IsFullSupport P₂) (t : ℝ) :
    igCurve (tripleProd P₁ P₂) t = tripleProd (igCurve P₁ t) (igCurve P₂ t) :=
  pmf_ext_prob fun ⟨⟨s₁, s₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩ ↦ by
    rw [prob_igCurve (h₁.tripleProd h₂), prob_tripleProd, prob_igCurve h₁, prob_igCurve h₂,
      igWeight_tripleProd, igNorm_tripleProd, mul_div_mul_comm]

/-- KL divergence tensorizes across `tripleProd` under absolute continuity. -/
theorem klDivReal_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ Q₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ Q₂ : PMF (S₂ × Y₂ × Z₂))
    (hac₁ : ∀ x, prob Q₁ x = 0 → prob P₁ x = 0)
    (hac₂ : ∀ y, prob Q₂ y = 0 → prob P₂ y = 0) :
    klDivReal (tripleProd P₁ P₂) (tripleProd Q₁ Q₂) = klDivReal P₁ Q₁ + klDivReal P₂ Q₂ := by
  let e := tripleSwapEquiv S₁ Y₁ Z₁ S₂ Y₂ Z₂
  rw [← klDivReal_prod P₁ Q₁ P₂ Q₂ hac₁ hac₂, klDivReal_def, klDivReal_def]
  exact (Fintype.sum_bijective e e.bijective _ _ fun ⟨⟨s₁, y₁, z₁⟩, ⟨s₂, y₂, z₂⟩⟩ ↦ by
    dsimp [e, tripleSwapEquiv]; rw [prob_tripleProd, prob_tripleProd, prob_prod, prob_prod]).symm

/-- Complementary information `CI_IG` is superadditive on full-support independent products. -/
theorem cIIG_tripleProd_ge {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)}
    (h₁ : IsFullSupport P₁) (h₂ : IsFullSupport P₂) :
    cIIG P₁ + cIIG P₂ ≤ cIIG (tripleProd P₁ P₂) := by
  have h12 : IsFullSupport (tripleProd P₁ P₂) := h₁.tripleProd h₂
  let tstar := Classical.choose (exists_isMin_klDivReal_igCurve h12)
  have hmin₁ : cIIG P₁ ≤ klDivReal P₁ (igCurve P₁ tstar) := by
    rw [cIIG_of_isFullSupport h₁]
    exact Classical.choose_spec (exists_isMin_klDivReal_igCurve h₁) (Set.mem_univ tstar)
  have hmin₂ : cIIG P₂ ≤ klDivReal P₂ (igCurve P₂ tstar) := by
    rw [cIIG_of_isFullSupport h₂]
    exact Classical.choose_spec (exists_isMin_klDivReal_igCurve h₂) (Set.mem_univ tstar)
  rw [cIIG_of_isFullSupport h12, show pStarIG (tripleProd P₁ P₂) h12 =
      tripleProd (igCurve P₁ tstar) (igCurve P₂ tstar) from igCurve_tripleProd h₁ h₂ tstar,
    klDivReal_tripleProd P₁ (igCurve P₁ tstar) P₂ (igCurve P₂ tstar)
      (fun x hx ↦ absurd hx (h₁.igCurve tstar x).ne')
      (fun y hy ↦ absurd hy (h₂.igCurve tstar y).ne')]; linarith

/-- Complementary information `CI_IG` is superadditive on the full-support locus. -/
theorem isTripleSuperadditiveOn_cIIG :
    IsTripleSuperadditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIIG) :=
  (isTripleSuperadditiveOn_iff _ _).2 fun _ _ h₁ h₂ ↦ cIIG_tripleProd_ge h₁ h₂

/-- Shared information `SI_IG` is superadditive on full-support independent products. -/
theorem sIIG_tripleProd_ge {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)}
    (h₁ : IsFullSupport P₁) (h₂ : IsFullSupport P₂) :
    sIIG P₁ + sIIG P₂ ≤ sIIG (tripleProd P₁ P₂) := by
  rw [sIIG_eq_coInfo_add_cIIG h₁, sIIG_eq_coInfo_add_cIIG h₂,
    sIIG_eq_coInfo_add_cIIG (h₁.tripleProd h₂), miSY_tripleProd, cmiSYZ_tripleProd]
  linarith [cIIG_tripleProd_ge h₁ h₂]

/-- Shared information `SI_IG` is superadditive on the full-support locus. -/
theorem isTripleSuperadditiveOn_sIIG :
    IsTripleSuperadditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIIG) :=
  (isTripleSuperadditiveOn_iff _ _).2 fun _ _ h₁ h₂ ↦ sIIG_tripleProd_ge h₁ h₂

/-- Unique information `UI_IG(S; Y \ Z)` is subadditive on the full-support locus. -/
theorem isTripleSubadditiveOn_uIYIG :
    IsTripleSubadditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYIG) :=
  (isTripleSubadditiveOn_iff _ _).2 fun P₁ P₂ h₁ h₂ ↦ by
    linarith [sIIG_tripleProd_ge h₁ h₂, miSY_tripleProd P₁ P₂,
      show sIIG P₁ = miSY P₁ - uIYIG P₁ from rfl,
      show sIIG P₂ = miSY P₂ - uIYIG P₂ from rfl,
      show sIIG (tripleProd P₁ P₂) = miSY (tripleProd P₁ P₂) - uIYIG (tripleProd P₁ P₂) from rfl]

/-- Unique information `UI_IG(S; Z \ Y)` is subadditive on the full-support locus. -/
theorem isTripleSubadditiveOn_uIZIG :
    IsTripleSubadditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZIG) :=
  (isTripleSubadditiveOn_iff _ _).2 fun P₁ P₂ h₁ h₂ ↦ by
    rw [← uIYIG_swapYZ, ← uIYIG_swapYZ, ← uIYIG_swapYZ, swapYZ_tripleProd]
    exact (isTripleSubadditiveOn_iff _ _).1 isTripleSubadditiveOn_uIYIG
      (swapYZ P₁) (swapYZ P₂) h₁.swapYZ h₂.swapYZ

private lemma markovSYZ_igWitness : markovSYZ igWitness.{u} = igWitness.{u} :=
  pmf_ext_prob fun ⟨s, y, z⟩ ↦ by
    rw [prob_markovSYZ, prob_margYZ_igWitness, prob_margSY_igWitness, prob_margY_igWitness,
      igWitness, prob_pmfOfReal]; dsimp only; split_ifs <;> norm_num

private lemma cIIG_igWitness : cIIG igWitness.{u} = 0 := by
  have hW := isFullSupport_igWitness.{u}
  have hc1 : igCurve igWitness.{u} 1 = igWitness.{u} :=
    (igCurve_one hW).trans markovSYZ_igWitness
  have hmin : IsMinOn (fun u : ℝ ↦ klDivReal igWitness.{u} (igCurve igWitness.{u} u))
      Set.univ 1 := fun u _ ↦ by
    dsimp only [Set.mem_ofPred_eq]; rw [hc1, klDivReal_self]
    exact klDivReal_nonneg_of_ac _ _ fun x hx ↦ absurd hx (hW.igCurve u x).ne'
  rw [cIIG_of_isFullSupport hW, pStarIG_eq_of_isMin hW hmin, hc1, klDivReal_self]

private lemma eq_one_of_igCurve_igWitness_eq {t : ℝ}
    (h : igCurve igWitness.{u} t = igWitness.{u}) : t = 1 := by
  have hW := isFullSupport_igWitness.{u}
  let xT : ULift.{u} Bool × ULift.{u} Bool × ULift.{u} Bool :=
    (ULift.up true, ULift.up true, ULift.up true)
  let xF : ULift.{u} Bool × ULift.{u} Bool × ULift.{u} Bool :=
    (ULift.up false, ULift.up true, ULift.up true)
  have hT : prob (igCurve igWitness.{u} t) xT = 3 / 16 := by
    rw [h, igWitness, prob_pmfOfReal]; norm_num [xT]
  have hF : prob (igCurve igWitness.{u} t) xF = 1 / 16 := by
    rw [h, igWitness, prob_pmfOfReal]; norm_num [xF]
  rw [prob_igCurve hW t xT] at hT; rw [prob_igCurve hW t xF] at hF
  have hn := (igNorm_pos hW t).ne'
  have hw_eq : igWeight igWitness.{u} t xT = 3 * igWeight igWitness.{u} t xF := by
    linarith [(div_eq_iff hn).1 hT, (div_eq_iff hn).1 hF]
  simp only [xT, xF, igWeight_apply, prob_margYZ_igWitness, prob_margSY_igWitness,
    prob_margY_igWitness, prob_margSZ_igWitness, prob_margZ_igWitness] at hw_eq
  have ha : (3 / 8 : ℝ) / (1 / 2) = 3 * (1 / 4) := by norm_num
  have hb : (1 / 8 : ℝ) / (1 / 2) = 1 / 4 := by norm_num
  have hc : (1 / 4 : ℝ) / (1 / 2) = 1 / 2 := by norm_num
  simp only [↓reduceIte, Bool.false_eq_true, ha, hb, hc] at hw_eq
  rw [Real.mul_rpow (by norm_num) (by norm_num)] at hw_eq
  have h3t : (3 : ℝ) ^ t = 3 := by
    nlinarith [mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4) t)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (1 - t))]
  have hlog := congrArg Real.log h3t; rw [Real.log_rpow (by norm_num)] at hlog
  exact mul_right_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne' (by linarith)

/-- Complementary information `CI_IG` is not additive on the full-support locus. -/
theorem not_isTripleAdditiveOn_cIIG :
    ¬ IsTripleAdditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIIG) := by
  rw [isTripleAdditiveOn_iff]; intro hadd
  let P₁ := igWitness.{u}; let P₂ := swapYZ igWitness.{u}
  have h₁ : IsFullSupport P₁ := isFullSupport_igWitness
  have h₂ : IsFullSupport P₂ := h₁.swapYZ
  have h12 : IsFullSupport (tripleProd P₁ P₂) := h₁.tripleProd h₂
  have hc0 : cIIG (tripleProd P₁ P₂) = 0 := by
    rw [hadd P₁ P₂ h₁ h₂, show cIIG P₂ = cIIG P₁ from cIIG_swapYZ P₁, cIIG_igWitness, add_zero]
  let tstar := Classical.choose (exists_isMin_klDivReal_igCurve h12)
  rw [cIIG_of_isFullSupport h12, show pStarIG (tripleProd P₁ P₂) h12 =
      tripleProd (igCurve P₁ tstar) (igCurve P₂ tstar) from igCurve_tripleProd h₁ h₂ tstar,
    klDivReal_tripleProd P₁ (igCurve P₁ tstar) P₂ (igCurve P₂ tstar)
      (fun x hx ↦ absurd hx (h₁.igCurve tstar x).ne')
      (fun y hy ↦ absurd hy (h₂.igCurve tstar y).ne')] at hc0
  have hnn₁ := klDivReal_nonneg_of_ac P₁ (igCurve P₁ tstar)
    fun x hx ↦ absurd hx (h₁.igCurve tstar x).ne'
  have hnn₂ := klDivReal_nonneg_of_ac P₂ (igCurve P₂ tstar)
    fun y hy ↦ absurd hy (h₂.igCurve tstar y).ne'
  have heq₁ : igCurve P₁ tstar = P₁ :=
    ((klDivReal_eq_zero_iff_of_ac P₁ (igCurve P₁ tstar)
      fun x hx ↦ absurd hx (h₁.igCurve tstar x).ne').1 (by linarith)).symm
  have heq₂ : igCurve P₂ tstar = P₂ :=
    ((klDivReal_eq_zero_iff_of_ac P₂ (igCurve P₂ tstar)
      fun y hy ↦ absurd hy (h₂.igCurve tstar y).ne').1 (by linarith)).symm
  have hswap_eq : igCurve P₁ (1 - tstar) = P₁ := by
    have hcurve : igCurve P₂ tstar = swapYZ (igCurve P₁ (1 - tstar)) := by
      dsimp [P₂]; simpa using igCurve_swapYZ h₁ (1 - tstar)
    rw [hcurve] at heq₂; simpa [P₂] using congrArg swapYZ heq₂
  linarith [eq_one_of_igCurve_igWitness_eq heq₁, eq_one_of_igCurve_igWitness_eq hswap_eq]

/-- Shared information `SI_IG` is not additive on the full-support locus. -/
theorem not_isTripleAdditiveOn_sIIG :
    ¬ IsTripleAdditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIIG) := by
  rw [isTripleAdditiveOn_iff]; intro hadd
  refine not_isTripleAdditiveOn_cIIG ((isTripleAdditiveOn_iff _ _).2 fun P₁ P₂ h₁ h₂ ↦ ?_)
  linarith [hadd P₁ P₂ h₁ h₂, sIIG_eq_coInfo_add_cIIG h₁, sIIG_eq_coInfo_add_cIIG h₂,
    sIIG_eq_coInfo_add_cIIG (h₁.tripleProd h₂), miSY_tripleProd P₁ P₂, cmiSYZ_tripleProd P₁ P₂]

/-- Unique information `UI_IG(S; Y \ Z)` is not additive on the full-support locus. -/
theorem not_isTripleAdditiveOn_uIYIG :
    ¬ IsTripleAdditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYIG) := by
  rw [isTripleAdditiveOn_iff]; intro hadd
  refine not_isTripleAdditiveOn_sIIG ((isTripleAdditiveOn_iff _ _).2 fun P₁ P₂ h₁ h₂ ↦ ?_)
  linarith [hadd P₁ P₂ h₁ h₂, miSY_tripleProd P₁ P₂,
    show sIIG P₁ = miSY P₁ - uIYIG P₁ from rfl,
    show sIIG P₂ = miSY P₂ - uIYIG P₂ from rfl,
    show sIIG (tripleProd P₁ P₂) = miSY (tripleProd P₁ P₂) - uIYIG (tripleProd P₁ P₂) from rfl]

/-- Unique information `UI_IG(S; Z \ Y)` is not additive on the full-support locus. -/
theorem not_isTripleAdditiveOn_uIZIG :
    ¬ IsTripleAdditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZIG) := by
  rw [isTripleAdditiveOn_iff]; intro hadd
  refine not_isTripleAdditiveOn_uIYIG ((isTripleAdditiveOn_iff _ _).2 fun P₁ P₂ h₁ h₂ ↦ ?_)
  have h := hadd (swapYZ P₁) (swapYZ P₂) h₁.swapYZ h₂.swapYZ
  rwa [← swapYZ_tripleProd, uIZIG_swapYZ, uIZIG_swapYZ, uIZIG_swapYZ] at h

/-- Complementary information `CI_IG` is additive on full-support i.i.d. pairs. -/
theorem isTripleIIDAdditiveOn_cIIG :
    IsTripleIIDAdditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIIG) :=
  (isTripleIIDAdditiveOn_iff _ _).2 fun P hP ↦ by
    refine le_antisymm ?_ (by linarith [cIIG_tripleProd_ge hP hP])
    have hPP : IsFullSupport (tripleProd P P) := hP.tripleProd hP
    let t₁ := Classical.choose (exists_isMin_klDivReal_igCurve hP)
    have hle : klDivReal (tripleProd P P) (pStarIG (tripleProd P P) hPP) ≤
        klDivReal (tripleProd P P) (igCurve (tripleProd P P) t₁) :=
      Classical.choose_spec (exists_isMin_klDivReal_igCurve hPP) (Set.mem_univ t₁)
    rw [igCurve_tripleProd hP hP t₁,
      klDivReal_tripleProd P (igCurve P t₁) P (igCurve P t₁)
        (fun x hx ↦ absurd hx (hP.igCurve t₁ x).ne')
        (fun x hx ↦ absurd hx (hP.igCurve t₁ x).ne')] at hle
    rw [cIIG_of_isFullSupport hPP, cIIG_of_isFullSupport hP]
    change klDivReal (tripleProd P P) (pStarIG (tripleProd P P) hPP) ≤
      2 * klDivReal P (igCurve P t₁)
    linarith

/-- Shared information `SI_IG` is additive on full-support i.i.d. pairs. -/
theorem isTripleIIDAdditiveOn_sIIG :
    IsTripleIIDAdditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIIG) :=
  (isTripleIIDAdditiveOn_iff _ _).2 fun P hP ↦ by
    rw [sIIG_eq_coInfo_add_cIIG (hP.tripleProd hP), sIIG_eq_coInfo_add_cIIG hP,
      miSY_tripleProd, cmiSYZ_tripleProd,
      (isTripleIIDAdditiveOn_iff _ _).1 isTripleIIDAdditiveOn_cIIG P hP]; ring

/-- Unique information `UI_IG(S; Y \ Z)` is additive on full-support i.i.d. pairs. -/
theorem isTripleIIDAdditiveOn_uIYIG :
    IsTripleIIDAdditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYIG) :=
  (isTripleIIDAdditiveOn_iff _ _).2 fun P hP ↦ by
    linarith [(isTripleIIDAdditiveOn_iff _ _).1 isTripleIIDAdditiveOn_sIIG P hP,
      miSY_tripleProd P P, show sIIG P = miSY P - uIYIG P from rfl,
      show sIIG (tripleProd P P) = miSY (tripleProd P P) - uIYIG (tripleProd P P) from rfl]

/-- Unique information `UI_IG(S; Z \ Y)` is additive on full-support i.i.d. pairs. -/
theorem isTripleIIDAdditiveOn_uIZIG :
    IsTripleIIDAdditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZIG) :=
  (isTripleIIDAdditiveOn_iff _ _).2 fun P hP ↦ by
    rw [← uIYIG_swapYZ, ← uIYIG_swapYZ, swapYZ_tripleProd]
    exact (isTripleIIDAdditiveOn_iff _ _).1 isTripleIIDAdditiveOn_uIYIG (swapYZ P) hP.swapYZ

end IGSuperadditivity

end Papers.arxiv_2204_10982
