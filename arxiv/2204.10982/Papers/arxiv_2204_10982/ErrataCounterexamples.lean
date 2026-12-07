module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v2), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.Additivity
public import Papers.arxiv_2204_10982.BrojaAndDep
public import Papers.arxiv_2204_10982.CommonInfoMeasures
public import Papers.arxiv_2204_10982.CommonInfoStar

import Papers.arxiv_2204_10982.DepContinuity

/-!
# Concrete Counterexamples for the Additivity Errata in `arXiv:2204.10982v2`

Constructs explicit non-degenerate finite-alphabet counterexamples establishing three mathematical
discrepancies in Section 4 of `arXiv:2204.10982v2`:

1. **UI-construction additivity**: Without the crossing
   hypothesis of , a non-zero subadditive `δ` satisfying
   `0 ≤ δ(S; Y \ Z) ≤ min(I(S; Y), I(S; Y | Z))` can yield strictly additive `UI_δ`, `SI_δ`, and
   `CI_δ` (`exists_subadditive_delta_uiConstr_additive`,
   `exists_inconsistent_subadditive_delta_uiConstr_additive`).
2. **Direction of `SI_dep` vs `UI_dep`**: Because `UI_dep` takes a
   pointwise minimum of two additive functionals, `UI_dep` is superadditive (and neither
   subadditive nor additive), whereas `SI_dep = I(S; Y) - UI_dep` is subadditive and fails both
   superadditivity and additivity (`sIDep_tripleProd_lt_add_witness`,
   `not_isTripleSuperadditive_sIDep`, `not_isTripleSuperadditiveOn_isFullSupport_sIDep`).
3. **Deterministic pushforward gap in the `I_*` subadditivity proof**: Constructs a
non-degenerate distribution
   `P : PMF (Bool × Fin 3 × Bool)` with full-support marginals for which
   `SI_∩^GH(P) = 0 < SI_∩^*(P)` and every deterministic map `(f_S, f_Y, f_Z)` preserving the
   `(S, Y)` and `(S, Z)` marginals pushes `P` to `P` itself (`sICapGH_lt_sICapStar_witness`,
   `not_exists_deterministic_gh_reduction`).

All proofs use standard Lean axioms only.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

universe u

section Helpers

private lemma mutualInfo_eq_zero_iff_eq_prod {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) : mutualInfo p = 0 ↔ p = (p.map Prod.fst).prod (p.map Prod.snd) := by
  have hkl : mutualInfo p = klDivReal p ((p.map Prod.fst).prod (p.map Prod.snd)) := by
    rw [mutualInfo_eq_klDiv_prod, klDivReal_def]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [prob_prod_apply]
  rw [hkl]
  refine klDivReal_eq_zero_iff_of_ac p ((p.map Prod.fst).prod (p.map Prod.snd)) fun ⟨a, b⟩ h0 ↦ ?_
  rw [prob_prod, mul_eq_zero] at h0
  exact h0.elim (fun ha ↦ prob_eq_zero_of_map_fst_eq_zero ha b)
    (fun hb ↦ prob_eq_zero_of_map_snd_eq_zero hb a)

private lemma mutualInfo_pos_of_ne_prod {α β : Type*} [Fintype α] [Fintype β]
    {p : PMF (α × β)} (hne : p ≠ (p.map Prod.fst).prod (p.map Prod.snd)) : 0 < mutualInfo p :=
  lt_of_le_of_ne (mutualInfo_nonneg p) fun h0 ↦
    hne ((mutualInfo_eq_zero_iff_eq_prod p).1 h0.symm)

private lemma prob_le_prob_map {α β : Type*} [Finite α] (p : PMF α) (f : α → β) (a : α) :
    prob p a ≤ prob (p.map f) (f a) := by
  classical
  let _ := Fintype.ofFinite α
  rw [prob_map]
  simpa using Finset.single_le_sum (f := fun a' ↦ if f a = f a' then prob p a' else 0)
    (fun a' _ ↦ by split_ifs <;> [exact prob_nonneg p a'; exact le_rfl]) (Finset.mem_univ a)

private def tripleEquiv {S S' Y Y' Z Z' : Type*} (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    S × Y × Z ≃ S' × Y' × Z' :=
  Equiv.prodCongr eS (Equiv.prodCongr eY eZ)

private lemma map_tripleEquiv_symm {S S' Y Y' Z Z' : Type*}
    (P : PMF (S × Y × Z)) (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    (P.map (tripleEquiv eS eY eZ)).map (tripleEquiv eS.symm eY.symm eZ.symm) = P := by
  rw [PMF.map_comp]
  have hid : (tripleEquiv eS.symm eY.symm eZ.symm : _ → _) ∘ tripleEquiv eS eY eZ = id := by
    ext ⟨s, y, z⟩ <;> simp [tripleEquiv]
  rw [hid, PMF.map_id]

private lemma margSY_map_tripleEquiv {S S' Y Y' Z Z' : Type*}
    (P : PMF (S × Y × Z)) (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    margSY (P.map (tripleEquiv eS eY eZ)) = (margSY P).map (Equiv.prodCongr eS eY) := by
  rw [margSY_def, margSY_def, PMF.map_comp, PMF.map_comp]; rfl

private lemma margSZ_map_tripleEquiv {S S' Y Y' Z Z' : Type*}
    (P : PMF (S × Y × Z)) (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    margSZ (P.map (tripleEquiv eS eY eZ)) = (margSZ P).map (Equiv.prodCongr eS eZ) := by
  rw [margSZ_def, margSZ_def, PMF.map_comp, PMF.map_comp]; rfl

private lemma margYZ_map_tripleEquiv {S S' Y Y' Z Z' : Type*}
    (P : PMF (S × Y × Z)) (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    margYZ (P.map (tripleEquiv eS eY eZ)) = (margYZ P).map (Equiv.prodCongr eY eZ) := by
  rw [margYZ_def, margYZ_def, PMF.map_comp, PMF.map_comp]; rfl

private lemma entropy_map_equiv' {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (e : α ≃ β) :
    entropy (p.map e) = entropy p := by
  rw [entropy_def, entropy_def]
  exact (Fintype.sum_bijective e e.bijective _ _ fun a ↦ by
    rw [prob_map_injective p e.injective a]).symm

private lemma condEntropy_map_prodCongr {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    (p : PMF (α × β)) (e₁ : α ≃ α') (e₂ : β ≃ β') :
    condEntropy (p.map (Equiv.prodCongr e₁ e₂)) = condEntropy p := by
  have hs : (p.map (Equiv.prodCongr e₁ e₂)).map Prod.snd = (p.map Prod.snd).map e₂ := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [condEntropy_eq_joint_sub, condEntropy_eq_joint_sub, hs, entropy_map_equiv',
    entropy_map_equiv']

private lemma cmiSYZ_map_tripleEquiv {S S' Y Y' Z Z' : Type*}
    [Fintype S] [Fintype S'] [Fintype Y] [Fintype Y'] [Fintype Z] [Fintype Z']
    (P : PMF (S × Y × Z)) (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    cmiSYZ (P.map (tripleEquiv eS eY eZ)) = cmiSYZ P := by
  rw [cmiSYZ_def, cmiSYZ_def, condMutualInfo_def, condMutualInfo_def]
  have h1 : (P.map (tripleEquiv eS eY eZ)).map (fun x ↦ (x.1, x.2.2)) =
      (P.map fun x ↦ (x.1, x.2.2)).map (Equiv.prodCongr eS eZ) := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have h2 : (P.map (tripleEquiv eS eY eZ)).map (fun x ↦ (x.2.1, x.2.2)) =
      (P.map fun x ↦ (x.2.1, x.2.2)).map (Equiv.prodCongr eY eZ) := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have h3 : (P.map (tripleEquiv eS eY eZ)).map (fun x ↦ ((x.1, x.2.1), x.2.2)) =
      (P.map fun x ↦ ((x.1, x.2.1), x.2.2)).map
        (Equiv.prodCongr (Equiv.prodCongr eS eY) eZ) := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [h1, h2, h3, condEntropy_map_prodCongr, condEntropy_map_prodCongr, condEntropy_map_prodCongr]

private lemma miSY_map_tripleEquiv {S S' Y Y' Z Z' : Type*}
    [Fintype S] [Fintype S'] [Fintype Y] [Fintype Y']
    (P : PMF (S × Y × Z)) (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    miSY (P.map (tripleEquiv eS eY eZ)) = miSY P := by
  have hf : ((margSY P).map (Equiv.prodCongr eS eY)).map Prod.fst =
      ((margSY P).map Prod.fst).map eS := by rw [PMF.map_comp, PMF.map_comp]; rfl
  have hs : ((margSY P).map (Equiv.prodCongr eS eY)).map Prod.snd =
      ((margSY P).map Prod.snd).map eY := by rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [miSY_def, miSY_def, margSY_map_tripleEquiv, mutualInfo_def, mutualInfo_def, hf, hs,
    entropy_map_equiv', entropy_map_equiv', entropy_map_equiv']

private lemma mem_deltaSet_map_tripleEquiv {S S' Y Y' Z Z' : Type*}
    {P Q : PMF (S × Y × Z)} (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') (hQ : Q ∈ deltaSet P) :
    Q.map (tripleEquiv eS eY eZ) ∈ deltaSet (P.map (tripleEquiv eS eY eZ)) :=
  ⟨by rw [margSY_map_tripleEquiv, margSY_map_tripleEquiv, hQ.1],
   by rw [margSZ_map_tripleEquiv, margSZ_map_tripleEquiv, hQ.2]⟩

private lemma mem_delta2Set_map_tripleEquiv {S S' Y Y' Z Z' : Type*}
    {P Q : PMF (S × Y × Z)} (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') (hQ : Q ∈ delta2Set P) :
    Q.map (tripleEquiv eS eY eZ) ∈ delta2Set (P.map (tripleEquiv eS eY eZ)) :=
  ⟨(mem_deltaSet_map_tripleEquiv eS eY eZ (delta2Set_subset_deltaSet hQ)).1,
   (mem_deltaSet_map_tripleEquiv eS eY eZ (delta2Set_subset_deltaSet hQ)).2,
   by rw [margYZ_map_tripleEquiv, margYZ_map_tripleEquiv, hQ.2.2]⟩

private lemma uIYBROJA_map_tripleEquiv_le {S S' Y Y' Z Z' : Type*}
    [Fintype S] [Fintype S'] [Fintype Y] [Fintype Y'] [Fintype Z] [Fintype Z']
    (P : PMF (S × Y × Z)) (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    uIYBROJA (P.map (tripleEquiv eS eY eZ)) ≤ uIYBROJA P := by
  obtain ⟨Q, hQm, hQeq⟩ := exists_isMin_uIYBROJA P
  rw [← hQeq, ← cmiSYZ_map_tripleEquiv Q eS eY eZ]
  exact uIYBROJA_le_cmiSYZ_of_mem (mem_deltaSet_map_tripleEquiv eS eY eZ hQm)

private lemma uIYBROJA_map_tripleEquiv {S S' Y Y' Z Z' : Type*}
    [Fintype S] [Fintype S'] [Fintype Y] [Fintype Y'] [Fintype Z] [Fintype Z']
    (P : PMF (S × Y × Z)) (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    uIYBROJA (P.map (tripleEquiv eS eY eZ)) = uIYBROJA P := by
  refine le_antisymm (uIYBROJA_map_tripleEquiv_le P eS eY eZ) ?_
  have h := uIYBROJA_map_tripleEquiv_le (P.map (tripleEquiv eS eY eZ)) eS.symm eY.symm eZ.symm
  rwa [map_tripleEquiv_symm] at h

private lemma condIndepTriple_map_tripleEquiv {S S' Y Y' Z Z' : Type*}
    [Fintype S] [Fintype S'] [Fintype Y] [Fintype Y'] [Fintype Z] [Fintype Z']
    (P : PMF (S × Y × Z)) (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    condIndepTriple (P.map (tripleEquiv eS eY eZ)) =
      (condIndepTriple P).map (tripleEquiv eS eY eZ) := by
  refine pmf_ext_prob fun ⟨s', y', z'⟩ ↦ ?_
  obtain ⟨s, rfl⟩ := eS.surjective s'
  obtain ⟨y, rfl⟩ := eY.surjective y'
  obtain ⟨z, rfl⟩ := eZ.surjective z'
  have hmS : margS (P.map (tripleEquiv eS eY eZ)) = (margS P).map eS := by
    rw [margS_def, margS_def, PMF.map_comp, PMF.map_comp]; rfl
  have h1 : prob (margSY (P.map (tripleEquiv eS eY eZ))) (eS s, eY y) =
      prob (margSY P) (s, y) := by
    rw [margSY_map_tripleEquiv]
    exact prob_map_injective (margSY P) (Equiv.prodCongr eS eY).injective (s, y)
  have h2 : prob (margSZ (P.map (tripleEquiv eS eY eZ))) (eS s, eZ z) =
      prob (margSZ P) (s, z) := by
    rw [margSZ_map_tripleEquiv]
    exact prob_map_injective (margSZ P) (Equiv.prodCongr eS eZ).injective (s, z)
  rw [prob_condIndepTriple, h1, h2, hmS, prob_map_injective (margS P) eS.injective s,
    ← prob_condIndepTriple, show (eS s, eY y, eZ z) = tripleEquiv eS eY eZ (s, y, z) from rfl,
    prob_map_injective _ (tripleEquiv eS eY eZ).injective]

private lemma pDelta_map_tripleEquiv {S S' Y Y' Z Z' : Type*}
    [Fintype S] [Fintype S'] [Fintype Y] [Fintype Y'] [Fintype Z] [Fintype Z']
    (P : PMF (S × Y × Z)) (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    pDelta (P.map (tripleEquiv eS eY eZ)) = (pDelta P).map (tripleEquiv eS eY eZ) := by
  refine pDelta_eq_of_isMax (mem_delta2Set_map_tripleEquiv eS eY eZ (pDelta_mem_delta2Set P))
    fun R hR ↦ ?_
  have hR' : R.map (tripleEquiv eS.symm eY.symm eZ.symm) ∈ delta2Set P := by
    have hm := mem_delta2Set_map_tripleEquiv eS.symm eY.symm eZ.symm hR
    rwa [map_tripleEquiv_symm] at hm
  rw [entropy_map_equiv', ← entropy_map_equiv' R (tripleEquiv eS.symm eY.symm eZ.symm)]
  exact entropy_le_entropy_pDelta hR'

private lemma uIYDep_map_tripleEquiv {S S' Y Y' Z Z' : Type*}
    [Fintype S] [Fintype S'] [Fintype Y] [Fintype Y'] [Fintype Z] [Fintype Z']
    (P : PMF (S × Y × Z)) (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    uIYDep (P.map (tripleEquiv eS eY eZ)) = uIYDep P := by
  rw [uIYDep_def, uIYDep_def, condIndepTriple_map_tripleEquiv, pDelta_map_tripleEquiv,
    cmiSYZ_map_tripleEquiv, cmiSYZ_map_tripleEquiv]

private lemma sIDep_map_tripleEquiv {S S' Y Y' Z Z' : Type*}
    [Fintype S] [Fintype S'] [Fintype Y] [Fintype Y'] [Fintype Z] [Fintype Z']
    (P : PMF (S × Y × Z)) (eS : S ≃ S') (eY : Y ≃ Y') (eZ : Z ≃ Z') :
    sIDep (P.map (tripleEquiv eS eY eZ)) = sIDep P := by
  rw [sIDep_def, sIDep_def, miSY_map_tripleEquiv, uIYDep_map_tripleEquiv]

private lemma tripleProd_map_tripleEquiv {S₁ S₁' Y₁ Y₁' Z₁ Z₁' S₂ S₂' Y₂ Y₂' Z₂ Z₂' : Type*}
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂))
    (eS₁ : S₁ ≃ S₁') (eY₁ : Y₁ ≃ Y₁') (eZ₁ : Z₁ ≃ Z₁')
    (eS₂ : S₂ ≃ S₂') (eY₂ : Y₂ ≃ Y₂') (eZ₂ : Z₂ ≃ Z₂') :
    tripleProd (P₁.map (tripleEquiv eS₁ eY₁ eZ₁)) (P₂.map (tripleEquiv eS₂ eY₂ eZ₂)) =
      (tripleProd P₁ P₂).map (tripleEquiv (Equiv.prodCongr eS₁ eS₂)
        (Equiv.prodCongr eY₁ eY₂) (Equiv.prodCongr eZ₁ eZ₂)) := by
  rw [tripleProd_def, tripleProd_def, ← prod_map_prod, PMF.map_comp, PMF.map_comp]; rfl

end Helpers

section UIConstructionCounterexample

/-- Pointwise upper bound `UI_BROJA(S; Y \ Z) ≤ min(I(S; Y), I(S; Y | Z))`. -/
lemma uIYBROJA_le_min_miSY_cmiSYZ {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : uIYBROJA P ≤ min (miSY P) (cmiSYZ P) := by
  refine le_min ?_ (uIYBROJA_le_cmiSYZ P)
  have h := sIBROJA_nonneg P; rw [sIBROJA_def] at h; linarith

/-- Pointwise upper bound `UI_BROJA(S; Z \ Y) ≤ min(I(S; Z), I(S; Z | Y))`. -/
lemma uIZBROJA_le_min_miSZ_cmiSZY {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : uIZBROJA P ≤ min (miSZ P) (cmiSZY P) := by
  simpa using uIYBROJA_le_min_miSY_cmiSYZ (swapYZ P)

/-- Applying the UI construction to `(uIYBROJA, uIZBROJA)` recovers `uIYBROJA`. -/
@[simp] lemma uiConstrY_broja_eq {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : uiConstrY uIYBROJA uIZBROJA P = uIYBROJA P := by
  rw [uiConstrY_def]; exact max_eq_left (by linarith [isConsistentUI_broja P])

/-- Applying the UI construction to `(uIYBROJA, uIZBROJA)` recovers `uIZBROJA`. -/
@[simp] lemma uiConstrZ_broja_eq {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : uiConstrZ uIYBROJA uIZBROJA P = uIZBROJA P := by
  rw [uiConstrZ_def]; exact max_eq_left (by linarith [isConsistentUI_broja P])

/-- Applying the UI construction to `(uIYBROJA, uIZBROJA)` recovers `sIBROJA`. -/
@[simp] lemma sIConstr_broja_eq {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : sIConstr uIYBROJA uIZBROJA P = sIBROJA P := by
  rw [sIConstr_eq_miSY_sub_uiConstrY, uiConstrY_broja_eq, sIBROJA_def]

/-- Applying the UI construction to `(uIYBROJA, uIZBROJA)` recovers `cIBROJA`. -/
@[simp] lemma cIConstr_broja_eq {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : cIConstr uIYBROJA uIZBROJA P = cIBROJA P := by
  rw [cIConstr_eq_cmiSYZ_sub_uiConstrY, uiConstrY_broja_eq, cIBROJA_def]

private def brojaPosWeight : Bool × Bool × Bool → ℝ
  | (s, y, _) => if s = y then 3 / 16 else 1 / 16

private def brojaPosPMF : PMF (Bool × Bool × Bool) :=
  pmfOfReal brojaPosWeight
    (fun ⟨s, y, _⟩ ↦ by dsimp [brojaPosWeight]; split_ifs <;> norm_num)
    (by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool,
          brojaPosWeight]; norm_num)

/-- There exists a full-support binary triple distribution on which `uIYBROJA` is strictly
positive. -/
theorem exists_fullSupport_uIYBROJA_pos :
    ∃ P : PMF (Bool × Bool × Bool), IsFullSupport P ∧ 0 < uIYBROJA P := by
  refine ⟨brojaPosPMF, fun ⟨s, y, _⟩ ↦ ?_, ?_⟩
  · rw [brojaPosPMF, prob_pmfOfReal]; dsimp [brojaPosWeight]; split_ifs <;> norm_num
  · have hmiSZ : miSZ brojaPosPMF = 0 := by
      rw [miSZ_def]
      refine (mutualInfo_eq_zero_iff_eq_prod (margSZ brojaPosPMF)).2
        (pmf_ext_prob fun ⟨s, z⟩ ↦ ?_)
      rw [prob_prod, margSZ_fst, margSZ_snd, prob_margSZ, prob_margS, prob_margZ]
      cases s <;> cases z <;> simp [brojaPosPMF, brojaPosWeight] <;> norm_num
    have hsI0 : sIBROJA brojaPosPMF = 0 := by
      have hle := sI_le_sIMMI_of_isNonnegBivariatePID
        (isNonnegBivariatePID_broja Bool Bool Bool) brojaPosPMF
      rw [sIMMI_def, hmiSZ, min_eq_right (miSY_nonneg brojaPosPMF)] at hle
      exact le_antisymm hle (sIBROJA_nonneg brojaPosPMF)
    rw [show uIYBROJA brojaPosPMF = miSY brojaPosPMF by linarith [sIBROJA_def brojaPosPMF],
      miSY_def]
    refine mutualInfo_pos_of_ne_prod fun heq ↦ ?_
    have hval := congrArg (fun q ↦ prob q (true, true)) heq
    rw [prob_prod, margSY_fst, margSY_snd, prob_margSY, prob_margS, prob_margY] at hval
    simp [brojaPosPMF, brojaPosWeight] at hval; norm_num at hval

/-- Counterexample to the unconditioned non-additivity claim for the UI construction: there exists
a symmetric, nonnegative, non-trivial subadditive pair `(δ_Y, δ_Z)` satisfying
`δ_Y ≤ min(I(S; Y), I(S; Y | Z))` and `δ_Z ≤ min(I(S; Z), I(S; Z | Y))` whose induced
`UI_δ(S; Y \ Z)`, `UI_δ(S; Z \ Y)`, `SI_δ`, and `CI_δ` are all strictly additive. -/
theorem exists_subadditive_delta_uiConstr_additive :
    ∃ (δY δZ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ),
      (∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
        δZ P = δY (swapYZ P) ∧ 0 ≤ δY P ∧ δY P ≤ min (miSY P) (cmiSYZ P) ∧
        0 ≤ δZ P ∧ δZ P ≤ min (miSZ P) (cmiSZY P)) ∧
      (∃ P : PMF (ULift.{u} Bool × ULift.{u} Bool × ULift.{u} Bool),
        IsFullSupport P ∧ 0 < δY P) ∧
      IsTripleSubadditive.{u} δY ∧ IsTripleSubadditive.{u} δZ ∧
      IsTripleAdditive.{u}
        (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uiConstrY δY δZ) ∧
      IsTripleAdditive.{u}
        (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uiConstrZ δY δZ) ∧
      IsTripleAdditive.{u}
        (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIConstr δY δZ) ∧
      IsTripleAdditive.{u}
        (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIConstr δY δZ) := by
  refine ⟨fun P ↦ uIYBROJA P, fun P ↦ uIZBROJA P,
    fun P ↦ ⟨rfl, uIYBROJA_nonneg P, uIYBROJA_le_min_miSY_cmiSYZ P,
      uIZBROJA_nonneg P, uIZBROJA_le_min_miSZ_cmiSZY P⟩,
    ?_, isTripleAdditive_uIYBROJA.isTripleSubadditive,
    isTripleAdditive_uIZBROJA.isTripleSubadditive, ?_, ?_, ?_, ?_⟩
  · obtain ⟨P₀, hfs, hpos⟩ := exists_fullSupport_uIYBROJA_pos
    let eB : Bool ≃ ULift.{u} Bool := Equiv.ulift.symm
    refine ⟨P₀.map (tripleEquiv eB eB eB), fun ⟨⟨s⟩, ⟨y⟩, ⟨z⟩⟩ ↦ ?_, ?_⟩
    · rw [show (ULift.up s, ULift.up y, ULift.up z) = tripleEquiv eB eB eB (s, y, z) from rfl,
        prob_map_injective P₀ (tripleEquiv eB eB eB).injective]
      exact hfs (s, y, z)
    · dsimp only; rwa [uIYBROJA_map_tripleEquiv]
  · rw [isTripleAdditive_iff]; intros; simp [uIYBROJA_tripleProd]
  · rw [isTripleAdditive_iff]; intros; simp [uIZBROJA_tripleProd]
  · rw [isTripleAdditive_iff]; intros; simp [sIBROJA_tripleProd]
  · rw [isTripleAdditive_iff]; intros; simp [cIBROJA_tripleProd]

/-- Asymmetric variant: even when `(δ_Y, δ_Z) = (uIYBROJA, 0)` violates unique-information
consistency on full-support binary distributions, the UI construction still produces strictly
additive `UI_δ`, `SI_δ`, and `CI_δ`. -/
theorem exists_inconsistent_subadditive_delta_uiConstr_additive :
    ∃ (δY δZ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ),
      (∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
        0 ≤ δY P ∧ δY P ≤ min (miSY P) (cmiSYZ P) ∧
        0 ≤ δZ P ∧ δZ P ≤ min (miSZ P) (cmiSZY P)) ∧
      (∃ P : PMF (ULift.{u} Bool × ULift.{u} Bool × ULift.{u} Bool),
        IsFullSupport P ∧ miSY P + δZ P ≠ miSZ P + δY P) ∧
      IsTripleSubadditive.{u} δY ∧ IsTripleSubadditive.{u} δZ ∧
      IsTripleAdditive.{u}
        (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uiConstrY δY δZ) ∧
      IsTripleAdditive.{u}
        (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uiConstrZ δY δZ) ∧
      IsTripleAdditive.{u}
        (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIConstr δY δZ) ∧
      IsTripleAdditive.{u}
        (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIConstr δY δZ) := by
  have hz_sub : IsTripleSubadditive.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] (_ : PMF (S × Y × Z)) ↦ (0 : ℝ)) := by
    rw [isTripleSubadditive_iff]; intros; norm_num
  have huY : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
      uiConstrY uIYBROJA (fun _ ↦ 0) P = uIYBROJA P := fun P ↦ by
    rw [uiConstrY_def]
    exact max_eq_left (by linarith [isConsistentUI_broja P, uIZBROJA_nonneg P])
  have huZ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
      uiConstrZ uIYBROJA (fun _ ↦ 0) P = uIZBROJA P := fun P ↦ by
    rw [uiConstrZ_def,
      show uIYBROJA P + miSZ P - miSY P = uIZBROJA P by linarith [isConsistentUI_broja P]]
    exact max_eq_right (uIZBROJA_nonneg P)
  refine ⟨fun P ↦ uIYBROJA P, fun _ ↦ 0,
    fun P ↦ ⟨uIYBROJA_nonneg P, uIYBROJA_le_min_miSY_cmiSYZ P,
      le_rfl, le_min (miSZ_nonneg P) (cmiSZY_nonneg P)⟩,
    ?_, isTripleAdditive_uIYBROJA.isTripleSubadditive, hz_sub, ?_, ?_, ?_, ?_⟩
  · obtain ⟨P₀, hfs, hpos⟩ := exists_fullSupport_uIYBROJA_pos
    let eB : Bool ≃ ULift.{u} Bool := Equiv.ulift.symm
    let Q := (swapYZ P₀).map (tripleEquiv eB eB eB)
    refine ⟨Q, fun ⟨⟨s⟩, ⟨y⟩, ⟨z⟩⟩ ↦ ?_, ?_⟩
    · rw [show (ULift.up s, ULift.up y, ULift.up z) = tripleEquiv eB eB eB (s, y, z) from rfl,
        prob_map_injective _ (tripleEquiv eB eB eB).injective, prob_swapYZ]
      exact hfs (s, z, y)
    · dsimp only
      have hsw : swapYZ Q = P₀.map (tripleEquiv eB eB eB) := by
        dsimp only [Q]; rw [swapYZ_def, swapYZ_def, PMF.map_comp, PMF.map_comp]; congr 1
      have huZQ : uIZBROJA Q = uIYBROJA P₀ := by
        rw [uIZBROJA_def, hsw, uIYBROJA_map_tripleEquiv]
      linarith [isConsistentUI_broja Q]
  · rw [isTripleAdditive_iff]; intros; simp [huY, uIYBROJA_tripleProd]
  · rw [isTripleAdditive_iff]; intros; simp [huZ, uIZBROJA_tripleProd]
  · have hsI : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
        sIConstr uIYBROJA (fun _ ↦ 0) P = sIBROJA P := fun P ↦ by
      rw [sIConstr_eq_miSY_sub_uiConstrY, huY, sIBROJA_def]
    rw [isTripleAdditive_iff]; intros; simp [hsI, sIBROJA_tripleProd]
  · have hcI : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
        cIConstr uIYBROJA (fun _ ↦ 0) P = cIBROJA P := fun P ↦ by
      rw [cIConstr_eq_cmiSYZ_sub_uiConstrY, huY, cIBROJA_def]
    rw [isTripleAdditive_iff]; intros; simp [hcI, cIBROJA_tripleProd]

end UIConstructionCounterexample

section DepSuperadditivityCounterexample

private lemma condIndepTriple_tripleProd_eq {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    condIndepTriple (tripleProd P₁ P₂) =
      tripleProd (condIndepTriple P₁) (condIndepTriple P₂) := by
  refine pmf_ext_prob fun ⟨⟨s₁, s₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩ ↦ ?_
  rw [prob_condIndepTriple, prob_tripleProd, prob_condIndepTriple, prob_condIndepTriple,
    margSY_tripleProd, margSZ_tripleProd, margS_tripleProd, prob_pairProd, prob_pairProd,
    prob_prod, div_mul_div_comm, mul_mul_mul_comm]

private lemma pDelta_tripleProd_eq {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    pDelta (tripleProd P₁ P₂) = tripleProd (pDelta P₁) (pDelta P₂) := by
  have hmem : tripleProd (pDelta P₁) (pDelta P₂) ∈ delta2Set (tripleProd P₁ P₂) :=
    ⟨(tripleProd_mem_deltaSet (pDelta_mem_deltaSet P₁) (pDelta_mem_deltaSet P₂)).1,
     (tripleProd_mem_deltaSet (pDelta_mem_deltaSet P₁) (pDelta_mem_deltaSet P₂)).2, by
      rw [margYZ_tripleProd, margYZ_tripleProd, (pDelta_mem_delta2Set P₁).2.2,
        (pDelta_mem_delta2Set P₂).2.2]⟩
  refine pDelta_eq_of_isMax hmem fun R hR ↦ ?_
  have hR₁ : tripleProjFst R ∈ delta2Set P₁ :=
    ⟨(tripleProjFst_mem_deltaSet (delta2Set_subset_deltaSet hR)).1,
     (tripleProjFst_mem_deltaSet (delta2Set_subset_deltaSet hR)).2, by
      rw [margYZ_tripleProjFst, hR.2.2, margYZ_tripleProd, pairProd_def, PMF.map_comp]
      exact prod_map_fst (margYZ P₁) (margYZ P₂)⟩
  have hR₂ : tripleProjSnd R ∈ delta2Set P₂ :=
    ⟨(tripleProjSnd_mem_deltaSet (delta2Set_subset_deltaSet hR)).1,
     (tripleProjSnd_mem_deltaSet (delta2Set_subset_deltaSet hR)).2, by
      rw [margYZ_tripleProjSnd, hR.2.2, margYZ_tripleProd, pairProd_def, PMF.map_comp]
      exact prod_map_snd (margYZ P₁) (margYZ P₂)⟩
  let e : (S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂) ≃ (S₁ × Y₁ × Z₁) × (S₂ × Y₂ × Z₂) :=
    ⟨fun x ↦ ((x.1.1, x.2.1.1, x.2.2.1), (x.1.2, x.2.1.2, x.2.2.2)),
     fun y ↦ ((y.1.1, y.2.1), (y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)),
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmi : 0 ≤ mutualInfo (R.map e) := mutualInfo_nonneg (R.map e)
  rw [mutualInfo_def, entropy_map_equiv' R e,
    show (R.map e).map Prod.fst = tripleProjFst R by rw [tripleProjFst_def, PMF.map_comp]; rfl,
    show (R.map e).map Prod.snd = tripleProjSnd R by rw [tripleProjSnd_def, PMF.map_comp]; rfl]
    at hmi
  rw [entropy_tripleProd]
  linarith [entropy_le_entropy_pDelta hR₁, entropy_le_entropy_pDelta hR₂]

private def depCrossWeight₁ : Bool × Bool × Bool → ℝ
  | (false, false, false) => 3 / 8 | (false, true, true) => 1 / 8
  | (true, false, false) => 1 / 8 | (true, true, true) => 3 / 8
  | _ => 0

private def depCrossPMF₁ : PMF (Bool × Bool × Bool) :=
  pmfOfReal depCrossWeight₁
    (fun ⟨s, y, z⟩ ↦ by cases s <;> cases y <;> cases z <;> norm_num [depCrossWeight₁])
    (by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool,
          depCrossWeight₁]; norm_num)

private def depCrossWeight₂ : Bool × Bool × Bool → ℝ
  | (false, false, true) => 1 / 4 | (false, true, true) => 1 / 4
  | (true, false, false) => 1 / 4 | (true, true, false) => 1 / 8
  | (true, true, true) => 1 / 8 | _ => 0

private def depCrossPMF₂ : PMF (Bool × Bool × Bool) :=
  pmfOfReal depCrossWeight₂
    (fun ⟨s, y, z⟩ ↦ by cases s <;> cases y <;> cases z <;> norm_num [depCrossWeight₂])
    (by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool,
          depCrossWeight₂]; norm_num)

private lemma eq_depCrossPMF₁_of_mem_delta2Set {Q : PMF (Bool × Bool × Bool)}
    (hQ : Q ∈ delta2Set depCrossPMF₁) : Q = depCrossPMF₁ := by
  have hyzFT : prob (margYZ Q) (false, true) = 0 := by
    rw [hQ.2.2, prob_margYZ]; simp [depCrossPMF₁, depCrossWeight₁]
  have hyzTF : prob (margYZ Q) (true, false) = 0 := by
    rw [hQ.2.2, prob_margYZ]; simp [depCrossPMF₁, depCrossWeight₁]
  rw [prob_margYZ, Fintype.sum_bool] at hyzFT hyzTF
  have hQ_FFT : prob Q (false, false, true) = 0 := by
    linarith [prob_nonneg Q (false, false, true), prob_nonneg Q (true, false, true)]
  have hQ_TFT : prob Q (true, false, true) = 0 := by
    linarith [prob_nonneg Q (false, false, true), prob_nonneg Q (true, false, true)]
  have hQ_FTF : prob Q (false, true, false) = 0 := by
    linarith [prob_nonneg Q (false, true, false), prob_nonneg Q (true, true, false)]
  have hQ_TTF : prob Q (true, true, false) = 0 := by
    linarith [prob_nonneg Q (false, true, false), prob_nonneg Q (true, true, false)]
  have hsy := fun s y ↦ congrArg (fun M ↦ prob M (s, y)) hQ.1
  have hFF := hsy false false; have hFT := hsy false true
  have hTF := hsy true false; have hTT := hsy true true
  simp only [prob_margSY, Fintype.sum_bool, depCrossPMF₁, prob_pmfOfReal, depCrossWeight₁]
    at hFF hFT hTF hTT
  refine pmf_ext_prob fun ⟨s, y, z⟩ ↦ ?_
  cases s <;> cases y <;> cases z <;>
    simp only [depCrossPMF₁, prob_pmfOfReal, depCrossWeight₁] <;> linarith

private lemma eq_depCrossPMF₂_of_mem_delta2Set {Q : PMF (Bool × Bool × Bool)}
    (hQ : Q ∈ delta2Set depCrossPMF₂) : Q = depCrossPMF₂ := by
  have hszFF : prob (margSZ Q) (false, false) = 0 := by
    rw [hQ.2.1, prob_margSZ]; simp [depCrossPMF₂, depCrossWeight₂]
  rw [prob_margSZ, Fintype.sum_bool] at hszFF
  have hFFF : prob Q (false, false, false) = 0 := by
    linarith [prob_nonneg Q (false, false, false), prob_nonneg Q (false, true, false)]
  have hFTF : prob Q (false, true, false) = 0 := by
    linarith [prob_nonneg Q (false, false, false), prob_nonneg Q (false, true, false)]
  have hsyFF := congrArg (fun M ↦ prob M (false, false)) hQ.1
  have hsyFT := congrArg (fun M ↦ prob M (false, true)) hQ.1
  have hsyTF := congrArg (fun M ↦ prob M (true, false)) hQ.1
  have hyzFT := congrArg (fun M ↦ prob M (false, true)) hQ.2.2
  have hszTF := congrArg (fun M ↦ prob M (true, false)) hQ.2.1
  have hszTT := congrArg (fun M ↦ prob M (true, true)) hQ.2.1
  simp only [prob_margSY, prob_margSZ, prob_margYZ, Fintype.sum_bool, depCrossPMF₂,
    prob_pmfOfReal, depCrossWeight₂] at hsyFF hsyFT hsyTF hyzFT hszTF hszTT
  refine pmf_ext_prob fun ⟨s, y, z⟩ ↦ ?_
  cases s <;> cases y <;> cases z <;>
    simp only [depCrossPMF₂, prob_pmfOfReal, depCrossWeight₂] <;> linarith

private lemma cmiSYZ_pDelta_depCrossPMF₁ : cmiSYZ (pDelta depCrossPMF₁) = 0 := by
  rw [eq_depCrossPMF₁_of_mem_delta2Set (pDelta_mem_delta2Set depCrossPMF₁), cmiSYZ_eq_zero_iff]
  intro s y z; cases s <;> cases y <;> cases z <;> simp [depCrossPMF₁, depCrossWeight₁]

private lemma cmiSYZ_condIndepTriple_depCrossPMF₁_pos :
    0 < cmiSYZ (condIndepTriple depCrossPMF₁) := by
  refine lt_of_le_of_ne (cmiSYZ_nonneg _) fun h0 ↦ ?_
  have heq := (cmiSYZ_eq_zero_iff (condIndepTriple depCrossPMF₁)).1 h0.symm true true true
  rw [margSZ_condIndepTriple, prob_margZ, prob_margYZ] at heq
  simp only [Fintype.sum_bool, prob_condIndepTriple, prob_margSY, prob_margSZ, prob_margS,
    depCrossPMF₁, prob_pmfOfReal, depCrossWeight₁] at heq
  norm_num at heq

private lemma cmiSYZ_condIndepTriple_depCrossPMF₂ :
    cmiSYZ (condIndepTriple depCrossPMF₂) = 0 := by
  rw [cmiSYZ_eq_zero_iff]; intro s y z; rw [margSZ_condIndepTriple, prob_margZ, prob_margYZ]
  cases s <;> cases y <;> cases z <;> simp [depCrossPMF₂, depCrossWeight₂] <;> norm_num

private lemma cmiSYZ_pDelta_depCrossPMF₂_pos : 0 < cmiSYZ (pDelta depCrossPMF₂) := by
  rw [eq_depCrossPMF₂_of_mem_delta2Set (pDelta_mem_delta2Set depCrossPMF₂)]
  refine lt_of_le_of_ne (cmiSYZ_nonneg _) fun h0 ↦ ?_
  have heq := (cmiSYZ_eq_zero_iff depCrossPMF₂).1 h0.symm true true true
  simp only [prob_margZ, prob_margSZ, prob_margYZ, Fintype.sum_bool, depCrossPMF₂,
    prob_pmfOfReal, depCrossWeight₂] at heq
  norm_num at heq

/-- Explicit binary counterexample witnessing strict superadditivity of `UI_dep` and strict
subadditivity of `SI_dep`: `uIYDep P₁ + uIYDep P₂ < uIYDep (P₁ ⊗ P₂)` and
`sIDep (P₁ ⊗ P₂) < sIDep P₁ + sIDep P₂`, with all six individual marginals having full support on
`Bool`. -/
theorem sIDep_tripleProd_lt_add_witness :
    ∃ P₁ P₂ : PMF (Bool × Bool × Bool),
      IsFullSupport (margS P₁) ∧ IsFullSupport (margY P₁) ∧ IsFullSupport (margZ P₁) ∧
      IsFullSupport (margS P₂) ∧ IsFullSupport (margY P₂) ∧ IsFullSupport (margZ P₂) ∧
      uIYDep P₁ + uIYDep P₂ < uIYDep (tripleProd P₁ P₂) ∧
      sIDep (tripleProd P₁ P₂) < sIDep P₁ + sIDep P₂ := by
  have hc₁ := cmiSYZ_condIndepTriple_depCrossPMF₁_pos
  have hp₁ := cmiSYZ_pDelta_depCrossPMF₁
  have hc₂ := cmiSYZ_condIndepTriple_depCrossPMF₂
  have hp₂ := cmiSYZ_pDelta_depCrossPMF₂_pos
  have hu₁ : uIYDep depCrossPMF₁ = 0 := by rw [uIYDep_def, hp₁, min_eq_right hc₁.le]
  have hu₂ : uIYDep depCrossPMF₂ = 0 := by rw [uIYDep_def, hc₂, min_eq_left hp₂.le]
  have hu₁₂ : 0 < uIYDep (tripleProd depCrossPMF₁ depCrossPMF₂) := by
    rw [uIYDep_def, condIndepTriple_tripleProd_eq, pDelta_tripleProd_eq, cmiSYZ_tripleProd,
      cmiSYZ_tripleProd, hc₂, hp₁, add_zero, zero_add]
    exact lt_min hc₁ hp₂
  refine ⟨depCrossPMF₁, depCrossPMF₂, ?_, ?_, ?_, ?_, ?_, ?_, by linarith, ?_⟩
  · intro s; cases s <;> simp [depCrossPMF₁, depCrossWeight₁] <;> norm_num
  · intro y; cases y <;> simp [depCrossPMF₁, depCrossWeight₁] <;> norm_num
  · intro z; cases z <;> simp [depCrossPMF₁, depCrossWeight₁] <;> norm_num
  · intro s; cases s <;> simp [depCrossPMF₂, depCrossWeight₂]; norm_num
  · intro y; cases y <;> simp [depCrossPMF₂, depCrossWeight₂]; norm_num
  · intro z; cases z <;> simp [depCrossPMF₂, depCrossWeight₂] <;> norm_num
  · rw [sIDep_def, sIDep_def, sIDep_def, miSY_tripleProd, hu₁, hu₂]; linarith

/-- Shared information `SI_dep` is not superadditive (disproving the superadditivity claim for
`SI_dep`). -/
theorem not_isTripleSuperadditive_sIDep :
    ¬ IsTripleSuperadditive.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIDep) := by
  rw [isTripleSuperadditive_iff]; push Not
  obtain ⟨P₁, P₂, _, _, _, _, _, _, _, hlt⟩ := sIDep_tripleProd_lt_add_witness
  let eB : Bool ≃ ULift.{u} Bool := Equiv.ulift.symm
  refine ⟨_, _, _, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    P₁.map (tripleEquiv eB eB eB), P₂.map (tripleEquiv eB eB eB), ?_⟩
  rwa [tripleProd_map_tripleEquiv, sIDep_map_tripleEquiv, sIDep_map_tripleEquiv,
    sIDep_map_tripleEquiv]

/-- Shared information `SI_dep` is not additive. -/
theorem not_isTripleAdditive_sIDep :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIDep) :=
  fun h ↦ not_isTripleSuperadditive_sIDep.{u} h.isTripleSuperadditive

/-- Unique information `UI_dep(S; Y \ Z)` is not subadditive. -/
theorem not_isTripleSubadditive_uIYDep :
    ¬ IsTripleSubadditive.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYDep) := by
  rw [isTripleSubadditive_iff]; push Not
  obtain ⟨P₁, P₂, _, _, _, _, _, _, hlt, _⟩ := sIDep_tripleProd_lt_add_witness
  let eB : Bool ≃ ULift.{u} Bool := Equiv.ulift.symm
  refine ⟨_, _, _, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    P₁.map (tripleEquiv eB eB eB), P₂.map (tripleEquiv eB eB eB), ?_⟩
  rwa [tripleProd_map_tripleEquiv, uIYDep_map_tripleEquiv, uIYDep_map_tripleEquiv,
    uIYDep_map_tripleEquiv]

/-- Unique information `UI_dep(S; Y \ Z)` is not additive. -/
theorem not_isTripleAdditive_uIYDep :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYDep) :=
  fun h ↦ not_isTripleSubadditive_uIYDep.{u} h.isTripleSubadditive

/-- Unique information `UI_dep(S; Z \ Y)` is not subadditive. -/
theorem not_isTripleSubadditive_uIZDep :
    ¬ IsTripleSubadditive.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZDep) := by
  intro hsub; refine not_isTripleSubadditive_uIYDep.{u} ?_
  rw [isTripleSubadditive_iff] at hsub ⊢
  intro S₁ Y₁ Z₁ S₂ Y₂ Z₂ _ _ _ _ _ _ P₁ P₂
  have h := hsub (swapYZ P₁) (swapYZ P₂)
  rwa [← swapYZ_tripleProd, uIZDep_swapYZ, uIZDep_swapYZ, uIZDep_swapYZ] at h

/-- Unique information `UI_dep(S; Z \ Y)` is not additive. -/
theorem not_isTripleAdditive_uIZDep :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZDep) :=
  fun h ↦ not_isTripleSubadditive_uIZDep.{u} h.isTripleSubadditive

/-- Even when restricted to full-support distributions (`IsFullSupport`), `SI_dep` fails
superadditivity by continuity of `SI_dep`. -/
theorem not_isTripleSuperadditiveOn_isFullSupport_sIDep :
    ¬ IsTripleSuperadditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIDep) := by
  rw [isTripleSuperadditiveOn_iff]; push Not
  obtain ⟨P₁, P₂, _, _, _, _, _, _, _, hlt⟩ := sIDep_tripleProd_lt_add_witness
  let U : PMF (Bool × Bool × Bool) := pmfOfReal (fun _ ↦ 1 / 8) (fun _ ↦ by norm_num) (by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num)
  have hU : IsFullSupport U := fun _ ↦ by rw [prob_pmfOfReal]; norm_num
  let seq (P : PMF (Bool × Bool × Bool)) (n : ℕ) : PMF (Bool × Bool × Bool) :=
    pmfConvexComb (1 / (n + 2 : ℝ)) (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity)) P U
  have hfs (P : PMF (Bool × Bool × Bool)) (n : ℕ) : IsFullSupport (seq P n) := fun x ↦ by
    have ht : 0 < (1 / (n + 2 : ℝ)) := by positivity
    have h1t : 0 ≤ 1 - (1 / (n + 2 : ℝ)) :=
      sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by positivity))
    rw [prob_pmfConvexComb]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h1t (prob_nonneg P x)) (mul_pos ht (hU x))
  have htend (P : PMF (Bool × Bool × Bool)) : Tendsto (seq P) atTop (nhds P) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    dsimp only [seq]; simp_rw [dist_pmf_eq, pmfL1Dist_pmfConvexComb_left]
    have h0 : Tendsto (fun n : ℕ ↦ (1 / (n + 2 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa using h0.mul_const (pmfL1Dist P U)
  have hprod_tend : Tendsto (fun n ↦ tripleProd (seq P₁ n) (seq P₂ n)) atTop
      (nhds (tripleProd P₁ P₂)) := by
    rw [tendsto_iff_forall_prob_tendsto]
    rintro ⟨⟨s₁, s₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩; simp_rw [prob_tripleProd]
    exact (tendsto_iff_forall_prob_tendsto.1 (htend P₁) (s₁, y₁, z₁)).mul
      (tendsto_iff_forall_prob_tendsto.1 (htend P₂) (s₂, y₂, z₂))
  have hsum : Tendsto (fun n ↦ sIDep (seq P₁ n) + sIDep (seq P₂ n)) atTop
      (nhds (sIDep P₁ + sIDep P₂)) :=
    ((continuous_sIDep.tendsto P₁).comp (htend P₁)).add
      ((continuous_sIDep.tendsto P₂).comp (htend P₂))
  obtain ⟨n, hn⟩ := (((continuous_sIDep.tendsto _).comp hprod_tend).eventually_lt hsum hlt).exists
  let eB : Bool ≃ ULift.{u} Bool := Equiv.ulift.symm
  refine ⟨_, _, _, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    (seq P₁ n).map (tripleEquiv eB eB eB), (seq P₂ n).map (tripleEquiv eB eB eB),
    fun ⟨⟨s⟩, ⟨y⟩, ⟨z⟩⟩ ↦ ?_, fun ⟨⟨s⟩, ⟨y⟩, ⟨z⟩⟩ ↦ ?_, ?_⟩
  · rw [show (ULift.up s, ULift.up y, ULift.up z) = tripleEquiv eB eB eB (s, y, z) from rfl,
      prob_map_injective _ (tripleEquiv eB eB eB).injective]; exact hfs P₁ n (s, y, z)
  · rw [show (ULift.up s, ULift.up y, ULift.up z) = tripleEquiv eB eB eB (s, y, z) from rfl,
      prob_map_injective _ (tripleEquiv eB eB eB).injective]; exact hfs P₂ n (s, y, z)
  · rwa [tripleProd_map_tripleEquiv, sIDep_map_tripleEquiv, sIDep_map_tripleEquiv,
      sIDep_map_tripleEquiv]

/-- Even when restricted to full-support distributions (`IsFullSupport`), `SI_dep` is not
additive. -/
theorem not_isTripleAdditiveOn_isFullSupport_sIDep :
    ¬ IsTripleAdditiveOn.{u}
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ IsFullSupport)
      (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIDep) := by
  intro hadd; refine not_isTripleSuperadditiveOn_isFullSupport_sIDep.{u} ?_
  rw [isTripleSuperadditiveOn_iff]; rw [isTripleAdditiveOn_iff] at hadd
  exact fun P₁ P₂ h₁ h₂ ↦ (hadd P₁ P₂ h₁ h₂).ge

end DepSuperadditivityCounterexample

section DeterministicGHReductionCounterexample

private def ghGapWeight : Bool × Fin 3 × Bool → ℝ
  | (false, 0, true) => 1 / 6 | (false, 1, false) => 2 / 6
  | (true, 1, true) => 2 / 6 | (true, 2, false) => 1 / 6
  | _ => 0

private def ghGapPMF : PMF (Bool × Fin 3 × Bool) :=
  pmfOfReal ghGapWeight
    (fun ⟨s, y, z⟩ ↦ by cases s <;> fin_cases y <;> cases z <;> norm_num [ghGapWeight])
    (by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool,
          Fin.sum_univ_three, ghGapWeight]; norm_num)

private def ghGapLamY : Fin 3 → PMF Bool
  | 0 => pmfOfReal (fun q ↦ if q = false then 1 else 0)
      (fun q ↦ by cases q <;> norm_num) (by simp)
  | 1 => pmfOfReal (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by simp)
  | 2 => pmfOfReal (fun q ↦ if q = true then 1 else 0)
      (fun q ↦ by cases q <;> norm_num) (by simp)

private def ghGapLamZ (z : Bool) : PMF Bool :=
  pmfOfReal (fun q ↦ if q = z then 1 else 0)
    (fun q ↦ by cases q <;> cases z <;> norm_num) (by cases z <;> simp)

private lemma sICapStar_ghGapPMF_pos : 0 < sICapStar ghGapPMF := by
  have hstar : IsCommonStar ghGapPMF ghGapLamY ghGapLamZ := fun s q ↦ by
    cases s <;> cases q <;>
      simp [Fin.sum_univ_three, ghGapPMF, ghGapWeight, ghGapLamY, ghGapLamZ] <;> norm_num
  have hjoint : commonStarJointSQ ghGapPMF ghGapLamY = margSZ ghGapPMF :=
    pmf_ext_prob fun ⟨s, q⟩ ↦ by
      rw [prob_commonStarJointSQ, prob_margSZ]
      cases s <;> cases q <;>
        simp [Fin.sum_univ_three, ghGapPMF, ghGapWeight, ghGapLamY] <;> norm_num
  have hmi_le : miSZ ghGapPMF ≤ sICapStar ghGapPMF := by
    rw [miSZ_def, ← hjoint]
    exact le_csSup (bddAbove_sICapStar ghGapPMF) ⟨Bool, inferInstance, ghGapLamY, ghGapLamZ,
      hstar, rfl⟩
  have hmi_pos : 0 < miSZ ghGapPMF := by
    rw [miSZ_def]; refine mutualInfo_pos_of_ne_prod fun heq ↦ ?_
    have hval := congrArg (fun M ↦ prob M (false, false)) heq
    rw [prob_prod, margSZ_fst, margSZ_snd, prob_margSZ, prob_margS, prob_margZ] at hval
    simp [Fin.sum_univ_three, ghGapPMF, ghGapWeight] at hval; norm_num at hval
  exact lt_of_lt_of_le hmi_pos hmi_le

private lemma sICapGH_ghGapPMF_eq_zero : sICapGH ghGapPMF = 0 := by
  refine le_antisymm (csSup_le ⟨0, zero_mem_sICapGH_set ghGapPMF⟩ ?_) (sICapGH_nonneg ghGapPMF)
  rintro _ ⟨Q, _, R, hR, rfl⟩
  have hR_zero (s : Bool) (y : Fin 3) (z : Bool) (q : Q) (hw0 : ghGapWeight (s, y, z) = 0) :
      prob R (s, y, z, q) = 0 := by
    have hle := prob_le_prob_map R (fun x : Bool × Fin 3 × Bool × Q ↦ (x.1, x.2.1, x.2.2.1))
      (s, y, z, q)
    rw [hR.1, ghGapPMF, prob_pmfOfReal, hw0] at hle
    exact le_antisymm hle (prob_nonneg R _)
  let T_Y : PMF (Bool × Q × Fin 3) := R.map fun x ↦ (x.1, x.2.2.2, x.2.1)
  let T_Z : PMF (Bool × Q × Bool) := R.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)
  have hTY_prob (s : Bool) (q : Q) (y : Fin 3) :
      prob T_Y (s, q, y) = ∑ z : Bool, prob R (s, y, z, q) := by
    classical
    rw [prob_map, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp
  have hTY_yz (q : Q) (y : Fin 3) : prob (T_Y.map fun w ↦ (w.2.1, w.2.2)) (q, y) =
      ∑ s : Bool, ∑ z : Bool, prob R (s, y, z, q) := by
    classical
    have hc : T_Y.map (fun w ↦ (w.2.1, w.2.2)) = R.map fun x ↦ (x.2.2.2, x.2.1) := by
      dsimp [T_Y]; rw [PMF.map_comp]; rfl
    rw [hc, prob_map, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp
  have hTY_z : T_Y.map (fun w ↦ w.2.2) = margY ghGapPMF := by
    dsimp [T_Y]; rw [PMF.map_comp, ← hR.1, margY_def, PMF.map_comp]; rfl
  have hTY_xz : T_Y.map (fun w ↦ (w.1, w.2.2)) = margSY ghGapPMF := by
    dsimp [T_Y]; rw [PMF.map_comp, ← hR.1, margSY_def, PMF.map_comp]; rfl
  have hTZ_prob (s : Bool) (q : Q) (z : Bool) :
      prob T_Z (s, q, z) = ∑ y : Fin 3, prob R (s, y, z, q) := by
    classical
    rw [prob_map, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp
  have hTZ_yz (q : Q) (z : Bool) : prob (T_Z.map fun w ↦ (w.2.1, w.2.2)) (q, z) =
      ∑ s : Bool, ∑ y : Fin 3, prob R (s, y, z, q) := by
    classical
    have hc : T_Z.map (fun w ↦ (w.2.1, w.2.2)) = R.map fun x ↦ (x.2.2.2, x.2.2.1) := by
      dsimp [T_Z]; rw [PMF.map_comp]; rfl
    rw [hc, prob_map, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp
  have hTZ_z : T_Z.map (fun w ↦ w.2.2) = margZ ghGapPMF := by
    dsimp [T_Z]; rw [PMF.map_comp, ← hR.1, margZ_def, PMF.map_comp]; rfl
  have hTZ_xz : T_Z.map (fun w ↦ (w.1, w.2.2)) = margSZ ghGapPMF := by
    dsimp [T_Z]; rw [PMF.map_comp, ← hR.1, margSZ_def, PMF.map_comp]; rfl
  have hrel (q : Q) :
      prob R (true, 1, true, q) = prob R (false, 1, false, q) ∧
      prob R (true, 2, false, q) = (1 / 2 : ℝ) * prob R (false, 1, false, q) ∧
      prob R (false, 0, true, q) = (1 / 2 : ℝ) * prob R (false, 1, false, q) := by
    have zF0F := hR_zero false 0 false q rfl; have zF1T := hR_zero false 1 true q rfl
    have zF2F := hR_zero false 2 false q rfl; have zF2T := hR_zero false 2 true q rfl
    have zT0F := hR_zero true 0 false q rfl; have zT0T := hR_zero true 0 true q rfl
    have zT1F := hR_zero true 1 false q rfl; have zT2T := hR_zero true 2 true q rfl
    have eqY := (condMutualInfo_eq_zero_iff T_Y).1 hR.2.1 false q 1
    rw [hTY_z, hTY_xz, hTY_prob, hTY_yz] at eqY
    simp only [Fintype.sum_bool, prob_margY, prob_margSY, ghGapPMF, prob_pmfOfReal, ghGapWeight,
      zF1T, zT1F] at eqY
    have eqZF := (condMutualInfo_eq_zero_iff T_Z).1 hR.2.2 false q false
    rw [hTZ_z, hTZ_xz, hTZ_prob, hTZ_yz] at eqZF
    simp only [Fintype.sum_bool, Fin.sum_univ_three, prob_margZ, prob_margSZ, ghGapPMF,
      prob_pmfOfReal, ghGapWeight, zF0F, zF2F, zT0F, zT1F] at eqZF
    have eqZT := (condMutualInfo_eq_zero_iff T_Z).1 hR.2.2 true q true
    rw [hTZ_z, hTZ_xz, hTZ_prob, hTZ_yz] at eqZT
    simp only [Fintype.sum_bool, Fin.sum_univ_three, prob_margZ, prob_margSZ, ghGapPMF,
      prob_pmfOfReal, ghGapWeight, zF1T, zF2T, zT0T, zT2T] at eqZT
    exact ⟨by linarith, by linarith, by linarith⟩
  let M : PMF (Bool × Q) := R.map fun x : Bool × Fin 3 × Bool × Q ↦ (x.1, x.2.2.2)
  have hM_prob (s : Bool) (q : Q) :
      prob M (s, q) = (3 / 2 : ℝ) * prob R (false, 1, false, q) := by
    classical
    have hp : prob M (s, q) = ∑ y : Fin 3, ∑ z : Bool, prob R (s, y, z, q) := by
      dsimp [M]; rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp
    obtain ⟨h1, h2, h3⟩ := hrel q
    rw [hp, Fin.sum_univ_three]; simp only [Fintype.sum_bool]
    cases s
    · rw [hR_zero false 0 false q rfl, hR_zero false 1 true q rfl,
        hR_zero false 2 false q rfl, hR_zero false 2 true q rfl, h3]; ring
    · rw [hR_zero true 0 false q rfl, hR_zero true 0 true q rfl,
        hR_zero true 1 false q rfl, hR_zero true 2 true q rfl, h1, h2]; ring
  refine le_of_eq ((mutualInfo_eq_zero_iff_eq_prod M).2 (pmf_ext_prob fun ⟨s, q⟩ ↦ ?_))
  have hMfst : M.map Prod.fst = margS ghGapPMF := by
    dsimp [M]; rw [PMF.map_comp, ← hR.1, margS_def, PMF.map_comp]; rfl
  have hMsnd : prob (M.map Prod.snd) q = 3 * prob R (false, 1, false, q) := by
    rw [prob_map_snd, Fintype.sum_bool, hM_prob true q, hM_prob false q]; ring
  have hS : prob (margS ghGapPMF) s = 1 / 2 := by
    cases s <;> simp [Fin.sum_univ_three, ghGapPMF, ghGapWeight] <;> norm_num
  rw [prob_prod, hMfst, hS, hMsnd, hM_prob s q]; ring

private lemma prob_map_ghGapPMF {β : Type*} [DecidableEq β]
    (g : Bool × Fin 3 × Bool → β) (b : β) :
    prob (ghGapPMF.map g) b =
      (if b = g (false, 0, true) then (1 / 6 : ℝ) else 0) +
      (if b = g (false, 1, false) then (2 / 6 : ℝ) else 0) +
      (if b = g (true, 1, true) then (2 / 6 : ℝ) else 0) +
      (if b = g (true, 2, false) then (1 / 6 : ℝ) else 0) := by
  rw [prob_map, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, ghGapPMF,
    prob_pmfOfReal, ghGapWeight, ite_self]; ring

private lemma weight_sum_eq_one_sixth {a₁ a₂ a₃ a₄ : Prop}
    [Decidable a₁] [Decidable a₂] [Decidable a₃] [Decidable a₄]
    (h : (if a₁ then (1 / 6 : ℝ) else 0) + (if a₂ then (2 / 6 : ℝ) else 0) +
      (if a₃ then (2 / 6 : ℝ) else 0) + (if a₄ then (1 / 6 : ℝ) else 0) = 1 / 6) :
    ¬ a₂ ∧ ¬ a₃ ∧ (a₁ ↔ ¬ a₄) := by
  by_cases ha₁ : a₁ <;> by_cases ha₂ : a₂ <;> by_cases ha₃ : a₃ <;> by_cases ha₄ : a₄ <;>
    simp_all <;> norm_num at h

private lemma weight_sum_eq_two_sixths {a₁ a₂ a₃ a₄ : Prop}
    [Decidable a₁] [Decidable a₂] [Decidable a₃] [Decidable a₄] (h₁ : ¬ a₁) (h₄ : ¬ a₄)
    (h : (if a₁ then (1 / 6 : ℝ) else 0) + (if a₂ then (2 / 6 : ℝ) else 0) +
      (if a₃ then (2 / 6 : ℝ) else 0) + (if a₄ then (1 / 6 : ℝ) else 0) = 2 / 6) :
    a₂ ↔ ¬ a₃ := by
  by_cases ha₂ : a₂ <;> by_cases ha₃ : a₃ <;> simp_all; norm_num at h

private lemma pair_swap_of_iff {α : Type*} {c d u v : α} (hcd : c ≠ d)
    (hc : c = u ↔ c ≠ v) (hd : d = u ↔ d ≠ v) : (u = c ∧ v = d) ∨ (u = d ∧ v = c) := by
  by_cases h1 : c = u
  · left
    have hdu : d ≠ u := fun h ↦ hcd (h1.trans h.symm)
    exact ⟨h1.symm, (by by_contra hv; exact hdu (hd.2 hv) : d = v).symm⟩
  · right
    have hcv : c = v := by by_contra hv; exact h1 (hc.2 hv)
    have hdv : d ≠ v := fun h ↦ hcd (hcv.trans h.symm)
    exact ⟨(hd.2 hdv).symm, hcv.symm⟩

private lemma map_eq_ghGapPMF_of_mem_deltaSet
    {f : Bool × Fin 3 × Bool → Bool × Fin 3 × Bool}
    (hf : ghGapPMF.map f ∈ deltaSet ghGapPMF) : ghGapPMF.map f = ghGapPMF := by
  let x₁ : Bool × Fin 3 × Bool := (false, 0, true)
  let x₂ : Bool × Fin 3 × Bool := (false, 1, false)
  let x₃ : Bool × Fin 3 × Bool := (true, 1, true)
  let x₄ : Bool × Fin 3 × Bool := (true, 2, false)
  let sy : Bool × Fin 3 × Bool → Bool × Fin 3 := fun w ↦ (w.1, w.2.1)
  let sz : Bool × Fin 3 × Bool → Bool × Bool := fun w ↦ (w.1, w.2.2)
  have hmSY (b : Bool × Fin 3) : prob (ghGapPMF.map (sy ∘ f)) b = prob (margSY ghGapPMF) b := by
    have hc : ghGapPMF.map (sy ∘ f) = margSY (ghGapPMF.map f) := by rw [margSY_def, PMF.map_comp]
    rw [hc, hf.1]
  have hmSZ (b : Bool × Bool) : prob (ghGapPMF.map (sz ∘ f)) b = prob (margSZ ghGapPMF) b := by
    have hc : ghGapPMF.map (sz ∘ f) = margSZ (ghGapPMF.map f) := by rw [margSZ_def, PMF.map_comp]
    rw [hc, hf.2]
  have hF0 := hmSY (false, 0); rw [prob_map_ghGapPMF, prob_margSY] at hF0
  simp only [Fintype.sum_bool, ghGapPMF, prob_pmfOfReal, ghGapWeight, add_zero] at hF0
  have hT2 := hmSY (true, 2); rw [prob_map_ghGapPMF, prob_margSY] at hT2
  simp only [Fintype.sum_bool, ghGapPMF, prob_pmfOfReal, ghGapWeight, zero_add] at hT2
  have hp14 : (sy (f x₁) = (false, 0) ∧ sy (f x₄) = (true, 2)) ∨
      (sy (f x₁) = (true, 2) ∧ sy (f x₄) = (false, 0)) :=
    pair_swap_of_iff (by decide : (false, (0 : Fin 3)) ≠ (true, 2))
      (weight_sum_eq_one_sixth hF0).2.2 (weight_sum_eq_one_sixth hT2).2.2
  have hF1 := hmSY (false, 1); rw [prob_map_ghGapPMF, prob_margSY] at hF1
  simp only [Fintype.sum_bool, ghGapPMF, prob_pmfOfReal, ghGapWeight, zero_add] at hF1
  have hT1 := hmSY (true, 1); rw [prob_map_ghGapPMF, prob_margSY] at hT1
  simp only [Fintype.sum_bool, ghGapPMF, prob_pmfOfReal, ghGapWeight, add_zero] at hT1
  have hp14_ne : (false, (1 : Fin 3)) ≠ sy (f x₁) ∧ (false, (1 : Fin 3)) ≠ sy (f x₄) ∧
      (true, (1 : Fin 3)) ≠ sy (f x₁) ∧ (true, (1 : Fin 3)) ≠ sy (f x₄) := by
    rcases hp14 with ⟨e1, e4⟩ | ⟨e1, e4⟩ <;> rw [e1, e4] <;> decide
  have hp23 : (sy (f x₂) = (false, 1) ∧ sy (f x₃) = (true, 1)) ∨
      (sy (f x₂) = (true, 1) ∧ sy (f x₃) = (false, 1)) :=
    pair_swap_of_iff (by decide : (false, (1 : Fin 3)) ≠ (true, 1))
      (weight_sum_eq_two_sixths hp14_ne.1 hp14_ne.2.1 hF1)
      (weight_sum_eq_two_sixths hp14_ne.2.2.1 hp14_ne.2.2.2 hT1)
  have hszFT := hmSZ (false, true); rw [prob_map_ghGapPMF, prob_margSZ] at hszFT
  simp only [Fin.sum_univ_three, ghGapPMF, prob_pmfOfReal, ghGapWeight, add_zero] at hszFT
  have wszFT := weight_sum_eq_one_sixth hszFT
  have hszTF := hmSZ (true, false); rw [prob_map_ghGapPMF, prob_margSZ] at hszTF
  simp only [Fin.sum_univ_three, ghGapPMF, prob_pmfOfReal, ghGapWeight,
    add_zero, zero_add] at hszTF
  have wszTF := weight_sum_eq_one_sixth hszTF
  rcases h1eq : f x₁ with ⟨s₁, y₁, z₁⟩; rcases h2eq : f x₂ with ⟨s₂, y₂, z₂⟩
  rcases h3eq : f x₃ with ⟨s₃, y₃, z₃⟩; rcases h4eq : f x₄ with ⟨s₄, y₄, z₄⟩
  have hset14 : (f x₁ = x₁ ∧ f x₄ = x₄) ∨ (f x₁ = x₄ ∧ f x₄ = x₁) := by
    have hFT14 : (false, true) = sz (f x₁) ↔ (false, true) ≠ sz (f x₄) := wszFT.2.2
    have hTF14 : (true, false) = sz (f x₁) ↔ (true, false) ≠ sz (f x₄) := wszTF.2.2
    simp only [h1eq, h4eq, sy, sz, Prod.mk.injEq] at hp14 hFT14 hTF14 ⊢
    rcases hp14 with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;>
      cases z₁ <;> cases z₄ <;> simp [x₁, x₄] at hFT14 hTF14 ⊢
  have hset23 : (f x₂ = x₂ ∧ f x₃ = x₃) ∨ (f x₂ = x₃ ∧ f x₃ = x₂) := by
    have hFT2 : (false, true) ≠ sz (f x₂) := wszFT.1
    have hFT3 : (false, true) ≠ sz (f x₃) := wszFT.2.1
    have hTF2 : (true, false) ≠ sz (f x₂) := wszTF.1
    have hTF3 : (true, false) ≠ sz (f x₃) := wszTF.2.1
    simp only [h2eq, h3eq, sy, sz, Prod.mk.injEq] at hp23 hFT2 hFT3 hTF2 hTF3 ⊢
    rcases hp23 with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;>
      cases z₂ <;> cases z₃ <;> simp [x₂, x₃] at hFT2 hFT3 hTF2 hTF3 ⊢
  refine pmf_ext_prob fun w ↦ ?_
  have hid : ghGapPMF.map id = ghGapPMF := PMF.map_id ghGapPMF
  rw [prob_map_ghGapPMF f w, ← hid, prob_map_ghGapPMF id w]
  change (if w = f x₁ then (1 / 6 : ℝ) else 0) + (if w = f x₂ then 2 / 6 else 0) +
      (if w = f x₃ then 2 / 6 else 0) + (if w = f x₄ then 1 / 6 else 0) =
    (if w = x₁ then 1 / 6 else 0) + (if w = x₂ then 2 / 6 else 0) +
      (if w = x₃ then 2 / 6 else 0) + (if w = x₄ then 1 / 6 else 0)
  rcases hset14 with ⟨e1, e4⟩ | ⟨e1, e4⟩ <;> rcases hset23 with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    rw [e1, e2, e3, e4] <;> ring

private lemma isFullSupport_ghGapPMF_marginals :
    IsFullSupport (margS ghGapPMF) ∧ IsFullSupport (margY ghGapPMF) ∧
      IsFullSupport (margZ ghGapPMF) := by
  refine ⟨fun s ↦ ?_, fun y ↦ ?_, fun z ↦ ?_⟩
  · cases s <;> simp [Fin.sum_univ_three, ghGapPMF, ghGapWeight] <;> norm_num
  · fin_cases y <;> simp [ghGapPMF, ghGapWeight]
  · cases z <;> simp [Fin.sum_univ_three, ghGapPMF, ghGapWeight] <;> norm_num

/-- Strict separation witness in the common-information hierarchy: there exists a distribution
`P : PMF (Bool × Fin 3 × Bool)` whose individual marginals all have full support and for which
`SI_∩^GH(P) = 0 < SI_∩^*(P)`. -/
theorem sICapGH_lt_sICapStar_witness :
    ∃ P : PMF (Bool × Fin 3 × Bool),
      IsFullSupport (margS P) ∧ IsFullSupport (margY P) ∧ IsFullSupport (margZ P) ∧
      sICapGH P = 0 ∧ 0 < sICapStar P :=
  ⟨ghGapPMF, isFullSupport_ghGapPMF_marginals.1, isFullSupport_ghGapPMF_marginals.2.1,
    isFullSupport_ghGapPMF_marginals.2.2, sICapGH_ghGapPMF_eq_zero, sICapStar_ghGapPMF_pos⟩

/-- Counterexample to the deterministic pushforward reduction claimed in the subadditivity proof
of `I_∩^*`: there exists `P : PMF (Bool × Fin 3 × Bool)` with full-support individual marginals
and `0 < sICapStar P` such that no deterministic functions `f_S, f_Y, f_Z` of `(S, Y, Z)` satisfy
`P(S', Y') = P(S, Y)`, `P(S', Z') = P(S, Z)`, and `SI_∩^*(P) = SI_∩^GH(P')`. -/
theorem not_exists_deterministic_gh_reduction :
    ∃ P : PMF (Bool × Fin 3 × Bool),
      IsFullSupport (margS P) ∧ IsFullSupport (margY P) ∧ IsFullSupport (margZ P) ∧
      0 < sICapStar P ∧
      ¬ ∃ (fS : Bool × Fin 3 × Bool → Bool) (fY : Bool × Fin 3 × Bool → Fin 3)
          (fZ : Bool × Fin 3 × Bool → Bool),
        let P' := P.map fun x ↦ (fS x, fY x, fZ x)
        margSY P' = margSY P ∧ margSZ P' = margSZ P ∧ sICapStar P = sICapGH P' := by
  refine ⟨ghGapPMF, isFullSupport_ghGapPMF_marginals.1, isFullSupport_ghGapPMF_marginals.2.1,
    isFullSupport_ghGapPMF_marginals.2.2, sICapStar_ghGapPMF_pos, ?_⟩
  rintro ⟨fS, fY, fZ, hmSY, hmSZ, heq⟩
  have hmap_eq := map_eq_ghGapPMF_of_mem_deltaSet (f := fun x ↦ (fS x, fY x, fZ x)) ⟨hmSY, hmSZ⟩
  rw [hmap_eq, sICapGH_ghGapPMF_eq_zero] at heq
  exact sICapStar_ghGapPMF_pos.ne' heq

end DeterministicGHReductionCounterexample

end Papers.arxiv_2204_10982
