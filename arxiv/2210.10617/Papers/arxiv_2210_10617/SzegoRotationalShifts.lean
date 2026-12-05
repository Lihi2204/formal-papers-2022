module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sibaprasad Barik, Bappa Bisai, "A
   generalization of Ando's dilation, and isometric dilations for a class of tuples of
   $q$-commuting contractions", arXiv:2210.10617, https://arxiv.org/abs/2210.10617. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10617.Defs

import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Doubly $q$-Commuting Positivity and Rotational Shifts

This module formalizes Propositions 3.2 and 3.3 of `arXiv:2210.10617v1` under standard Lean
axioms: doubly $q$-commuting contraction tuples satisfy Brehmer positivity and Szegő positivity,
and the $q$-commuting rotational shifts $(M_{z_m} R_{[q]_m})_{m=1}^n$ on
$H^2_E(\mathbb{D}^n)$ are pure doubly $q$-commuting isometries satisfying Szegő positivity.

## Main declarations

- `Papers.arxiv_2210_10617.IsDoublyQCommuting.subtupleSzegoInv_nonneg`,
  `Papers.arxiv_2210_10617.IsDoublyQCommuting.satisfiesBrehmerPositivity`,
  `Papers.arxiv_2210_10617.IsDoublyQCommuting.satisfiesSzegoPositivity`: doubly
  $q$-commuting contraction tuples satisfy Brehmer positivity and Szegő positivity.
- `Papers.arxiv_2210_10617.hardyRotation_comp_coordShift`,
  `Papers.arxiv_2210_10617.coordShift_adjoint_comp_hardyRotation`,
  `Papers.arxiv_2210_10617.hardyRotation_comp_coordShift_adjoint`,
  `Papers.arxiv_2210_10617.rotationalOp_comp_coordShift`,
  `Papers.arxiv_2210_10617.rotationalOp_adjoint_comp_coordShift_adjoint`,
  `Papers.arxiv_2210_10617.rotationalOp_comp_coordShift_adjoint`,
  `Papers.arxiv_2210_10617.rotationalShift_apply_coe`,
  `Papers.arxiv_2210_10617.isometry_rotationalShift`,
  `Papers.arxiv_2210_10617.rotationalShift_mem_qContractionClass`,
  `Papers.arxiv_2210_10617.rotationalShift_adjoint_apply_coe`,
  `Papers.arxiv_2210_10617.norm_rotationalShift_adjoint_pow_eq`,
  `Papers.arxiv_2210_10617.isPure_rotationalShift`,
  `Papers.arxiv_2210_10617.isDoublyQCommuting_rotationalShift`,
  `Papers.arxiv_2210_10617.satisfiesSzegoPositivity_rotationalShift`: properties of the
  rotational shift tuple on $H^2_E(\mathbb{D}^n)$.

## Source correspondence

- `main.tex` (`arXiv:2210.10617v1`):
  - Proposition 3.2 (`\label{doublyszego}`, lines 575–599):
    `IsDoublyQCommuting.subtupleSzegoInv_nonneg`,
    `IsDoublyQCommuting.satisfiesBrehmerPositivity`,
    `IsDoublyQCommuting.satisfiesSzegoPositivity`.
  - Proposition 3.3 (`\label{properties}`, lines 619–707):
    `rotationalShift_mem_qContractionClass`, `rotationalShift_adjoint_apply_coe`,
    `isometry_rotationalShift`, `isPure_rotationalShift`,
    `isDoublyQCommuting_rotationalShift`, `satisfiesSzegoPositivity_rotationalShift`.
-/

public section

namespace Papers.arxiv_2210_10617

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace InnerProduct ENNReal

universe u

section DoublyQCommutingPositivity

section CommuteNonneg
attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower
private lemma isPositive_comp_of_commute {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcomm : A ∘L B = B ∘L A) : 0 ≤ A ∘L B :=
  Commute.mul_nonneg hA hB hcomm
end CommuteNonneg

private lemma one_sub_self_comp_adjoint_nonneg {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) :
    0 ≤ (1 : H →L[ℂ] H) - A ∘L A† := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨(IsSelfAdjoint.one (R := H →L[ℂ] H)).sub
    (isPositive_self_comp_adjoint A).isSelfAdjoint, fun x ↦ ?_⟩
  have hsub : ⟪((1 : H →L[ℂ] H) - A ∘L A†) x, x⟫_ℂ = ⟪x, x⟫_ℂ - ⟪(A†) x, (A†) x⟫_ℂ := by
    rw [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, adjoint_inner_right]
  rw [reApplyInnerSelf_apply, hsub, map_sub,
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hle : ‖(A†) x‖ ≤ 1 * ‖x‖ := (A†).le_of_opNorm_le
    (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hA) x
  nlinarith [norm_nonneg ((A†) x), norm_nonneg x]

private lemma self_comp_adjoint_comm_left {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hdc : IsDoublyQCommuting q T)
    {p r : Fin n} (hpr : p ≠ r) :
    T p ∘L (T r ∘L (T r)†) = (T r ∘L (T r)†) ∘L T p := by
  have hdc' := isDoublyQCommuting_iff.mp hdc
  have hqc := isQCommuting_iff.mp hdc'.1
  calc T p ∘L (T r ∘L (T r)†) = (T p ∘L T r) ∘L (T r)† := (comp_assoc _ _ _).symm
    _ = (q p r • (T r ∘L T p)) ∘L (T r)† := by rw [hqc p r]
    _ = q p r • (T r ∘L (T p ∘L (T r)†)) := by rw [smul_comp, comp_assoc]
    _ = q p r • (T r ∘L (starRingEnd ℂ (q p r) • ((T r)† ∘L T p))) := by
        rw [hdc'.2 p r hpr]
    _ = (q p r * starRingEnd ℂ (q p r)) • ((T r ∘L (T r)†) ∘L T p) := by
        rw [comp_smul, smul_smul, comp_assoc]
    _ = (T r ∘L (T r)†) ∘L T p := by rw [hq.mul_conj_self p r, one_smul]

private lemma self_comp_adjoint_comm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hdc : IsDoublyQCommuting q T)
    (p r : Fin n) :
    Commute (T p ∘L (T p)†) (T r ∘L (T r)†) := by
  by_cases hpr : p = r
  · subst hpr; rfl
  · have h1 : T p ∘L (T r ∘L (T r)†) = (T r ∘L (T r)†) ∘L T p :=
      self_comp_adjoint_comm_left hq hdc hpr
    have h2 : (T p)† ∘L (T r ∘L (T r)†) = (T r ∘L (T r)†) ∘L (T p)† := by
      have hadj := congrArg ContinuousLinearMap.adjoint h1
      simp only [adjoint_comp, adjoint_adjoint] at hadj
      simpa only [comp_assoc] using hadj.symm
    change (T p ∘L (T p)†) ∘L (T r ∘L (T r)†) = (T r ∘L (T r)†) ∘L (T p ∘L (T p)†)
    calc (T p ∘L (T p)†) ∘L (T r ∘L (T r)†)
        = T p ∘L ((T p)† ∘L (T r ∘L (T r)†)) := comp_assoc _ _ _
      _ = T p ∘L ((T r ∘L (T r)†) ∘L (T p)†) := by rw [h2]
      _ = (T p ∘L (T r ∘L (T r)†)) ∘L (T p)† := (comp_assoc _ _ _).symm
      _ = ((T r ∘L (T r)†) ∘L T p) ∘L (T p)† := by rw [h1]
      _ = (T r ∘L (T r)†) ∘L (T p ∘L (T p)†) := comp_assoc _ _ _

private lemma list_prod_comp_adjoint_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hdc : IsDoublyQCommuting q T) :
    ∀ {L : List (Fin n)}, L.Nodup →
      (L.map T).prod ∘L ((L.map T).prod)† = (L.map fun r ↦ T r ∘L (T r)†).prod
  | [], _ => by
      simp only [List.map_nil, List.prod_nil]
      rw [← star_eq_adjoint, star_one]; ext x; rfl
  | a :: L, hnodup => by
      rw [List.nodup_cons] at hnodup
      have ih := list_prod_comp_adjoint_eq hq hdc hnodup.2
      let P : H →L[ℂ] H := (L.map T).prod
      let Q : H →L[ℂ] H := (L.map fun r ↦ T r ∘L (T r)†).prod
      have hcommT : T a ∘L Q = Q ∘L T a := by
        change T a * Q = Q * T a
        refine (Commute.list_prod_right _ _ fun X hX ↦ ?_).eq
        rcases List.mem_map.mp hX with ⟨r, hrL, rfl⟩
        exact self_comp_adjoint_comm_left hq hdc (fun har ↦ hnodup.1 (har ▸ hrL))
      have hcommAA : Q ∘L (T a ∘L (T a)†) = (T a ∘L (T a)†) ∘L Q := by
        change Q * (T a ∘L (T a)†) = (T a ∘L (T a)†) * Q
        refine (Commute.list_prod_right _ _ fun X hX ↦ ?_).symm.eq
        rcases List.mem_map.mp hX with ⟨r, _, rfl⟩
        exact self_comp_adjoint_comm hq hdc a r
      simp only [List.map_cons, List.prod_cons]
      change (T a ∘L P) ∘L (T a ∘L P)† = (T a ∘L (T a)†) ∘L Q
      rw [adjoint_comp, comp_assoc, ← comp_assoc P (P†) ((T a)†), ih]
      change T a ∘L (Q ∘L (T a)†) = (T a ∘L (T a)†) ∘L Q
      rw [← comp_assoc, hcommT, comp_assoc]
      exact hcommAA

private lemma pairwise_self_comp_adjoint_comm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hdc : IsDoublyQCommuting q T)
    (F : Finset (Fin n)) :
    (F : Set (Fin n)).Pairwise (Function.onFun Commute fun p ↦ T p ∘L (T p)†) :=
  fun p _ r _ _ ↦ self_comp_adjoint_comm hq hdc p r

private lemma orderedSubsetProd_comp_adjoint_eq_noncommProd {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q)
    (hdc : IsDoublyQCommuting q T) (F : Finset (Fin n)) :
    orderedSubsetProd T F ∘L (orderedSubsetProd T F)† =
      F.noncommProd (fun p ↦ T p ∘L (T p)†) (pairwise_self_comp_adjoint_comm hq hdc F) := by
  rw [orderedSubsetProd_def, list_prod_comp_adjoint_eq hq hdc (Finset.sort_nodup F (· ≤ ·)),
    ← Finset.noncommProd_toFinset (F.sort (· ≤ ·)) (fun p ↦ T p ∘L (T p)†)
      (pairwise_self_comp_adjoint_comm hq hdc (F.sort (· ≤ ·)).toFinset)
      (Finset.sort_nodup F (· ≤ ·))]
  exact Finset.noncommProd_congr (by ext x; simp) (fun _ _ ↦ rfl) _

private lemma one_sub_self_comp_adjoint_comm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hdc : IsDoublyQCommuting q T)
    (p r : Fin n) :
    Commute ((1 : H →L[ℂ] H) - T p ∘L (T p)†) ((1 : H →L[ℂ] H) - T r ∘L (T r)†) :=
  (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
    (self_comp_adjoint_comm hq hdc p r))

private lemma pairwise_one_sub_self_comp_adjoint_comm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hdc : IsDoublyQCommuting q T)
    (G : Finset (Fin n)) :
    (G : Set (Fin n)).Pairwise
      (Function.onFun Commute fun p ↦ (1 : H →L[ℂ] H) - T p ∘L (T p)†) :=
  fun p _ r _ _ ↦ one_sub_self_comp_adjoint_comm hq hdc p r

private lemma insert_injOn_powerset {α : Type*} [DecidableEq α] {F : Finset α} {a : α}
    (ha : a ∉ F) : Set.InjOn (insert a) (F.powerset : Set (Finset α)) := by
  intro G₁ hG₁ G₂ hG₂ h
  have h1 : a ∉ G₁ := fun hm ↦ ha (Finset.mem_powerset.mp hG₁ hm)
  have h2 : a ∉ G₂ := fun hm ↦ ha (Finset.mem_powerset.mp hG₂ hm)
  have he := congrArg (fun s : Finset α ↦ s.erase a) h
  simpa [Finset.erase_insert h1, Finset.erase_insert h2] using he

private lemma disjoint_powerset_image_insert {α : Type*} [DecidableEq α] {F : Finset α} {a : α}
    (ha : a ∉ F) : Disjoint F.powerset (F.powerset.image (insert a)) := by
  rw [Finset.disjoint_left]
  intro G hG himg
  rcases Finset.mem_image.mp himg with ⟨G', _, rfl⟩
  exact ha (Finset.mem_powerset.mp hG (Finset.mem_insert_self a G'))

private lemma subtupleSzegoInv_insert {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hdc : IsDoublyQCommuting q T)
    {a : Fin n} {G : Finset (Fin n)} (ha : a ∉ G) :
    subtupleSzegoInv T (insert a G) =
      ((1 : H →L[ℂ] H) - T a ∘L (T a)†) ∘L subtupleSzegoInv T G := by
  rw [subtupleSzegoInv_def, Finset.powerset_insert,
    Finset.sum_union (disjoint_powerset_image_insert ha),
    Finset.sum_image (insert_injOn_powerset ha), ← subtupleSzegoInv_def, sub_comp,
    ← ContinuousLinearMap.mul_def (1 : H →L[ℂ] H), one_mul, sub_eq_add_neg]
  congr 1
  rw [subtupleSzegoInv_def]
  change ∑ F ∈ G.powerset, ((-1 : ℂ) ^ (insert a F).card) •
      (orderedSubsetProd T (insert a F) ∘L (orderedSubsetProd T (insert a F))†) =
    -((T a ∘L (T a)†) * ∑ F ∈ G.powerset, ((-1 : ℂ) ^ F.card) •
      (orderedSubsetProd T F ∘L (orderedSubsetProd T F)†))
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have haF : a ∉ F := fun hm ↦ ha (Finset.mem_powerset.mp hF hm)
  have hins := Finset.noncommProd_insert_of_notMem F a (fun p ↦ T p ∘L (T p)†)
    (pairwise_self_comp_adjoint_comm hq hdc (insert a F)) haF
  rw [Finset.card_insert_of_notMem haF, pow_succ, mul_neg_one, neg_smul,
    orderedSubsetProd_comp_adjoint_eq_noncommProd hq hdc (insert a F),
    orderedSubsetProd_comp_adjoint_eq_noncommProd hq hdc F, hins, mul_smul_comm]

private lemma subtupleSzegoInv_eq_noncommProd {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hq : IsQSystem q) (hdc : IsDoublyQCommuting q T)
    (G : Finset (Fin n)) :
    subtupleSzegoInv T G =
      G.noncommProd (fun p ↦ (1 : H →L[ℂ] H) - T p ∘L (T p)†)
        (pairwise_one_sub_self_comp_adjoint_comm hq hdc G) := by
  induction G using Finset.induction with
  | empty => exact subtupleSzegoInv_empty T
  | @insert a G ha ih =>
    have hins := Finset.noncommProd_insert_of_notMem G a
      (fun p ↦ (1 : H →L[ℂ] H) - T p ∘L (T p)†)
      (pairwise_one_sub_self_comp_adjoint_comm hq hdc (insert a G)) ha
    rw [subtupleSzegoInv_insert hq hdc ha, ih, hins]
    rfl

/-- Proposition 3.2 (sub-tuple form): for a doubly $q$-commuting tuple of contractions $T$,
every sub-tuple Szegő inverse operator $\sum_{F \subseteq G} (-1)^{|F|} T_F T_F^*$ is
positive semidefinite. -/
theorem IsDoublyQCommuting.subtupleSzegoInv_nonneg {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hdc : IsDoublyQCommuting q T) (hq : IsQSystem q)
    (hcontr : ∀ i, ‖T i‖ ≤ 1) (G : Finset (Fin n)) :
    0 ≤ subtupleSzegoInv T G := by
  rw [subtupleSzegoInv_eq_noncommProd hq hdc G]
  induction G using Finset.induction with
  | empty =>
    change 0 ≤ (1 : H →L[ℂ] H)
    exact nonneg_iff_isPositive.mpr isPositive_one
  | @insert a G ha ih =>
    have hins := Finset.noncommProd_insert_of_notMem G a
      (fun p ↦ (1 : H →L[ℂ] H) - T p ∘L (T p)†)
      (pairwise_one_sub_self_comp_adjoint_comm hq hdc (insert a G)) ha
    rw [hins]
    have hcomm : ((1 : H →L[ℂ] H) - T a ∘L (T a)†) ∘L
        G.noncommProd (fun p ↦ (1 : H →L[ℂ] H) - T p ∘L (T p)†)
          (pairwise_one_sub_self_comp_adjoint_comm hq hdc G) =
        G.noncommProd (fun p ↦ (1 : H →L[ℂ] H) - T p ∘L (T p)†)
          (pairwise_one_sub_self_comp_adjoint_comm hq hdc G) ∘L
        ((1 : H →L[ℂ] H) - T a ∘L (T a)†) :=
      (Finset.noncommProd_commute G _
        (pairwise_one_sub_self_comp_adjoint_comm hq hdc G)
        ((1 : H →L[ℂ] H) - T a ∘L (T a)†) fun p _ ↦
        one_sub_self_comp_adjoint_comm hq hdc a p).eq
    exact isPositive_comp_of_commute (one_sub_self_comp_adjoint_nonneg (hcontr a)) ih hcomm

/-- Proposition 3.2 (Brehmer positivity): every doubly $q$-commuting tuple of contractions
satisfies Brehmer positivity. -/
theorem IsDoublyQCommuting.satisfiesBrehmerPositivity {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hdc : IsDoublyQCommuting q T) (hq : IsQSystem q)
    (hcontr : ∀ i, ‖T i‖ ≤ 1) :
    SatisfiesBrehmerPositivity T :=
  satisfiesBrehmerPositivity_iff.mpr fun G ↦ hdc.subtupleSzegoInv_nonneg hq hcontr G

/-- Proposition 3.2 (Szegő positivity): every doubly $q$-commuting tuple of contractions
satisfies Szegő positivity. -/
theorem IsDoublyQCommuting.satisfiesSzegoPositivity {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ}
    {T : Fin n → H →L[ℂ] H} (hdc : IsDoublyQCommuting q T) (hq : IsQSystem q)
    (hcontr : ∀ i, ‖T i‖ ≤ 1) :
    SatisfiesSzegoPositivity T :=
  (hdc.satisfiesBrehmerPositivity hq hcontr).satisfiesSzegoPositivity

end DoublyQCommutingPositivity

section RotationalShifts

/-- Commutation of a diagonal Hardy rotation $R_w$ with a forward coordinate shift $M_{z_j}$. -/
theorem hardyRotation_comp_coordShift {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {w : ι → ℂ} (hw : ∀ t, ‖w t‖ ≤ 1) (j : ι) :
    hardyRotation ι E w ∘L HardyMultidisk.coordShift ι E j =
      w j • (HardyMultidisk.coordShift ι E j ∘L hardyRotation ι E w) := by
  ext f k
  rw [comp_apply, hardyRotation_apply_of_norm_le_one hw, HardyMultidisk.coordShift_apply_coe,
    smul_apply, lp.coeFn_smul, Pi.smul_apply, comp_apply,
    HardyMultidisk.coordShift_apply_coe]
  by_cases hk : 1 ≤ k j
  · have hle : Finsupp.single j 1 ≤ k := Finsupp.single_le_iff.mpr hk
    have hadd : (k - Finsupp.single j 1) + Finsupp.single j 1 = k := tsub_add_cancel_of_le hle
    simp only [hk, ↓reduceIte]
    rw [hardyRotation_apply_of_norm_le_one hw, smul_smul, ← hadd, monomialWeight_add,
      monomialWeight_single, pow_one, mul_comm, hadd]
  · simp [hk]

/-- Commutation of the adjoint of a coordinate shift $M_{z_j}^*$ with a diagonal Hardy rotation
$R_w$. -/
theorem coordShift_adjoint_comp_hardyRotation {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {w : ι → ℂ} (hw : ∀ t, ‖w t‖ ≤ 1) (j : ι) :
    (HardyMultidisk.coordShift ι E j)† ∘L hardyRotation ι E w =
      w j • (hardyRotation ι E w ∘L (HardyMultidisk.coordShift ι E j)†) := by
  ext f k
  simp only [comp_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply]
  rw [HardyMultidisk.coordShift_adjoint_apply_coe, hardyRotation_apply_of_norm_le_one hw,
    hardyRotation_apply_of_norm_le_one hw, HardyMultidisk.coordShift_adjoint_apply_coe,
    monomialWeight_add, monomialWeight_single, pow_one, smul_smul, mul_comm]

/-- Commutation of a unimodular Hardy rotation $R_w$ with a backward coordinate shift
$M_{z_j}^*$. -/
theorem hardyRotation_comp_coordShift_adjoint {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {w : ι → ℂ} (hw : ∀ t, ‖w t‖ = 1) (j : ι) :
    hardyRotation ι E w ∘L (HardyMultidisk.coordShift ι E j)† =
      starRingEnd ℂ (w j) • ((HardyMultidisk.coordShift ι E j)† ∘L hardyRotation ι E w) := by
  have hwle : ∀ t, ‖w t‖ ≤ 1 := fun t ↦ (hw t).le
  rw [coordShift_adjoint_comp_hardyRotation hwle j, smul_smul, Complex.conj_mul',
    hw j, Complex.ofReal_one, one_pow, one_smul]

/-- Commutation of $R_{[q]_m}$ with the coordinate shift $M_{z_j}$. -/
theorem rotationalOp_comp_coordShift {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (m j : Fin n) :
    rotationalOp q E m ∘L HardyMultidisk.coordShift (Fin n) E j =
      qSqrt q m j • (HardyMultidisk.coordShift (Fin n) E j ∘L rotationalOp q E m) := by
  rw [rotationalOp_def]
  exact hardyRotation_comp_coordShift (fun t ↦ (hq.norm_qSqrt m t).le) j

/-- Commutation of $R_{[q]_m}^*$ with the backward coordinate shift $M_{z_j}^*$. -/
theorem rotationalOp_adjoint_comp_coordShift_adjoint {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (m j : Fin n) :
    (rotationalOp q E m)† ∘L (HardyMultidisk.coordShift (Fin n) E j)† =
      qSqrt q m j • ((HardyMultidisk.coordShift (Fin n) E j)† ∘L (rotationalOp q E m)†) := by
  rw [rotationalOp_def,
    adjoint_hardyRotation_of_norm_le_one (fun t ↦ (hq.norm_qSqrt m t).le)]
  have hc : ∀ t, ‖starRingEnd ℂ (qSqrt q m t)‖ = 1 := fun t ↦ by simp [hq.norm_qSqrt m t]
  rw [hardyRotation_comp_coordShift_adjoint hc j, Complex.conj_conj]

/-- Commutation of $R_{[q]_m}$ with the backward coordinate shift $M_{z_j}^*$. -/
theorem rotationalOp_comp_coordShift_adjoint {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (m j : Fin n) :
    rotationalOp q E m ∘L (HardyMultidisk.coordShift (Fin n) E j)† =
      starRingEnd ℂ (qSqrt q m j) •
        ((HardyMultidisk.coordShift (Fin n) E j)† ∘L rotationalOp q E m) := by
  rw [rotationalOp_def]
  exact hardyRotation_comp_coordShift_adjoint (hq.norm_qSqrt m) j

/-- Coefficient-wise formula for a rotational shift $M_{z_m} R_{[q]_m}$. -/
theorem rotationalShift_apply_coe {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (m : Fin n)
    (f : HardyMultidisk.HardySpace (Fin n) E) (k : Fin n →₀ ℕ) :
    rotationalShift q E m f k =
      if 1 ≤ k m then
        monomialWeight (qSqrt q m) (k - Finsupp.single m 1) • f (k - Finsupp.single m 1)
      else 0 := by
  rw [rotationalShift_def, comp_apply, HardyMultidisk.coordShift_apply_coe, rotationalOp_def]
  split_ifs with hk
  · exact hardyRotation_apply_of_norm_le_one (fun t ↦ (hq.norm_qSqrt m t).le) f _
  · rfl

/-- Proposition 3.3(iii), part 1: each rotational shift $M_{z_m} R_{[q]_m}$ is an isometry. -/
theorem isometry_rotationalShift {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (m : Fin n) :
    Isometry (rotationalShift q E m) := by
  rw [rotationalShift_def, rotationalOp_def]
  exact (HardyMultidisk.isometry_coordShift m).comp (isometry_hardyRotation (hq.norm_qSqrt m))

/-- Proposition 3.3(i): $(M_{z_1} R_{[q]_1}, \dots, M_{z_n} R_{[q]_n})$ belongs to
$\mathcal{T}^{q,n}(H^2_E(\mathbb{D}^n))$. -/
theorem rotationalShift_mem_qContractionClass {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    rotationalShift q E ∈ qContractionClass q (HardyMultidisk.HardySpace (Fin n) E) := by
  rw [mem_qContractionClass_iff, isQCommuting_iff]
  refine ⟨fun m ↦ opNorm_le_bound _ zero_le_one fun f ↦ ?_, fun i j ↦ ?_⟩
  · rw [(isometry_rotationalShift hq E m).norm_map_of_map_zero (map_zero _), one_mul]
  · have hR : rotationalOp q E i ∘L rotationalOp q E j =
        rotationalOp q E j ∘L rotationalOp q E i := by
      rw [rotationalOp_def, rotationalOp_def,
        hardyRotation_comp_of_norm_le_one (fun t ↦ (hq.norm_qSqrt i t).le)
          (fun t ↦ (hq.norm_qSqrt j t).le),
        hardyRotation_comp_of_norm_le_one (fun t ↦ (hq.norm_qSqrt j t).le)
          (fun t ↦ (hq.norm_qSqrt i t).le)]
      congr 1; ext t; exact mul_comm _ _
    have hL : rotationalShift q E i ∘L rotationalShift q E j =
        qSqrt q i j • (HardyMultidisk.coordShift (Fin n) E i ∘L
          HardyMultidisk.coordShift (Fin n) E j ∘L
          rotationalOp q E i ∘L rotationalOp q E j) := by
      rw [rotationalShift_def, rotationalShift_def]
      calc (HardyMultidisk.coordShift (Fin n) E i ∘L rotationalOp q E i) ∘L
            (HardyMultidisk.coordShift (Fin n) E j ∘L rotationalOp q E j)
          = HardyMultidisk.coordShift (Fin n) E i ∘L
              (rotationalOp q E i ∘L HardyMultidisk.coordShift (Fin n) E j) ∘L
              rotationalOp q E j := by simp only [comp_assoc]
        _ = HardyMultidisk.coordShift (Fin n) E i ∘L
              (qSqrt q i j • (HardyMultidisk.coordShift (Fin n) E j ∘L rotationalOp q E i)) ∘L
              rotationalOp q E j := by rw [rotationalOp_comp_coordShift hq E i j]
        _ = qSqrt q i j • (HardyMultidisk.coordShift (Fin n) E i ∘L
              HardyMultidisk.coordShift (Fin n) E j ∘L
              rotationalOp q E i ∘L rotationalOp q E j) := by
            simp only [smul_comp, comp_smul, comp_assoc]
    have hR' : rotationalShift q E j ∘L rotationalShift q E i =
        qSqrt q j i • (HardyMultidisk.coordShift (Fin n) E i ∘L
          HardyMultidisk.coordShift (Fin n) E j ∘L
          rotationalOp q E i ∘L rotationalOp q E j) := by
      rw [rotationalShift_def, rotationalShift_def]
      calc (HardyMultidisk.coordShift (Fin n) E j ∘L rotationalOp q E j) ∘L
            (HardyMultidisk.coordShift (Fin n) E i ∘L rotationalOp q E i)
          = HardyMultidisk.coordShift (Fin n) E j ∘L
              (rotationalOp q E j ∘L HardyMultidisk.coordShift (Fin n) E i) ∘L
              rotationalOp q E i := by simp only [comp_assoc]
        _ = HardyMultidisk.coordShift (Fin n) E j ∘L
              (qSqrt q j i • (HardyMultidisk.coordShift (Fin n) E i ∘L rotationalOp q E j)) ∘L
              rotationalOp q E i := by rw [rotationalOp_comp_coordShift hq E j i]
        _ = qSqrt q j i • (HardyMultidisk.coordShift (Fin n) E i ∘L
              HardyMultidisk.coordShift (Fin n) E j ∘L
              rotationalOp q E i ∘L rotationalOp q E j) := by
            simp only [smul_comp, comp_smul, comp_assoc]
            rw [hR, ← comp_assoc (HardyMultidisk.coordShift (Fin n) E j),
              HardyMultidisk.coordShift_comm j i]
            simp only [comp_assoc]
    have hqeq : q i j * qSqrt q j i = qSqrt q i j := by
      rw [← hq.sq_qSqrt i j, sq, qSqrt_symm_conj q i j, mul_assoc, hq.qSqrt_mul_conj_self i j,
        mul_one]
    rw [hL, hR', smul_smul, hqeq]

/-- Proposition 3.3(ii): coordinate formula for the adjoint $(M_{z_m} R_{[q]_m})^*$ on
$H^2_E(\mathbb{D}^n)$. -/
theorem rotationalShift_adjoint_apply_coe {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (m : Fin n)
    (f : HardyMultidisk.HardySpace (Fin n) E) (k : Fin n →₀ ℕ) :
    (((rotationalShift q E m)†) f) k =
      monomialWeight (fun i ↦ starRingEnd ℂ (qSqrt q m i)) k • f (k + Finsupp.single m 1) := by
  rw [rotationalShift_def, adjoint_comp, comp_apply, rotationalOp_def,
    adjoint_hardyRotation_of_norm_le_one (fun t ↦ (hq.norm_qSqrt m t).le),
    hardyRotation_apply_of_norm_le_one (fun t ↦ by simp [hq.norm_qSqrt m t]),
    HardyMultidisk.coordShift_adjoint_apply_coe]

private lemma norm_rotationalShift_adjoint_pow_apply_coe {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (m : Fin n) (p : ℕ) (f : HardyMultidisk.HardySpace (Fin n) E)
    (k : Fin n →₀ ℕ) :
    ‖(((rotationalShift q E m)† ^ p) f) k‖ = ‖f (k + Finsupp.single m p)‖ := by
  induction p generalizing f k with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply,
      rotationalShift_adjoint_apply_coe hq m, norm_smul,
      norm_monomialWeight_eq_one (fun i ↦ by simp [hq.norm_qSqrt m i]), one_mul, ih,
      add_assoc, ← Finsupp.single_add, Nat.add_comm 1 p]

/-- Norm identity comparing powers of $(M_{z_m} R_{[q]_m})^*$ and $M_{z_m}^*$. -/
theorem norm_rotationalShift_adjoint_pow_eq {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (m : Fin n) (p : ℕ) (f : HardyMultidisk.HardySpace (Fin n) E) :
    ‖((rotationalShift q E m)† ^ p) f‖ =
      ‖((HardyMultidisk.coordShift (Fin n) E m)† ^ p) f‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (((rotationalShift q E m)† ^ p) f)
  have h2 := lp.norm_rpow_eq_tsum hp (((HardyMultidisk.coordShift (Fin n) E m)† ^ p) f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  have hsq : ‖((rotationalShift q E m)† ^ p) f‖ ^ 2 =
      ‖((HardyMultidisk.coordShift (Fin n) E m)† ^ p) f‖ ^ 2 := by
    rw [h1, h2]
    refine tsum_congr fun k ↦ ?_
    rw [norm_rotationalShift_adjoint_pow_apply_coe hq m p f k,
      HardyMultidisk.coordShift_adjoint_pow_apply_coe m p f k]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Proposition 3.3(iii), part 2: the rotational shift tuple is pure. -/
theorem isPure_rotationalShift {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    OperatorDilation.IsPure (rotationalShift q E) := by
  rw [OperatorDilation.isPure_iff]
  intro m f
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_rotationalShift_adjoint_pow_eq hq m _ f]
  exact (tendsto_zero_iff_norm_tendsto_zero.mp
    (HardyMultidisk.tendsto_coordShift_adjoint_pow m f))

/-- Proposition 3.3(iv), part 1: $(M_{z_1} R_{[q]_1}, \dots, M_{z_n} R_{[q]_n})$ is doubly
$q$-commuting. -/
theorem isDoublyQCommuting_rotationalShift {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    IsDoublyQCommuting q (rotationalShift q E) := by
  rw [isDoublyQCommuting_iff]
  refine ⟨(mem_qContractionClass_iff.mp (rotationalShift_mem_qContractionClass hq E)).2,
    fun i j hij ↦ ?_⟩
  have hS : HardyMultidisk.coordShift (Fin n) E i ∘L
      (HardyMultidisk.coordShift (Fin n) E j)† =
      (HardyMultidisk.coordShift (Fin n) E j)† ∘L
      HardyMultidisk.coordShift (Fin n) E i :=
    (HardyMultidisk.coordShift_doublyCommuting hij).symm
  have hR : rotationalOp q E i ∘L (rotationalOp q E j)† =
      (rotationalOp q E j)† ∘L rotationalOp q E i := by
    rw [rotationalOp_def, rotationalOp_def,
      adjoint_hardyRotation_of_norm_le_one (fun t ↦ (hq.norm_qSqrt j t).le),
      hardyRotation_comp_of_norm_le_one (fun t ↦ (hq.norm_qSqrt i t).le)
        (fun t ↦ by simp [hq.norm_qSqrt j t]),
      hardyRotation_comp_of_norm_le_one (fun t ↦ by simp [hq.norm_qSqrt j t])
        (fun t ↦ (hq.norm_qSqrt i t).le)]
    congr 1; ext t; exact mul_comm _ _
  have hSR : HardyMultidisk.coordShift (Fin n) E i ∘L (rotationalOp q E j)† =
      starRingEnd ℂ (qSqrt q i j) •
        ((rotationalOp q E j)† ∘L HardyMultidisk.coordShift (Fin n) E i) := by
    rw [rotationalOp_def,
      adjoint_hardyRotation_of_norm_le_one (fun t ↦ (hq.norm_qSqrt j t).le),
      hardyRotation_comp_coordShift (fun t ↦ by simp [hq.norm_qSqrt j t]) i,
      smul_smul, qSqrt_symm_conj q i j, Complex.conj_conj,
      mul_comm, hq.qSqrt_mul_conj_self i j, one_smul]
  rw [rotationalShift_def, rotationalShift_def, adjoint_comp]
  calc (HardyMultidisk.coordShift (Fin n) E i ∘L rotationalOp q E i) ∘L
        ((rotationalOp q E j)† ∘L (HardyMultidisk.coordShift (Fin n) E j)†)
      = HardyMultidisk.coordShift (Fin n) E i ∘L
          (rotationalOp q E i ∘L (rotationalOp q E j)†) ∘L
          (HardyMultidisk.coordShift (Fin n) E j)† := by simp only [comp_assoc]
    _ = HardyMultidisk.coordShift (Fin n) E i ∘L
          (rotationalOp q E j)† ∘L
          (rotationalOp q E i ∘L (HardyMultidisk.coordShift (Fin n) E j)†) := by
        rw [hR]; simp only [comp_assoc]
    _ = starRingEnd ℂ (qSqrt q i j) •
          ((HardyMultidisk.coordShift (Fin n) E i ∘L (rotationalOp q E j)†) ∘L
            ((HardyMultidisk.coordShift (Fin n) E j)† ∘L rotationalOp q E i)) := by
        rw [rotationalOp_comp_coordShift_adjoint hq E i j, comp_smul, comp_smul, comp_assoc]
    _ = (starRingEnd ℂ (qSqrt q i j) * starRingEnd ℂ (qSqrt q i j)) •
          ((rotationalOp q E j)† ∘L
            (HardyMultidisk.coordShift (Fin n) E i ∘L
              (HardyMultidisk.coordShift (Fin n) E j)†) ∘L rotationalOp q E i) := by
        rw [hSR, smul_comp, smul_smul]; simp only [comp_assoc]
    _ = starRingEnd ℂ (q i j) •
          (((rotationalOp q E j)† ∘L (HardyMultidisk.coordShift (Fin n) E j)†) ∘L
            (HardyMultidisk.coordShift (Fin n) E i ∘L rotationalOp q E i)) := by
        rw [← map_mul, ← sq, hq.sq_qSqrt i j, hS]
        simp only [comp_assoc]

/-- Proposition 3.3(iv), part 2: the rotational shift tuple satisfies Szegő positivity. -/
theorem satisfiesSzegoPositivity_rotationalShift {n : ℕ} {q : Fin n → Fin n → ℂ}
    (hq : IsQSystem q) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    SatisfiesSzegoPositivity (rotationalShift q E) :=
  (isDoublyQCommuting_rotationalShift hq E).satisfiesSzegoPositivity hq
    (mem_qContractionClass_iff.mp (rotationalShift_mem_qContractionClass hq E)).1

end RotationalShifts

end Papers.arxiv_2210_10617
