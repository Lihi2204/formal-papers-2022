module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of a Certain Class of Spherical Designs", arXiv:2212.04594,
   https://arxiv.org/abs/2212.04594. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04594.SphereSixDefs

/-!
# Mutually Dual $3$-Stiff Configurations on $S^6$: Kissing $56$ and $E_7$ Roots $126$

Formalization of the main results of Section 10 (, Lemmas 10.1–10.2 and Theorem 10.3)
of Sergiy Borodachov, *Absolute Minima of Potentials of a Certain Class of Spherical Designs*
(`arXiv:2212.04594`):

1. **Spherical $5$-design property of $\overline{\omega}_{126}$**: exact dot-product distribution
   of the $126$ normalized $E_7$ minimal vectors on $S^6$, showing via central symmetry and the
   Gegenbauer criterion that $\overline{\omega}_{126}$ is a spherical $5$-design.
2. **Mutual duality on $S^6$ (Lemmas 10.1 and 10.2)**:
   $\mathcal{D}_3(\overline{\omega}_{56}) = \overline{\omega}_{126}$ and
   $\mathcal{D}_3(\overline{\omega}_{126}) = \overline{\omega}_{56}$, establishing $3$-stiffness
   of both configurations on $S^6$.
3. **Universal minima on $S^6$ (Theorem 10.3)**:
   for every potential function $f$ differentiable up to order $3$ on $(0, 4)$ with convex (resp.
   strictly convex) $f^{(4)}$ on $(0, 4)$, $p_f(\cdot, \overline{\omega}_{56})$ attains its
   absolute minimum over $S^6$ at (resp. precisely at) $\overline{\omega}_{126}$, and
   $p_f(\cdot, \overline{\omega}_{126})$ attains its absolute minimum over $S^6$ at (resp.
   precisely at) $\overline{\omega}_{56}$.

## Main declarations

* `Papers.arxiv_2212_04594.isSphericalDesignSet_e7Roots126`.
* `Papers.arxiv_2212_04594.isStiffConfig_kissing56`,
  `Papers.arxiv_2212_04594.isStiffConfig_e7Roots126`.
* `Papers.arxiv_2212_04594.dualConfig_kissing56`,
  `Papers.arxiv_2212_04594.dualConfig_e7Roots126`.
* `Papers.arxiv_2212_04594.sphericalPotential_le_kissing56`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_e7Roots126`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_kissing56`,
  `Papers.arxiv_2212_04594.sphericalPotential_le_e7Roots126`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_kissing56`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_e7Roots126`.

## Source correspondence

* `main.tex` (`arXiv:2212.04594`), Section 10:
  - Spherical $5$-design property of $\overline{\omega}_{126}$:
    `isSphericalDesignSet_e7Roots126`.
  - Lemma 10.1: `isStiffConfig_kissing56`, `dualConfig_kissing56`.
  - Lemma 10.2: `isStiffConfig_e7Roots126`, `dualConfig_e7Roots126`.
  - Theorem 10.3: `sphericalPotential_le_kissing56`,
    `eq_minPotential_iff_mem_e7Roots126`, `isUniversalMinimum_kissing56`,
    `sphericalPotential_le_e7Roots126`, `eq_minPotential_iff_mem_kissing56`,
    `isUniversalMinimum_e7Roots126`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_04594

open Finset Metric Polynomial Set
open scoped InnerProductSpace Polynomial

/-! ### 1. Spherical $5$-Design Property of $\overline{\omega}_{126}$ -/

private lemma card_distinct_pairs_fin8 :
    Fintype.card {p : Fin 8 × Fin 8 // p.1 ≠ p.2} = 56 := by decide

private lemma card_typeA_partition (p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2}) :
    (Finset.univ.filter fun r : {r : Fin 8 × Fin 8 // r.1 ≠ r.2} ↦
        r.1 = p.1 ∨ r.1 = (p.1.2, p.1.1)).card = 2 ∧
      (Finset.univ.filter fun r : {r : Fin 8 × Fin 8 // r.1 ≠ r.2} ↦
        ¬ (r.1 = p.1 ∨ r.1 = (p.1.2, p.1.1)) ∧
          (r.1.1 = p.1.1 ∨ r.1.2 = p.1.2 ∨ r.1.1 = p.1.2 ∨ r.1.2 = p.1.1)).card = 24 ∧
      (Finset.univ.filter fun r : {r : Fin 8 × Fin 8 // r.1 ≠ r.2} ↦
        ¬ (r.1 = p.1 ∨ r.1 = (p.1.2, p.1.1)) ∧
          ¬ (r.1.1 = p.1.1 ∨ r.1.2 = p.1.2 ∨ r.1.1 = p.1.2 ∨ r.1.2 = p.1.1)).card = 30 := by
  let A := Finset.univ.filter fun r : {r : Fin 8 × Fin 8 // r.1 ≠ r.2} ↦
    r.1 = p.1 ∨ r.1 = (p.1.2, p.1.1)
  let B := Finset.univ.filter fun r : {r : Fin 8 × Fin 8 // r.1 ≠ r.2} ↦
    ¬ (r.1 = p.1 ∨ r.1 = (p.1.2, p.1.1)) ∧
      (r.1.1 = p.1.1 ∨ r.1.2 = p.1.2 ∨ r.1.1 = p.1.2 ∨ r.1.2 = p.1.1)
  let C := Finset.univ.filter fun r : {r : Fin 8 × Fin 8 // r.1 ≠ r.2} ↦
    ¬ (r.1 = p.1 ∨ r.1 = (p.1.2, p.1.1)) ∧
      ¬ (r.1.1 = p.1.1 ∨ r.1.2 = p.1.2 ∨ r.1.1 = p.1.2 ∨ r.1.2 = p.1.1)
  have hA : A.card = 2 := by
    let q : {r : Fin 8 × Fin 8 // r.1 ≠ r.2} := ⟨(p.1.2, p.1.1), p.2.symm⟩
    have hpq : p ≠ q := fun h ↦ p.2 (congrArg (fun z ↦ z.1.1) h)
    have hAeq : A = {p, q} := by
      ext r
      simp only [A, q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
    rw [hAeq, Finset.card_pair hpq]
  have hC : C.card = 30 := by
    let S : Finset (Fin 8) := (Finset.univ.erase p.1.1).erase p.1.2
    have hS : S.card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨p.2.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hbij : C.card = S.offDiag.card := by
      refine Finset.card_bij (fun r _ ↦ r.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro r hr
        obtain ⟨_, hnot⟩ := (Finset.mem_filter.mp hr).2
        push Not at hnot
        obtain ⟨h1, h2, h3, h4⟩ := hnot
        refine Finset.mem_offDiag.mpr ⟨?_, ?_, r.2⟩
        · exact Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩
        · exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h4, Finset.mem_univ _⟩⟩
      · intro ab hab
        obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
        have ha2 : ab.1 ≠ p.1.2 := (Finset.mem_erase.mp ha).1
        have ha1 : ab.1 ≠ p.1.1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
        have hb2 : ab.2 ≠ p.1.2 := (Finset.mem_erase.mp hb).1
        have hb1 : ab.2 ≠ p.1.1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb)).1
        refine ⟨⟨ab, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · rintro (heq | heq)
          · exact ha1 (congrArg Prod.fst heq)
          · exact ha2 (congrArg Prod.fst heq)
        · push Not; exact ⟨ha1, hb2, ha2, hb1⟩
    rw [hbij, Finset.offDiag_card, hS]
  have hAB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1
  have hAC : Disjoint A C := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1
  have hBC : Disjoint B C := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
  have hunion : A ∪ B ∪ C = Finset.univ := by
    ext r
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    tauto
  have htot : A.card + B.card + C.card = 56 := by
    rw [← Finset.card_union_of_disjoint hAB,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), hunion,
      Finset.card_univ, card_distinct_pairs_fin8]
  exact ⟨hA, show B.card = 24 by omega, hC⟩

private lemma e7_sum_poly_even {q : ℝ[X]} (hq2 : q.eval (-1) = q.eval 1)
    (hqh : q.eval (-(1 / 2)) = q.eval (1 / 2))
    (hbal : 2 * q.eval 1 + 64 * q.eval (1 / 2) + 60 * q.eval 0 = 0) :
    ∀ x ∈ e7Roots126, ∑ y ∈ e7Roots126,
      q.eval ⟪(x : EuclideanSpace ℝ (Fin 7)), (y : EuclideanSpace ℝ (Fin 7))⟫_ℝ = 0 := by
  classical
  have hinjA : Function.Injective (fun p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2} ↦
      sphere6EquivH.symm (e7TypeAPtH p)) :=
    fun _ _ h ↦ e7TypeAPtH_injective (sphere6EquivH.symm.injective h)
  have hinjB : Function.Injective (fun I : {S : Finset (Fin 8) // S.card = 4} ↦
      sphere6EquivH.symm (e7TypeBPtH I)) :=
    fun _ _ h ↦ e7TypeBPtH_injective (sphere6EquivH.symm.injective h)
  have hsum_split : ∀ x : EuclideanSphere 7,
      ∑ y ∈ e7Roots126, q.eval ⟪(x : EuclideanSpace ℝ (Fin 7)), (y : EuclideanSpace ℝ (Fin 7))⟫_ℝ =
        (∑ p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2},
            q.eval ⟪((sphere6EquivH x).1 : EuclideanSpace ℝ (Fin 8)),
              ((e7TypeAPtH p).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ) +
          (∑ J : {S : Finset (Fin 8) // S.card = 4},
            q.eval ⟪((sphere6EquivH x).1 : EuclideanSpace ℝ (Fin 8)),
              ((e7TypeBPtH J).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ) := by
    intro x
    rw [e7Roots126_def, Finset.sum_union disjoint_e7TypeA_e7TypeB, e7TypeA_def, e7TypeB_def,
      Finset.sum_image (fun _ _ _ _ h ↦ hinjA h), Finset.sum_image (fun _ _ _ _ h ↦ hinjB h)]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      rw [← inner_sphere6EquivH, sphere6EquivH.apply_symm_apply]
  have hA_val : ∀ (p r : {p : Fin 8 × Fin 8 // p.1 ≠ p.2}),
      q.eval ⟪((e7TypeAPtH p).1 : EuclideanSpace ℝ (Fin 8)),
        ((e7TypeAPtH r).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ =
      if r.1 = p.1 ∨ r.1 = (p.1.2, p.1.1) then q.eval 1
      else if r.1.1 = p.1.1 ∨ r.1.2 = p.1.2 ∨ r.1.1 = p.1.2 ∨ r.1.2 = p.1.1 then q.eval (1 / 2)
      else q.eval 0 := by
    intro p r
    rw [inner_e7TypeA_H]
    simp only [coe_e7TypeAPtH, e7TypeAVecH_apply]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hdiv : ∀ a b : ℝ, (a / Real.sqrt 2 - b / Real.sqrt 2) / Real.sqrt 2 = (a - b) / 2 := by
      intro a b; rw [← sub_div, div_div, h2]
    rw [hdiv]
    by_cases h1 : r.1.1 = p.1.1 <;> by_cases h2' : r.1.2 = p.1.2 <;>
      by_cases h3 : r.1.1 = p.1.2 <;> by_cases h4 : r.1.2 = p.1.1
    all_goals
      try exact absurd (h1.symm.trans h3) p.2
      try exact absurd (h4.symm.trans h2') p.2
      try exact absurd (h1.trans h4.symm) r.2
      try exact absurd (h3.trans h2'.symm) r.2
    all_goals simp only [h1, h2', h3, h4, p.2, p.2.symm, ↓reduceIte, Prod.ext_iff, and_true,
      and_false, or_true, or_false]
    all_goals norm_num
    all_goals first | exact hq2 | exact hqh
  have hAB_val : ∀ (p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2}) (J : {S : Finset (Fin 8) // S.card = 4}),
      q.eval ⟪((e7TypeAPtH p).1 : EuclideanSpace ℝ (Fin 8)),
        ((e7TypeBPtH J).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ =
      if (p.1.1 ∈ J.1) ≠ (p.1.2 ∈ J.1) then q.eval (1 / 2) else q.eval 0 := by
    intro p J
    rw [real_inner_comm, inner_e7TypeA_H]
    simp only [coe_e7TypeBPtH, e7TypeBVecH_apply]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hdiv : ∀ a b : ℝ,
        (a / (2 * Real.sqrt 2) - b / (2 * Real.sqrt 2)) / Real.sqrt 2 = (a - b) / 4 := by
      intro a b; rw [← sub_div, div_div, mul_assoc, h2]; ring
    rw [hdiv]
    by_cases h1 : p.1.1 ∈ J.1 <;> by_cases h2' : p.1.2 ∈ J.1
    · simp [h1, h2']
    · simp only [h1, h2', ↓reduceIte, ne_eq, eq_iff_iff, true_iff, not_false_eq_true]; norm_num
    · simp only [h1, h2', ↓reduceIte, ne_eq, eq_iff_iff, false_iff]
      norm_num; exact hqh
    · simp [h1, h2']
  have hB_counts : ∀ I : {S : Finset (Fin 8) // S.card = 4},
      (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
          (I.1 ∩ J.1).card = 4 ∨ (I.1 ∩ J.1).card = 0).card = 2 ∧
        (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
          (I.1 ∩ J.1).card = 3 ∨ (I.1 ∩ J.1).card = 1).card = 32 ∧
        (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
          (I.1 ∩ J.1).card = 2).card = 36 := by
    intro I
    have hcard : ∀ k : ℕ,
        (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
            (I.1 ∩ J.1).card = k).card =
          (I.1.powersetCard k ×ˢ (Finset.univ \ I.1).powersetCard (4 - k)).card := by
      intro k
      refine Finset.card_bij (fun J _ ↦ (I.1 ∩ J.1, J.1 \ I.1)) ?_ ?_ ?_
      · intro J hJ
        have hk := (Finset.mem_filter.mp hJ).2
        refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hk⟩,
          Finset.mem_powersetCard.mpr
            ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, ?_⟩⟩
        change (J.1 \ I.1).card = 4 - k
        have hu := Finset.card_inter_add_card_sdiff J.1 I.1
        rw [Finset.inter_comm] at hu; have hJ4 := J.2; omega
      · intro J₁ _ J₂ _ heq
        have h1 : I.1 ∩ J₁.1 = I.1 ∩ J₂.1 := congrArg Prod.fst heq
        have h2 : J₁.1 \ I.1 = J₂.1 \ I.1 := congrArg Prod.snd heq
        apply Subtype.ext
        rw [← Finset.sdiff_union_inter J₁.1 I.1, Finset.inter_comm J₁.1 I.1, h1, h2,
          Finset.inter_comm I.1 J₂.1, Finset.sdiff_union_inter]
      · intro ⟨A, B⟩ hAB
        obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
        obtain ⟨hAI, hAc⟩ := Finset.mem_powersetCard.mp hA
        obtain ⟨hBI, hBc⟩ := Finset.mem_powersetCard.mp hB
        have hdisj : Disjoint A B := Disjoint.mono hAI hBI disjoint_sdiff_self_right
        have hAB_card : (A ∪ B).card = 4 := by
          rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]
          have : k ≤ 4 := hAc ▸ (Finset.card_le_card hAI).trans I.2.le
          omega
        refine ⟨⟨A ∪ B, hAB_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hint : I.1 ∩ (A ∪ B) = A := by
            ext u; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨huI, hu⟩ ↦
              hu.resolve_right (fun huB ↦ (Finset.mem_sdiff.mp (hBI huB)).2 huI),
              fun huA ↦ ⟨hAI huA, Or.inl huA⟩⟩
          rw [hint, hAc]
        · refine Prod.ext ?_ ?_
          · ext u; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨huI, hu⟩ ↦
              hu.resolve_right (fun huB ↦ (Finset.mem_sdiff.mp (hBI huB)).2 huI),
              fun huA ↦ ⟨hAI huA, Or.inl huA⟩⟩
          · ext u; simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨hu, huI⟩ ↦ hu.resolve_left (fun huA ↦ huI (hAI huA)),
              fun huB ↦ ⟨Or.inr huB, (Finset.mem_sdiff.mp (hBI huB)).2⟩⟩
    have hcomp : (Finset.univ \ I.1).card = 4 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, I.2]
    have hval : ∀ k, (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
        (I.1 ∩ J.1).card = k).card = Nat.choose 4 k * Nat.choose 4 (4 - k) := by
      intro k; rw [hcard k, Finset.card_product, Finset.card_powersetCard,
        Finset.card_powersetCard, I.2, hcomp]
    refine ⟨?_, ?_, by rw [hval 2]; decide⟩
    · rw [Finset.filter_or, Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h4 h0 ↦ by omega), hval 4, hval 0]; decide
    · rw [Finset.filter_or, Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h3 h1 ↦ by omega), hval 3, hval 1]; decide
  intro x hx
  rw [hsum_split x]
  rw [e7Roots126_def, Finset.mem_union, e7TypeA_def, e7TypeB_def] at hx
  rcases hx with hxA | hxB
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxA
    rw [sphere6EquivH.apply_symm_apply]
    simp_rw [hA_val p, hAB_val p]
    have hS1 : ∑ r : {r : Fin 8 × Fin 8 // r.1 ≠ r.2},
        (if r.1 = p.1 ∨ r.1 = (p.1.2, p.1.1) then q.eval 1
        else if r.1.1 = p.1.1 ∨ r.1.2 = p.1.2 ∨ r.1.1 = p.1.2 ∨ r.1.2 = p.1.1 then q.eval (1 / 2)
        else q.eval 0) = 2 * q.eval 1 + 24 * q.eval (1 / 2) + 30 * q.eval 0 := by
      obtain ⟨hc1, hc2, hc3⟩ := card_typeA_partition p
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        Finset.filter_filter, Finset.filter_filter, hc1, hc2, hc3]
      norm_num; ring
    have hS2 : ∑ J : {S : Finset (Fin 8) // S.card = 4},
        (if (p.1.1 ∈ J.1) ≠ (p.1.2 ∈ J.1) then q.eval (1 / 2) else q.eval 0) =
        40 * q.eval (1 / 2) + 30 * q.eval 0 := by
      have hc40 : (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
          (p.1.1 ∈ J.1) ≠ (p.1.2 ∈ J.1)).card = 40 := by
        have hpart : (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
              (p.1.1 ∈ J.1) ≠ (p.1.2 ∈ J.1)) =
            (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
              p.1.1 ∈ J.1 ∧ p.1.2 ∉ J.1) ∪
            (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
              p.1.1 ∉ J.1 ∧ p.1.2 ∈ J.1) := by
          ext J; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : p.1.1 ∈ J.1 <;> by_cases h2 : p.1.2 ∈ J.1 <;> simp [h1, h2]
        have h20 : ∀ a b : Fin 8, a ≠ b →
            (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
              a ∈ J.1 ∧ b ∉ J.1).card = 20 := by
          intro a b hab
          have hbij : (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
              a ∈ J.1 ∧ b ∉ J.1).card =
              ((Finset.univ.erase a |>.erase b).powersetCard 3).card := by
            refine Finset.card_bij (fun J _ ↦ J.1.erase a) ?_ ?_ ?_
            · intro J hJ
              obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hJ).2
              refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem ha, J.2]⟩
              intro u hu
              refine Finset.mem_erase.mpr ⟨fun hub ↦ hb (hub ▸ Finset.mem_of_mem_erase hu),
                Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hu, Finset.mem_univ u⟩⟩
            · intro J₁ hJ₁ J₂ hJ₂ heq
              apply Subtype.ext
              rw [← Finset.insert_erase (Finset.mem_filter.mp hJ₁).2.1, heq,
                Finset.insert_erase (Finset.mem_filter.mp hJ₂).2.1]
            · intro S hS
              obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
              have haS : a ∉ S := fun ha ↦
                (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hSsub ha))).1 rfl
              have hbS : b ∉ S := fun hb ↦ (Finset.mem_erase.mp (hSsub hb)).1 rfl
              refine ⟨⟨insert a S, by rw [Finset.card_insert_of_notMem haS, hScard]⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self a S,
                  fun h ↦ (Finset.mem_insert.mp h).elim hab.symm hbS⟩,
                Finset.erase_insert haS⟩
          have h6 : (Finset.univ.erase a |>.erase b).card = 6 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
              Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
          rw [hbij, Finset.card_powersetCard, h6]; decide
        rw [hpart, Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1), h20 p.1.1 p.1.2 p.2,
          show (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
              p.1.1 ∉ J.1 ∧ p.1.2 ∈ J.1) =
            (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
              p.1.2 ∈ J.1 ∧ p.1.1 ∉ J.1) by ext J; simp [and_comm],
          h20 p.1.2 p.1.1 p.2.symm]
      have hc30 : (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
          ¬ ((p.1.1 ∈ J.1) ≠ (p.1.2 ∈ J.1))).card = 30 := by
        have heq : (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
            ¬ ((p.1.1 ∈ J.1) ≠ (p.1.2 ∈ J.1))) =
            Finset.univ \ (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
              (p.1.1 ∈ J.1) ≠ (p.1.2 ∈ J.1)) := by ext J; simp
        rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_four_subsets_fin8,
          hc40]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hc40, hc30]
      norm_num
    rw [hS1, hS2]; linarith
  · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hxB
    rw [sphere6EquivH.apply_symm_apply]
    have hBA : ∀ p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2},
        q.eval ⟪((e7TypeBPtH I).1 : EuclideanSpace ℝ (Fin 8)),
          ((e7TypeAPtH p).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ =
        if (p.1.1 ∈ I.1) ≠ (p.1.2 ∈ I.1) then q.eval (1 / 2) else q.eval 0 := fun p ↦ by
      rw [real_inner_comm]; exact hAB_val p I
    have hBB : ∀ J : {S : Finset (Fin 8) // S.card = 4},
        q.eval ⟪((e7TypeBPtH I).1 : EuclideanSpace ℝ (Fin 8)),
          ((e7TypeBPtH J).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ =
        if (I.1 ∩ J.1).card = 4 ∨ (I.1 ∩ J.1).card = 0 then q.eval 1
        else if (I.1 ∩ J.1).card = 3 ∨ (I.1 ∩ J.1).card = 1 then q.eval (1 / 2)
        else q.eval 0 := by
      intro J
      rw [inner_e7TypeB_e7TypeB]
      have hle : (I.1 ∩ J.1).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans I.2.le
      rcases (by omega : (I.1 ∩ J.1).card = 0 ∨ (I.1 ∩ J.1).card = 1 ∨ (I.1 ∩ J.1).card = 2 ∨
          (I.1 ∩ J.1).card = 3 ∨ (I.1 ∩ J.1).card = 4) with h0 | h1 | h2 | h3 | h4
      · rw [h0]; norm_num; exact hq2
      · rw [h1]; norm_num; exact hqh
      · rw [h2]; norm_num
      · rw [h3]; norm_num
      · rw [h4]; norm_num
    simp_rw [hBA, hBB]
    have hS1 : ∑ p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2},
        (if (p.1.1 ∈ I.1) ≠ (p.1.2 ∈ I.1) then q.eval (1 / 2) else q.eval 0) =
        32 * q.eval (1 / 2) + 24 * q.eval 0 := by
      have hc32 : (Finset.univ.filter fun p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2} ↦
          (p.1.1 ∈ I.1) ≠ (p.1.2 ∈ I.1)).card = 32 := by
        have hcomp : (Finset.univ \ I.1).card = 4 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, I.2]
        have hbij : (Finset.univ.filter fun p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2} ↦
              (p.1.1 ∈ I.1) ≠ (p.1.2 ∈ I.1)).card =
            (I.1 ×ˢ (Finset.univ \ I.1)).card + ((Finset.univ \ I.1) ×ˢ I.1).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦
            (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).1).2 (Finset.mem_product.mp h1).1)]
          refine Finset.card_bij (fun p _ ↦ p.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
          · intro p hp
            have hne := (Finset.mem_filter.mp hp).2
            rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_sdiff,
              Finset.mem_sdiff]
            by_cases h1 : p.1.1 ∈ I.1 <;> by_cases h2 : p.1.2 ∈ I.1 <;> simp_all
          · intro ⟨a, b⟩ hab
            have hne : a ≠ b := by
              rcases Finset.mem_union.mp hab with h | h
              · exact fun heq ↦ (Finset.mem_sdiff.mp (Finset.mem_product.mp h).2).2
                  (heq ▸ (Finset.mem_product.mp h).1)
              · exact fun heq ↦ (Finset.mem_sdiff.mp (Finset.mem_product.mp h).1).2
                  (heq ▸ (Finset.mem_product.mp h).2)
            refine ⟨⟨(a, b), hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rcases Finset.mem_union.mp hab with h | h
            · simp [(Finset.mem_product.mp h).1,
                (Finset.mem_sdiff.mp (Finset.mem_product.mp h).2).2]
            · simp [(Finset.mem_sdiff.mp (Finset.mem_product.mp h).1).2,
                (Finset.mem_product.mp h).2]
        rw [hbij, Finset.card_product, Finset.card_product, I.2, hcomp]
      have hc24 : (Finset.univ.filter fun p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2} ↦
          ¬ ((p.1.1 ∈ I.1) ≠ (p.1.2 ∈ I.1))).card = 24 := by
        have heq : (Finset.univ.filter fun p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2} ↦
            ¬ ((p.1.1 ∈ I.1) ≠ (p.1.2 ∈ I.1))) =
            Finset.univ \ (Finset.univ.filter fun p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2} ↦
              (p.1.1 ∈ I.1) ≠ (p.1.2 ∈ I.1)) := by ext p; simp
        rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_distinct_pairs_fin8,
          hc32]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hc32, hc24]
      norm_num
    have hS2 : ∑ J : {S : Finset (Fin 8) // S.card = 4},
        (if (I.1 ∩ J.1).card = 4 ∨ (I.1 ∩ J.1).card = 0 then q.eval 1
        else if (I.1 ∩ J.1).card = 3 ∨ (I.1 ∩ J.1).card = 1 then q.eval (1 / 2)
        else q.eval 0) = 2 * q.eval 1 + 32 * q.eval (1 / 2) + 36 * q.eval 0 := by
      obtain ⟨h2, h32, h36⟩ := hB_counts I
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        Finset.filter_filter, Finset.filter_filter, h2]
      have hf1 : (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
          ¬ ((I.1 ∩ J.1).card = 4 ∨ (I.1 ∩ J.1).card = 0) ∧
            ((I.1 ∩ J.1).card = 3 ∨ (I.1 ∩ J.1).card = 1)) =
          Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
            (I.1 ∩ J.1).card = 3 ∨ (I.1 ∩ J.1).card = 1 := by
        ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hf2 : (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
          ¬ ((I.1 ∩ J.1).card = 4 ∨ (I.1 ∩ J.1).card = 0) ∧
            ¬ ((I.1 ∩ J.1).card = 3 ∨ (I.1 ∩ J.1).card = 1)) =
          Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 4} ↦
            (I.1 ∩ J.1).card = 2 := by
        ext J
        have hle : (I.1 ∩ J.1).card ≤ 4 :=
          (Finset.card_le_card Finset.inter_subset_left).trans I.2.le
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hf1, hf2, h32, h36]; norm_num; ring
    rw [hS1, hS2]; linarith

/-- The $E_7$ root configuration $\overline{\omega}_{126}$ is a spherical $5$-design on $S^6$. -/
theorem isSphericalDesignSet_e7Roots126 : IsSphericalDesignSet 5 e7Roots126 := by
  have hne : e7Roots126.Nonempty := Finset.card_pos.mp (by rw [card_e7Roots126]; omega)
  rw [isSphericalDesignSet_iff_sum_gegenbauer_eq_zero (by omega : 1 ≤ 6) hne]
  intro k hk1 hk5
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨0, rfl⟩
      antipodalConfig_e7Roots126
  · refine Finset.sum_eq_zero (e7_sum_poly_even ?_ ?_ ?_)
    · rw [eval_sphericalGegenbauerPoly_two (by omega), eval_sphericalGegenbauerPoly_two (by omega)]
      norm_num
    · rw [eval_sphericalGegenbauerPoly_two (by omega), eval_sphericalGegenbauerPoly_two (by omega)]
      norm_num
    · simp only [eval_sphericalGegenbauerPoly_two (by omega : 1 ≤ 6)]; norm_num
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨1, rfl⟩
      antipodalConfig_e7Roots126
  · refine Finset.sum_eq_zero (e7_sum_poly_even ?_ ?_ ?_)
    · rw [eval_sphericalGegenbauerPoly_four (by omega),
        eval_sphericalGegenbauerPoly_four (by omega)]
      norm_num
    · rw [eval_sphericalGegenbauerPoly_four (by omega),
        eval_sphericalGegenbauerPoly_four (by omega)]
      norm_num
    · simp only [eval_sphericalGegenbauerPoly_four (by omega : 1 ≤ 6)]; norm_num
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨2, rfl⟩
      antipodalConfig_e7Roots126

/-! ### 2. Mutual Duality on $S^6$ (Lemmas 10.1 and 10.2) -/

private lemma inner_kissing56_e7Roots126_mem {x : EuclideanSphere 7} (hx : x ∈ e7Roots126)
    {y : EuclideanSphere 7} (hy : y ∈ kissing56) :
    ⟪(x : EuclideanSpace ℝ (Fin 7)), (y : EuclideanSpace ℝ (Fin 7))⟫_ℝ ∈
      ({-1 / Real.sqrt 3, 0, 1 / Real.sqrt 3} : Finset ℝ) := by
  classical
  rw [kissing56_def, Finset.mem_image] at hy
  obtain ⟨⟨I, s⟩, _, rfl⟩ := hy
  rw [← inner_sphere6EquivH, sphere6EquivH.apply_symm_apply, inner_H_kissing56PtH]
  obtain ⟨i, j, hij, hIeq⟩ := Finset.card_eq_two.mp I.2
  have hsumI : ∑ b ∈ I.1, (sphere6EquivH x).1.1 b =
      (sphere6EquivH x).1.1 i + (sphere6EquivH x).1.1 j := by
    rw [hIeq, Finset.sum_pair hij]
  rw [hsumI]
  have hrt : (2 / Real.sqrt 6) * (1 / Real.sqrt 2) = 1 / Real.sqrt 3 := by
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    rw [h6]; field_simp [h2ne, h3ne]; linarith
  have hmem_pm : ∀ v : ℝ, v = -1 / Real.sqrt 2 ∨ v = 0 ∨ v = 1 / Real.sqrt 2 →
      -(if s then (-1 : ℝ) else 1) * (2 / Real.sqrt 6) * v ∈
        ({-1 / Real.sqrt 3, 0, 1 / Real.sqrt 3} : Finset ℝ) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hv with rfl | rfl | rfl
    · cases s
      · right; right; simp only [Bool.false_eq_true, ↓reduceIte]; linear_combination hrt
      · left; simp only [↓reduceIte]; linear_combination -hrt
    · simp
    · cases s
      · left; simp only [Bool.false_eq_true, ↓reduceIte]; linear_combination -hrt
      · right; right; simp only [↓reduceIte]; linear_combination hrt
  refine hmem_pm _ ?_
  rw [e7Roots126_def, Finset.mem_union, e7TypeA_def, e7TypeB_def] at hx
  rcases hx with hxA | hxB
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxA
    rw [sphere6EquivH.apply_symm_apply]
    have hval : ∀ b : Fin 8, e7TypeAVecH p.1.1 p.1.2 b =
        if b = p.1.1 then 1 / Real.sqrt 2 else if b = p.1.2 then -1 / Real.sqrt 2 else 0 := by
      intro b; rw [e7TypeAVecH_apply]; split_ifs <;> ring
    simp_rw [coe_e7TypeAPtH, hval]
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact absurd (h1.trans h2.symm) hij
    · right; left; ring
    · right; right; ring
    · right; left; ring
    · exact absurd (h4.trans h6.symm) hij
    · left; ring
    · right; right; ring
    · left; ring
    · right; left; ring
  · obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hxB
    rw [sphere6EquivH.apply_symm_apply]
    simp only [coe_e7TypeBPtH, e7TypeBVecH_apply]
    by_cases hi : i ∈ J.1 <;> by_cases hj : j ∈ J.1 <;> simp only [hi, hj, ↓reduceIte]
    · right; right; ring
    · right; left; ring
    · right; left; ring
    · left; ring

private lemma e7Roots126_subset_dualConfig_kissing56 :
    (e7Roots126 : Set (EuclideanSphere 7)) ⊆ dualConfig 3 kissing56 := by
  intro x hx
  rw [mem_dualConfig]
  have hsub : dotProductSet x kissing56 ⊆ {-1 / Real.sqrt 3, 0, 1 / Real.sqrt 3} := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_dotProductSet.mp ht
    exact inner_kissing56_e7Roots126_mem hx hy
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_le_two) 1))

private lemma kissing56_subset_dualConfig_e7Roots126 :
    (kissing56 : Set (EuclideanSphere 7)) ⊆ dualConfig 3 e7Roots126 := by
  intro y hy
  rw [mem_dualConfig]
  have hsub : dotProductSet y e7Roots126 ⊆ {-1 / Real.sqrt 3, 0, 1 / Real.sqrt 3} := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_dotProductSet.mp ht
    rw [real_inner_comm]
    exact inner_kissing56_e7Roots126_mem hx hy
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_le_two) 1))

/-- The kissing configuration $\overline{\omega}_{56}$ on $S^6$ is $3$-stiff. -/
theorem isStiffConfig_kissing56 : IsStiffConfig 3 kissing56 := by
  rw [isStiffConfig_iff]
  have hne : e7Roots126.Nonempty := Finset.card_pos.mp (by rw [card_e7Roots126]; omega)
  obtain ⟨x, hx⟩ := hne
  exact ⟨by omega, isSphericalDesignSet_kissing56, ⟨x, e7Roots126_subset_dualConfig_kissing56 hx⟩⟩

/-- The $E_7$ root configuration $\overline{\omega}_{126}$ on $S^6$ is $3$-stiff. -/
theorem isStiffConfig_e7Roots126 : IsStiffConfig 3 e7Roots126 := by
  rw [isStiffConfig_iff]
  have hne : kissing56.Nonempty := Finset.card_pos.mp (by rw [card_kissing56]; omega)
  obtain ⟨y, hy⟩ := hne
  exact ⟨by omega, isSphericalDesignSet_e7Roots126, ⟨y, kissing56_subset_dualConfig_e7Roots126 hy⟩⟩

private lemma sqrt_three_div_nine :
    Real.sqrt (3 / (((6 : ℕ) : ℝ) + 3)) = 1 / Real.sqrt 3 := by
  rw [show (3 : ℝ) / (((6 : ℕ) : ℝ) + 3) = 1 / 3 by norm_num, Real.sqrt_div zero_le_one,
    Real.sqrt_one]

/-- **Lemma 10.1**: the dual configuration $\mathcal{D}_3(\overline{\omega}_{56})$
on $S^6$ is precisely the $E_7$ root configuration $\overline{\omega}_{126}$. -/
theorem dualConfig_kissing56 : dualConfig 3 kissing56 = (e7Roots126 : Set (EuclideanSphere 7)) := by
  classical
  refine Set.Subset.antisymm ?_ e7Roots126_subset_dualConfig_kissing56
  intro z hz
  have hdot := dotProductSet_eq_of_isStiffConfig_three (by omega : 1 ≤ 6)
    isStiffConfig_kissing56 hz
  rw [sqrt_three_div_nine] at hdot
  set x : ZeroSumSphere6 := sphere6EquivH z
  set a : ℝ := 1 / Real.sqrt 2
  have ha_pos : 0 < a := by positivity
  -- Equation (V1): for every i ≠ j, x_i + x_j ∈ {-a, 0, a}
  have hV1 : ∀ i j : Fin 8, i ≠ j → x.1.1 i + x.1.1 j = -a ∨ x.1.1 i + x.1.1 j = 0 ∨
      x.1.1 i + x.1.1 j = a := by
    intro i j hij
    let I : {S : Finset (Fin 8) // S.card = 2} := ⟨{i, j}, Finset.card_pair hij⟩
    have hmem : sphere6EquivH.symm (kissing56PtH I false) ∈ kissing56 := by
      rw [kissing56_def]
      exact Finset.mem_image.mpr ⟨(I, false), Finset.mem_univ _, rfl⟩
    have htin : ⟪(z : EuclideanSpace ℝ (Fin 7)),
        (sphere6EquivH.symm (kissing56PtH I false) : EuclideanSpace ℝ (Fin 7))⟫_ℝ ∈
        dotProductSet z kissing56 := mem_dotProductSet.mpr ⟨_, hmem, rfl⟩
    rw [hdot, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      ← inner_sphere6EquivH, sphere6EquivH.apply_symm_apply] at htin
    change ⟪(x.1 : EuclideanSpace ℝ (Fin 8)),
        ((kissing56PtH I false).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ = _ ∨ _ at htin
    rw [inner_H_kissing56PtH] at htin
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Finset.sum_pair hij, I] at htin
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hrt : (2 / Real.sqrt 6) * a = 1 / Real.sqrt 3 := by
      dsimp only [a]; rw [h6]
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [h2ne, h3ne]; linarith
    have hc_ne : (2 / Real.sqrt 6 : ℝ) ≠ 0 := by positivity
    rcases htin with h1 | h2' | h3
    · right; right
      apply mul_left_cancel₀ hc_ne
      linarith [hrt]
    · right; left
      have h0 : (2 / Real.sqrt 6) * (x.1.1 i + x.1.1 j) = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hc_ne
    · left
      apply mul_left_cancel₀ hc_ne
      linarith [hrt]
  let vals : Finset ℝ := Finset.univ.image (fun i : Fin 8 ↦ x.1.1 i)
  have hnorm_sq : ∑ i : Fin 8, (x.1.1 i) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x.1.1
    rw [mem_sphere_zero_iff_norm.mp x.1.2, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hcard_ge2 : 2 ≤ vals.card := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < vals.card :=
      Finset.card_pos.mpr ⟨x.1.1 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    have h1 : vals.card = 1 := by omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
    have hall : ∀ i : Fin 8, x.1.1 i = c := fun i ↦
      Finset.mem_singleton.mp (hc ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hsum0 : ∑ i : Fin 8, x.1.1 i = 0 := x.2
    simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum0
    have hc0 : c = 0 := by norm_num at hsum0; exact hsum0
    simp_rw [hall, hc0] at hnorm_sq
    norm_num at hnorm_sq
  by_cases hge3 : 3 ≤ vals.card
  · -- Case 1: at least 3 distinct coordinate values x_k < x_l < x_m
    obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, h12, h23⟩ :
        ∃ v₁ ∈ vals, ∃ v₂ ∈ vals, ∃ v₃ ∈ vals, v₁ < v₂ ∧ v₂ < v₃ := by
      let e := vals.orderEmbOfFin rfl
      exact ⟨e ⟨0, by omega⟩, vals.orderEmbOfFin_mem rfl _,
        e ⟨1, by omega⟩, vals.orderEmbOfFin_mem rfl _,
        e ⟨2, by omega⟩, vals.orderEmbOfFin_mem rfl _,
        e.strictMono (Fin.mk_lt_mk.mpr (by omega)),
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))⟩
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hv₁
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hv₂
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hv₃
    have hkl : k ≠ l := fun h ↦ by subst h; linarith
    have hkm : k ≠ m := fun h ↦ by subst h; linarith
    have hlm : l ≠ m := fun h ↦ by subst h; linarith
    have h1 := hV1 k l hkl
    have h2 := hV1 k m hkm
    have h3 := hV1 l m hlm
    have hxk : x.1.1 k = -a := by rcases h1 with _ | _ | _ <;> rcases h2 with _ | _ | _ <;>
      rcases h3 with _ | _ | _ <;> linarith
    have hxl : x.1.1 l = 0 := by rcases h1 with _ | _ | _ <;> rcases h2 with _ | _ | _ <;>
      rcases h3 with _ | _ | _ <;> linarith
    have hxm : x.1.1 m = a := by rcases h1 with _ | _ | _ <;> rcases h2 with _ | _ | _ <;>
      rcases h3 with _ | _ | _ <;> linarith
    have hother : ∀ i : Fin 8, i ≠ k → i ≠ m → x.1.1 i = 0 := by
      intro i hik him
      rcases lt_trichotomy (x.1.1 i) 0 with hneg | hzero | hpos
      · rcases hV1 i k hik with h | h | h <;> linarith
      · exact hzero
      · rcases hV1 i m him with h | h | h <;> linarith
    have hx_eq : x = e7TypeAPtH ⟨(m, k), hkm.symm⟩ := by
      apply Subtype.ext; apply Subtype.ext; ext i
      simp only [coe_e7TypeAPtH, e7TypeAVecH_apply]
      by_cases him : i = m
      · subst him; simp [hxm, a]
      · by_cases hik : i = k
        · subst hik; simp [him, hxk, a, neg_div]
        · simp [him, hik, hother i hik him]
    rw [Finset.mem_coe, e7Roots126_def, Finset.mem_union, e7TypeA_def]
    refine Or.inl (Finset.mem_image.mpr ⟨⟨(m, k), hkm.symm⟩, Finset.mem_univ _, ?_⟩)
    rw [← hx_eq]; exact sphere6EquivH.symm_apply_apply z
  · -- Case 2: exactly 2 distinct coordinate values b < c
    have hcard2 : vals.card = 2 := by omega
    let e := vals.orderEmbOfFin hcard2
    set b : ℝ := e ⟨0, by omega⟩
    set c : ℝ := e ⟨1, by omega⟩
    have hbc : b < c := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hvals_eq : ∀ i : Fin 8, x.1.1 i = b ∨ x.1.1 i = c := by
      intro i
      have hmem : x.1.1 i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨idx, hidx⟩ := hmem
      fin_cases idx
      · exact Or.inl hidx.symm
      · exact Or.inr hidx.symm
    let S_b := Finset.univ.filter fun i : Fin 8 ↦ x.1.1 i = b
    let S_c := Finset.univ.filter fun i : Fin 8 ↦ x.1.1 i = c
    have hSb_pos : 1 ≤ S_b.card := by
      have hb_mem : b ∈ vals := vals.orderEmbOfFin_mem hcard2 ⟨0, by omega⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb_mem
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hSc_pos : 1 ≤ S_c.card := by
      have hc_mem : c ∈ vals := vals.orderEmbOfFin_mem hcard2 ⟨1, by omega⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc_mem
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hdisj : Disjoint S_b S_c :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hbc.ne (h1.symm.trans h2)
    have hunion : S_b ∪ S_c = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        S_b, S_c]
      exact hvals_eq i
    have hsum_card : S_b.card + S_c.card = 8 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hsum0 : (S_b.card : ℝ) * b + (S_c.card : ℝ) * c = 0 := by
      have hs : ∑ i ∈ S_b ∪ S_c, x.1.1 i = 0 := by rw [hunion]; exact x.2
      rw [Finset.sum_union hdisj] at hs
      have h1 : ∑ i ∈ S_b, x.1.1 i = (S_b.card : ℝ) * b := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
          nsmul_eq_mul]
      have h2 : ∑ i ∈ S_c, x.1.1 i = (S_c.card : ℝ) * c := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
          nsmul_eq_mul]
      linarith
    have hSb_ge2 : 2 ≤ S_b.card := by
      by_contra hlt
      have hSb1 : S_b.card = 1 := by omega
      have hSc7 : S_c.card = 7 := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S_b.card)
      obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < S_c.card)
      have hxi : x.1.1 i = b := (Finset.mem_filter.mp hi).2
      have hxj1 : x.1.1 j₁ = c := (Finset.mem_filter.mp hj₁).2
      have hxj2 : x.1.1 j₂ = c := (Finset.mem_filter.mp hj₂).2
      have hij1 : i ≠ j₁ := fun h ↦ hbc.ne (hxi.symm.trans (h ▸ hxj1))
      have hb_eq : b = -7 * c := by rw [hSb1, hSc7] at hsum0; push_cast at hsum0; linarith
      have hc_pos : 0 < c := by linarith
      rcases hV1 i j₁ hij1 with h | h | h <;> rcases hV1 j₁ j₂ hj12 with h' | h' | h' <;> linarith
    have hSc_ge2 : 2 ≤ S_c.card := by
      by_contra hlt
      have hSc1 : S_c.card = 1 := by omega
      have hSb7 : S_b.card = 7 := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S_c.card)
      obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < S_b.card)
      have hxi : x.1.1 i = c := (Finset.mem_filter.mp hi).2
      have hxj1 : x.1.1 j₁ = b := (Finset.mem_filter.mp hj₁).2
      have hxj2 : x.1.1 j₂ = b := (Finset.mem_filter.mp hj₂).2
      have hij1 : i ≠ j₁ := fun h ↦ hbc.ne' (hxi.symm.trans (h ▸ hxj1))
      have hc_eq : c = -7 * b := by rw [hSb7, hSc1] at hsum0; push_cast at hsum0; linarith
      have hb_neg : b < 0 := by linarith
      rcases hV1 i j₁ hij1 with h | h | h <;> rcases hV1 j₁ j₂ hj12 with h' | h' | h' <;> linarith
    obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < S_b.card)
    obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < S_c.card)
    have hxi1 : x.1.1 i₁ = b := (Finset.mem_filter.mp hi₁).2
    have hxi2 : x.1.1 i₂ = b := (Finset.mem_filter.mp hi₂).2
    have hxj1 : x.1.1 j₁ = c := (Finset.mem_filter.mp hj₁).2
    have hxj2 : x.1.1 j₂ = c := (Finset.mem_filter.mp hj₂).2
    have h1 : b + b = -a ∨ b + b = 0 ∨ b + b = a := by
      have := hV1 i₁ i₂ hi12; rwa [hxi1, hxi2] at this
    have h3 : c + c = -a ∨ c + c = 0 ∨ c + c = a := by
      have := hV1 j₁ j₂ hj12; rwa [hxj1, hxj2] at this
    have hb_neg : b < 0 := by
      by_contra hbn; push Not at hbn
      have hc_pos : 0 < c := by linarith only [hbc, hbn]
      have hSb_nn : (0 : ℝ) ≤ (S_b.card : ℝ) := Nat.cast_nonneg _
      have hSc_pos_r : (0 : ℝ) < (S_c.card : ℝ) := by exact_mod_cast (by omega : 0 < S_c.card)
      nlinarith only [hsum0, hbn, hc_pos, hSb_nn, hSc_pos_r]
    have hc_pos : 0 < c := by
      by_contra hcn; push Not at hcn
      have hSb_pos_r : (0 : ℝ) < (S_b.card : ℝ) := by exact_mod_cast (by omega : 0 < S_b.card)
      have hSc_nn : (0 : ℝ) ≤ (S_c.card : ℝ) := Nat.cast_nonneg _
      nlinarith only [hsum0, hb_neg, hcn, hSb_pos_r, hSc_nn]
    have hb_val : b = -a / 2 := by
      rcases h1 with h | h | h <;> linarith only [h, hb_neg, ha_pos]
    have hc_val : c = a / 2 := by
      rcases h3 with h | h | h <;> linarith only [h, hc_pos, ha_pos]
    have hSc4 : S_c.card = 4 := by
      rw [hb_val, hc_val] at hsum0
      have hmul : ∀ sb sc : ℝ, sb * (-a / 2) + sc * (a / 2) = 0 → sc = sb := by
        intro sb sc h
        have h0 : (sc - sb) * (a / 2) = 0 := by linarith
        have := (mul_eq_zero.mp h0).resolve_right (by positivity)
        linarith
      have heq_r : (S_c.card : ℝ) = (S_b.card : ℝ) := hmul _ _ hsum0
      have heq_n : S_c.card = S_b.card := by exact_mod_cast heq_r
      omega
    have hx_eq : x = e7TypeBPtH ⟨S_c, hSc4⟩ := by
      apply Subtype.ext; apply Subtype.ext; ext i
      simp only [coe_e7TypeBPtH, e7TypeBVecH_apply]
      by_cases hi : i ∈ S_c
      · simp only [hi, ↓reduceIte]
        rw [(Finset.mem_filter.mp hi).2, hc_val]
        dsimp only [a]; ring
      · have hib : i ∈ S_b := by
          have : i ∈ S_b ∪ S_c := hunion.symm ▸ Finset.mem_univ i
          exact (Finset.mem_union.mp this).resolve_right hi
        simp only [hi, ↓reduceIte]
        rw [(Finset.mem_filter.mp hib).2, hb_val]
        dsimp only [a]; ring
    rw [Finset.mem_coe, e7Roots126_def, Finset.mem_union, e7TypeB_def]
    refine Or.inr (Finset.mem_image.mpr ⟨⟨S_c, hSc4⟩, Finset.mem_univ _, ?_⟩)
    rw [← hx_eq]; exact sphere6EquivH.symm_apply_apply z

/-- **Lemma 10.2**: the dual configuration $\mathcal{D}_3(\overline{\omega}_{126})$
on $S^6$ is precisely the kissing configuration $\overline{\omega}_{56}$. -/
theorem dualConfig_e7Roots126 :
    dualConfig 3 e7Roots126 = (kissing56 : Set (EuclideanSphere 7)) := by
  classical
  refine Set.Subset.antisymm ?_ kissing56_subset_dualConfig_e7Roots126
  intro z hz
  have hdot := dotProductSet_eq_of_isStiffConfig_three (by omega : 1 ≤ 6)
    isStiffConfig_e7Roots126 hz
  rw [sqrt_three_div_nine] at hdot
  set x : ZeroSumSphere6 := sphere6EquivH z
  -- For every i ≠ j, (x_i - x_j) / √2 ∈ {-1/√3, 0, 1/√3}
  have hdiff : ∀ i j : Fin 8, i ≠ j →
      (x.1.1 i - x.1.1 j) / Real.sqrt 2 = -(1 / Real.sqrt 3) ∨
        (x.1.1 i - x.1.1 j) / Real.sqrt 2 = 0 ∨
        (x.1.1 i - x.1.1 j) / Real.sqrt 2 = 1 / Real.sqrt 3 := by
    intro i j hij
    have hmem : sphere6EquivH.symm (e7TypeAPtH ⟨(i, j), hij⟩) ∈ e7Roots126 := by
      rw [e7Roots126_def, Finset.mem_union, e7TypeA_def]
      exact Or.inl (Finset.mem_image.mpr ⟨⟨(i, j), hij⟩, Finset.mem_univ _, rfl⟩)
    have htin : ⟪(z : EuclideanSpace ℝ (Fin 7)),
        (sphere6EquivH.symm (e7TypeAPtH ⟨(i, j), hij⟩) : EuclideanSpace ℝ (Fin 7))⟫_ℝ ∈
        dotProductSet z e7Roots126 := mem_dotProductSet.mpr ⟨_, hmem, rfl⟩
    rw [hdot, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      ← inner_sphere6EquivH, sphere6EquivH.apply_symm_apply] at htin
    change ⟪(x.1 : EuclideanSpace ℝ (Fin 8)),
        ((e7TypeAPtH ⟨(i, j), hij⟩).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ = _ ∨ _ at htin
    rw [inner_e7TypeA_H] at htin
    exact htin
  let vals : Finset ℝ := Finset.univ.image (fun i : Fin 8 ↦ x.1.1 i)
  have hnorm_sq : ∑ i : Fin 8, (x.1.1 i) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x.1.1
    rw [mem_sphere_zero_iff_norm.mp x.1.2, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hcard_le2 : vals.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    let e := vals.orderEmbOfFin rfl
    have hv1 : e ⟨0, by omega⟩ ∈ vals := vals.orderEmbOfFin_mem rfl _
    have hv2 : e ⟨1, by omega⟩ ∈ vals := vals.orderEmbOfFin_mem rfl _
    have hv3 : e ⟨2, by omega⟩ ∈ vals := vals.orderEmbOfFin_mem rfl _
    have h12 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have h23 : e ⟨1, by omega⟩ < e ⟨2, by omega⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hv1
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hv2
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hv3
    have hlk : l ≠ k := fun h ↦ by subst h; linarith
    have hmk : m ≠ k := fun h ↦ by subst h; linarith
    have hpos1 : 0 < (x.1.1 l - x.1.1 k) / Real.sqrt 2 := div_pos (by linarith) (by positivity)
    have hlt12 : (x.1.1 l - x.1.1 k) / Real.sqrt 2 < (x.1.1 m - x.1.1 k) / Real.sqrt 2 :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    have hrt3 : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
    rcases hdiff l k hlk with h1 | h1 | h1 <;> rcases hdiff m k hmk with h2 | h2 | h2 <;> linarith
  have hcard_ge2 : 2 ≤ vals.card := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < vals.card :=
      Finset.card_pos.mpr ⟨x.1.1 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    have h1 : vals.card = 1 := by omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
    have hall : ∀ i : Fin 8, x.1.1 i = c := fun i ↦
      Finset.mem_singleton.mp (hc ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hsum0 : ∑ i : Fin 8, x.1.1 i = 0 := x.2
    simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum0
    have hc0 : c = 0 := by norm_num at hsum0; exact hsum0
    simp_rw [hall, hc0] at hnorm_sq
    norm_num at hnorm_sq
  have hcard2 : vals.card = 2 := le_antisymm hcard_le2 hcard_ge2
  let e := vals.orderEmbOfFin hcard2
  set b : ℝ := e ⟨0, by omega⟩
  set c : ℝ := e ⟨1, by omega⟩
  have hbc : b < c := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (vals.orderEmbOfFin_mem hcard2 ⟨0, by omega⟩)
  obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp (vals.orderEmbOfFin_mem hcard2 ⟨1, by omega⟩)
  have hji : j₀ ≠ i₀ := fun h ↦ hbc.ne' (hj₀.symm.trans (h ▸ hi₀))
  have hcb_div : (c - b) / Real.sqrt 2 = 1 / Real.sqrt 3 := by
    have hpos : 0 < (c - b) / Real.sqrt 2 := div_pos (by linarith) (by positivity)
    have hrt3 : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
    rcases hdiff j₀ i₀ hji with h | h | h
    · rw [hi₀, hj₀] at h; change (c - b) / Real.sqrt 2 = _ at h; linarith
    · rw [hi₀, hj₀] at h; change (c - b) / Real.sqrt 2 = _ at h; linarith
    · rwa [hi₀, hj₀] at h
  set δ : ℝ := Real.sqrt (2 / 3)
  have hδ_eq : c - b = δ := by
    have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    have hsq : Real.sqrt 2 / Real.sqrt 3 = δ := (Real.sqrt_div (by norm_num) 3).symm
    rw [← hsq, eq_div_iff h3.ne']
    have := (div_eq_div_iff h2.ne' h3.ne').mp hcb_div
    linarith
  have hδ_sq : δ ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hvals_eq : ∀ i : Fin 8, x.1.1 i = b ∨ x.1.1 i = c := by
    intro i
    have hmem : x.1.1 i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨idx, hidx⟩ := hmem
    fin_cases idx
    · exact Or.inl hidx.symm
    · exact Or.inr hidx.symm
  let S_b := Finset.univ.filter fun i : Fin 8 ↦ x.1.1 i = b
  let S_c := Finset.univ.filter fun i : Fin 8 ↦ x.1.1 i = c
  have hdisj : Disjoint S_b S_c :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hbc.ne (h1.symm.trans h2)
  have hunion : S_b ∪ S_c = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S_b, S_c]
    exact hvals_eq i
  have hsum_card : S_b.card + S_c.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsum0 : (S_b.card : ℝ) * b + (S_c.card : ℝ) * c = 0 := by
    have hs : ∑ i ∈ S_b ∪ S_c, x.1.1 i = 0 := by rw [hunion]; exact x.2
    rw [Finset.sum_union hdisj] at hs
    have h1 : ∑ i ∈ S_b, x.1.1 i = (S_b.card : ℝ) * b := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul]
    have h2 : ∑ i ∈ S_c, x.1.1 i = (S_c.card : ℝ) * c := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul]
    linarith
  have hsq1 : (S_b.card : ℝ) * b ^ 2 + (S_c.card : ℝ) * c ^ 2 = 1 := by
    have hs : ∑ i ∈ S_b ∪ S_c, (x.1.1 i) ^ 2 = 1 := by rw [hunion]; exact hnorm_sq
    rw [Finset.sum_union hdisj] at hs
    have h1 : ∑ i ∈ S_b, (x.1.1 i) ^ 2 = (S_b.card : ℝ) * b ^ 2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
        nsmul_eq_mul]
    have h2 : ∑ i ∈ S_c, (x.1.1 i) ^ 2 = (S_c.card : ℝ) * c ^ 2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
        nsmul_eq_mul]
    linarith
  have hcard_r : (S_b.card : ℝ) + (S_c.card : ℝ) = 8 := by exact_mod_cast hsum_card
  have hb_formula : b = -((S_c.card : ℝ) / 8) * δ := by
    have : 8 * b + (S_c.card : ℝ) * δ = 0 := by
      linear_combination hsum0 - (S_c.card : ℝ) * hδ_eq - b * hcard_r
    linarith
  have hc_formula : c = ((S_b.card : ℝ) / 8) * δ := by
    linear_combination hδ_eq + hb_formula - (δ / 8) * hcard_r
  have hprod12_r : (S_b.card : ℝ) * (S_c.card : ℝ) = 12 := by
    have hsub : (S_b.card : ℝ) * (-((S_c.card : ℝ) / 8) * δ) ^ 2 +
        (S_c.card : ℝ) * (((S_b.card : ℝ) / 8) * δ) ^ 2 = 1 := by
      rw [← hb_formula, ← hc_formula]; exact hsq1
    have hsimp : (S_b.card : ℝ) * (S_c.card : ℝ) * ((S_b.card : ℝ) + (S_c.card : ℝ)) / 64 *
        δ ^ 2 = 1 := by
      linear_combination hsub
    rw [hcard_r, hδ_sq] at hsimp
    linarith
  have hprod12 : S_b.card * S_c.card = 12 := by exact_mod_cast hprod12_r
  have hcases : S_c.card = 2 ∨ S_b.card = 2 := by
    have hSc_le : S_c.card ≤ 8 := by omega
    interval_cases hSc : S_c.card <;> omega
  have hδ_sqrt6 : δ / 4 = 1 / (2 * Real.sqrt 6) := by
    have hpos1 : 0 ≤ δ / 4 := by positivity
    have hpos2 : 0 ≤ 1 / (2 * Real.sqrt 6) := by positivity
    rw [← sq_eq_sq₀ hpos1 hpos2, div_pow, hδ_sq, div_pow, one_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Finset.mem_coe, kissing56_def, Finset.mem_image]
  rcases hcases with hSc2 | hSb2
  · have hSb6 : S_b.card = 6 := by omega
    have hx_eq : x = kissing56PtH ⟨S_c, hSc2⟩ true := by
      apply Subtype.ext; apply Subtype.ext; ext i
      simp only [coe_kissing56PtH, kissing56VecH_apply, ↓reduceIte]
      by_cases hi : i ∈ S_c
      · simp only [hi, ↓reduceIte]
        rw [(Finset.mem_filter.mp hi).2, hc_formula, hSb6]
        push_cast; linear_combination 3 * hδ_sqrt6
      · have hib : i ∈ S_b :=
          (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i)).resolve_right hi
        simp only [hi, ↓reduceIte]
        rw [(Finset.mem_filter.mp hib).2, hb_formula, hSc2]
        push_cast; linear_combination -hδ_sqrt6
    refine ⟨(⟨S_c, hSc2⟩, true), Finset.mem_univ _, ?_⟩
    rw [← hx_eq]; exact sphere6EquivH.symm_apply_apply z
  · have hSc6 : S_c.card = 6 := by omega
    have hx_eq : x = kissing56PtH ⟨S_b, hSb2⟩ false := by
      apply Subtype.ext; apply Subtype.ext; ext i
      simp only [coe_kissing56PtH, kissing56VecH_apply, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i ∈ S_b
      · simp only [hi, ↓reduceIte]
        rw [(Finset.mem_filter.mp hi).2, hb_formula, hSc6]
        push_cast; linear_combination -3 * hδ_sqrt6
      · have hic : i ∈ S_c :=
          (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i)).resolve_left hi
        simp only [hi, ↓reduceIte]
        rw [(Finset.mem_filter.mp hic).2, hc_formula, hSb2]
        push_cast; linear_combination hδ_sqrt6
    refine ⟨(⟨S_b, hSb2⟩, false), Finset.mem_univ _, ?_⟩
    rw [← hx_eq]; exact sphere6EquivH.symm_apply_apply z

/-! ### 3. Universal Minima on $S^6$ (Theorem 10.3) -/

/-- **Theorem 10.3 (Part (i), non-strict)**: for any potential function $f$ differentiable on
$(0, 4)$ with convex $f^{(4)}$ on $(0, 4)$, the potential $p_f(\cdot, \overline{\omega}_{56})$
attains its absolute minimum over $S^6$ at every point of $\overline{\omega}_{126}$. -/
theorem sphericalPotential_le_kissing56 {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 4,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 4 (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere 7} (hy : y ∈ e7Roots126) (x : EuclideanSphere 7) :
    sphericalPotential f kissing56 y ≤ sphericalPotential f kissing56 x :=
  sphericalPotential_le_of_isStiffConfig (d := 6) (m := 3) (by omega) hf
    (by simpa using hf_diff) hf_conv isStiffConfig_kissing56 (dualConfig_kissing56.symm ▸ hy) x

/-- **Theorem 10.3 (Part (i), strict uniqueness)**: when $f^{(4)}$ is strictly convex on $(0, 4)$,
the points of absolute minimum of $p_f(\cdot, \overline{\omega}_{56})$ on $S^6$ are precisely the
$126$ points of $\overline{\omega}_{126}$. -/
theorem eq_minPotential_iff_mem_e7Roots126 {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 4,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 4 (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere 7) :
    sphericalPotential f kissing56 z = minPotential f kissing56 ↔ z ∈ e7Roots126 := by
  rw [eq_minPotential_iff_mem_dualConfig_of_isStiffConfig (d := 6) (m := 3) (by omega) hf
    (by simpa using hf_diff) hf_sconv isStiffConfig_kissing56, dualConfig_kissing56,
    Finset.mem_coe]

/-- Every point of $\overline{\omega}_{126}$ is a universal minimum of $\overline{\omega}_{56}$ on
$S^6$. -/
theorem isUniversalMinimum_kissing56 {y : EuclideanSphere 7} (hy : y ∈ e7Roots126) :
    IsUniversalMinimum kissing56 y :=
  isUniversalMinimum_of_isStiffConfig (d := 6) (m := 3) (by omega) isStiffConfig_kissing56
    (dualConfig_kissing56.symm ▸ hy)

/-- **Theorem 10.3 (Part (ii), non-strict)**: for any potential function $f$ differentiable on
$(0, 4)$ with convex $f^{(4)}$ on $(0, 4)$, the potential $p_f(\cdot, \overline{\omega}_{126})$
attains its absolute minimum over $S^6$ at every point of $\overline{\omega}_{56}$. -/
theorem sphericalPotential_le_e7Roots126 {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 4,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 4 (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere 7} (hy : y ∈ kissing56) (x : EuclideanSphere 7) :
    sphericalPotential f e7Roots126 y ≤ sphericalPotential f e7Roots126 x :=
  sphericalPotential_le_of_isStiffConfig (d := 6) (m := 3) (by omega) hf
    (by simpa using hf_diff) hf_conv isStiffConfig_e7Roots126 (dualConfig_e7Roots126.symm ▸ hy) x

/-- **Theorem 10.3 (Part (ii), strict uniqueness)**: when $f^{(4)}$ is strictly convex on $(0, 4)$,
the points of absolute minimum of $p_f(\cdot, \overline{\omega}_{126})$ on $S^6$ are precisely the
$56$ points of $\overline{\omega}_{56}$. -/
theorem eq_minPotential_iff_mem_kissing56 {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 4,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 4 (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere 7) :
    sphericalPotential f e7Roots126 z = minPotential f e7Roots126 ↔ z ∈ kissing56 := by
  rw [eq_minPotential_iff_mem_dualConfig_of_isStiffConfig (d := 6) (m := 3) (by omega) hf
    (by simpa using hf_diff) hf_sconv isStiffConfig_e7Roots126, dualConfig_e7Roots126,
    Finset.mem_coe]

/-- Every point of $\overline{\omega}_{56}$ is a universal minimum of $\overline{\omega}_{126}$ on
$S^6$. -/
theorem isUniversalMinimum_e7Roots126 {y : EuclideanSphere 7} (hy : y ∈ kissing56) :
    IsUniversalMinimum e7Roots126 y :=
  isUniversalMinimum_of_isStiffConfig (d := 6) (m := 3) (by omega) isStiffConfig_e7Roots126
    (dualConfig_e7Roots126.symm ▸ hy)

end Papers.arxiv_2212_04594

end
