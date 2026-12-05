module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Osajda, Piotr Przytycki, "Coxeter
   groups are biautomatic", arXiv:2206.07804, https://arxiv.org/abs/2206.07804. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Papers.arxiv_2206_07804.VoraciousProjection

/-!
# The Voracious Language of a Coxeter Group

This module formalizes the voracious language `\mathcal{V}` (`voraciousLanguage`) defined
inductively in Section 2 (`sec:intro`) of Damian Osajda and Piotr Przytycki, *"Coxeter groups are
biautomatic"* (`arXiv:2206.07804`), together with its basic geodesic, surjectivity, fiber
finiteness, and diagram-automorphism invariance properties:

* `voraciousLanguage`: the geodesic language `\mathcal{V} \subseteq B^*` defined by greedy
  suffix peeling `p(g)⁻¹ * g`.
* `isReduced_of_mem_voraciousLanguage` and `length_eq_of_mem_voraciousLanguage`: every word in
  `\mathcal{V}` is reduced (geodesic).
* `take_length_voraciousProjection_mem_voraciousLanguage`: prefix evaluation at `cs.length (p(g))`.
* `exists_mem_voraciousLanguage_wordProd_eq` and `finite_voraciousLanguage_fiber`: surjectivity
  onto `W` (condition (i) of biautomaticity) with finite fibers.
* `map_mem_voraciousLanguage_of_isDiagramAutomorphism`: preservation under diagram automorphisms.

## Source correspondence

* Section 2 (`sec:intro`), voracious language `\mathcal{V}`:
  `voraciousLanguage`, `isReduced_of_mem_voraciousLanguage`,
  `exists_mem_voraciousLanguage_wordProd_eq`, `finite_voraciousLanguage_fiber`,
  `map_mem_voraciousLanguage_of_isDiagramAutomorphism`.
-/

public section

namespace Papers.arxiv_2206_07804

section VoraciousLanguage

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- For `g ≠ 1`, `cs.length ((voraciousProjection cs g)⁻¹ * g) > 0`. -/
private lemma length_voraciousProjection_inv_mul_pos {g : W} (hg : g ≠ 1) :
    0 < cs.length ((voraciousProjection cs g)⁻¹ * g) := by
  refine Nat.pos_of_ne_zero fun heq ↦ ?_
  rw [cs.length_eq_zero_iff] at heq
  exact voraciousProjection_ne_self cs hg (eq_of_inv_mul_eq_one heq)

/-- Recursive membership predicate defining the *voracious language* `\mathcal{V} \subseteq B^*`
(Section 2 of `arXiv:2206.07804`):
* The empty word `[]` belongs to `\mathcal{V}`, and no nonempty word representing `1` does.
* A nonempty word `v` with `g := cs.wordProd v ≠ 1`, `p := voraciousProjection cs g`,
  `w := p⁻¹ * g`, and `k := cs.length w` belongs to `\mathcal{V}` iff `k ≤ v.length`,
  `v.take (v.length - k)` belongs to `\mathcal{V}`, and `cs.wordProd (v.drop (v.length - k)) = w`.
-/
noncomputable def IsVoraciousWord : List B → Prop
  | [] => True
  | a :: as =>
      if _ : 0 < cs.length
          ((voraciousProjection cs (cs.wordProd (a :: as)))⁻¹ * cs.wordProd (a :: as)) then
        let v := a :: as
        let g := cs.wordProd v
        let p := voraciousProjection cs g
        let w := p⁻¹ * g
        let k := cs.length w
        k ≤ v.length ∧ IsVoraciousWord (v.take (v.length - k)) ∧
          cs.wordProd (v.drop (v.length - k)) = w
      else False
termination_by v => v.length
decreasing_by
  simp only [List.length_cons, List.length_take]
  omega

/-- The *voracious language* `\mathcal{V} : Language B` of `cs` (Section 2 of
`arXiv:2206.07804`). -/
noncomputable def voraciousLanguage : Language B :=
  {v : List B | IsVoraciousWord cs v}

/-- Definitional unfolding of `voraciousLanguage`. -/
theorem voraciousLanguage_def :
    voraciousLanguage cs = {v : List B | IsVoraciousWord cs v} :=
  (rfl)

/-- Membership in `voraciousLanguage cs` for `[]`. -/
@[simp]
theorem nil_mem_voraciousLanguage : ([] : List B) ∈ voraciousLanguage cs := by
  change IsVoraciousWord cs []
  unfold IsVoraciousWord
  trivial

/-- Unfolding characterization of membership in `voraciousLanguage cs` for `a :: as`. -/
theorem cons_mem_voraciousLanguage_iff (a : B) (as : List B) :
    (a :: as) ∈ voraciousLanguage cs ↔
      let v := a :: as
      let g := cs.wordProd v
      g ≠ 1 ∧
        let p := voraciousProjection cs g
        let w := p⁻¹ * g
        let k := cs.length w
        k ≤ v.length ∧ v.take (v.length - k) ∈ voraciousLanguage cs ∧
          cs.wordProd (v.drop (v.length - k)) = w := by
  change IsVoraciousWord cs (a :: as) ↔ _
  conv_lhs => unfold IsVoraciousWord
  dsimp only
  split_ifs with hk
  · have hg : cs.wordProd (a :: as) ≠ 1 := by
      intro h1
      have hlen := cs.rightWeakLE_iff.mp
        (voraciousProjection_rightWeakLE cs (cs.wordProd (a :: as)))
      rw [h1, cs.length_one] at hlen
      rw [h1] at hk
      omega
    exact ⟨fun h ↦ ⟨hg, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · exact ⟨False.elim, fun ⟨hg, _⟩ ↦ hk (length_voraciousProjection_inv_mul_pos cs hg)⟩

/-- Every word in `voraciousLanguage cs` is reduced (`cs.IsReduced v`, Section 2: "Such a language
is called *geodesic*"). -/
theorem isReduced_of_mem_voraciousLanguage {v : List B} (hv : v ∈ voraciousLanguage cs) :
    cs.IsReduced v := by
  suffices H : ∀ (n : ℕ) (v : List B), v.length = n → v ∈ voraciousLanguage cs → cs.IsReduced v from
    H v.length v rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro v hlen hv
      cases v with
      | nil => exact show cs.length (cs.wordProd []) = [].length by simp
      | cons a as =>
          rw [cons_mem_voraciousLanguage_iff] at hv
          dsimp only at hv
          obtain ⟨hg, hk_le, htake_mem, hdrop_prod⟩ := hv
          set v := a :: as
          set g := cs.wordProd v
          set p := voraciousProjection cs g
          set w := p⁻¹ * g
          set k := cs.length w
          have hk_pos : 0 < k := length_voraciousProjection_inv_mul_pos cs hg
          have htake_red : cs.IsReduced (v.take (v.length - k)) :=
            ih (v.take (v.length - k)).length (by simp; omega) _ rfl htake_mem
          have htake_prod : cs.wordProd (v.take (v.length - k)) = p := by
            have hg_split : g = cs.wordProd (v.take (v.length - k)) * w := by
              rw [← hdrop_prod, ← cs.wordProd_append, List.take_append_drop]
            calc cs.wordProd (v.take (v.length - k))
                = (cs.wordProd (v.take (v.length - k)) * w) * w⁻¹ := by group
              _ = g * (p⁻¹ * g)⁻¹ := by rw [← hg_split]
              _ = p := by group
          have htake_len : v.length - k = cs.length p := by
            have h1 := htake_red.eq
            rw [List.length_take, Nat.min_eq_left (by omega), htake_prod] at h1
            exact h1.symm
          have hpg : cs.length p + k = cs.length g :=
            cs.rightWeakLE_iff.mp (voraciousProjection_rightWeakLE cs g)
          change cs.length g = v.length
          omega

/-- The word length of any `v ∈ voraciousLanguage cs` equals the Coxeter length of
`cs.wordProd v`. -/
theorem length_eq_of_mem_voraciousLanguage {v : List B} (hv : v ∈ voraciousLanguage cs) :
    v.length = cs.length (cs.wordProd v) :=
  (isReduced_of_mem_voraciousLanguage cs hv).eq.symm

/-- For `v ∈ voraciousLanguage cs` with `g := cs.wordProd v ≠ 1`, the prefix of length
`cs.length (voraciousProjection cs g)` lies in `voraciousLanguage cs` and evaluates to
`voraciousProjection cs g`. -/
theorem take_length_voraciousProjection_mem_voraciousLanguage {v : List B}
    (hv : v ∈ voraciousLanguage cs) (hg : cs.wordProd v ≠ 1) :
    v.take (cs.length (voraciousProjection cs (cs.wordProd v))) ∈ voraciousLanguage cs ∧
      cs.wordProd (v.take (cs.length (voraciousProjection cs (cs.wordProd v)))) =
        voraciousProjection cs (cs.wordProd v) := by
  cases v with
  | nil => simp [cs.wordProd_nil] at hg
  | cons a as =>
      have hv_len := length_eq_of_mem_voraciousLanguage cs hv
      rw [cons_mem_voraciousLanguage_iff] at hv
      dsimp only at hv
      obtain ⟨_, hk_le, htake_mem, hdrop_prod⟩ := hv
      set v := a :: as
      set g := cs.wordProd v
      set p := voraciousProjection cs g
      set w := p⁻¹ * g
      set k := cs.length w
      have hpg : cs.length p + k = cs.length g :=
        cs.rightWeakLE_iff.mp (voraciousProjection_rightWeakLE cs g)
      have hsub : v.length - k = cs.length p := by omega
      rw [hsub] at htake_mem hdrop_prod
      refine ⟨htake_mem, ?_⟩
      have hg_split : g = cs.wordProd (v.take (cs.length p)) * w := by
        rw [← hdrop_prod, ← cs.wordProd_append, List.take_append_drop]
      calc cs.wordProd (v.take (cs.length p))
          = (cs.wordProd (v.take (cs.length p)) * w) * w⁻¹ := by group
        _ = g * (p⁻¹ * g)⁻¹ := by rw [← hg_split]
        _ = p := by group

/-- Every group element `g : W` is represented by at least one word in `voraciousLanguage cs`
(Section 2: "the voracious language satisfies part (i) of the definition of biautomaticity"). -/
theorem exists_mem_voraciousLanguage_wordProd_eq (g : W) :
    ∃ v ∈ voraciousLanguage cs, cs.wordProd v = g := by
  suffices H : ∀ (n : ℕ) (g : W), cs.length g = n →
      ∃ v ∈ voraciousLanguage cs, cs.wordProd v = g from
    H (cs.length g) g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro g hlen
      by_cases hg1 : g = 1
      · subst hg1; exact ⟨[], nil_mem_voraciousLanguage cs, cs.wordProd_nil⟩
      · set p := voraciousProjection cs g
        set w := p⁻¹ * g
        have hp_lt : cs.length p < cs.length g := length_voraciousProjection_lt cs hg1
        obtain ⟨v₁, hv₁_mem, hv₁_prod⟩ := ih (cs.length p) (by omega) p rfl
        obtain ⟨v₂, hv₂_red, hv₂_prod⟩ := cs.exists_isReduced w
        have hv₁_len : v₁.length = cs.length p := by
          rw [length_eq_of_mem_voraciousLanguage cs hv₁_mem, hv₁_prod]
        have hv₂_len : v₂.length = cs.length w := by rw [← hv₂_red.eq, ← hv₂_prod]
        have hpg : cs.length p + cs.length w = cs.length g :=
          cs.rightWeakLE_iff.mp (voraciousProjection_rightWeakLE cs g)
        have hv_ne : v₁ ++ v₂ ≠ [] := by
          intro hnil
          have : (v₁ ++ v₂).length = 0 := by simp [hnil]
          rw [List.length_append, hv₁_len, hv₂_len] at this
          have hg_pos : 0 < cs.length g :=
            Nat.pos_of_ne_zero (mt cs.length_eq_zero_iff.mp hg1)
          omega
        cases hv_eq : v₁ ++ v₂ with
        | nil => exact absurd hv_eq hv_ne
        | cons a as =>
            refine ⟨a :: as, ?_, ?_⟩
            · rw [cons_mem_voraciousLanguage_iff]
              dsimp only
              have hprod : cs.wordProd (a :: as) = g := by
                rw [← hv_eq, cs.wordProd_append, hv₁_prod, ← hv₂_prod, mul_inv_cancel_left]
              have hlen_all : (a :: as).length = cs.length p + cs.length w := by
                rw [← hv_eq, List.length_append, hv₁_len, hv₂_len]
              refine ⟨hprod ▸ hg1, ?_, ?_, ?_⟩
              · rw [hprod]
                change cs.length w ≤ (a :: as).length
                omega
              · rw [hprod]
                change (a :: as).take ((a :: as).length - cs.length w) ∈ voraciousLanguage cs
                rw [show (a :: as).length - cs.length w = v₁.length by omega,
                  ← hv_eq, List.take_left]
                exact hv₁_mem
              · rw [hprod]
                change cs.wordProd ((a :: as).drop ((a :: as).length - cs.length w)) = w
                rw [show (a :: as).length - cs.length w = v₁.length by omega,
                  ← hv_eq, List.drop_left]
                exact hv₂_prod.symm
            · rw [← hv_eq, cs.wordProd_append, hv₁_prod, ← hv₂_prod, mul_inv_cancel_left]

/-- For every `g : W`, the set of words in `voraciousLanguage cs` representing `g` is finite
(Section 2: "and the set of words in `\mathcal{V}` representing each `g \in G` is finite"). -/
theorem finite_voraciousLanguage_fiber (g : W) :
    {v ∈ voraciousLanguage cs | cs.wordProd v = g}.Finite := by
  suffices H : ∀ (n : ℕ) (g : W),
      {v : List B | v.length = n ∧ cs.IsReduced v ∧ cs.wordProd v = g}.Finite by
    refine (H (cs.length g) g).subset fun v ⟨hv_mem, hv_prod⟩ ↦ ?_
    refine ⟨?_, isReduced_of_mem_voraciousLanguage cs hv_mem, hv_prod⟩
    rw [length_eq_of_mem_voraciousLanguage cs hv_mem, hv_prod]
  intro n
  induction n with
  | zero =>
      intro g
      refine (Set.finite_singleton []).subset fun v ⟨hlen, _, _⟩ ↦ ?_
      rw [Set.mem_singleton_iff]
      exact List.eq_nil_of_length_eq_zero hlen
  | succ n ih =>
      intro g
      let D : Set B := {b : B | cs.simple b ∈ cs.leftInversions g}
      have hD_fin : D.Finite :=
        (cs.finite_leftInversions g).preimage (cs.simple_injective.injOn)
      have hsub : {v : List B | v.length = n + 1 ∧ cs.IsReduced v ∧ cs.wordProd v = g} ⊆
          ⋃ b ∈ D, (fun w : List B ↦ b :: w) ''
            {w : List B | w.length = n ∧ cs.IsReduced w ∧ cs.wordProd w = cs.simple b * g} := by
        intro v ⟨hlen, hred, hprod⟩
        cases v with
        | nil => simp at hlen
        | cons b w =>
            simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
            have hb_desc : cs.IsLeftDescent g b := by
              rw [← cs.simple_rightWeakLE_iff_isLeftDescent, cs.rightWeakLE_iff]
              have hw_len : w.length = n := by simp at hlen; omega
              have hred_eq := hred.eq
              rw [cs.wordProd_cons, List.length_cons, hw_len] at hred_eq
              have hle_mul := cs.length_mul_le (cs.simple b) (cs.wordProd w)
              rw [← hprod, cs.wordProd_cons, cs.inv_simple, ← mul_assoc,
                cs.simple_mul_simple_self, one_mul]
              have hle_w : cs.length (cs.wordProd w) ≤ n :=
                (cs.length_wordProd_le w).trans (by omega)
              rw [cs.length_simple] at hle_mul ⊢
              omega
            have hb_mem : b ∈ D := by
              dsimp [D]
              exact (cs.rightWeakLE_iff_leftInversions_subset.mp
                (cs.simple_rightWeakLE_iff_isLeftDescent.mpr hb_desc))
                (by rw [cs.leftInversions_simple]; simp)
            have hw_prod : cs.wordProd w = cs.simple b * g := by
              rw [← hprod, cs.wordProd_cons, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
            have hw_len : w.length = n := by simp at hlen; omega
            have hw_red : cs.IsReduced w := by
              change cs.length (cs.wordProd w) = w.length
              rw [hw_prod, hw_len]
              have h1 := cs.isLeftDescent_iff.mp hb_desc
              have h2 := hred.eq
              rw [hprod] at h2; omega
            exact ⟨b, hb_mem, w, ⟨hw_len, hw_red, hw_prod⟩, rfl⟩
      exact (hD_fin.biUnion fun b _ ↦ (ih (cs.simple b * g)).image _).subset hsub

/-- Diagram automorphisms preserve `voraciousLanguage cs` (Section 2: "It is clear from the
definition that the voracious language is preserved by the automorphisms of `W` stabilising
`S`"). -/
theorem map_mem_voraciousLanguage_of_isDiagramAutomorphism {θ : B ≃ B}
    (hθ : M.IsDiagramAutomorphism θ) {v : List B} (hv : v ∈ voraciousLanguage cs) :
    v.map θ ∈ voraciousLanguage cs := by
  suffices H : ∀ (n : ℕ) (v : List B), v.length = n → v ∈ voraciousLanguage cs →
      v.map θ ∈ voraciousLanguage cs from H v.length v rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro v hlen hv
      cases v with
      | nil => simp
      | cons a as =>
          rw [cons_mem_voraciousLanguage_iff] at hv
          dsimp only at hv
          obtain ⟨hg, hk_le, htake_mem, hdrop_prod⟩ := hv
          simp only [List.map_cons]
          rw [cons_mem_voraciousLanguage_iff]
          dsimp only
          let φ := cs.diagramAut hθ
          set v := a :: as
          have hlen_v : v.length = n := hlen
          have hmap_cons : θ a :: as.map θ = v.map θ := rfl
          have hprod_map : cs.wordProd (v.map θ) = φ (cs.wordProd v) :=
            (cs.diagramAut_wordProd hθ v).symm
          have hproj_map : voraciousProjection cs (cs.wordProd (v.map θ)) =
              φ (voraciousProjection cs (cs.wordProd v)) := by
            rw [hprod_map]; exact voraciousProjection_diagramAut cs hθ _
          have hw_map : (voraciousProjection cs (cs.wordProd (v.map θ)))⁻¹ *
              cs.wordProd (v.map θ) =
              φ ((voraciousProjection cs (cs.wordProd v))⁻¹ * cs.wordProd v) := by
            rw [hproj_map, hprod_map, ← map_inv, ← map_mul]
          have hk_map : cs.length ((voraciousProjection cs (cs.wordProd (v.map θ)))⁻¹ *
              cs.wordProd (v.map θ)) =
              cs.length ((voraciousProjection cs (cs.wordProd v))⁻¹ * cs.wordProd v) := by
            rw [hw_map, cs.length_diagramAut]
          have hg_map : cs.wordProd (v.map θ) ≠ 1 := by
            rw [hprod_map]; exact fun h ↦ hg (φ.injective (h.trans (map_one φ).symm))
          have hk_pos := length_voraciousProjection_inv_mul_pos cs hg
          refine ⟨hg_map, ?_, ?_, ?_⟩
          · rw [hmap_cons, hk_map]; simpa [v] using hk_le
          · simp only [List.length_cons, List.length_map]
            have hlen_as : as.length + 1 = v.length := rfl
            rw [hmap_cons, hk_map, hlen_as, ← List.map_take]
            exact ih (v.take (v.length - cs.length
              ((voraciousProjection cs (cs.wordProd v))⁻¹ * cs.wordProd v))).length
              (by simp [hlen_v]; omega) _ rfl htake_mem
          · simp only [List.length_cons, List.length_map]
            have hlen_as : as.length + 1 = v.length := rfl
            rw [hmap_cons, hk_map, hlen_as, ← List.map_drop, hw_map,
              ← cs.diagramAut_wordProd hθ, hdrop_prod]

end VoraciousLanguage

end Papers.arxiv_2206_07804
