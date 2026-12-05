module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela E. Harris, Brian M. Kamau, J. Carlos
   Martínez Mori, Roger Tian, "On the Outcome Map of MVP Parking Functions: Permutations
   Avoiding 321 and 3412, and Motzkin Paths", arXiv:2207.13041,
   https://arxiv.org/abs/2207.13041, DOI: https://doi.org/10.54550/ECA2023V3S2R11. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13041.AllowedSpots

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Preference Independence and Pattern Avoidance for MVP Outcomes

This module formalizes the second half of Section 3 of `arXiv:2207.13041` under standard Lean
axioms: sufficiency of avoiding the permutation patterns $(3, 2, 1)$ and $(3, 4, 1, 2)$ for
preference independence, the complete characterization
$|\mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi)| = \prod_{j=1}^n |\Omega_j(\pi)|$ if and only if $\pi$
avoids $(3, 2, 1)$ and $(3, 4, 1, 2)$, and the concrete evaluation on
$\pi = (5, 1, 2, 3, 6, 9, 4, 7, 8) \in \mathfrak{S}_9$.

## Main declarations

- `Papers.arxiv_2207_13041.isMVPOutcome_of_avoids_perm321_and_perm3412`,
  `Papers.arxiv_2207_13041.achievesPreferenceIndependence_of_avoids_perm321_and_perm3412`,
  `Papers.arxiv_2207_13041.card_mvpFiber_eq_prod_of_avoids_perm321_and_perm3412`:
  every allowed preference vector for a $(3, 2, 1)$- and $(3, 4, 1, 2)$-avoiding permutation
  $\pi$ achieves MVP outcome $\pi$, so $\pi$ achieves preference independence.
- `Papers.arxiv_2207_13041.card_mvpFiber_eq_prod_iff_avoids_perm321_and_perm3412`,
  `Papers.arxiv_2207_13041.achievesPreferenceIndependence_iff_avoids_perm321_and_perm3412`:
  exact equivalence between preference independence (equality in the product fiber bound) and
  simultaneous avoidance of $(3, 2, 1)$ and $(3, 4, 1, 2)$.
- `Papers.arxiv_2207_13041.example32Perm`,
  `Papers.arxiv_2207_13041.achievesPreferenceIndependence_example32Perm`,
  `Papers.arxiv_2207_13041.card_mvpFiber_example32Perm`:
  preference independence and fiber cardinality $128$ for $(5, 1, 2, 3, 6, 9, 4, 7, 8)$.

## Source correspondence

- `main.tex` (`arXiv:2207.13041`):
  - Unlabelled example on $(5, 1, 2, 3, 6, 9, 4, 7, 8)$ (lines 365–367): `example32Perm`,
    `example32Perm_avoids_perm321`, `example32Perm_avoids_perm3412`,
    `prod_card_allowedSpots_example32Perm`, `achievesPreferenceIndependence_example32Perm`,
    `card_mvpFiber_example32Perm`.
  - `\label{equality}` (lines 443–759): `isMVPOutcome_of_avoids_perm321_and_perm3412`,
    `achievesPreferenceIndependence_of_avoids_perm321_and_perm3412`,
    `card_mvpFiber_eq_prod_of_avoids_perm321_and_perm3412`.
  - `\label{thm:equality}` (lines 764–767):
    `card_mvpFiber_eq_prod_iff_avoids_perm321_and_perm3412`,
    `achievesPreferenceIndependence_iff_avoids_perm321_and_perm3412`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_13041

open Combinatorics Equiv Finset

/-! ### Geometric region invariants for `321`- and `3412`-avoiding permutations -/

private theorem lt_apply_of_gt_of_avoids_perm321 {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h321 : π.AvoidsPattern PatternPerm.perm321) {jₘ s v : Fin n}
    (hjₘ_lt : jₘ < s) (hπ_lt : π s < π jₘ) (hsv : s < v) :
    π s < π v := by
  by_contra hnot
  have hv_lt : π v < π s :=
    lt_of_le_of_ne (not_lt.mp hnot) (π.injective.ne (ne_of_gt hsv))
  exact (Equiv.Perm.avoidsPattern_perm321_iff π).mp h321 jₘ s v hjₘ_lt hsv ⟨hv_lt, hπ_lt⟩

private theorem apply_lt_max_of_lt_of_avoids_perm321 {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h321 : π.AvoidsPattern PatternPerm.perm321) {j jₘ s : Fin n}
    (hjjₘ : j < jₘ) (hjₘ_lt : jₘ < s) (hπ_lt : π s < π jₘ) :
    π j < π jₘ := by
  by_contra hnot
  have hjₘ_lt_j : π jₘ < π j :=
    lt_of_le_of_ne (not_lt.mp hnot) (π.injective.ne (ne_of_gt hjjₘ))
  exact (Equiv.Perm.avoidsPattern_perm321_iff π).mp h321 j jₘ s hjjₘ hjₘ_lt ⟨hπ_lt, hjₘ_lt_j⟩

private theorem apply_lt_of_lt_of_ne_of_gt {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412)
    {jₘ s u v : Fin n} (hjₘ_lt : jₘ < s) (hπ_lt : π s < π jₘ)
    (hjₘ_max : ∀ j : Fin n, j < s → π s < π j → j ≤ jₘ)
    (hus : u < s) (hujₘ : u ≠ jₘ) (hsv : s < v) :
    π u < π v := by
  have hπsv : π s < π v := lt_apply_of_gt_of_avoids_perm321 h321 hjₘ_lt hπ_lt hsv
  rcases le_or_gt (π u) (π s) with hle | hgt
  · exact lt_of_le_of_lt hle hπsv
  · have hujₘ_lt : u < jₘ := lt_of_le_of_ne (hjₘ_max u hus hgt) hujₘ
    have hπujₘ : π u < π jₘ :=
      apply_lt_max_of_lt_of_avoids_perm321 h321 hujₘ_lt hjₘ_lt hπ_lt
    by_contra hnot
    have hπvu : π v < π u :=
      lt_of_le_of_ne (not_lt.mp hnot) (π.injective.ne (ne_of_gt (hus.trans hsv)))
    exact (Equiv.Perm.avoidsPattern_perm3412_iff π).mp h3412 u jₘ s v hujₘ_lt hjₘ_lt hsv
      ⟨hπsv, hπvu, hπujₘ⟩

private theorem pref_apply_ne_of_gt {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h321 : π.AvoidsPattern PatternPerm.perm321) {α : Fin n → Fin n}
    (hα : α ∈ allowedPrefs π) {jₘ s v : Fin n}
    (hjₘ_lt : jₘ < s) (hπ_lt : π s < π jₘ) (hsv : s < v) :
    α (π v) ≠ s := by
  intro heq
  have hmem : s ∈ allowedSpots π v := heq ▸ mem_allowedPrefs_iff.mp hα v
  have hπvs : π v < π s := lt_apply_of_mem_allowedSpots_of_ne hmem (ne_of_lt hsv)
  exact lt_asymm hπvs (lt_apply_of_gt_of_avoids_perm321 h321 hjₘ_lt hπ_lt hsv)

private theorem pref_apply_eq_max_of_gt_of_le {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412)
    {α : Fin n → Fin n} (hα : α ∈ allowedPrefs π) {jₘ s v : Fin n}
    (hjₘ_lt : jₘ < s) (hπ_lt : π s < π jₘ)
    (hjₘ_max : ∀ j : Fin n, j < s → π s < π j → j ≤ jₘ)
    (hsv : s < v) (hle : α (π v) ≤ s) :
    α (π v) = jₘ ∧ π v < π jₘ := by
  have hne_s : α (π v) ≠ s := pref_apply_ne_of_gt h321 hα hjₘ_lt hπ_lt hsv
  have hu_lt_s : α (π v) < s := lt_of_le_of_ne hle hne_s
  have hmem : α (π v) ∈ allowedSpots π v := mem_allowedPrefs_iff.mp hα v
  have hπvu : π v < π (α (π v)) :=
    lt_apply_of_mem_allowedSpots_of_ne hmem (ne_of_lt (hu_lt_s.trans hsv))
  have heq : α (π v) = jₘ := by
    by_contra hne_jₘ
    exact lt_asymm hπvu
      (apply_lt_of_lt_of_ne_of_gt h321 h3412 hjₘ_lt hπ_lt hjₘ_max hu_lt_s hne_jₘ hsv)
  exact ⟨heq, heq ▸ hπvu⟩

/-! ### Prefix-closure and bumping step analysis at the first cross-spot arrival -/

private theorem exists_mem_prefix_mvpStreet_succ_eq_some {n : ℕ} {π : Equiv.Perm (Fin n)}
    {α : Fin n → Fin n} (hα : α ∈ allowedPrefs π) {jₘ s t₁ : Fin n}
    (hjₘ_lt : jₘ < s) (ht₁_pref : α t₁ = jₘ)
    (hS₀_eq : (Finset.univ.filter fun c : Fin n ↦ c.1 < t₁.1 ∧ α c ≤ s) =
      ((Finset.Iic s).erase jₘ).image π) :
    ∃ c₀ ∈ ((Finset.Iic s).erase jₘ).image π, mvpStreet α (t₁.1 + 1) s = some c₀ := by
  let S₀ : Finset (Fin n) := ((Finset.Iic s).erase jₘ).image π
  have hS₀_eq' : (Finset.univ.filter fun c : Fin n ↦ c.1 < t₁.1 ∧ α c ≤ s) = S₀ := hS₀_eq
  have hS₀_card : S₀.card = s.1 := by
    rw [Finset.card_image_of_injective _ π.injective,
      Finset.card_erase_of_mem (Finset.mem_Iic.mpr hjₘ_lt.le), Fin.card_Iic]
    omega
  have hcap : ∀ q₀ : Fin n, q₀ ≤ s →
      (Finset.univ.filter fun c : Fin n ↦ c.1 < t₁.1 ∧ q₀ ≤ α c ∧ α c ≤ s).card ≤
        s.1 + 1 - q₀.1 := by
    intro q₀ _
    have hsub : (Finset.univ.filter fun c : Fin n ↦ c.1 < t₁.1 ∧ q₀ ≤ α c ∧ α c ≤ s) ⊆
        (Finset.Icc q₀ s).image π := by
      intro c hc
      obtain ⟨_, hlt_t₁, hq₀_le, hle_s⟩ := Finset.mem_filter.mp hc
      have hc_S₀ : c ∈ S₀ := by
        rw [← hS₀_eq']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hlt_t₁, hle_s⟩
      obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.mp hc_S₀
      have hu_le_s : u ≤ s := Finset.mem_Iic.mp (Finset.mem_of_mem_erase hu_mem)
      have hpref_le_u : α (π u) ≤ u := le_of_mem_allowedSpots (mem_allowedPrefs_iff.mp hα u)
      exact Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨hq₀_le.trans hpref_le_u, hu_le_s⟩, rfl⟩
    calc (Finset.univ.filter fun c : Fin n ↦ c.1 < t₁.1 ∧ q₀ ≤ α c ∧ α c ≤ s).card
        ≤ ((Finset.Icc q₀ s).image π).card := Finset.card_le_card hsub
      _ = (Finset.Icc q₀ s).card := Finset.card_image_of_injective _ π.injective
      _ = s.1 + 1 - q₀.1 := Fin.card_Icc q₀ s
  obtain ⟨hocc_lt, _, hcard_occ⟩ := mvpStreet_prefix_closure α t₁.isLt.le s hcap
  have hocc_S₀ : ∀ q c : Fin n, q ≤ s → mvpStreet α t₁.1 q = some c → c ∈ S₀ := by
    intro q c hqs hq
    rw [← hS₀_eq']
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hocc_lt q c hqs hq⟩
  have hfilter_some_eq :
      ((Finset.Iic s).filter fun q : Fin n ↦ (mvpStreet α t₁.1 q).isSome = true) =
        Finset.univ.filter fun q : Fin n ↦ q ≤ s ∧ (mvpStreet α t₁.1 q).isSome = true := by
    ext q; simp
  have hcard_empty :
      ((Finset.Iic s).filter fun q : Fin n ↦ ¬ (mvpStreet α t₁.1 q).isSome = true).card = 1 := by
    have hunion :
        ((Finset.Iic s).filter fun q : Fin n ↦ (mvpStreet α t₁.1 q).isSome = true) ∪
          ((Finset.Iic s).filter fun q : Fin n ↦ ¬ (mvpStreet α t₁.1 q).isSome = true) =
            Finset.Iic s := by
      ext q; cases h : mvpStreet α t₁.1 q <;> simp [h]
    have hdisj : Disjoint
        ((Finset.Iic s).filter fun q : Fin n ↦ (mvpStreet α t₁.1 q).isSome = true)
        ((Finset.Iic s).filter fun q : Fin n ↦ ¬ (mvpStreet α t₁.1 q).isSome = true) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hadd := (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
    rw [hfilter_some_eq, hcard_occ, hS₀_eq', hS₀_card, Fin.card_Iic] at hadd
    omega
  obtain ⟨e, he_singleton⟩ := Finset.card_eq_one.mp hcard_empty
  have he_mem : e ∈ (Finset.Iic s).filter fun q : Fin n ↦ ¬ (mvpStreet α t₁.1 q).isSome = true := by
    rw [he_singleton]; exact Finset.mem_singleton_self e
  have he_le_s : e ≤ s := Finset.mem_Iic.mp (Finset.mem_filter.mp he_mem).1
  have he_none : mvpStreet α t₁.1 e = none := by
    have hns := (Finset.mem_filter.mp he_mem).2
    rwa [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hns
  have hsome_of_ne : ∀ q : Fin n, q ≤ s → q ≠ e → (mvpStreet α t₁.1 q).isSome = true := by
    intro q hqs hqe
    by_contra hns
    have hq_mem :
        q ∈ (Finset.Iic s).filter fun x : Fin n ↦ ¬ (mvpStreet α t₁.1 x).isSome = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hqs, hns⟩
    rw [he_singleton, Finset.mem_singleton] at hq_mem
    exact hqe hq_mem
  have hjₘ_le_e : jₘ ≤ e := by
    by_contra hnot_le
    have he_lt : e < jₘ := not_le.mp hnot_le
    have he1_lt : e.1 + 1 < n := by
      have := Fin.lt_def.mp he_lt; have := Fin.lt_def.mp hjₘ_lt; omega
    let e' : Fin n := ⟨e.1 + 1, he1_lt⟩
    let B : Finset (Fin n) := Finset.Icc e' s
    have hjₘ_B : jₘ ∈ B := Finset.mem_Icc.mpr
      ⟨Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp he_lt)), hjₘ_lt.le⟩
    choose d hd using fun q : B ↦ by
      have hq_icc := Finset.mem_Icc.mp q.2
      have he_lt_q : e < q.1 := Fin.lt_def.mpr (by
        have : e.1 + 1 ≤ q.1.1 := Fin.le_def.mp hq_icc.1; omega)
      exact Option.isSome_iff_exists.mp (hsome_of_ne q.1 hq_icc.2 (ne_of_gt he_lt_q))
    let u : B → Fin n := fun q ↦ π.symm (d q)
    have hinj_u : Function.Injective u := fun q₁ q₂ heq ↦ by
      have hd_eq : d q₁ = d q₂ := π.symm.injective heq
      exact Subtype.ext (mvpStreet_injective α t₁.1 (hd q₁) (hd_eq ▸ hd q₂))
    have hsub_u : Finset.univ.image u ⊆ B.erase jₘ := by
      intro x hx
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      have hq_icc := Finset.mem_Icc.mp q.2
      have hd_S₀ : d q ∈ S₀ := hocc_S₀ q.1 (d q) hq_icc.2 (hd q)
      obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp hd_S₀
      have hu_eq_w : u q = w := by simp [u, ← hw_eq]
      rw [hu_eq_w]
      obtain ⟨hw_ne, hw_le⟩ := Finset.mem_erase.mp hw_mem
      refine Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_Icc.mpr ⟨?_, Finset.mem_Iic.mp hw_le⟩⟩
      have he_le_q : e ≤ q.1 := Fin.le_def.mpr (by
        have : e.1 + 1 ≤ q.1.1 := Fin.le_def.mp hq_icc.1; omega)
      have he_lt_pref : e < α (d q) := by
        by_contra hle_e
        have his :=
          (mvpStreet_pref_le_and_Icc_isSome α t₁.1 (hd q)).2 e (not_lt.mp hle_e) he_le_q
        simp [he_none] at his
      have hpref_le_w : α (d q) ≤ w := by
        rw [← hw_eq]
        exact le_of_mem_allowedSpots (mem_allowedPrefs_iff.mp hα w)
      exact Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp (he_lt_pref.trans_le hpref_le_w)))
    have hcard_le : B.card ≤ (B.erase jₘ).card := by
      calc B.card = (Finset.univ.image u).card := by
            rw [Finset.card_image_of_injective _ hinj_u, Finset.card_univ, Fintype.card_coe]
        _ ≤ (B.erase jₘ).card := Finset.card_le_card hsub_u
    have hcard_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨jₘ, hjₘ_B⟩
    rw [Finset.card_erase_of_mem hjₘ_B] at hcard_le
    omega
  have ht₁_fin : (⟨t₁.1, t₁.isLt⟩ : Fin n) = t₁ := Fin.ext rfl
  rw [mvpStreet_succ_of_lt α t₁.isLt, ht₁_fin, ht₁_pref]
  rcases eq_or_lt_of_le hjₘ_le_e with rfl | hjₘ_lt_e
  · obtain ⟨c₀, hc₀⟩ :=
      Option.isSome_iff_exists.mp (hsome_of_ne s le_rfl (ne_of_gt hjₘ_lt))
    refine ⟨c₀, hocc_S₀ s c₀ le_rfl hc₀, ?_⟩
    rw [mvpStep_of_eq_none he_none, Function.update_of_ne (ne_of_gt hjₘ_lt), hc₀]
  · obtain ⟨old, hold⟩ :=
      Option.isSome_iff_exists.mp (hsome_of_ne jₘ hjₘ_lt.le (ne_of_lt hjₘ_lt_e))
    have hgt : firstEmptyGt (mvpStreet α t₁.1) jₘ = some e :=
      firstEmptyGt_eq_some_iff.mpr ⟨hjₘ_lt_e, he_none, fun k _ hke ↦
        hsome_of_ne k (hke.le.trans he_le_s) (ne_of_lt hke)⟩
    rw [mvpStep_of_eq_some_of_eq_some hold hgt]
    by_cases hse : s = e
    · subst hse
      exact ⟨old, hocc_S₀ jₘ old hjₘ_lt.le hold, Function.update_self ..⟩
    · obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (hsome_of_ne s le_rfl hse)
      refine ⟨c₀, hocc_S₀ s c₀ le_rfl hc₀, ?_⟩
      rw [Function.update_of_ne hse, Function.update_of_ne (ne_of_gt hjₘ_lt), hc₀]

/-! ### Sufficiency and characterization of preference independence -/

/-- If `π : Perm (Fin n)` avoids `(3, 2, 1)` and `(3, 4, 1, 2)`, then every allowed preference
vector `α ∈ allowedPrefs π` has MVP outcome `π`. -/
theorem isMVPOutcome_of_avoids_perm321_and_perm3412 {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412)
    {α : Fin n → Fin n} (hα : α ∈ allowedPrefs π) :
    IsMVPOutcome α π := by
  have hpf : IsMVPParkingFunction α := isMVPParkingFunction_of_mem_allowedPrefs hα
  have hmain : ∀ m : ℕ, ∀ s : Fin n, s.1 = m → mvpStreet α n s = some (π s) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro s hs_eq
      have ih_fin : ∀ u : Fin n, u < s → mvpStreet α n u = some (π u) :=
        fun u hu ↦ ih u.1 (hs_eq ▸ Fin.lt_def.mp hu) u rfl
      obtain ⟨c, hc⟩ :=
        Option.isSome_iff_exists.mp ((isMVPParkingFunction_iff_forall_isSome α).mp hpf s)
      let a : Fin n := π.symm c
      have hs_final : mvpStreet α n s = some (π a) := by simpa [a] using hc
      rcases lt_trichotomy a s with has | rfl | hsa
      · exact absurd (mvpStreet_injective α n (ih_fin a has) hs_final) (ne_of_lt has)
      · exact hs_final
      · exfalso
        by_cases htriv : α (π s) = s
        · have hs_eq_ps := mvpStreet_final_eq_of_mem_allowedPrefs_of_pref_eq hα htriv
          rw [hs_eq_ps, Option.some.injEq] at hs_final
          exact ne_of_lt hsa (π.injective hs_final)
        · have hmem_s : α (π s) ∈ allowedSpots π s := mem_allowedPrefs_iff.mp hα s
          have hj₀_lt : α (π s) < s := lt_of_mem_allowedSpots_of_ne hmem_s htriv
          have hπ_j₀ : π s < π (α (π s)) := lt_apply_of_mem_allowedSpots_of_ne hmem_s htriv
          let J : Finset (Fin n) := (Finset.Iio s).filter fun j ↦ π s < π j
          have hJ : J.Nonempty :=
            ⟨α (π s), Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hj₀_lt, hπ_j₀⟩⟩
          let jₘ : Fin n := J.max' hJ
          have hjₘ_mem := Finset.mem_filter.mp (Finset.max'_mem J hJ)
          have hjₘ_lt : jₘ < s := Finset.mem_Iio.mp hjₘ_mem.1
          have hπ_lt : π s < π jₘ := hjₘ_mem.2
          have hjₘ_max : ∀ j : Fin n, j < s → π s < π j → j ≤ jₘ := fun j hjs hπj ↦
            Finset.le_max' J j (Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hjs, hπj⟩)
          obtain ⟨ha_pref, _⟩ := pref_apply_eq_max_of_gt_of_le h321 h3412 hα hjₘ_lt hπ_lt
            hjₘ_max hsa (mvpStreet_pref_le α hs_final)
          let A : Finset (Fin n) := Finset.univ.filter fun d : Fin n ↦ s < π.symm d ∧ α d = jₘ
          have hpa_A : π a ∈ A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hsa, ha_pref⟩
          have hA : A.Nonempty := ⟨π a, hpa_A⟩
          let t₁ : Fin n := A.min' hA
          have ht₁_mem := (Finset.mem_filter.mp (Finset.min'_mem A hA)).2
          let a₁ : Fin n := π.symm t₁
          have ha₁_gt : s < a₁ := ht₁_mem.1
          have ht₁_pref : α t₁ = jₘ := ht₁_mem.2
          have ht₁_le_pa : t₁ ≤ π a := Finset.min'_le A (π a) hpa_A
          have ht₁_lt_pjₘ : t₁ < π jₘ := by
            have h := pref_apply_eq_max_of_gt_of_le h321 h3412 hα hjₘ_lt hπ_lt hjₘ_max ha₁_gt
              (by simpa [a₁, ht₁_pref] using hjₘ_lt.le)
            simpa [a₁] using h.2
          have hS₀_eq : (Finset.univ.filter fun d : Fin n ↦ d.1 < t₁.1 ∧ α d ≤ s) =
              ((Finset.Iic s).erase jₘ).image π := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_erase, Finset.mem_Iic]
            constructor
            · rintro ⟨hd_lt, hd_pref_le⟩
              have hd_lt_t₁ : d < t₁ := Fin.lt_def.mpr hd_lt
              refine ⟨π.symm d, ⟨?_, ?_⟩, π.apply_symm_apply d⟩
              · intro heq
                have hd_eq : d = π jₘ := by rw [← heq, π.apply_symm_apply]
                exact lt_asymm hd_lt_t₁ (hd_eq ▸ ht₁_lt_pjₘ)
              · by_contra hgt_s
                have hsv : s < π.symm d := not_le.mp hgt_s
                obtain ⟨hv_pref, _⟩ := pref_apply_eq_max_of_gt_of_le h321 h3412 hα hjₘ_lt
                  hπ_lt hjₘ_max hsv (by simpa using hd_pref_le)
                have hd_A : d ∈ A :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ d, hsv, by simpa using hv_pref⟩
                exact not_le_of_gt hd_lt_t₁ (Finset.min'_le A d hd_A)
            · rintro ⟨u, ⟨hu_ne, hu_le⟩, rfl⟩
              have hpu_lt : π u < t₁ := by
                have hpa₁ : π a₁ = t₁ := π.apply_symm_apply t₁
                rw [← hpa₁]
                rcases eq_or_lt_of_le hu_le with rfl | hu_lt
                · exact lt_apply_of_gt_of_avoids_perm321 h321 hjₘ_lt hπ_lt ha₁_gt
                · exact apply_lt_of_lt_of_ne_of_gt h321 h3412 hjₘ_lt hπ_lt hjₘ_max hu_lt
                    hu_ne ha₁_gt
              exact ⟨Fin.lt_def.mp hpu_lt,
                (le_of_mem_allowedSpots (mem_allowedPrefs_iff.mp hα u)).trans hu_le⟩
          obtain ⟨c₀, hc₀_mem, hs_succ⟩ :=
            exists_mem_prefix_mvpStreet_succ_eq_some hα hjₘ_lt ht₁_pref hS₀_eq
          have hs_persists : mvpStreet α n s = some c₀ := by
            refine mvpStreet_final_eq_of_no_later_pref α hs_succ t₁.isLt (fun d hd hds ↦ ?_)
            have ht₁_lt_d : t₁ < d := Fin.lt_def.mpr (Nat.lt_of_succ_le hd)
            let v : Fin n := π.symm d
            have hdv : π v = d := π.apply_symm_apply d
            rcases lt_trichotomy v s with hvs | rfl | hsv
            · have hle_v : α (π v) ≤ v := le_of_mem_allowedSpots (mem_allowedPrefs_iff.mp hα v)
              exact ne_of_lt (hle_v.trans_lt hvs) (hdv ▸ hds)
            · have hps_lt : π v < t₁ := by
                have hpa₁ : π a₁ = t₁ := π.apply_symm_apply t₁
                rw [← hpa₁]
                exact lt_apply_of_gt_of_avoids_perm321 h321 hjₘ_lt hπ_lt ha₁_gt
              exact lt_asymm ht₁_lt_d (hdv ▸ hps_lt)
            · exact pref_apply_ne_of_gt h321 hα hjₘ_lt hπ_lt hsv (hdv ▸ hds)
          rw [hs_persists, Option.some.injEq] at hs_final
          rw [← hS₀_eq, Finset.mem_filter] at hc₀_mem
          have hc₀_lt : c₀ < t₁ := Fin.lt_def.mpr hc₀_mem.2.1
          exact not_le_of_gt hc₀_lt (hs_final ▸ ht₁_le_pa)
  exact isMVPOutcome_iff.mpr fun j ↦ hmain j.1 j rfl

/-- If `π : Perm (Fin n)` avoids `(3, 2, 1)` and `(3, 4, 1, 2)`, then `π` achieves preference
independence (`mvpFiber π = allowedPrefs π`). -/
theorem achievesPreferenceIndependence_of_avoids_perm321_and_perm3412 {n : ℕ}
    {π : Equiv.Perm (Fin n)} (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412) :
    AchievesPreferenceIndependence π := by
  rw [achievesPreferenceIndependence_iff_mvpFiber_eq_allowedPrefs]
  exact Finset.Subset.antisymm (mvpFiber_subset_allowedPrefs π) fun α hα ↦
    mem_mvpFiber.mpr (isMVPOutcome_of_avoids_perm321_and_perm3412 h321 h3412 hα)

/-- If `π : Perm (Fin n)` avoids `(3, 2, 1)` and `(3, 4, 1, 2)`, then the MVP outcome fiber
cardinality equals the product of allowed-spot cardinalities:
$|\mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi)| = \prod_{j=1}^n |\Omega_j(\pi)|$. -/
theorem card_mvpFiber_eq_prod_of_avoids_perm321_and_perm3412 {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412) :
    (mvpFiber π).card = ∏ j : Fin n, (allowedSpots π j).card :=
  achievesPreferenceIndependence_iff.mp
    (achievesPreferenceIndependence_of_avoids_perm321_and_perm3412 h321 h3412)

/-- Complete characterization of preference independence: a permutation `π : Perm (Fin n)`
achieves preference independence if and only if `π` avoids `(3, 2, 1)` and `(3, 4, 1, 2)`. -/
theorem achievesPreferenceIndependence_iff_avoids_perm321_and_perm3412 {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    AchievesPreferenceIndependence π ↔
      π.AvoidsPattern PatternPerm.perm321 ∧ π.AvoidsPattern PatternPerm.perm3412 := by
  constructor
  · intro h
    rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.avoidsPattern_iff]
    exact ⟨fun hc ↦
        not_achievesPreferenceIndependence_of_contains_perm321_or_perm3412 (Or.inl hc) h,
      fun hc ↦
        not_achievesPreferenceIndependence_of_contains_perm321_or_perm3412 (Or.inr hc) h⟩
  · rintro ⟨h321, h3412⟩
    exact achievesPreferenceIndependence_of_avoids_perm321_and_perm3412 h321 h3412

/-- Equality holds in the product upper bound
$|\mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi)| = \prod_{j=1}^n |\Omega_j(\pi)|$ if and only if `π`
avoids `(3, 2, 1)` and `(3, 4, 1, 2)`. -/
theorem card_mvpFiber_eq_prod_iff_avoids_perm321_and_perm3412 {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (mvpFiber π).card = ∏ j : Fin n, (allowedSpots π j).card ↔
      π.AvoidsPattern PatternPerm.perm321 ∧ π.AvoidsPattern PatternPerm.perm3412 :=
  achievesPreferenceIndependence_iff.symm.trans
    (achievesPreferenceIndependence_iff_avoids_perm321_and_perm3412 π)

/-! ### Concrete evaluation on `(5, 1, 2, 3, 6, 9, 4, 7, 8)` -/

/-- The permutation `(5, 1, 2, 3, 6, 9, 4, 7, 8)` in `S_9`, encoded 0-indexed on `Fin 9` as
`![4, 0, 1, 2, 5, 8, 3, 6, 7]`. -/
def example32Perm : Equiv.Perm (Fin 9) where
  toFun := ![4, 0, 1, 2, 5, 8, 3, 6, 7]
  invFun := ![1, 2, 3, 6, 0, 4, 7, 8, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Unfolding formula for `example32Perm` on elements. -/
theorem example32Perm_def :
    (example32Perm : Fin 9 → Fin 9) = ![4, 0, 1, 2, 5, 8, 3, 6, 7] := by
  rfl

@[simp] theorem example32Perm_apply (i : Fin 9) :
    example32Perm i = (![4, 0, 1, 2, 5, 8, 3, 6, 7] : Fin 9 → Fin 9) i := by
  rfl

/-- `(5, 1, 2, 3, 6, 9, 4, 7, 8)` avoids `(3, 2, 1)`. -/
theorem example32Perm_avoids_perm321 :
    example32Perm.AvoidsPattern PatternPerm.perm321 := by
  rw [Equiv.Perm.avoidsPattern_perm321_iff]
  simp only [example32Perm_apply]
  decide

/-- `(5, 1, 2, 3, 6, 9, 4, 7, 8)` avoids `(3, 4, 1, 2)`. -/
theorem example32Perm_avoids_perm3412 :
    example32Perm.AvoidsPattern PatternPerm.perm3412 := by
  rw [Equiv.Perm.avoidsPattern_perm3412_iff]
  simp only [example32Perm_apply]
  decide

/-- For `π = (5, 1, 2, 3, 6, 9, 4, 7, 8)`, the product of allowed-spot cardinalities is `128`. -/
theorem prod_card_allowedSpots_example32Perm :
    (∏ j : Fin 9, (allowedSpots example32Perm j).card) = 128 := by
  have h0 : allowedSpots example32Perm 0 = {0} := by ext k; fin_cases k <;> simp
  have h1 : allowedSpots example32Perm 1 = {0, 1} := by ext k; fin_cases k <;> simp
  have h2 : allowedSpots example32Perm 2 = {0, 2} := by ext k; fin_cases k <;> simp
  have h3 : allowedSpots example32Perm 3 = {0, 3} := by ext k; fin_cases k <;> simp
  have h4 : allowedSpots example32Perm 4 = {4} := by ext k; fin_cases k <;> simp
  have h5 : allowedSpots example32Perm 5 = {5} := by ext k; fin_cases k <;> simp
  have h6 : allowedSpots example32Perm 6 = {0, 4, 5, 6} := by ext k; fin_cases k <;> simp
  have h7 : allowedSpots example32Perm 7 = {5, 7} := by ext k; fin_cases k <;> simp
  have h8 : allowedSpots example32Perm 8 = {5, 8} := by ext k; fin_cases k <;> simp
  rw [Fin.prod_univ_succ, Fin.prod_univ_eight]
  change (allowedSpots example32Perm 0).card *
      ((allowedSpots example32Perm 1).card * (allowedSpots example32Perm 2).card *
        (allowedSpots example32Perm 3).card * (allowedSpots example32Perm 4).card *
        (allowedSpots example32Perm 5).card * (allowedSpots example32Perm 6).card *
        (allowedSpots example32Perm 7).card * (allowedSpots example32Perm 8).card) = 128
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  decide

/-- `(5, 1, 2, 3, 6, 9, 4, 7, 8)` achieves preference independence. -/
theorem achievesPreferenceIndependence_example32Perm :
    AchievesPreferenceIndependence example32Perm :=
  achievesPreferenceIndependence_of_avoids_perm321_and_perm3412
    example32Perm_avoids_perm321 example32Perm_avoids_perm3412

/-- Fiber cardinality of `(5, 1, 2, 3, 6, 9, 4, 7, 8)` under the MVP outcome map:
$|\mathcal{O}_{\mathrm{MVP}_9}^{-1}((5, 1, 2, 3, 6, 9, 4, 7, 8))| = 128$. -/
theorem card_mvpFiber_example32Perm :
    (mvpFiber example32Perm).card = 128 := by
  rw [card_mvpFiber_eq_prod_of_avoids_perm321_and_perm3412
    example32Perm_avoids_perm321 example32Perm_avoids_perm3412,
    prod_card_allowedSpots_example32Perm]

end Papers.arxiv_2207_13041
