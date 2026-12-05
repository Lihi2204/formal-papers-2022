module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald G. Ferschweiler, Ryan Blair,
   Alexander R. Klotz, "Percolation and Dissolution of Borromean Networks", arXiv:2206.13571
   (v1), https://arxiv.org/abs/2206.13571, DOI: https://doi.org/10.1103/PhysRevE.107.024304.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13571.SingletTriplet

/-!
# Infinite-Lattice $\mathbb{Z}^2$ Bernoulli Probabilities and Localization

Extends the finite-box Ziff bridge, Borromean singlet ($P_{1B}$), and Borromean L-triplet
($P_{3B}$) results to the infinite square lattice $\mathbb{Z} \times \mathbb{Z}$ under the
Bernoulli product measure $\mathbb{P}_q = \bigotimes_{v \in \mathbb{Z}^2} \mathrm{Ber}(q)$
with $p = 1 - q$.

## Main declarations

- `Papers.«arxiv-2206.13571».bernoulliHomMeasure_real_preimage_comp_injective`:
  finite-box marginal pullback of homogeneous Bernoulli product measure on
  $\mathbb{Z} \times \mathbb{Z}$.
- `Papers.«arxiv-2206.13571».ziffDoubletTripletEvent_iff_Z2`,
  `Papers.«arxiv-2206.13571».bernoulliHomMeasure_real_Z2_ziffDoubletTriplet`:
  $\mathbb{Z}^2$ localization and probability $q^2(1 - (1 - q)^4)$ of Ziff's doublet-to-triplet
  bridge event at any lattice site $v \in \mathbb{Z} \times \mathbb{Z}$.
- `Papers.«arxiv-2206.13571».bernoulliHomMeasure_real_Z2_borromeanSinglet`,
  `Papers.«arxiv-2206.13571».bernoulliHomMeasure_real_Z2_borromeanSinglet_component`:
  exact $\mathbb{Z}^2$ isolated singlet probability $P_{1B}(1 - q, q)$ and singleton connected
  component support characterization at any lattice site $v$.
- `Papers.«arxiv-2206.13571».isIsolatedBorromeanLTriplet_iff_Z2`,
  `Papers.«arxiv-2206.13571».bernoulliHomMeasure_real_Z2_borromeanTriplet`,
  `Papers.«arxiv-2206.13571».bernoulliHomMeasure_real_Z2_borromeanTriplet_cluster`,
  `Papers.«arxiv-2206.13571».bernoulliHomMeasure_real_Z2_borromeanTriplet_ne_printed`:
  translation-equivariant $\mathbb{Z}^2$ cluster localization for all four central L-triplet
  orientations, exact isolated triplet probability $P_{3B}(1 - q, q)$, and strict inequality
  against the printed Equation (2) polynomial for $0 < q < 1$.

## Source correspondence

- `main.tex` (`arXiv:2206.13571v1`), Section III.A (line 183) and
  Section III.C (lines 203–217, Equations (1) and (2)).

## Formalization notes

None in this module (see `Papers/arxiv-2206.13571/SingletTriplet.lean` for Equation (2)).
-/

public section

namespace Papers.arxiv_2206_13571

open Combinatorics.Grid ProbabilityTheory SimpleGraph

/-! ### Finite-box marginal pullback on $\mathbb{Z} \times \mathbb{Z}$ -/

section PullbackHelper

/-- Marginal pullback of the homogeneous Bernoulli product measure on $\mathbb{Z} \times \mathbb{Z}$
along an injective finite-window embedding $f : \iota \to \mathbb{Z} \times \mathbb{Z}$. -/
theorem bernoulliHomMeasure_real_preimage_comp_injective {ι : Type*} [Finite ι]
    (q : unitInterval) {f : ι → ℤ × ℤ} (hf : Function.Injective f) (E : Set (ι → Bool)) :
    (bernoulliHomMeasure (ℤ × ℤ) q).real {ω : ℤ × ℤ → Bool | (fun u ↦ ω (f u)) ∈ E} =
      (bernoulliHomMeasure ι q).real E := by
  let S : Set (ℤ × ℤ) := Set.range f; let e : ι ≃ S := Equiv.ofInjective f hf
  let ePi := MeasurableEquiv.piCongrLeft (fun _ : S ↦ Bool) e
  let Φ : (ℤ × ℤ → Bool) → (ι → Bool) := fun ω ↦ ePi.symm (S.domRestrict ω)
  have hΦ_apply : ∀ (ω : ℤ × ℤ → Bool) (u : ι), Φ ω u = ω (f u) := fun _ _ ↦ rfl
  have hpre : {ω : ℤ × ℤ → Bool | (fun u ↦ ω (f u)) ∈ E} = Φ ⁻¹' E := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun h ↦ (funext (hΦ_apply ω)) ▸ h, fun h ↦ (funext (hΦ_apply ω)).symm ▸ h⟩
  have hdom_meas : Measurable (S.domRestrict : (ℤ × ℤ → Bool) → S → Bool) :=
    Measurable.of_eval fun s : S ↦ measurable_pi_apply (s : ℤ × ℤ)
  have hmap_dom : (bernoulliHomMeasure (ℤ × ℤ) q).map S.domRestrict =
      bernoulliProdMeasure (fun _ : S ↦ q) := by
    rw [bernoulliHomMeasure_def]; exact map_domRestrict_bernoulliProdMeasure (fun _ ↦ q) S
  have hmap_ePi : (bernoulliProdMeasure (fun _ : S ↦ q)).map ePi.symm =
      bernoulliHomMeasure ι q := by
    have heq : (ePi.symm : (S → Bool) → ι → Bool) =
        MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Bool) e.symm := by
      funext g u; simp [ePi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [bernoulliHomMeasure_def, heq]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ : ι ↦ q) e.symm
  have hmap : (bernoulliHomMeasure (ℤ × ℤ) q).map Φ = bernoulliHomMeasure ι q := by
    change (bernoulliHomMeasure (ℤ × ℤ) q).map (ePi.symm ∘ S.domRestrict) = _
    rw [← MeasureTheory.Measure.map_map ePi.symm.measurable hdom_meas, hmap_dom, hmap_ePi]
  have hΦ_meas : Measurable Φ := ePi.symm.measurable.comp hdom_meas
  rw [hpre, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, ← hmap,
    MeasureTheory.Measure.map_apply hΦ_meas (Set.Countable.measurableSet (Set.to_countable _))]

end PullbackHelper

/-! ### Ziff doublet-to-triplet bridge on $\mathbb{Z} \times \mathbb{Z}$ -/

section ZiffZ2

private lemma ziff_z2_tri_iff (v z : ℤ × ℤ) :
    IsUnitRightTriangle v (v.1 + 1, v.2) z ↔
      z = (v.1, v.2 - 1) ∨ z = (v.1 + 1, v.2 - 1) ∨
        z = (v.1, v.2 + 1) ∨ z = (v.1 + 1, v.2 + 1) := by
  rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
    isRightAngleCorner_iff_coords]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : z.1 = v.1 ∨ z.1 = v.1 + 1 := by omega
    have h2 : z.2 = v.2 - 1 ∨ z.2 = v.2 + 1 := by omega
    rcases h1 with hx | hx <;> rcases h2 with hy | hy
    · exact Or.inl (Prod.ext hx hy)
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hx hy)))
    · exact Or.inr (Or.inl (Prod.ext hx hy))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext hx hy)))
  · rintro (rfl | rfl | rfl | rfl) <;> dsimp only <;> omega

/-- Localization equivalence on $\mathbb{Z} \times \mathbb{Z}$ for Ziff's doublet-to-triplet
bridge: two horizontally adjacent sites $v$ and $v + (1, 0)$ are occupied and directly adjacent
in `borromeanGraphZ2 ω` if and only if the restriction of $\omega$ to the $2 \times 3$ box
$\{v_1, v_1 + 1\} \times \{v_2 - 1, v_2, v_2 + 1\}$ belongs to `ziffDoubletTripletEvent`. -/
theorem ziffDoubletTripletEvent_iff_Z2 (ω : ℤ × ℤ → Bool) (v : ℤ × ℤ) :
    (∃ (h0 : ω v = true) (h1 : ω (v.1 + 1, v.2) = true),
      (borromeanGraphZ2 ω).Adj ⟨v, h0⟩ ⟨(v.1 + 1, v.2), h1⟩) ↔
      (fun u : Fin 2 × Fin 3 ↦ ω (v.1 + (u.1 : ℤ), v.2 + (u.2 : ℤ) - 1)) ∈
        ziffDoubletTripletEvent := by
  simp only [borromeanGraphZ2_adj, ziffDoubletTripletEvent_def, Set.mem_ofPred_eq,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    add_zero, add_sub_cancel_right]
  refine ⟨fun ⟨h0, h1, z, hz, htri⟩ ↦ ⟨h0, h1, ?_⟩, fun ⟨h0, h1, h⟩ ↦ ⟨h0, h1, ?_⟩⟩
  · rcases (ziff_z2_tri_iff v z).mp htri with rfl | rfl | rfl | rfl
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (Or.inl (by simpa [add_sub_assoc] using hz)))
    · exact Or.inr (Or.inr (Or.inr (by simpa [add_sub_assoc] using hz)))
  · rcases h with h | h | h | h
    · exact ⟨(v.1, v.2 - 1), h, (ziff_z2_tri_iff v _).mpr (Or.inl rfl)⟩
    · exact ⟨(v.1 + 1, v.2 - 1), h, (ziff_z2_tri_iff v _).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨(v.1, v.2 + 1), by simpa [add_sub_assoc] using h,
        (ziff_z2_tri_iff v _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨(v.1 + 1, v.2 + 1), by simpa [add_sub_assoc] using h,
        (ziff_z2_tri_iff v _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- Under the infinite-lattice product measure $\mathbb{P}_q$ on $\mathbb{Z} \times \mathbb{Z}$,
the probability that $v$ and $v + (1, 0)$ form a Borromean-linked doublet equals Ziff's bridge
probability $q^2 (1 - (1 - q)^4)$. -/
theorem bernoulliHomMeasure_real_Z2_ziffDoubletTriplet (q : unitInterval) (v : ℤ × ℤ) :
    (bernoulliHomMeasure (ℤ × ℤ) q).real
        {ω | ∃ (h0 : ω v = true) (h1 : ω (v.1 + 1, v.2) = true),
          (borromeanGraphZ2 ω).Adj ⟨v, h0⟩ ⟨(v.1 + 1, v.2), h1⟩} =
      ziffDoubletToTripletProb (q : ℝ) := by
  let f : Fin 2 × Fin 3 → ℤ × ℤ := fun u ↦ (v.1 + (u.1 : ℤ), v.2 + (u.2 : ℤ) - 1)
  have hf : Function.Injective f := fun a b hab ↦ by
    simp only [f, Prod.mk.injEq] at hab; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have heq : {ω : ℤ × ℤ → Bool | ∃ (h0 : ω v = true) (h1 : ω (v.1 + 1, v.2) = true),
      (borromeanGraphZ2 ω).Adj ⟨v, h0⟩ ⟨(v.1 + 1, v.2), h1⟩} =
      {ω : ℤ × ℤ → Bool | (fun u ↦ ω (f u)) ∈ ziffDoubletTripletEvent} := by
    ext ω; exact ziffDoubletTripletEvent_iff_Z2 ω v
  rw [heq, bernoulliHomMeasure_real_preimage_comp_injective q hf,
    bernoulliHomMeasure_real_ziffDoubletTripletEvent]

end ZiffZ2

/-! ### Borromean isolated singlet probability $P_{1B}$ on $\mathbb{Z} \times \mathbb{Z}$ -/

section SingletZ2

/-- Under the infinite-lattice product measure $\mathbb{P}_q$ on $\mathbb{Z} \times \mathbb{Z}$,
the probability that a site $v \in \mathbb{Z} \times \mathbb{Z}$ is an isolated vertex in
`borromeanGraphZ2` equals $P_{1B}(1 - q, q)$. -/
theorem bernoulliHomMeasure_real_Z2_borromeanSinglet (q : unitInterval) (v : ℤ × ℤ) :
    (bernoulliHomMeasure (ℤ × ℤ) q).real
        {ω | ∃ h : ω v = true, ∀ w : OccupiedSite ω, ¬ (borromeanGraphZ2 ω).Adj ⟨v, h⟩ w} =
      borromeanSingletProb (1 - (q : ℝ)) (q : ℝ) := by
  let f : Fin 3 × Fin 3 → ℤ × ℤ := fun u ↦ (v.1 + (u.1 : ℤ) - 1, v.2 + (u.2 : ℤ) - 1)
  have hf : Function.Injective f := fun a b hab ↦ by
    simp only [f, Prod.mk.injEq] at hab; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have heq : {ω : ℤ × ℤ → Bool |
      ∃ h : ω v = true, ∀ w : OccupiedSite ω, ¬ (borromeanGraphZ2 ω).Adj ⟨v, h⟩ w} =
      {ω : ℤ × ℤ → Bool | (fun u ↦ ω (f u)) ∈ {ω₃ | IsIsolatedBorromean3x3 ω₃}} := by
    ext ω; exact isIsolatedBorromean3x3_iff_Z2 ω v
  rw [heq, bernoulliHomMeasure_real_preimage_comp_injective q hf,
    bernoulliHomMeasure_real_isolatedBorromean3x3]

/-- Connected-component characterization of the $\mathbb{Z} \times \mathbb{Z}$ isolated singlet
event: the probability that site $v$ is occupied and its connected component in
`borromeanGraphZ2 ω` has support $\{v\}$ equals $P_{1B}(1 - q, q)$. -/
theorem bernoulliHomMeasure_real_Z2_borromeanSinglet_component (q : unitInterval) (v : ℤ × ℤ) :
    (bernoulliHomMeasure (ℤ × ℤ) q).real
        {ω | ∃ h : ω v = true,
          ((borromeanGraphZ2 ω).connectedComponentMk ⟨v, h⟩).supp = {⟨v, h⟩}} =
      borromeanSingletProb (1 - (q : ℝ)) (q : ℝ) := by
  have heq : {ω : ℤ × ℤ → Bool | ∃ h : ω v = true,
      ((borromeanGraphZ2 ω).connectedComponentMk ⟨v, h⟩).supp = {⟨v, h⟩}} =
      {ω | ∃ h : ω v = true, ∀ w : OccupiedSite ω, ¬ (borromeanGraphZ2 ω).Adj ⟨v, h⟩ w} := by
    ext ω; refine exists_congr fun h ↦ ?_; rw [Set.ext_iff]
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
    refine ⟨fun hsupp w hadj ↦ ?_, fun hnoadj w ↦ ⟨fun ⟨walk⟩ ↦ ?_, ?_⟩⟩
    · have hw : w = ⟨v, h⟩ := (hsupp w).mp (SimpleGraph.reachable_comm.mp hadj.reachable)
      rw [hw] at hadj; exact (borromeanGraphZ2 ω).loopless.irrefl ⟨v, h⟩ hadj
    · match walk.reverse with
      | .nil => rfl
      | .cons hadj _ => exact False.elim (hnoadj _ hadj)
    · rintro rfl; exact SimpleGraph.Reachable.refl _
  rw [heq, bernoulliHomMeasure_real_Z2_borromeanSinglet]

end SingletZ2

/-! ### Borromean isolated L-triplet localization and $P_{3B}$ on $\mathbb{Z} \times \mathbb{Z}$ -/

section TripletZ2

private lemma centralLTriplets_card_three :
    ∀ L ∈ ({centralLTriplet0, centralLTriplet1, centralLTriplet2, centralLTriplet3} :
      Finset (Finset (Fin 4 × Fin 4))), L.card = 3 := by
  have hcard : ∀ {a b c : Fin 4 × Fin 4}, a ≠ b → a ≠ c → b ≠ c →
      ({a, b, c} : Finset (Fin 4 × Fin 4)).card = 3 := fun hab hac hbc ↦ by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  intro L hL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · rw [centralLTriplet0_def]
    exact hcard (by decide) (by decide) (by decide)
  · rw [centralLTriplet1_eq]
    exact hcard (by decide) (by decide) (by decide)
  · rw [centralLTriplet2_eq]
    exact hcard (by decide) (by decide) (by decide)
  · rw [centralLTriplet3_eq]
    exact hcard (by decide) (by decide) (by decide)

private lemma exists_third_of_tri {L : Finset (Fin 4 × Fin 4)} {a b c : Fin 4 × Fin 4}
    (hL : L = {a, b, c})
    (htri : IsUnitRightTriangle (rectSiteToZ2 a) (rectSiteToZ2 b) (rectSiteToZ2 c)) :
    ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∃ z ∈ L,
      IsUnitRightTriangle (rectSiteToZ2 x) (rectSiteToZ2 y) (rectSiteToZ2 z) := by
  subst hL
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨c, by simp, htri⟩
  · exact ⟨b, by simp, htri.symm₂₃⟩
  · exact ⟨c, by simp, htri.symm₁₂⟩
  · exact absurd rfl hxy
  · exact ⟨a, by simp, htri.symm₁₂.symm₂₃⟩
  · exact ⟨b, by simp, htri.symm₂₃.symm₁₂⟩
  · exact ⟨a, by simp, htri.symm₂₃.symm₁₂.symm₂₃⟩
  · exact absurd rfl hxy

private lemma centralLTriplets_interior_and_tri :
    ∀ L ∈ ({centralLTriplet0, centralLTriplet1, centralLTriplet2, centralLTriplet3} :
      Finset (Finset (Fin 4 × Fin 4))),
      (∀ x ∈ L, 1 ≤ (x.1 : ℤ) ∧ (x.1 : ℤ) ≤ 2 ∧ 1 ≤ (x.2 : ℤ) ∧ (x.2 : ℤ) ≤ 2) ∧
        ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∃ z ∈ L,
          IsUnitRightTriangle (rectSiteToZ2 x) (rectSiteToZ2 y) (rectSiteToZ2 z) := by
  have hint : ∀ {a b c : Fin 4 × Fin 4},
      (1 ≤ a.1.val ∧ a.1.val ≤ 2 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ 2) →
      (1 ≤ b.1.val ∧ b.1.val ≤ 2 ∧ 1 ≤ b.2.val ∧ b.2.val ≤ 2) →
      (1 ≤ c.1.val ∧ c.1.val ≤ 2 ∧ 1 ≤ c.2.val ∧ c.2.val ≤ 2) →
      ∀ x ∈ ({a, b, c} : Finset (Fin 4 × Fin 4)),
        1 ≤ (x.1 : ℤ) ∧ (x.1 : ℤ) ≤ 2 ∧ 1 ≤ (x.2 : ℤ) ∧ (x.2 : ℤ) ≤ 2 := by
    intro a b c ha hb hc x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  intro L hL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · refine ⟨?_, exists_third_of_tri centralLTriplet0_def ?_⟩
    · rw [centralLTriplet0_def]
      exact hint (by decide) (by decide) (by decide)
    · rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords,
        isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords]
      simp only [rectSiteToZ2_apply, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.one_mod, Nat.cast_one, Nat.cast_ofNat]
      norm_num
  · refine ⟨?_, exists_third_of_tri centralLTriplet1_eq ?_⟩
    · rw [centralLTriplet1_eq]
      exact hint (by decide) (by decide) (by decide)
    · rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords,
        isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords]
      simp only [rectSiteToZ2_apply, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.one_mod, Nat.cast_one, Nat.cast_ofNat]
      norm_num
  · refine ⟨?_, exists_third_of_tri centralLTriplet2_eq ?_⟩
    · rw [centralLTriplet2_eq]
      exact hint (by decide) (by decide) (by decide)
    · rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords,
        isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords]
      simp only [rectSiteToZ2_apply, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.one_mod, Nat.cast_one, Nat.cast_ofNat]
      norm_num
  · refine ⟨?_, exists_third_of_tri centralLTriplet3_eq ?_⟩
    · rw [centralLTriplet3_eq]
      exact hint (by decide) (by decide) (by decide)
    · rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords,
        isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords]
      simp only [rectSiteToZ2_apply, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.one_mod, Nat.cast_one, Nat.cast_ofNat]
      norm_num

private lemma isUnitRightTriangle_shift4 (v : ℤ × ℤ) (a b c : Fin 4 × Fin 4) :
    IsUnitRightTriangle (v.1 + (a.1 : ℤ), v.2 + (a.2 : ℤ))
      (v.1 + (b.1 : ℤ), v.2 + (b.2 : ℤ)) (v.1 + (c.1 : ℤ), v.2 + (c.2 : ℤ)) ↔
      IsUnitRightTriangle (rectSiteToZ2 a) (rectSiteToZ2 b) (rectSiteToZ2 c) := by
  have hrc : ∀ x y z : Fin 4 × Fin 4,
      IsRightAngleCorner (v.1 + (x.1 : ℤ), v.2 + (x.2 : ℤ))
        (v.1 + (y.1 : ℤ), v.2 + (y.2 : ℤ)) (v.1 + (z.1 : ℤ), v.2 + (z.2 : ℤ)) ↔
      IsRightAngleCorner (rectSiteToZ2 x) (rectSiteToZ2 y) (rectSiteToZ2 z) := fun x y z ↦ by
    simp only [isRightAngleCorner_iff_coords, rectSiteToZ2_apply]; omega
  simp only [isUnitRightTriangle_def, hrc]

/-- Translation-equivariant $\mathbb{Z}^2$ localization equivalence for all four central
L-triplets $L \in \{L_0, L_1, L_2, L_3\}$ at any basepoint $v \in \mathbb{Z} \times \mathbb{Z}$:
the shifted triplet $v + L$ forms an isolated connected component in `borromeanGraphZ2 ω` if and
only if the restriction of $\omega$ to $v + \mathrm{Fin}\,4 \times \mathrm{Fin}\,4$ satisfies
`IsIsolatedBorromeanLTriplet L`. -/
theorem isIsolatedBorromeanLTriplet_iff_Z2
    {L : Finset (Fin 4 × Fin 4)}
    (hL : L ∈ ({centralLTriplet0, centralLTriplet1, centralLTriplet2, centralLTriplet3} :
      Finset (Finset (Fin 4 × Fin 4))))
    {a : Fin 4 × Fin 4} (ha : a ∈ L) (ω : ℤ × ℤ → Bool) (v : ℤ × ℤ) :
    (∃ hocc : ∀ x ∈ L, ω (v.1 + (x.1 : ℤ), v.2 + (x.2 : ℤ)) = true,
      ∀ w : OccupiedSite ω,
        (borromeanGraphZ2 ω).Reachable
          ⟨(v.1 + (a.1 : ℤ), v.2 + (a.2 : ℤ)), hocc a ha⟩ w ↔
          ∃ x ∈ L, (v.1 + (x.1 : ℤ), v.2 + (x.2 : ℤ)) = w.1) ↔
      IsIsolatedBorromeanLTriplet L
        (fun u : Fin 4 × Fin 4 ↦ ω (v.1 + (u.1 : ℤ), v.2 + (u.2 : ℤ))) := by
  let shift : Fin 4 × Fin 4 → ℤ × ℤ := fun u ↦ (v.1 + (u.1 : ℤ), v.2 + (u.2 : ℤ))
  have hshift_inj : Function.Injective shift := fun p q hpq ↦ by
    simp only [shift, Prod.mk.injEq] at hpq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  obtain ⟨hint, htriL⟩ := centralLTriplets_interior_and_tri L hL
  have hreach_L : ∀ (hocc : ∀ x ∈ L, ω (shift x) = true) {x : Fin 4 × Fin 4} (hx : x ∈ L),
      (borromeanGraphZ2 ω).Reachable ⟨shift a, hocc a ha⟩ ⟨shift x, hocc x hx⟩ := by
    intro hocc x hx; by_cases hxa : x = a
    · subst hxa; exact SimpleGraph.Reachable.refl _
    · obtain ⟨z, hz, htri⟩ := htriL a ha x hx (Ne.symm hxa)
      exact (borromeanGraphZ2_adj.mpr
        ⟨shift z, hocc z hz, (isUnitRightTriangle_shift4 v a x z).mpr htri⟩).reachable
  rw [isIsolatedBorromeanLTriplet_def]
  refine ⟨fun ⟨hocc, hreach⟩ ↦ ⟨hocc, fun x hxL y hyL hy z hz hxyz ↦ ?_⟩,
    fun ⟨hocc, hclosed⟩ ↦ ⟨hocc, fun w ↦ ⟨fun ⟨walk⟩ ↦ ?_,
      fun ⟨x, hxL, hwx⟩ ↦ (Subtype.ext hwx : (⟨shift x, hocc x hxL⟩ : OccupiedSite ω) = w) ▸
        hreach_L hocc hxL⟩⟩⟩
  · obtain ⟨x', hx', heq⟩ := (hreach ⟨shift y, hy⟩).mp ((hreach_L hocc hxL).trans
      (borromeanGraphZ2_adj.mpr
        ⟨shift z, hz, (isUnitRightTriangle_shift4 v x y z).mpr hxyz⟩).reachable)
    exact hyL (hshift_inj heq.symm ▸ hx')
  · have walk_mem : ∀ {u q : OccupiedSite ω}, (borromeanGraphZ2 ω).Walk u q →
        (∃ x ∈ L, shift x = u.1) → ∃ x' ∈ L, shift x' = q.1 := by
      intro u q walk hu; induction walk with
      | nil => exact hu
      | @cons p r s hpr _ ih =>
        refine ih ?_; rcases hu with ⟨x, hxL, hpx⟩
        rcases borromeanGraphZ2_adj.mp hpr with ⟨z, hz, htri⟩; rw [← hpx] at htri
        have hx_int := hint x hxL
        have hb : (r.1.1 - (shift x).1).natAbs ≤ 1 ∧ (r.1.2 - (shift x).2).natAbs ≤ 1 ∧
            (z.1 - (shift x).1).natAbs ≤ 1 ∧ (z.2 - (shift x).2).natAbs ≤ 1 := by
          rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords,
            isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords] at htri; omega
        dsimp only [shift] at hb
        let y₀ : Fin 4 × Fin 4 :=
          (⟨(r.1.1 - v.1).toNat, by omega⟩, ⟨(r.1.2 - v.2).toNat, by omega⟩)
        let z₀ : Fin 4 × Fin 4 :=
          (⟨(z.1 - v.1).toNat, by omega⟩, ⟨(z.2 - v.2).toNat, by omega⟩)
        have hy₀ : shift y₀ = r.1 := by ext <;> simp only [shift, y₀] <;> omega
        have hz₀ : shift z₀ = z := by ext <;> simp only [shift, z₀] <;> omega
        by_cases hyL : y₀ ∈ L
        · exact ⟨y₀, hyL, hy₀⟩
        · refine False.elim (hclosed x hxL y₀ hyL ?_ z₀ ?_ ?_)
          · change ω (shift y₀) = true; rw [hy₀]; exact r.2
          · change ω (shift z₀) = true; rw [hz₀]; exact hz
          · have htri' : IsUnitRightTriangle (shift x) (shift y₀) (shift z₀) := by
              rw [hy₀, hz₀]; exact htri
            exact (isUnitRightTriangle_shift4 v x y₀ z₀).mp htri'
    exact walk_mem walk ⟨a, ha, rfl⟩

/-- Under the infinite-lattice product measure $\mathbb{P}_q$ on $\mathbb{Z} \times \mathbb{Z}$,
the probability that the $4 \times 4$ window at any basepoint $v \in \mathbb{Z} \times \mathbb{Z}$
contains an isolated central Borromean L-triplet in one of the four orientations
$\{L_0, L_1, L_2, L_3\}$ equals $P_{3B}(1 - q, q)$. -/
theorem bernoulliHomMeasure_real_Z2_borromeanTriplet (q : unitInterval) (v : ℤ × ℤ) :
    (bernoulliHomMeasure (ℤ × ℤ) q).real
        (⋃ L ∈ ({centralLTriplet0, centralLTriplet1, centralLTriplet2, centralLTriplet3} :
          Finset (Finset (Fin 4 × Fin 4))),
          {ω : ℤ × ℤ → Bool |
            IsIsolatedBorromeanLTriplet L
              (fun u : Fin 4 × Fin 4 ↦ ω (v.1 + (u.1 : ℤ), v.2 + (u.2 : ℤ)))}) =
      borromeanTripletProb (1 - (q : ℝ)) (q : ℝ) := by
  let f : Fin 4 × Fin 4 → ℤ × ℤ := fun u ↦ (v.1 + (u.1 : ℤ), v.2 + (u.2 : ℤ))
  have hf : Function.Injective f := fun a b hab ↦ by
    simp only [f, Prod.mk.injEq] at hab
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let E4 : Set (Fin 4 × Fin 4 → Bool) :=
    {ω₄ | IsIsolatedBorromeanLTriplet centralLTriplet0 ω₄} ∪
      {ω₄ | IsIsolatedBorromeanLTriplet centralLTriplet1 ω₄} ∪
      {ω₄ | IsIsolatedBorromeanLTriplet centralLTriplet2 ω₄} ∪
      {ω₄ | IsIsolatedBorromeanLTriplet centralLTriplet3 ω₄}
  have heq : (⋃ L ∈ ({centralLTriplet0, centralLTriplet1, centralLTriplet2, centralLTriplet3} :
        Finset (Finset (Fin 4 × Fin 4))),
      {ω : ℤ × ℤ → Bool | IsIsolatedBorromeanLTriplet L (fun u ↦ ω (f u))}) =
      {ω : ℤ × ℤ → Bool | (fun u ↦ ω (f u)) ∈ E4} := by
    ext ω
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion,
      Set.mem_ofPred_eq, exists_prop, E4, Set.mem_union]
    constructor
    · rintro ⟨L, rfl | rfl | rfl | rfl, h⟩ <;> tauto
    · rintro (((h | h) | h) | h)
      · exact ⟨centralLTriplet0, Or.inl rfl, h⟩
      · exact ⟨centralLTriplet1, Or.inr (Or.inl rfl), h⟩
      · exact ⟨centralLTriplet2, Or.inr (Or.inr (Or.inl rfl)), h⟩
      · exact ⟨centralLTriplet3, Or.inr (Or.inr (Or.inr rfl)), h⟩
  rw [heq, bernoulliHomMeasure_real_preimage_comp_injective q hf E4,
    bernoulliHomMeasure_real_isolatedBorromeanLTriplet_union]

/-- Cluster-component formulation on $\mathbb{Z} \times \mathbb{Z}$ for the isolated Borromean
L-triplet event: the probability that the shifted triplet $v + L$ forms an isolated connected
component of `borromeanGraphZ2 ω` for one of the four central L-triplets
$L \in \{L_0, L_1, L_2, L_3\}$ equals $P_{3B}(1 - q, q)$. -/
theorem bernoulliHomMeasure_real_Z2_borromeanTriplet_cluster (q : unitInterval) (v : ℤ × ℤ) :
    (bernoulliHomMeasure (ℤ × ℤ) q).real
        (⋃ L ∈ ({centralLTriplet0, centralLTriplet1, centralLTriplet2, centralLTriplet3} :
          Finset (Finset (Fin 4 × Fin 4))),
          {ω : ℤ × ℤ → Bool |
            ∃ (a : Fin 4 × Fin 4) (ha : a ∈ L)
              (hocc : ∀ x ∈ L, ω (v.1 + (x.1 : ℤ), v.2 + (x.2 : ℤ)) = true),
              ∀ w : OccupiedSite ω,
                (borromeanGraphZ2 ω).Reachable
                  ⟨(v.1 + (a.1 : ℤ), v.2 + (a.2 : ℤ)), hocc a ha⟩ w ↔
                  ∃ x ∈ L, (v.1 + (x.1 : ℤ), v.2 + (x.2 : ℤ)) = w.1}) =
      borromeanTripletProb (1 - (q : ℝ)) (q : ℝ) := by
  have hunion : (⋃ L ∈ ({centralLTriplet0, centralLTriplet1, centralLTriplet2, centralLTriplet3} :
        Finset (Finset (Fin 4 × Fin 4))),
        {ω : ℤ × ℤ → Bool |
          ∃ (a : Fin 4 × Fin 4) (ha : a ∈ L)
            (hocc : ∀ x ∈ L, ω (v.1 + (x.1 : ℤ), v.2 + (x.2 : ℤ)) = true),
            ∀ w : OccupiedSite ω,
              (borromeanGraphZ2 ω).Reachable
                ⟨(v.1 + (a.1 : ℤ), v.2 + (a.2 : ℤ)), hocc a ha⟩ w ↔
                ∃ x ∈ L, (v.1 + (x.1 : ℤ), v.2 + (x.2 : ℤ)) = w.1}) =
      ⋃ L ∈ ({centralLTriplet0, centralLTriplet1, centralLTriplet2, centralLTriplet3} :
        Finset (Finset (Fin 4 × Fin 4))),
        {ω : ℤ × ℤ → Bool |
          IsIsolatedBorromeanLTriplet L
            (fun u : Fin 4 × Fin 4 ↦ ω (v.1 + (u.1 : ℤ), v.2 + (u.2 : ℤ)))} := by
    refine Set.iUnion₂_congr fun L hL ↦ ?_
    have hcard : L.card = 3 := centralLTriplets_card_three L hL
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, ha, hocc, hreach⟩ ↦ (isIsolatedBorromeanLTriplet_iff_Z2 hL ha ω v).mp
      ⟨hocc, hreach⟩, fun hiso ↦
      let ⟨hocc, hreach⟩ := (isIsolatedBorromeanLTriplet_iff_Z2 hL ha₀ ω v).mpr hiso
      ⟨a₀, ha₀, hocc, hreach⟩⟩
  rw [hunion, bernoulliHomMeasure_real_Z2_borromeanTriplet]

/-- For every $0 < q < 1$, the exact $\mathbb{Z}^2$ Bernoulli measure of the isolated Borromean
L-triplet event is strictly greater than the printed Equation (2) polynomial
`borromeanTripletProbPrinted (1 - q) q`. -/
theorem bernoulliHomMeasure_real_Z2_borromeanTriplet_ne_printed (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (v : ℤ × ℤ) :
    borromeanTripletProbPrinted (1 - (q : ℝ)) (q : ℝ) <
      (bernoulliHomMeasure (ℤ × ℤ) q).real
        (⋃ L ∈ ({centralLTriplet0, centralLTriplet1, centralLTriplet2, centralLTriplet3} :
          Finset (Finset (Fin 4 × Fin 4))),
          {ω : ℤ × ℤ → Bool |
            IsIsolatedBorromeanLTriplet L
              (fun u : Fin 4 × Fin 4 ↦ ω (v.1 + (u.1 : ℤ), v.2 + (u.2 : ℤ)))}) := by
  rw [bernoulliHomMeasure_real_Z2_borromeanTriplet q v]
  exact borromeanTripletProb_printed_lt_exact hq0 hq1

end TripletZ2

end Papers.arxiv_2206_13571
