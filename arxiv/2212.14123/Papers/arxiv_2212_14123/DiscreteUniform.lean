module

public import Papers.arxiv_2212_14123.Distances

/-!
# Finite Uniform Measure Networks: Divisibility and Symmetry

Formalizes the finite uniform measure network classes `C_fin` (`IsFiniteUniform`) and `C_n`
(`IsFiniteUniformOfCard`), the divisibility criterion `GM_p(X, Y) < ⊤ ↔ n ∣ m`, and
equal-cardinality symmetry `GM_p(X, Y) = GM_p(Y, X) < ⊤` on `C_n` (`Proposition 3.7`).

## Main declarations

- `Papers.«arxiv-2212.14123».MeasureNetwork.IsFiniteUniform`,
  `Papers.«arxiv-2212.14123».MeasureNetwork.IsFiniteUniformOfCard`,
  `Papers.«arxiv-2212.14123».gmEDist_lt_top_iff_dvd`,
  `Papers.«arxiv-2212.14123».measurePreserving_iff_bijective_of_isFiniteUniformOfCard`,
  `Papers.«arxiv-2212.14123».gmEDist_symm_of_isFiniteUniformOfCard`,
  `Papers.«arxiv-2212.14123».gmEDist_lt_top_of_isFiniteUniformOfCard`.

## Source correspondence

- Section (`\label{sec:gw_as_gm}`, Subsection *Discrete Spaces*): `C_fin`, `C_n`, and the
  divisibility/symmetry proposition.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_14123

universe u u' v v' w

/-! ### Finite Uniform Measure Networks (`C_fin` and `C_n`) -/

namespace MeasureNetwork

/-- Every finite measure network has positive cardinality `0 < Nat.card X`. -/
theorem card_pos (X : MeasureNetwork.{u}) [Finite X] : 0 < Nat.card X :=
  Nat.card_pos

/-- A measure network `X` belongs to the finite uniform class `C_fin` if its carrier is finite and
`X.mu` assigns uniform mass `(Nat.card X)⁻¹` to every singleton `{x}`. -/
def IsFiniteUniform (X : MeasureNetwork.{u}) : Prop :=
  Finite X ∧ ∀ x : X, X.mu {x} = (Nat.card X : ℝ≥0∞)⁻¹

theorem isFiniteUniform_def (X : MeasureNetwork.{u}) :
    X.IsFiniteUniform = (Finite X ∧ ∀ x : X, X.mu {x} = (Nat.card X : ℝ≥0∞)⁻¹) := rfl

@[simp, grind =]
theorem isFiniteUniform_iff (X : MeasureNetwork.{u}) :
    X.IsFiniteUniform ↔ Finite X ∧ ∀ x : X, X.mu {x} = (Nat.card X : ℝ≥0∞)⁻¹ := Iff.rfl

/-- Carrier finiteness of a finite uniform measure network. -/
theorem IsFiniteUniform.finite {X : MeasureNetwork.{u}} (hX : X.IsFiniteUniform) : Finite X :=
  hX.1

/-- Singleton mass formula `X.mu {x} = (Nat.card X)⁻¹` for a finite uniform measure network. -/
theorem IsFiniteUniform.mu_singleton {X : MeasureNetwork.{u}} (hX : X.IsFiniteUniform) (x : X) :
    X.mu {x} = (Nat.card X : ℝ≥0∞)⁻¹ :=
  hX.2 x

/-- Every finite uniform measure network has positive cardinality `0 < Nat.card X`. -/
theorem IsFiniteUniform.card_pos {X : MeasureNetwork.{u}} (hX : X.IsFiniteUniform) :
    0 < Nat.card X := by
  have _ : Finite X := hX.finite
  exact X.card_pos

/-- The cardinality of a finite uniform measure network is nonzero. -/
theorem IsFiniteUniform.card_ne_zero {X : MeasureNetwork.{u}} (hX : X.IsFiniteUniform) :
    Nat.card X ≠ 0 :=
  hX.card_pos.ne'

/-- Every finite Polish measure network carries the discrete topology. -/
theorem IsFiniteUniform.discreteTopology {X : MeasureNetwork.{u}} (hX : X.IsFiniteUniform) :
    DiscreteTopology X := by
  have _ : Finite X := hX.finite
  exact Finite.instDiscreteTopology

/-- On a finite uniform measure network `X`, every subset `s : Set X` has measure
`(Nat.card s : ℝ≥0∞) / (Nat.card X : ℝ≥0∞)`. -/
theorem IsFiniteUniform.mu_apply {X : MeasureNetwork.{u}} (hX : X.IsFiniteUniform) (s : Set X) :
    X.mu s = (Nat.card s : ℝ≥0∞) / (Nat.card X : ℝ≥0∞) := by
  classical
  have _ : Finite X := hX.finite
  have _ : Fintype X := Fintype.ofFinite X
  have hs : s = ⋃ x ∈ s.toFinset, ({x} : Set X) := by
    ext x
    simp
  nth_rw 1 [hs]
  rw [measure_biUnion_finset]
  · simp_rw [hX.mu_singleton]
    rw [Finset.sum_const, nsmul_eq_mul, Set.toFinset_card, ← Nat.card_eq_fintype_card,
      div_eq_mul_inv]
  · intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  · intro x _
    exact measurableSet_singleton x

/-- `MeasureNetwork.ofFiniteUniform V K` belongs to the finite uniform class `C_fin`. -/
theorem isFiniteUniform_ofFiniteUniform (V : Type u) [Fintype V] [Nonempty V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    (K : V × V → ℝ) : (ofFiniteUniform V K).IsFiniteUniform := by
  refine ⟨Finite.of_fintype V, fun v ↦ ?_⟩
  rw [ofFiniteUniform_mu]
  change Measure.uniformOfFinset (Finset.univ : Finset V) {v} = (Nat.card V : ℝ≥0∞)⁻¹
  simp only [Measure.uniformOfFinset_apply_singleton, Finset.mem_univ, ↓reduceIte,
    Finset.card_univ, Nat.card_eq_fintype_card]

/-- A measure network `X` belongs to the `n`-point uniform class `C_n` if it is finite uniform and
`Nat.card X = n`. -/
def IsFiniteUniformOfCard (n : ℕ) (X : MeasureNetwork.{u}) : Prop :=
  X.IsFiniteUniform ∧ Nat.card X = n

theorem isFiniteUniformOfCard_def (n : ℕ) (X : MeasureNetwork.{u}) :
    X.IsFiniteUniformOfCard n = (X.IsFiniteUniform ∧ Nat.card X = n) := rfl

@[simp, grind =]
theorem isFiniteUniformOfCard_iff (n : ℕ) (X : MeasureNetwork.{u}) :
    X.IsFiniteUniformOfCard n ↔ X.IsFiniteUniform ∧ Nat.card X = n := Iff.rfl

/-- Underlying `IsFiniteUniform` property of `X ∈ C_n`. -/
theorem IsFiniteUniformOfCard.isFiniteUniform {n : ℕ} {X : MeasureNetwork.{u}}
    (hX : X.IsFiniteUniformOfCard n) : X.IsFiniteUniform :=
  hX.1

/-- Cardinality identity `Nat.card X = n` for `X ∈ C_n`. -/
theorem IsFiniteUniformOfCard.card_eq {n : ℕ} {X : MeasureNetwork.{u}}
    (hX : X.IsFiniteUniformOfCard n) : Nat.card X = n :=
  hX.2

/-- If `C_n` is inhabited by a measure network `X`, then `0 < n`. -/
theorem IsFiniteUniformOfCard.pos {n : ℕ} {X : MeasureNetwork.{u}}
    (hX : X.IsFiniteUniformOfCard n) : 0 < n :=
  hX.card_eq ▸ hX.isFiniteUniform.card_pos

/-- If `X ∈ C_n`, then `n ≠ 0`. -/
theorem IsFiniteUniformOfCard.ne_zero {n : ℕ} {X : MeasureNetwork.{u}}
    (hX : X.IsFiniteUniformOfCard n) : n ≠ 0 :=
  hX.pos.ne'

/-- Singleton mass formula `X.mu {x} = (n : ℝ≥0∞)⁻¹` for `X ∈ C_n`. -/
theorem IsFiniteUniformOfCard.mu_singleton {n : ℕ} {X : MeasureNetwork.{u}}
    (hX : X.IsFiniteUniformOfCard n) (x : X) : X.mu {x} = (n : ℝ≥0∞)⁻¹ := by
  rw [hX.isFiniteUniform.mu_singleton, hX.card_eq]

/-- Subset mass formula `X.mu s = (Nat.card s : ℝ≥0∞) / (n : ℝ≥0∞)` for `X ∈ C_n`. -/
theorem IsFiniteUniformOfCard.mu_apply {n : ℕ} {X : MeasureNetwork.{u}}
    (hX : X.IsFiniteUniformOfCard n) (s : Set X) :
    X.mu s = (Nat.card s : ℝ≥0∞) / (n : ℝ≥0∞) := by
  rw [hX.isFiniteUniform.mu_apply, hX.card_eq]

/-- `MeasureNetwork.ofFiniteUniform V K` belongs to `C_{|V|}`. -/
theorem isFiniteUniformOfCard_ofFiniteUniform (V : Type u) [Fintype V] [Nonempty V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    (K : V × V → ℝ) : (ofFiniteUniform V K).IsFiniteUniformOfCard (Fintype.card V) :=
  ⟨isFiniteUniform_ofFiniteUniform V K, Nat.card_eq_fintype_card⟩

end MeasureNetwork

/-! ### Divisibility and Symmetry of Gromov-Monge Distance on Discrete Spaces -/

/-- Any map `φ : X → Y` out of a finite Polish measure network `X` is measurable. -/
theorem measurable_of_finite_measureNetwork (X : MeasureNetwork.{u}) [Finite X]
    {α : Type*} [MeasurableSpace α] (φ : X → α) : Measurable φ := by
  have _ : DiscreteTopology X := Finite.instDiscreteTopology
  exact Measurable.of_discrete

/-- For any finite measure network `X`, any measure network `Y`, any map `φ : X → Y`, and any
exponent `p : ℝ≥0∞`, the map distortion `mapDistortion p X Y φ` is finite. -/
theorem mapDistortion_lt_top_of_finite (p : ℝ≥0∞) (X : MeasureNetwork.{u}) [Finite X]
    (Y : MeasureNetwork.{v}) (φ : X → Y) : mapDistortion p X Y φ < ⊤ := by
  classical
  have _ : Fintype (X × X) := Fintype.ofFinite (X × X)
  have hφ : Measurable φ := measurable_of_finite_measureNetwork X φ
  let f : X × X → ℝ≥0∞ := fun q ↦ edist (X.omega q) (Y.omega (φ q.1, φ q.2))
  have hf : Measurable f :=
    measurable_edist.comp (X.measurable_omega.prodMk (Y.measurable_omega.comp (hφ.prodMap hφ)))
  let M : ℝ≥0∞ := ∑ q : X × X, f q
  have hM : M < ⊤ := ENNReal.sum_lt_top.mpr fun q _ ↦ edist_lt_top _ _
  rw [mapDistortion_eq_eLpNorm hφ p]
  refine ((eLpNorm_le_eLpNorm_of_exponent_le le_top).trans ?_).trans_lt hM
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun q ↦ by
    simpa only [eNorm_eq_self] using
      Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ q))

/-- If `X ∈ C_m`, `Y ∈ C_n`, and `φ : X → Y` is measure-preserving, then every fiber `φ ⁻¹' {y}`
satisfies `m = Nat.card (φ ⁻¹' {y}) * n`. -/
private theorem card_eq_card_preimage_mul_of_measurePreserving {m n : ℕ}
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (hX : X.IsFiniteUniformOfCard m) (hY : Y.IsFiniteUniformOfCard n)
    {φ : X → Y} (hφ : MeasurePreserving φ X.mu Y.mu) (y : Y) :
    m = Nat.card (φ ⁻¹' {y}) * n := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne_zero
  have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hY.ne_zero
  have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hpre : X.mu (φ ⁻¹' {y}) = Y.mu {y} :=
    hφ.measure_preimage (measurableSet_singleton y).nullMeasurableSet
  rw [hX.mu_apply, hY.mu_singleton, div_eq_mul_inv] at hpre
  have hmul : (Nat.card (φ ⁻¹' {y}) : ℝ≥0∞) * (n : ℝ≥0∞) = (m : ℝ≥0∞) := by
    calc (Nat.card (φ ⁻¹' {y}) : ℝ≥0∞) * (n : ℝ≥0∞)
        = (Nat.card (φ ⁻¹' {y}) : ℝ≥0∞) * ((m : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)) * (n : ℝ≥0∞) := by
          rw [ENNReal.inv_mul_cancel hm0 hm_top, mul_one]
      _ = ((Nat.card (φ ⁻¹' {y}) : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) * ((m : ℝ≥0∞) * (n : ℝ≥0∞)) := by ring
      _ = (n : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) * (n : ℝ≥0∞)) := by rw [hpre]
      _ = (m : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)) := by ring
      _ = (m : ℝ≥0∞) := by rw [ENNReal.inv_mul_cancel hn0 hn_top, mul_one]
  exact_mod_cast hmul.symm

/-- Between finite uniform measure networks `X ∈ C_m` and `Y ∈ C_n`, a measure-preserving map
`φ : X → Y` exists if and only if `n ∣ m`. -/
theorem exists_measurePreserving_iff_dvd_of_isFiniteUniformOfCard {m n : ℕ}
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (hX : X.IsFiniteUniformOfCard m) (hY : Y.IsFiniteUniformOfCard n) :
    (∃ φ : X → Y, MeasurePreserving φ X.mu Y.mu) ↔ n ∣ m := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨y⟩ := Y.nonempty
    exact ⟨Nat.card (φ ⁻¹' {y}), (card_eq_card_preimage_mul_of_measurePreserving hX hY hφ y).trans
      (Nat.mul_comm _ _)⟩
  · have _ : Finite X := hX.isFiniteUniform.finite
    have _ : Finite Y := hY.isFiniteUniform.finite
    have hk_ne : k ≠ 0 := fun hk0 ↦ hX.ne_zero (by simp [hk, hk0])
    let eX : X ≃ Fin m := Finite.equivFinOfCardEq hX.card_eq
    let eY : Fin n ≃ Y := (Finite.equivFinOfCardEq hY.card_eq).symm
    let e : X ≃ Fin n × Fin k := eX.trans ((finCongr hk).trans finProdFinEquiv.symm)
    let φ : X → Y := fun x ↦ eY (e x).1
    have hφ_meas : Measurable φ := measurable_of_finite_measureNetwork X φ
    refine ⟨φ, hφ_meas, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hφ_meas hs, hX.mu_apply, hY.mu_apply]
    let ePre : φ ⁻¹' s ≃ s × Fin k :=
      { toFun := fun x ↦ (⟨φ x.1, x.2⟩, (e x.1).2)
        invFun := fun p ↦ ⟨e.symm (eY.symm p.1.1, p.2), by simp [φ]⟩
        left_inv := fun x ↦ Subtype.ext (by simp [φ])
        right_inv := fun ⟨⟨y, hy⟩, j⟩ ↦ by simp [φ] }
    have hcard : Nat.card (φ ⁻¹' s) = Nat.card s * k := by
      rw [Nat.card_congr ePre, Nat.card_prod, Nat.card_fin]
    rw [hcard, hk, Nat.cast_mul, Nat.cast_mul]
    exact ENNReal.mul_div_mul_right (Nat.card s : ℝ≥0∞) (n : ℝ≥0∞)
      (Nat.cast_ne_zero.mpr hk_ne) (ENNReal.natCast_ne_top k)

/-- For finite uniform measure networks `X ∈ C_m` and `Y ∈ C_n` and any exponent `p : ℝ≥0∞`,
`GM_p(X, Y) < ⊤` if and only if `n ∣ m`. -/
theorem gmEDist_lt_top_iff_dvd (p : ℝ≥0∞) {m n : ℕ}
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (hX : X.IsFiniteUniformOfCard m) (hY : Y.IsFiniteUniformOfCard n) :
    gmEDist p X Y < ⊤ ↔ n ∣ m := by
  rw [← exists_measurePreserving_iff_dvd_of_isFiniteUniformOfCard hX hY]
  refine ⟨fun hlt ↦ exists_measurePreserving_of_gmEDist_ne_top hlt.ne, fun ⟨φ, hφ⟩ ↦ ?_⟩
  have _ : Finite X := hX.isFiniteUniform.finite
  exact (gmEDist_le hφ).trans_lt (mapDistortion_lt_top_of_finite p X Y φ)

/-- Between finite uniform measure networks `X, Y ∈ C_n` of the same cardinality, every
measure-preserving map `φ : X → Y` is bijective. -/
theorem bijective_of_measurePreserving_of_isFiniteUniformOfCard {n : ℕ}
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (hX : X.IsFiniteUniformOfCard n) (hY : Y.IsFiniteUniformOfCard n)
    {φ : X → Y} (hφ : MeasurePreserving φ X.mu Y.mu) : Function.Bijective φ := by
  have _ : Finite X := hX.isFiniteUniform.finite
  have _ : Finite Y := hY.isFiniteUniform.finite
  have _ : Fintype X := Fintype.ofFinite X
  have _ : Fintype Y := Fintype.ofFinite Y
  have hsurj : Function.Surjective φ := fun y ↦ by
    have hcard := card_eq_card_preimage_mul_of_measurePreserving hX hY hφ y
    have hpos : 0 < Nat.card (φ ⁻¹' {y}) := by
      by_contra h0
      rw [not_lt, Nat.le_zero] at h0
      exact hX.ne_zero (by simpa [h0] using hcard)
    have hne : Nonempty (φ ⁻¹' {y}) := (Nat.card_pos_iff.mp hpos).1
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx⟩
  have hcard_eq : Fintype.card X = Fintype.card Y := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hX.card_eq, hY.card_eq]
  exact (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard_eq⟩

/-- Between finite uniform measure networks `X, Y ∈ C_n` of the same cardinality, a map
`φ : X → Y` is measure-preserving if and only if it is bijective. -/
theorem measurePreserving_iff_bijective_of_isFiniteUniformOfCard {n : ℕ}
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (hX : X.IsFiniteUniformOfCard n) (hY : Y.IsFiniteUniformOfCard n) (φ : X → Y) :
    MeasurePreserving φ X.mu Y.mu ↔ Function.Bijective φ := by
  refine ⟨bijective_of_measurePreserving_of_isFiniteUniformOfCard hX hY, fun hbij ↦ ?_⟩
  have _ : Finite X := hX.isFiniteUniform.finite
  have hmeas : Measurable φ := measurable_of_finite_measureNetwork X φ
  let e : X ≃ Y := Equiv.ofBijective φ hbij
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, hX.mu_apply, hY.mu_apply]
  have hcard : Nat.card (φ ⁻¹' s) = Nat.card s :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          change φ (e.symm y.1) ∈ s
          rw [Equiv.ofBijective_apply_symm_apply φ hbij]
          exact y.2⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  rw [hcard]

/-- For `X, Y ∈ C_n` and any bijection `e : X ≃ Y`, `dis_p(e) = dis_p(e.symm)` for all `p`. -/
theorem mapDistortion_symm_of_isFiniteUniformOfCard (p : ℝ≥0∞) {n : ℕ}
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (hX : X.IsFiniteUniformOfCard n) (hY : Y.IsFiniteUniformOfCard n) (e : X ≃ Y) :
    mapDistortion p X Y e = mapDistortion p Y X e.symm := by
  have he : MeasurePreserving e X.mu Y.mu :=
    (measurePreserving_iff_bijective_of_isFiniteUniformOfCard hX hY e).mpr e.bijective
  have hesymm : MeasurePreserving e.symm Y.mu X.mu :=
    (measurePreserving_iff_bijective_of_isFiniteUniformOfCard hY hX e.symm).mpr e.symm.bijective
  have hmY : Measurable (fun r : Y × Y ↦ edist (Y.omega r) (X.omega (e.symm r.1, e.symm r.2))) :=
    measurable_edist.comp (Y.measurable_omega.prodMk
      (X.measurable_omega.comp (hesymm.measurable.prodMap hesymm.measurable)))
  rw [mapDistortion_eq_eLpNorm he.measurable p, mapDistortion_eq_eLpNorm hesymm.measurable p,
    ← eLpNorm_comp_measurePreserving hmY.aestronglyMeasurable (he.prod he)]
  congr 1
  ext ⟨x, x'⟩
  simp [Function.comp_apply, edist_comm]

private theorem gmEDist_le_symm_of_isFiniteUniformOfCard (p : ℝ≥0∞) {n : ℕ}
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (hX : X.IsFiniteUniformOfCard n) (hY : Y.IsFiniteUniformOfCard n) :
    gmEDist p Y X ≤ gmEDist p X Y := by
  refine le_gmEDist fun φ hφ ↦ ?_
  let e : X ≃ Y := Equiv.ofBijective φ
    (bijective_of_measurePreserving_of_isFiniteUniformOfCard hX hY hφ)
  have hesymm : MeasurePreserving e.symm Y.mu X.mu :=
    (measurePreserving_iff_bijective_of_isFiniteUniformOfCard hY hX e.symm).mpr e.symm.bijective
  calc gmEDist p Y X
      ≤ mapDistortion p Y X e.symm := gmEDist_le hesymm
    _ = mapDistortion p X Y e := (mapDistortion_symm_of_isFiniteUniformOfCard p hX hY e).symm
    _ = mapDistortion p X Y φ := rfl

/-- On `C_n`, the Gromov-Monge `p`-distance is symmetric: `GM_p(X, Y) = GM_p(Y, X)` for all `p`. -/
theorem gmEDist_symm_of_isFiniteUniformOfCard (p : ℝ≥0∞) {n : ℕ}
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (hX : X.IsFiniteUniformOfCard n) (hY : Y.IsFiniteUniformOfCard n) :
    gmEDist p X Y = gmEDist p Y X :=
  le_antisymm
    (gmEDist_le_symm_of_isFiniteUniformOfCard p hY hX)
    (gmEDist_le_symm_of_isFiniteUniformOfCard p hX hY)

/-- On `C_n`, the Gromov-Monge `p`-distance is finite: `GM_p(X, Y) < ⊤` for all `p`. -/
theorem gmEDist_lt_top_of_isFiniteUniformOfCard (p : ℝ≥0∞) {n : ℕ}
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (hX : X.IsFiniteUniformOfCard n) (hY : Y.IsFiniteUniformOfCard n) :
    gmEDist p X Y < ⊤ :=
  (gmEDist_lt_top_iff_dvd p hX hY).mpr dvd_rfl

end Papers.arxiv_2212_14123
