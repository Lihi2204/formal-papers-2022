module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11104.FanQuotient

/-!
# Local Cone Groups, Lemma 2.1, and Remark 2.2

Section 2.4 group-decomposition preliminaries for Battaglia–Prato (`arXiv:2212.11104`):

- **Local cone groups** (`coneGroup`, `localConeGroup`, `reindexLocalConeGroup`): the countable
  subgroups `Γ_σ = {exp(X) | X ∈ ∏_{j ∈ I_σ} ℝ e_j, π(X) ∈ Q} ≤ (S¹)^d` and their coordinate
  identifications with subgroups of `(S¹)^{I_σ}` and `(S¹)^n`.
- **Lie algebra exponentials** (`expRealLieAlg`, `expComplexLieAlg`), plus the exact criterion
  `N_ℂ = exp(𝔫_ℂ)` when `Q = span_ℤ {X_1, ..., X_d}`.
- **Lemma 2.1**: `N = Γ_σ exp(𝔫)` and `N_ℂ = Γ_σ exp(𝔫_ℂ)`.
- **Remark 2.2**: for `a^j = π_σ⁻¹(X_j)`, `exp(a^j) ∈ Γ_σ` and `{e_j - a^j | j ∉ I_σ}` is a
  basis of both `𝔫` and `𝔫_ℂ`.

## Main declarations

- `Papers.arxiv_2212_11104.FundamentalTriple.coneGroup`, `localConeGroup`,
  `reindexLocalConeGroup`, `coneGroupEquivLocalConeGroup`, `localConeGroupEquivReindex`,
  `mem_coneGroup_iff_mem_complexKernel_and_eq_one_outside`.
- `Papers.arxiv_2212_11104.FundamentalTriple.expRealLieAlg`, `expComplexLieAlg`,
  `realKernel_eq_coneGroup_mul_expRealLieAlg`, `complexKernel_eq_coneGroup_mul_expComplexLieAlg`,
  `complexKernel_eq_expComplexLieAlg_of_span_rays`.
- `Papers.arxiv_2212_11104.FundamentalTriple.rayExponents`, `rayExponents_mem_coneGroup`,
  `realLieAlgBasis`, `complexLieAlgBasis`, `torusExp_rayExponents_mem_expComplexLieAlg`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`),
Section 2.4 (lines 544–564, Lemma 2.1 and Remark 2.2).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan

private theorem torusExp_ofReal {ι : Type*} (x : ι → ℝ) :
    torusExp (fun j ↦ (x j : ℂ)) = realTorusExp x := by
  ext j; simp

private theorem complex_exp_eq_one_exists_int {w : ℂ}
    (h : Complex.exp (2 * ↑Real.pi * Complex.I * w) = 1) : ∃ k : ℤ, w = k := by
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  exact ⟨k, mul_left_cancel₀ h2piI (by rw [hk]; ring)⟩

private noncomputable def extendByZero {d : ℕ} {α : Type*} [Zero α] (I : Finset (Fin d))
    (x : I → α) : Fin d → α := by
  classical
  exact fun j ↦ if h : j ∈ I then x ⟨j, h⟩ else 0

private theorem extendByZero_of_mem {d : ℕ} {α : Type*} [Zero α] {I : Finset (Fin d)}
    (x : I → α) {j : Fin d} (hj : j ∈ I) : extendByZero I x j = x ⟨j, hj⟩ := by
  classical
  simp only [extendByZero, hj, ↓reduceDIte]

private theorem extendByZero_of_notMem {d : ℕ} {α : Type*} [Zero α] {I : Finset (Fin d)}
    (x : I → α) {j : Fin d} (hj : j ∉ I) : extendByZero I x j = 0 := by
  classical
  simp only [extendByZero, hj, ↓reduceDIte]

namespace FundamentalTriple

variable {n d : ℕ} (T : FundamentalTriple n d)

/-! ### 1. Local Cone Groups `Γ_σ` -/

section ConeGroups

/-- The subgroup `Γ_σ = {exp(X) | X ∈ ∏_{j ∈ I_σ} ℝ e_j, π(X) ∈ Q} ≤ (ℂ*)^d`. -/
noncomputable def coneGroup {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (_hσ : σ ∈ maximalCones T.fan) : Subgroup (Fin d → ℂ)ˣ where
  carrier := {u | ∃ x : Fin d → ℝ,
    (∀ j, j ∉ T.indexSet σ → x j = 0) ∧ T.rayLinearMap x ∈ T.quasilattice ∧ realTorusExp x = u}
  mul_mem' := by
    rintro _ _ ⟨x, hx0, hxq, rfl⟩ ⟨y, hy0, hyq, rfl⟩
    exact ⟨x + y, fun j hj ↦ by simp [hx0 j hj, hy0 j hj],
      by rw [map_add]; exact T.quasilattice.add_mem hxq hyq, realTorusExp_add x y⟩
  one_mem' := ⟨0, fun _ _ ↦ rfl, by simp, realTorusExp_zero⟩
  inv_mem' := by
    rintro _ ⟨x, hx0, hxq, rfl⟩
    exact ⟨-x, fun j hj ↦ by simp [hx0 j hj],
      by rw [map_neg]; exact T.quasilattice.neg_mem hxq, realTorusExp_neg x⟩

/-- Membership in `T.coneGroup hσ`. -/
@[simp]
theorem mem_coneGroup_iff {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) {u : (Fin d → ℂ)ˣ} :
    u ∈ T.coneGroup hσ ↔
      ∃ x : Fin d → ℝ, (∀ j, j ∉ T.indexSet σ → x j = 0) ∧
        T.rayLinearMap x ∈ T.quasilattice ∧ realTorusExp x = u := by rfl

/-- `Γ_σ ≤ N`. -/
theorem coneGroup_le_realKernel {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) : T.coneGroup hσ ≤ T.realKernel := by
  rintro u ⟨x, _, hxq, rfl⟩; exact T.mem_realKernel_iff.mpr ⟨x, rfl, hxq⟩

/-- `Γ_σ ≤ N_ℂ`. -/
theorem coneGroup_le_complexKernel {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) : T.coneGroup hσ ≤ T.complexKernel :=
  (T.coneGroup_le_realKernel hσ).trans T.realKernel_le_complexKernel

/-- `Γ_σ ≤ (S¹)^d`. -/
theorem coneGroup_le_unitTorusSubgroup {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) : T.coneGroup hσ ≤ unitTorusSubgroup (Fin d) :=
  (T.coneGroup_le_realKernel hσ).trans T.realKernel_le_unitTorusSubgroup

/-- Every element of `Γ_σ` equals `1` on coordinates outside `I_σ`. -/
theorem coneGroup_coe_eq_one_of_notMem {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) {γ : (Fin d → ℂ)ˣ} (hγ : γ ∈ T.coneGroup hσ)
    {j : Fin d} (hj : j ∉ T.indexSet σ) : (γ : Fin d → ℂ) j = 1 := by
  obtain ⟨x, hx0, _, rfl⟩ := (T.mem_coneGroup_iff hσ).mp hγ
  simp [hx0 j hj]

/-- An element of `(ℂ*)^d` belongs to `Γ_σ` iff it lies in `N_ℂ` and equals `1` outside `I_σ`. -/
theorem mem_coneGroup_iff_mem_complexKernel_and_eq_one_outside
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hσ : σ ∈ maximalCones T.fan)
    {u : (Fin d → ℂ)ˣ} :
    u ∈ T.coneGroup hσ ↔ u ∈ T.complexKernel ∧ ∀ j, j ∉ T.indexSet σ → (u : Fin d → ℂ) j = 1 := by
  classical
  constructor
  · exact fun hu ↦ ⟨T.coneGroup_le_complexKernel hσ hu,
      fun _ hj ↦ T.coneGroup_coe_eq_one_of_notMem hσ hu hj⟩
  · rintro ⟨hu, hout⟩
    obtain ⟨Z, rfl, hZq⟩ := T.mem_complexKernel_iff.mp hu
    obtain ⟨q, hq, hqZ⟩ := mem_complexifyQuasilattice_iff.mp hZq
    have hint : ∀ j, ∃ k : ℤ, j ∉ T.indexSet σ → Z j = k := fun j ↦ by
      by_cases hj : j ∈ T.indexSet σ
      · exact ⟨0, fun h ↦ absurd hj h⟩
      · have h1 : Complex.exp (2 * ↑Real.pi * Complex.I * Z j) = 1 := by
          simpa only [torusExp_coe_apply] using hout j hj
        obtain ⟨k, hk⟩ := complex_exp_eq_one_exists_int h1
        exact ⟨k, fun _ ↦ hk⟩
    choose k hk using hint
    let kvec : Fin d → ℝ := fun j ↦ if j ∈ T.indexSet σ then 0 else (k j : ℝ)
    have hk_int : kvec ∈ realIntLattice (Fin d) := mem_realIntLattice_iff.mpr fun j ↦ by
      dsimp [kvec]; split_ifs <;> [exact ⟨0, by simp⟩; exact ⟨k j, rfl⟩]
    let Z' : Fin d → ℂ := Z - fun j ↦ (kvec j : ℂ)
    have hZ'_exp : torusExp Z' = torusExp Z := by
      have h1 : torusExp (fun j ↦ (kvec j : ℂ)) = 1 := torusExp_eq_one_iff.mpr fun j ↦ by
        obtain ⟨m, hm⟩ := mem_realIntLattice_iff.mp hk_int j; exact ⟨m, by simp [hm]⟩
      rw [torusExp_sub, h1, inv_one, mul_one]
    have hZ'_out : ∀ j, j ∉ T.indexSet σ → Z' j = 0 := fun j hj ↦ by
      simp only [Z', Pi.sub_apply, kvec, hj, ↓reduceIte, hk j hj, Complex.ofReal_intCast, sub_self]
    let q' := q - T.rayLinearMap kvec
    have hq'_mem : q' ∈ T.quasilattice :=
      T.quasilattice.sub_mem hq (T.rayLinearMap_mem_quasilattice_of_mem_realIntLattice hk_int)
    have hZ'_map : T.rayLinearMapComplex Z' = ofRealVec q' := by
      rw [map_sub, T.rayLinearMapComplex_ofReal, ← hqZ, map_sub]
    have hZ'_eq : (fun i : T.indexSet σ ↦ Z' i.1) =
        fun i ↦ ((T.piRestricted hσ).symm q' i : ℂ) := by
      apply (T.piRestrictedComplex hσ).injective
      rw [← T.rayLinearMapComplex_eq_piRestrictedComplex hσ hZ'_out, hZ'_map,
        T.piRestrictedComplex_ofReal hσ, LinearEquiv.apply_symm_apply]
    let x := extendByZero (T.indexSet σ) ((T.piRestricted hσ).symm q')
    refine (T.mem_coneGroup_iff hσ).mpr ⟨x, fun _ hj ↦ extendByZero_of_notMem _ hj, ?_, ?_⟩
    · rw [T.rayLinearMap_eq_piRestricted hσ (fun _ hj ↦ extendByZero_of_notMem _ hj)]
      have hx : (fun i : T.indexSet σ ↦ x i.1) = (T.piRestricted hσ).symm q' :=
        funext fun i ↦ extendByZero_of_mem _ i.2
      rwa [hx, LinearEquiv.apply_symm_apply]
    · rw [← hZ'_exp, ← torusExp_ofReal]
      congr 1; ext j
      by_cases hj : j ∈ T.indexSet σ
      · dsimp only [x]; rw [extendByZero_of_mem _ hj]; exact (congrFun hZ'_eq ⟨j, hj⟩).symm
      · dsimp only [x]; rw [extendByZero_of_notMem _ hj, hZ'_out j hj, Complex.ofReal_zero]

/-- The local cone group `Γ_σ` in `I_σ`-coordinates as a subgroup of `(I_σ → ℂ)ˣ`. -/
noncomputable def localConeGroup {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) : Subgroup (T.indexSet σ → ℂ)ˣ where
  carrier := {u | ∃ x : T.indexSet σ → ℝ, T.piRestricted hσ x ∈ T.quasilattice ∧ realTorusExp x = u}
  mul_mem' := by
    rintro _ _ ⟨x, hxq, rfl⟩ ⟨y, hyq, rfl⟩
    exact ⟨x + y, by rw [map_add]; exact T.quasilattice.add_mem hxq hyq, realTorusExp_add x y⟩
  one_mem' := ⟨0, by simp, realTorusExp_zero⟩
  inv_mem' := by
    rintro _ ⟨x, hxq, rfl⟩
    exact ⟨-x, by rw [map_neg]; exact T.quasilattice.neg_mem hxq, realTorusExp_neg x⟩

/-- Membership in `T.localConeGroup hσ`. -/
@[simp]
theorem mem_localConeGroup_iff {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) {u : (T.indexSet σ → ℂ)ˣ} :
    u ∈ T.localConeGroup hσ ↔
      ∃ x : T.indexSet σ → ℝ, T.piRestricted hσ x ∈ T.quasilattice ∧ realTorusExp x = u := by rfl

/-- `localConeGroup T hσ ≤ (S¹)^{I_σ}`. -/
theorem localConeGroup_le_unitTorusSubgroup {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) :
    T.localConeGroup hσ ≤ unitTorusSubgroup (T.indexSet σ) := by
  rintro u ⟨x, _, rfl⟩; exact realTorusExp_mem_unitTorusSubgroup x

/-- `T.localConeGroup hσ` is countable. -/
theorem countable_localConeGroup {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) : Countable (T.localConeGroup hσ) := by
  have _ : Countable T.quasilattice := T.isQuasilattice.countable
  let f : T.quasilattice → T.localConeGroup hσ := fun q ↦
    ⟨realTorusExp ((T.piRestricted hσ).symm q.1),
      (T.piRestricted hσ).symm q.1, by rw [LinearEquiv.apply_symm_apply]; exact q.2, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨u, x, hxq, rfl⟩
    refine ⟨⟨T.piRestricted hσ x, hxq⟩, Subtype.ext ?_⟩
    dsimp only [f]; rw [LinearEquiv.symm_apply_apply]
  exact hf.countable

/-- Canonical group isomorphism `T.coneGroup hσ ≃* T.localConeGroup hσ`. -/
noncomputable def coneGroupEquivLocalConeGroup {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) : T.coneGroup hσ ≃* T.localConeGroup hσ where
  toFun γ :=
    ⟨{ val := fun i ↦ (γ.1 : Fin d → ℂ) i.1
       inv := fun i ↦ ((γ.1⁻¹ : (Fin d → ℂ)ˣ) : Fin d → ℂ) i.1
       val_inv := funext fun i ↦ congrFun γ.1.val_inv i.1
       inv_val := funext fun i ↦ congrFun γ.1.inv_val i.1 }, by
      obtain ⟨x, hx0, hxq, hxu⟩ := (T.mem_coneGroup_iff hσ).mp γ.2
      refine (T.mem_localConeGroup_iff hσ).mpr
        ⟨fun i ↦ x i.1, by rwa [← T.rayLinearMap_eq_piRestricted hσ hx0], ?_⟩
      ext i; simp [← hxu]⟩
  invFun δ :=
    ⟨by
      classical
      exact
        { val := fun j ↦ if h : j ∈ T.indexSet σ then (δ.1 : T.indexSet σ → ℂ) ⟨j, h⟩ else 1
          inv := fun j ↦ if h : j ∈ T.indexSet σ then
            ((δ.1⁻¹ : (T.indexSet σ → ℂ)ˣ) : T.indexSet σ → ℂ) ⟨j, h⟩ else 1
          val_inv := funext fun j ↦ by
            by_cases h : j ∈ T.indexSet σ
            · simp only [Pi.mul_apply, Pi.one_apply, h, ↓reduceDIte]
              exact congrFun δ.1.val_inv ⟨j, h⟩
            · simp only [Pi.mul_apply, Pi.one_apply, h, ↓reduceDIte, mul_one]
          inv_val := funext fun j ↦ by
            by_cases h : j ∈ T.indexSet σ
            · simp only [Pi.mul_apply, Pi.one_apply, h, ↓reduceDIte]
              exact congrFun δ.1.inv_val ⟨j, h⟩
            · simp only [Pi.mul_apply, Pi.one_apply, h, ↓reduceDIte, mul_one] }, by
      obtain ⟨x, hxq, hxu⟩ := (T.mem_localConeGroup_iff hσ).mp δ.2
      refine (T.mem_coneGroup_iff hσ).mpr ⟨extendByZero (T.indexSet σ) x,
        fun _ hj ↦ extendByZero_of_notMem _ hj, ?_, ?_⟩
      · rw [T.rayLinearMap_eq_piRestricted hσ (fun _ hj ↦ extendByZero_of_notMem _ hj)]
        have hx : (fun i : T.indexSet σ ↦ extendByZero (T.indexSet σ) x i.1) = x :=
          funext fun i ↦ extendByZero_of_mem _ i.2
        rwa [hx]
      · ext j
        by_cases h : j ∈ T.indexSet σ
        · simp only [realTorusExp_coe_apply, extendByZero_of_mem _ h, h, ↓reduceDIte, ← hxu]
        · simp only [realTorusExp_coe_apply, extendByZero_of_notMem _ h, h, ↓reduceDIte,
            Complex.ofReal_zero, mul_zero, Complex.exp_zero]⟩
  left_inv γ := by
    apply Subtype.ext; ext j
    by_cases h : j ∈ T.indexSet σ
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte, T.coneGroup_coe_eq_one_of_notMem hσ γ.2 h]
  right_inv δ := by apply Subtype.ext; ext i; simp only [i.2, ↓reduceDIte]
  map_mul' _ _ := by apply Subtype.ext; ext i; rfl

/-- `T.coneGroup hσ` is countable. -/
theorem countable_coneGroup {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) : Countable (T.coneGroup hσ) := by
  have _ := T.countable_localConeGroup hσ
  exact (T.coneGroupEquivLocalConeGroup hσ).injective.countable

/-- Reindexing `T.localConeGroup hσ` to a subgroup of `(Fin n → ℂ)ˣ` via `e : Fin n ≃ I_σ`. -/
noncomputable def reindexLocalConeGroup {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) : Subgroup (Fin n → ℂ)ˣ where
  carrier := {u | ∃ x : Fin n → ℝ,
    T.piRestricted hσ (x ∘ e.symm) ∈ T.quasilattice ∧ realTorusExp x = u}
  mul_mem' := by
    rintro _ _ ⟨x, hxq, rfl⟩ ⟨y, hyq, rfl⟩
    refine ⟨x + y, ?_, realTorusExp_add x y⟩
    have hc : (x + y) ∘ e.symm = x ∘ e.symm + y ∘ e.symm := rfl
    rw [hc, map_add]; exact T.quasilattice.add_mem hxq hyq
  one_mem' := ⟨0, by
    have hc : (0 : Fin n → ℝ) ∘ e.symm = 0 := rfl
    rw [hc, map_zero]; exact T.quasilattice.zero_mem, realTorusExp_zero⟩
  inv_mem' := by
    rintro _ ⟨x, hxq, rfl⟩
    refine ⟨-x, ?_, realTorusExp_neg x⟩
    have hc : (-x) ∘ e.symm = -(x ∘ e.symm) := rfl
    rw [hc, map_neg]; exact T.quasilattice.neg_mem hxq

/-- Membership in `T.reindexLocalConeGroup hσ e`. -/
@[simp]
theorem mem_reindexLocalConeGroup_iff {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) {u : (Fin n → ℂ)ˣ} :
    u ∈ T.reindexLocalConeGroup hσ e ↔
      ∃ x : Fin n → ℝ, T.piRestricted hσ (x ∘ e.symm) ∈ T.quasilattice ∧ realTorusExp x = u := by
  rfl

/-- `T.reindexLocalConeGroup hσ e ≤ (S¹)^n`. -/
theorem reindexLocalConeGroup_le_unitTorusSubgroup
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hσ : σ ∈ maximalCones T.fan)
    (e : Fin n ≃ T.indexSet σ) :
    T.reindexLocalConeGroup hσ e ≤ unitTorusSubgroup (Fin n) := by
  rintro u ⟨x, _, rfl⟩; exact realTorusExp_mem_unitTorusSubgroup x

/-- Group isomorphism `T.localConeGroup hσ ≃* T.reindexLocalConeGroup hσ e`. -/
noncomputable def localConeGroupEquivReindex {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    T.localConeGroup hσ ≃* T.reindexLocalConeGroup hσ e where
  toFun δ :=
    ⟨{ val := fun k ↦ (δ.1 : T.indexSet σ → ℂ) (e k)
       inv := fun k ↦ ((δ.1⁻¹ : (T.indexSet σ → ℂ)ˣ) : T.indexSet σ → ℂ) (e k)
       val_inv := funext fun k ↦ congrFun δ.1.val_inv (e k)
       inv_val := funext fun k ↦ congrFun δ.1.inv_val (e k) }, by
      obtain ⟨x, hxq, hxu⟩ := (T.mem_localConeGroup_iff hσ).mp δ.2
      refine (T.mem_reindexLocalConeGroup_iff hσ e).mpr ⟨x ∘ e, ?_, ?_⟩
      · have hc : (x ∘ e) ∘ e.symm = x := funext fun i ↦ by simp
        rwa [hc]
      · ext k; simp [← hxu]⟩
  invFun γ :=
    ⟨{ val := fun i ↦ (γ.1 : Fin n → ℂ) (e.symm i)
       inv := fun i ↦ ((γ.1⁻¹ : (Fin n → ℂ)ˣ) : Fin n → ℂ) (e.symm i)
       val_inv := funext fun i ↦ congrFun γ.1.val_inv (e.symm i)
       inv_val := funext fun i ↦ congrFun γ.1.inv_val (e.symm i) }, by
      obtain ⟨x, hxq, hxu⟩ := (T.mem_reindexLocalConeGroup_iff hσ e).mp γ.2
      exact (T.mem_localConeGroup_iff hσ).mpr ⟨x ∘ e.symm, hxq, by ext i; simp [← hxu]⟩⟩
  left_inv _ := by apply Subtype.ext; ext i; simp
  right_inv _ := by apply Subtype.ext; ext k; simp
  map_mul' _ _ := by apply Subtype.ext; ext k; rfl

/-- `T.reindexLocalConeGroup hσ e` is countable. -/
theorem countable_reindexLocalConeGroup {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    Countable (T.reindexLocalConeGroup hσ e) := by
  have _ := T.countable_localConeGroup hσ
  exact (T.localConeGroupEquivReindex hσ e).symm.injective.countable

/-- The quasilattice in `ℝ^n` pulled back along `e : Fin n ≃ I_σ` and `π_σ`, whose image under
`exp` is `T.reindexLocalConeGroup hσ e`. -/
noncomputable def reindexQuasilattice {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  T.quasilattice.comap
    ((((T.piRestricted hσ).toLinearMap.comp
      (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.toLinearMap).restrictScalars ℤ)

/-- Membership in `T.reindexQuasilattice hσ e`. -/
@[simp]
theorem mem_reindexQuasilattice_iff {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ)
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ T.reindexQuasilattice hσ e ↔
      T.piRestricted hσ (v.ofLp ∘ e.symm) ∈ T.quasilattice := by rfl

/-- `T.reindexLocalConeGroup hσ e` equals `expQuasilattice (T.reindexQuasilattice hσ e)`. -/
theorem reindexLocalConeGroup_eq_expQuasilattice
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hσ : σ ∈ maximalCones T.fan)
    (e : Fin n ≃ T.indexSet σ) :
    T.reindexLocalConeGroup hσ e = expQuasilattice (T.reindexQuasilattice hσ e) := by
  ext u
  rw [mem_reindexLocalConeGroup_iff, mem_expQuasilattice_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨WithLp.toLp 2 x, (T.mem_reindexQuasilattice_iff hσ e).mpr hx, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.ofLp, (T.mem_reindexQuasilattice_iff hσ e).mp hq, rfl⟩

end ConeGroups

/-! ### 2. Lemma 2.1 and Remark 2.2 -/

section Lemma21AndRemark22

/-- The image `exp(𝔫) ≤ (S¹)^d ≤ (ℂ*)^d` of the real Lie algebra under `realTorusExp`. -/
noncomputable def expRealLieAlg : Subgroup (Fin d → ℂ)ˣ where
  carrier := {u | ∃ x ∈ T.realLieAlg, realTorusExp x = u}
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, T.realLieAlg.add_mem hx hy, realTorusExp_add x y⟩
  one_mem' := ⟨0, T.realLieAlg.zero_mem, realTorusExp_zero⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, T.realLieAlg.neg_mem hx, realTorusExp_neg x⟩

/-- Membership in `T.expRealLieAlg`. -/
@[simp]
theorem mem_expRealLieAlg_iff {u : (Fin d → ℂ)ˣ} :
    u ∈ T.expRealLieAlg ↔ ∃ x ∈ T.realLieAlg, realTorusExp x = u := by rfl

/-- `exp(𝔫) ≤ N`. -/
theorem expRealLieAlg_le_realKernel : T.expRealLieAlg ≤ T.realKernel := by
  rintro u ⟨x, hx, rfl⟩
  exact T.mem_realKernel_iff.mpr ⟨x, rfl, by rw [T.mem_realLieAlg_iff.mp hx]; exact zero_mem _⟩

/-- The image `exp(𝔫_ℂ) ≤ (ℂ*)^d` of the complex Lie algebra under `torusExp`. -/
noncomputable def expComplexLieAlg : Subgroup (Fin d → ℂ)ˣ where
  carrier := {u | ∃ z ∈ T.complexLieAlg, torusExp z = u}
  mul_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨z + w, T.complexLieAlg.add_mem hz hw, torusExp_add z w⟩
  one_mem' := ⟨0, T.complexLieAlg.zero_mem, torusExp_zero⟩
  inv_mem' := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨-z, T.complexLieAlg.neg_mem hz, torusExp_neg z⟩

/-- Membership in `T.expComplexLieAlg`. -/
@[simp]
theorem mem_expComplexLieAlg_iff {u : (Fin d → ℂ)ˣ} :
    u ∈ T.expComplexLieAlg ↔ ∃ z ∈ T.complexLieAlg, torusExp z = u := by rfl

/-- `exp(𝔫) ≤ exp(𝔫_ℂ)`. -/
theorem expRealLieAlg_le_expComplexLieAlg : T.expRealLieAlg ≤ T.expComplexLieAlg := by
  rintro u ⟨x, hx, rfl⟩
  exact ⟨fun j ↦ (x j : ℂ), by
    rw [mem_complexLieAlg_iff, T.rayLinearMapComplex_ofReal, T.mem_realLieAlg_iff.mp hx, map_zero],
    torusExp_ofReal x⟩

/-- `exp(𝔫_ℂ) ≤ N_ℂ`. -/
theorem expComplexLieAlg_le_complexKernel : T.expComplexLieAlg ≤ T.complexKernel := by
  rintro u ⟨z, hz, rfl⟩
  exact T.mem_complexKernel_iff.mpr
    ⟨z, rfl, by rw [T.mem_complexLieAlg_iff.mp hz]; exact AddSubgroup.zero_mem _⟩

/-- When the ray generators `X_1, ..., X_d` span the quasilattice `Q` over `ℤ`, `N_ℂ = exp(𝔫_ℂ)`.
-/
theorem complexKernel_eq_expComplexLieAlg_of_span_rays
    (hspan : T.quasilattice = Submodule.span ℤ (Set.range T.rays)) :
    T.complexKernel = T.expComplexLieAlg := by
  refine le_antisymm ?_ T.expComplexLieAlg_le_complexKernel
  intro u hu
  obtain ⟨Z, rfl, hZq⟩ := T.mem_complexKernel_iff.mp hu
  obtain ⟨q, hq, hqZ⟩ := mem_complexifyQuasilattice_iff.mp hZq
  rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hq
  obtain ⟨c, hc⟩ := hq
  let W : Fin d → ℂ := Z - fun j ↦ (c j : ℂ)
  have hW : W ∈ T.complexLieAlg := by
    rw [mem_complexLieAlg_iff, map_sub, ← hqZ]
    have hmap : T.rayLinearMapComplex (fun j ↦ (c j : ℂ)) = ofRealVec q := by
      have hreal : T.rayLinearMap (fun j ↦ (c j : ℝ)) = q := by
        rw [rayLinearMap_apply, ← hc]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Int.cast_smul_eq_zsmul ℝ]
      rw [← hreal, ← T.rayLinearMapComplex_ofReal]
      exact congrArg T.rayLinearMapComplex (funext fun j ↦ (Complex.ofReal_intCast (c j)).symm)
    rw [hmap, sub_self]
  refine T.mem_expComplexLieAlg_iff.mpr ⟨W, hW, ?_⟩
  have h1 : torusExp (fun j ↦ (c j : ℂ)) = 1 :=
    torusExp_eq_one_iff.mpr fun j ↦ ⟨c j, rfl⟩
  rw [torusExp_sub, h1, inv_one, mul_one]

/-- Pointwise real part of Lemma 2.1: `u ∈ N ↔ ∃ γ ∈ Γ_σ, ∃ w ∈ exp(𝔫), u = γ * w`. -/
theorem mem_realKernel_iff_exists_coneGroup_mul_expRealLieAlg
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hσ : σ ∈ maximalCones T.fan)
    {u : (Fin d → ℂ)ˣ} :
    u ∈ T.realKernel ↔ ∃ γ ∈ T.coneGroup hσ, ∃ w ∈ T.expRealLieAlg, u = γ * w := by
  constructor
  · intro hu
    obtain ⟨X, rfl, hXq⟩ := T.mem_realKernel_iff.mp hu
    let Y := extendByZero (T.indexSet σ) ((T.piRestricted hσ).symm (T.rayLinearMap X))
    have hY0 : ∀ j, j ∉ T.indexSet σ → Y j = 0 := fun _ hj ↦ extendByZero_of_notMem _ hj
    have hYmap : T.rayLinearMap Y = T.rayLinearMap X := by
      rw [T.rayLinearMap_eq_piRestricted hσ hY0]
      have hY : (fun i : T.indexSet σ ↦ Y i.1) = (T.piRestricted hσ).symm (T.rayLinearMap X) :=
        funext fun i ↦ extendByZero_of_mem _ i.2
      rw [hY, LinearEquiv.apply_symm_apply]
    have hW : X - Y ∈ T.realLieAlg := by rw [mem_realLieAlg_iff, map_sub, hYmap, sub_self]
    refine ⟨realTorusExp Y, (T.mem_coneGroup_iff hσ).mpr ⟨Y, hY0, hYmap ▸ hXq, rfl⟩,
      realTorusExp (X - Y), T.mem_expRealLieAlg_iff.mpr ⟨X - Y, hW, rfl⟩, ?_⟩
    rw [← realTorusExp_add, add_sub_cancel]
  · rintro ⟨γ, hγ, w, hw, rfl⟩
    exact T.realKernel.mul_mem (T.coneGroup_le_realKernel hσ hγ)
      (T.expRealLieAlg_le_realKernel hw)

/-- **Lemma 2.1 (real case)**: for each maximal cone `σ`, `N = Γ_σ exp(𝔫)`. -/
theorem realKernel_eq_coneGroup_mul_expRealLieAlg
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hσ : σ ∈ maximalCones T.fan) :
    T.realKernel = T.coneGroup hσ ⊔ T.expRealLieAlg := by
  refine le_antisymm ?_ (sup_le (T.coneGroup_le_realKernel hσ) T.expRealLieAlg_le_realKernel)
  intro u hu
  obtain ⟨γ, hγ, w, hw, rfl⟩ :=
    (T.mem_realKernel_iff_exists_coneGroup_mul_expRealLieAlg hσ).mp hu
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hγ) (Subgroup.mem_sup_right hw)

/-- Pointwise complex part of Lemma 2.1: `u ∈ N_ℂ ↔ ∃ γ ∈ Γ_σ, ∃ w ∈ exp(𝔫_ℂ), u = γ * w`. -/
theorem mem_complexKernel_iff_exists_coneGroup_mul_expComplexLieAlg
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hσ : σ ∈ maximalCones T.fan)
    {u : (Fin d → ℂ)ˣ} :
    u ∈ T.complexKernel ↔ ∃ γ ∈ T.coneGroup hσ, ∃ w ∈ T.expComplexLieAlg, u = γ * w := by
  constructor
  · intro hu
    obtain ⟨Z, rfl, hZq⟩ := T.mem_complexKernel_iff.mp hu
    obtain ⟨q, hq, hqZ⟩ := mem_complexifyQuasilattice_iff.mp hZq
    let Y := extendByZero (T.indexSet σ) ((T.piRestricted hσ).symm q)
    have hY0 : ∀ j, j ∉ T.indexSet σ → Y j = 0 := fun _ hj ↦ extendByZero_of_notMem _ hj
    have hYmap : T.rayLinearMap Y = q := by
      rw [T.rayLinearMap_eq_piRestricted hσ hY0]
      have hY : (fun i : T.indexSet σ ↦ Y i.1) = (T.piRestricted hσ).symm q :=
        funext fun i ↦ extendByZero_of_mem _ i.2
      rw [hY, LinearEquiv.apply_symm_apply]
    let W : Fin d → ℂ := Z - fun j ↦ (Y j : ℂ)
    have hW : W ∈ T.complexLieAlg := by
      rw [mem_complexLieAlg_iff, map_sub, T.rayLinearMapComplex_ofReal, hYmap, ← hqZ, sub_self]
    refine ⟨realTorusExp Y, (T.mem_coneGroup_iff hσ).mpr ⟨Y, hY0, hYmap ▸ hq, rfl⟩,
      torusExp W, T.mem_expComplexLieAlg_iff.mpr ⟨W, hW, rfl⟩, ?_⟩
    rw [← torusExp_ofReal, ← torusExp_add, add_sub_cancel]
  · rintro ⟨γ, hγ, w, hw, rfl⟩
    exact T.complexKernel.mul_mem (T.coneGroup_le_complexKernel hσ hγ)
      (T.expComplexLieAlg_le_complexKernel hw)

/-- **Lemma 2.1 (complex case)**: for each maximal cone `σ`, `N_ℂ = Γ_σ exp(𝔫_ℂ)`. -/
theorem complexKernel_eq_coneGroup_mul_expComplexLieAlg
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hσ : σ ∈ maximalCones T.fan) :
    T.complexKernel = T.coneGroup hσ ⊔ T.expComplexLieAlg := by
  refine le_antisymm ?_
    (sup_le (T.coneGroup_le_complexKernel hσ) T.expComplexLieAlg_le_complexKernel)
  intro u hu
  obtain ⟨γ, hγ, w, hw, rfl⟩ :=
    (T.mem_complexKernel_iff_exists_coneGroup_mul_expComplexLieAlg hσ).mp hu
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hγ) (Subgroup.mem_sup_right hw)

/-- For a maximal cone `σ` and ray index `j`, the vector `a^j = π_σ⁻¹(X_j) ∈ ℝ^d` supported on
`I_σ`. -/
noncomputable def rayExponents {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (j : Fin d) : Fin d → ℝ :=
  extendByZero (T.indexSet σ) ((T.piRestricted hσ).symm (T.rays j))

/-- Coordinate of `T.rayExponents hσ j` at an active index `k ∈ I_σ`. -/
@[simp]
theorem rayExponents_apply_of_mem {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (j : Fin d) {k : Fin d} (hk : k ∈ T.indexSet σ) :
    T.rayExponents hσ j k = (T.piRestricted hσ).symm (T.rays j) ⟨k, hk⟩ :=
  extendByZero_of_mem _ hk

/-- Coordinate of `T.rayExponents hσ j` outside `I_σ` is `0`. -/
@[simp]
theorem rayExponents_apply_of_notMem {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (j : Fin d) {k : Fin d} (hk : k ∉ T.indexSet σ) :
    T.rayExponents hσ j k = 0 :=
  extendByZero_of_notMem _ hk

/-- `π(a^j) = X_j`. -/
theorem rayLinearMap_rayExponents {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (j : Fin d) :
    T.rayLinearMap (T.rayExponents hσ j) = T.rays j := by
  rw [T.rayLinearMap_eq_piRestricted hσ (fun _ hk ↦ T.rayExponents_apply_of_notMem hσ j hk)]
  have heq : (fun i : T.indexSet σ ↦ T.rayExponents hσ j i.1) =
      (T.piRestricted hσ).symm (T.rays j) :=
    funext fun i ↦ T.rayExponents_apply_of_mem hσ j i.2
  rw [heq, LinearEquiv.apply_symm_apply]

/-- **Remark 2.2 (part 1)**: `exp(a^j) ∈ Γ_σ` for every ray index `j`. -/
theorem rayExponents_mem_coneGroup {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (j : Fin d) :
    realTorusExp (T.rayExponents hσ j) ∈ T.coneGroup hσ :=
  (T.mem_coneGroup_iff hσ).mpr
    ⟨T.rayExponents hσ j, fun _ hk ↦ T.rayExponents_apply_of_notMem hσ j hk,
      by rw [T.rayLinearMap_rayExponents hσ j]; exact T.rays_mem_quasilattice j, rfl⟩

/-- `e_j - a^j ∈ 𝔫`. -/
theorem sub_rayExponents_mem_realLieAlg {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (j : Fin d) :
    Pi.single j (1 : ℝ) - T.rayExponents hσ j ∈ T.realLieAlg := by
  rw [mem_realLieAlg_iff, map_sub, rayLinearMap_single, one_smul, rayLinearMap_rayExponents,
    sub_self]

/-- `e_j - a^j ∈ 𝔫_ℂ`. -/
theorem sub_rayExponents_mem_complexLieAlg {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (j : Fin d) :
    Pi.single j (1 : ℂ) - (fun k ↦ (T.rayExponents hσ j k : ℂ)) ∈ T.complexLieAlg := by
  rw [mem_complexLieAlg_iff, map_sub, rayLinearMapComplex_single, one_smul,
    rayLinearMapComplex_ofReal, rayLinearMap_rayExponents, sub_self]

/-- **Remark 2.2 (real basis)**: `{e_j - a^j | j ∉ I_σ}` is a basis of `𝔫`. -/
noncomputable def realLieAlgBasis {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) :
    Module.Basis {j : Fin d // j ∉ T.indexSet σ} ℝ T.realLieAlg :=
  Module.Basis.mk
    (v := fun j ↦ ⟨Pi.single j.1 1 - T.rayExponents hσ j.1,
      T.sub_rayExponents_mem_realLieAlg hσ j.1⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc j₀
      have hcoord : ((∑ j : {j : Fin d // j ∉ T.indexSet σ},
          c j • (Pi.single j.1 (1 : ℝ) - T.rayExponents hσ j.1)) : Fin d → ℝ) j₀.1 = 0 := by
        simpa [Submodule.coe_sum] using congrArg (fun x : T.realLieAlg ↦ (x : Fin d → ℝ) j₀.1) hc
      rw [Finset.sum_apply, Finset.sum_eq_single j₀] at hcoord
      · simpa [T.rayExponents_apply_of_notMem hσ j₀.1 j₀.2] using hcoord
      · intro j _ hjne
        simp [Pi.single_eq_of_ne (fun h ↦ hjne (Subtype.ext h.symm)),
          T.rayExponents_apply_of_notMem hσ j.1 j₀.2]
      · exact fun h ↦ absurd (Finset.mem_univ j₀) h)
    (by
      intro x _
      let v : {j : Fin d // j ∉ T.indexSet σ} → T.realLieAlg := fun j ↦
        ⟨Pi.single j.1 1 - T.rayExponents hσ j.1, T.sub_rayExponents_mem_realLieAlg hσ j.1⟩
      let y : T.realLieAlg := ∑ j : {j : Fin d // j ∉ T.indexSet σ}, (x : Fin d → ℝ) j.1 • v j
      have hxy : x = y := by
        apply Subtype.ext
        have hdiff_out : ∀ k, k ∉ T.indexSet σ → ((x - y : T.realLieAlg) : Fin d → ℝ) k = 0 := by
          intro k hk
          have hyk : (y : Fin d → ℝ) k = (x : Fin d → ℝ) k := by
            simp only [y, Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
              smul_eq_mul, v, Pi.sub_apply]
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp [T.rayExponents_apply_of_notMem hσ k hk]
            · intro j _ hjne
              simp [Pi.single_eq_of_ne (fun h ↦ hjne (Subtype.ext h.symm)),
                T.rayExponents_apply_of_notMem hσ j.1 hk]
            · exact fun h ↦ absurd (Finset.mem_univ _) h
          simp [hyk]
        have hmap : T.rayLinearMap ((x - y : T.realLieAlg) : Fin d → ℝ) = 0 :=
          T.mem_realLieAlg_iff.mp (x - y).2
        rw [T.rayLinearMap_eq_piRestricted hσ hdiff_out] at hmap
        have hin := (T.piRestricted hσ).injective (hmap.trans (map_zero _).symm)
        ext k
        by_cases hk : k ∈ T.indexSet σ
        · exact sub_eq_zero.mp (congrFun hin ⟨k, hk⟩)
        · exact sub_eq_zero.mp (hdiff_out k hk)
      rw [hxy]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

/-- Value of `T.realLieAlgBasis hσ` on an index `j ∉ I_σ`. -/
@[simp]
theorem realLieAlgBasis_apply {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (j : {j : Fin d // j ∉ T.indexSet σ}) :
    ((T.realLieAlgBasis hσ j : T.realLieAlg) : Fin d → ℝ) =
      Pi.single j.1 1 - T.rayExponents hσ j.1 := by
  simp [realLieAlgBasis]

/-- Coordinates of `x ∈ 𝔫` in `T.realLieAlgBasis hσ` are its entries outside `I_σ`. -/
@[simp]
theorem realLieAlgBasis_repr_apply {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (x : T.realLieAlg) (j : {j : Fin d // j ∉ T.indexSet σ}) :
    (T.realLieAlgBasis hσ).repr x j = (x : Fin d → ℝ) j.1 := by
  have hsum := congrArg (fun y : T.realLieAlg ↦ (y : Fin d → ℝ) j.1)
    ((T.realLieAlgBasis hσ).sum_repr x)
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single j] at hsum
  · simpa [T.rayExponents_apply_of_notMem hσ j.1 j.2] using hsum
  · intro k _ hkne
    simp [Pi.single_eq_of_ne (fun h ↦ hkne (Subtype.ext h.symm)),
      T.rayExponents_apply_of_notMem hσ k.1 j.2]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

/-- **Remark 2.2 (complex basis)**: `{e_j - a^j | j ∉ I_σ}` is a basis of `𝔫_ℂ`. -/
noncomputable def complexLieAlgBasis {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) :
    Module.Basis {j : Fin d // j ∉ T.indexSet σ} ℂ T.complexLieAlg :=
  Module.Basis.mk
    (v := fun j ↦ ⟨Pi.single j.1 1 - (fun k ↦ (T.rayExponents hσ j.1 k : ℂ)),
      T.sub_rayExponents_mem_complexLieAlg hσ j.1⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc j₀
      have hcoord : ((∑ j : {j : Fin d // j ∉ T.indexSet σ},
          c j • (Pi.single j.1 (1 : ℂ) - fun k ↦ (T.rayExponents hσ j.1 k : ℂ))) :
            Fin d → ℂ) j₀.1 = 0 := by
        simpa [Submodule.coe_sum] using congrArg (fun z : T.complexLieAlg ↦ (z : Fin d → ℂ) j₀.1) hc
      rw [Finset.sum_apply, Finset.sum_eq_single j₀] at hcoord
      · simpa [T.rayExponents_apply_of_notMem hσ j₀.1 j₀.2] using hcoord
      · intro j _ hjne
        simp [Pi.single_eq_of_ne (fun h ↦ hjne (Subtype.ext h.symm)),
          T.rayExponents_apply_of_notMem hσ j.1 j₀.2]
      · exact fun h ↦ absurd (Finset.mem_univ j₀) h)
    (by
      intro z _
      let v : {j : Fin d // j ∉ T.indexSet σ} → T.complexLieAlg := fun j ↦
        ⟨Pi.single j.1 1 - (fun k ↦ (T.rayExponents hσ j.1 k : ℂ)),
          T.sub_rayExponents_mem_complexLieAlg hσ j.1⟩
      let y : T.complexLieAlg := ∑ j : {j : Fin d // j ∉ T.indexSet σ}, (z : Fin d → ℂ) j.1 • v j
      have hzy : z = y := by
        apply Subtype.ext
        have hdiff_out : ∀ k, k ∉ T.indexSet σ →
            ((z - y : T.complexLieAlg) : Fin d → ℂ) k = 0 := by
          intro k hk
          have hyk : (y : Fin d → ℂ) k = (z : Fin d → ℂ) k := by
            simp only [y, Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
              smul_eq_mul, v, Pi.sub_apply]
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp [T.rayExponents_apply_of_notMem hσ k hk]
            · intro j _ hjne
              simp [Pi.single_eq_of_ne (fun h ↦ hjne (Subtype.ext h.symm)),
                T.rayExponents_apply_of_notMem hσ j.1 hk]
            · exact fun h ↦ absurd (Finset.mem_univ _) h
          simp [hyk]
        have hmap : T.rayLinearMapComplex ((z - y : T.complexLieAlg) : Fin d → ℂ) = 0 :=
          T.mem_complexLieAlg_iff.mp (z - y).2
        rw [T.rayLinearMapComplex_eq_piRestrictedComplex hσ hdiff_out] at hmap
        have hin := (T.piRestrictedComplex hσ).injective (hmap.trans (map_zero _).symm)
        ext k
        by_cases hk : k ∈ T.indexSet σ
        · exact sub_eq_zero.mp (congrFun hin ⟨k, hk⟩)
        · exact sub_eq_zero.mp (hdiff_out k hk)
      rw [hzy]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

/-- Value of `T.complexLieAlgBasis hσ` on an index `j ∉ I_σ`. -/
@[simp]
theorem complexLieAlgBasis_apply {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (j : {j : Fin d // j ∉ T.indexSet σ}) :
    ((T.complexLieAlgBasis hσ j : T.complexLieAlg) : Fin d → ℂ) =
      Pi.single j.1 1 - fun k ↦ (T.rayExponents hσ j.1 k : ℂ) := by
  simp [complexLieAlgBasis]

/-- Coordinates of `z ∈ 𝔫_ℂ` in `T.complexLieAlgBasis hσ` are its entries outside `I_σ`. -/
@[simp]
theorem complexLieAlgBasis_repr_apply {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (z : T.complexLieAlg) (j : {j : Fin d // j ∉ T.indexSet σ}) :
    (T.complexLieAlgBasis hσ).repr z j = (z : Fin d → ℂ) j.1 := by
  have hsum := congrArg (fun y : T.complexLieAlg ↦ (y : Fin d → ℂ) j.1)
    ((T.complexLieAlgBasis hσ).sum_repr z)
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single j] at hsum
  · simpa [T.rayExponents_apply_of_notMem hσ j.1 j.2] using hsum
  · intro k _ hkne
    simp [Pi.single_eq_of_ne (fun h ↦ hkne (Subtype.ext h.symm)),
      T.rayExponents_apply_of_notMem hσ k.1 j.2]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

/-- Exponential of `-∑_{j ∉ I_σ} w_j (e_j - a^j)` lies in `exp(𝔫_ℂ)`. -/
theorem torusExp_rayExponents_mem_expComplexLieAlg
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hσ : σ ∈ maximalCones T.fan)
    (w : {j : Fin d // j ∉ T.indexSet σ} → ℂ) :
    torusExp (fun k ↦
      if hk : k ∈ T.indexSet σ then
        ∑ j : {j : Fin d // j ∉ T.indexSet σ}, w j * (T.rayExponents hσ j.1 k : ℂ)
      else -w ⟨k, hk⟩) ∈ T.expComplexLieAlg := by
  let z : T.complexLieAlg :=
    -∑ j : {j : Fin d // j ∉ T.indexSet σ}, w j • T.complexLieAlgBasis hσ j
  refine T.mem_expComplexLieAlg_iff.mpr ⟨(z : Fin d → ℂ), z.2, ?_⟩
  congr 1; ext k
  simp only [z, NegMemClass.coe_neg, Submodule.coe_sum, Pi.neg_apply, Finset.sum_apply,
    SetLike.val_smul, Pi.smul_apply, smul_eq_mul, complexLieAlgBasis_apply, Pi.sub_apply]
  by_cases hk : k ∈ T.indexSet σ
  · simp only [hk, ↓reduceDIte]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : k ≠ j.1 := fun h ↦ j.2 (h ▸ hk)
    simp [Pi.single_eq_of_ne hne]
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [T.rayExponents_apply_of_notMem hσ k hk]
    · intro j _ hjne
      simp [Pi.single_eq_of_ne (fun h ↦ hjne (Subtype.ext h.symm)),
        T.rayExponents_apply_of_notMem hσ j.1 hk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

end Lemma21AndRemark22

end FundamentalTriple

end Papers.arxiv_2212_11104
