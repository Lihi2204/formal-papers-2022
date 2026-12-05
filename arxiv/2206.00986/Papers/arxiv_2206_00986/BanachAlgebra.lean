module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00986.Defs

/-!
# Characteristic Functions, Completeness, Symmetries, and Lattice Structure of `BV(σ)`

Banach algebra completeness, singleton characteristic functions, infinite-dimensionality and
discontinuity on infinite compact sets, real- and complex-affine invariance, restriction
homomorphisms, and the pointwise lattice structure on `BV_ℝ(σ)` for planar bounded-variation
algebras (`arXiv:2206.00986v1`).

## Main declarations

* `ePlanarVar_indicator_singleton_le`, `memPlanarBV_indicator_singleton`, `PlanarBV.charSingleton`,
  `PlanarBV.supNorm_charSingleton`, `PlanarBV.variation_charSingleton_le`,
  `PlanarBV.norm_charSingleton_le`, `memPlanarBV_of_finite`:
  singleton indicator functions in `BV(σ)` with planar variation at most `2`, and bounded planar
  variation of all functions on finite sets.
* `PlanarBV.linearIndependent_charSingleton`, `PlanarBV.not_finiteDimensional_of_infinite`,
  `PlanarBV.exists_not_continuous_of_infinite_isCompact`,
  `PlanarBV.not_finiteDimensional_and_exists_not_continuous`:
  linear independence of singleton indicators, infinite-dimensionality of `BV(σ)` for infinite `σ`,
  and existence of discontinuous elements in `BV(σ)` on infinite compact planar sets.
* `PlanarBV.instCompleteSpace`, `PlanarBVReal.range_toPlanarBV`,
  `PlanarBVReal.isClosed_range_toPlanarBV`, `PlanarBVReal.instCompleteSpace`:
  completeness of `BV(σ)` and `BV_ℝ(σ)`, making `PlanarBV σ` a commutative Banach `ℂ`-algebra and
  `PlanarBVReal σ` a commutative Banach `ℝ`-algebra.
* `PlanarBV.affineCongr`, `PlanarBV.affineCongrLIE`, `complexAffineEquiv`,
  `PlanarBV.complexAffineCongr`, `PlanarBV.complexAffineCongrLIE`:
  isometric `ℂ`-algebra isomorphisms of `BV(σ)` induced by invertible real-affine and
  complex-affine transformations of `ℂ`.
* `ePlanarVar_restrict_le`, `PlanarBV.restrict`, `PlanarBV.restrictCLM`,
  `PlanarBV.norm_restrict_le`:
  contractive restriction homomorphisms `BV(σ) → BV(σ₁)` for `σ₁ ⊆ σ`.
* `PlanarBVReal.abs`, `PlanarBVReal.instLattice`, `PlanarBVReal.norm_sup_le`,
  `PlanarBVReal.norm_inf_le`, `PlanarBVReal.variation_sup_le`, `PlanarBVReal.variation_inf_le`,
  `PlanarBVReal.charSingleton`, `PlanarBVReal.norm_const_three_lt_two_sub_charSingleton`,
  `PlanarBVReal.exists_lt_and_norm_lt_unitInterval`:
  modulus contraction, pointwise lattice operations on `BV_ℝ(σ)` with norm and variation bounds,
  and the counterexample on `[0, 1]` showing that `BV_ℝ(σ)` is not a Banach lattice.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`):
  * `char-fns` and finite-domain consequence: `ePlanarVar_indicator_singleton_le`,
    `memPlanarBV_indicator_singleton`, `PlanarBV.charSingleton`,
    `PlanarBV.variation_charSingleton_le`, `memPlanarBV_of_finite`.
  * `bv-notc`: `PlanarBV.not_finiteDimensional_of_infinite`,
    `PlanarBV.exists_not_continuous_of_infinite_isCompact`,
    `PlanarBV.not_finiteDimensional_and_exists_not_continuous`.
  * Banach algebra completeness: `PlanarBV.instCompleteSpace`, `PlanarBVReal.instCompleteSpace`.
  * `aff-inv`: `PlanarBV.affineCongr`, `PlanarBV.affineCongrLIE`, `complexAffineEquiv`,
    `PlanarBV.complexAffineCongr`, `PlanarBV.complexAffineCongrLIE`.
  * `bv-restrict`: `ePlanarVar_restrict_le`, `PlanarBV.restrict`, `PlanarBV.restrictCLM`,
    `PlanarBV.norm_restrict_le`.
  * `absBV` and lattice properties of `BV_ℝ(σ)`: `eBVNorm_norm_le`, `PlanarBVReal.abs`,
    `PlanarBVReal.norm_abs_le`, `PlanarBVReal.instLattice`, `PlanarBVReal.norm_sup_le`,
    `PlanarBVReal.norm_inf_le`, `PlanarBVReal.variation_sup_le`, `PlanarBVReal.variation_inf_le`,
    `PlanarBVReal.norm_const_three_lt_two_sub_charSingleton`,
    `PlanarBVReal.exists_lt_and_norm_lt_unitInterval`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Singleton characteristic functions and finite domains -/

private lemma le_foldr_max_zero {r : ℝ} {L : List ℝ} (hr : r ∈ L) : r ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hr
  | cons a bs ih =>
    rcases List.mem_cons.mp hr with rfl | hbs
    · exact le_max_left r (bs.foldr max 0)
    · exact (ih hbs).trans (le_max_right a (bs.foldr max 0))

private lemma exists_line_through_avoiding (p : ℂ) (L : List ℂ) :
    ∃ ℓ : PlanarLine, p ∈ ℓ ∧ ∀ x ∈ L, x ∈ ℓ → x = p := by
  let badSlopes : List ℝ := L.map fun w ↦ (w - p).im / (w - p).re
  let t : ℝ := badSlopes.foldr max 0 + 1
  let v : ℂ := 1 + (t : ℂ) * Complex.I
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrArg Complex.re h
  refine ⟨PlanarLine.mkOfPointDir p hv, (PlanarLine.mem_mkOfPointDir hv).mpr ⟨0, by simp⟩, ?_⟩
  intro x hxL hxℓ
  obtain ⟨s, rfl⟩ := (PlanarLine.mem_mkOfPointDir hv).mp hxℓ
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · exfalso
    have hre : (p + s • v - p).re = s := by simp [v]
    have him : (p + s • v - p).im = s * t := by simp [v]
    have hquot : (p + s • v - p).im / (p + s • v - p).re = t := by
      rw [hre, him, mul_div_cancel_left₀ t hs]
    have hle := le_foldr_max_zero (hquot ▸ List.mem_map_of_mem hxL : t ∈ badSlopes)
    linarith [show badSlopes.foldr max 0 < t by dsimp [t]; linarith]

private lemma sum_fin_sub {n : ℕ} (g : ℕ → ℤ) :
    (∑ j : Fin n, (g (j.val + 1) - g j.val)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith

private lemma domRestrict_indicator_singleton_apply {σ : Set ℂ} (z₀ : ℂ) (w : σ)
    [Decidable ((w : ℂ) = z₀)] :
    σ.domRestrict (Set.indicator {z₀} (1 : ℂ → ℂ)) w = if (w : ℂ) = z₀ then 1 else 0 := by
  rw [Set.domRestrict_apply]
  by_cases hw : (w : ℂ) = z₀
  · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hw), Pi.one_apply]; simp [hw]
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hw)]; simp [hw]

private lemma cvar_indicator_singleton_le_two_mul_vf {σ : Set ℂ} (z₀ : ℂ) {S : List σ}
    (hS : 2 ≤ S.length) :
    cvar (σ.domRestrict (Set.indicator {z₀} (1 : ℂ → ℂ))) S ≤ 2 * (vf (S.map Subtype.val) : ℝ) := by
  classical
  set f : σ → ℂ := σ.domRestrict (Set.indicator {z₀} (1 : ℂ → ℂ))
  set L : List ℂ := S.map Subtype.val
  have hL_len : L.length = S.length := List.length_map Subtype.val
  obtain ⟨ℓ, hz₀ℓ, havoid⟩ := exists_line_through_avoiding z₀ L
  have hmem_iff : ∀ (k : ℕ) (hk : k < S.length), L[k]'(by omega) ∈ ℓ ↔ (S[k] : ℂ) = z₀ := by
    intro k hk
    rw [List.getElem_map Subtype.val]
    exact ⟨fun h ↦ havoid (S[k] : ℂ) (List.mem_map_of_mem (List.getElem_mem hk)) h,
      fun heq ↦ heq ▸ hz₀ℓ⟩
  set n : ℕ := S.length - 1
  have hn_pos : 0 < n := by omega
  let E : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ (S[j.val] : ℂ) ≠ z₀ ∧ (S[j.val + 1] : ℂ) = z₀
  let D : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ (S[j.val] : ℂ) = z₀ ∧ (S[j.val + 1] : ℂ) ≠ z₀
  have hcvar_eq : cvar f S = (E.card : ℝ) + (D.card : ℝ) := by
    rw [cvar_def]
    have hterm : ∀ j : Fin n, ‖f S[j.val + 1] - f S[j.val]‖ =
        (if j ∈ E then (1 : ℝ) else 0) + (if j ∈ D then (1 : ℝ) else 0) := by
      intro j
      simp only [E, D, Finset.mem_filter, Finset.mem_univ, true_and, f,
        domRestrict_indicator_singleton_apply]
      by_cases h0 : (S[j.val] : ℂ) = z₀ <;> by_cases h1 : (S[j.val + 1] : ℂ) = z₀ <;> simp [h0, h1]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_one]
  let g : ℕ → ℤ := fun k ↦ if hk : k < S.length then (if (S[k] : ℂ) = z₀ then 1 else 0) else 0
  have htele : (∑ j : Fin n, (g (j.val + 1) - g j.val)) = (E.card : ℤ) - (D.card : ℤ) := by
    have hstep : ∀ j : Fin n, g (j.val + 1) - g j.val =
        (if j ∈ E then (1 : ℤ) else 0) - (if j ∈ D then (1 : ℤ) else 0) := by
      intro j
      have hj0 : j.val < S.length := by omega
      have hj1 : j.val + 1 < S.length := by omega
      simp only [g, hj0, hj1, ↓reduceDIte, E, D, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h0 : (S[j.val] : ℂ) = z₀ <;> by_cases h1 : (S[j.val + 1] : ℂ) = z₀ <;> simp [h0, h1]
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_one]
  have htele_end : (E.card : ℤ) - (D.card : ℤ) = g n - g 0 := by rw [← htele, sum_fin_sub]
  have hg_n_nonneg : 0 ≤ g n := by simp only [g]; split_ifs <;> omega
  have hg0 : g 0 = if (S[0]'(by omega) : ℂ) = z₀ then 1 else 0 := by
    simp [g, show 0 < S.length by omega]
  have hD_le : D.card ≤ E.card + (if (S[0]'(by omega) : ℂ) = z₀ then 1 else 0) := by
    have h : (D.card : ℤ) ≤ (E.card : ℤ) + g 0 := by omega
    rw [hg0] at h; split_ifs at h ⊢ <;> omega
  have hvf_lower : E.card + (if (S[0]'(by omega) : ℂ) = z₀ then 1 else 0) ≤ vfLine L ℓ := by
    rw [vfLine_eq_card_filter (by omega) ℓ]
    let crossSet : Finset (Fin (L.length - 1)) :=
      Finset.univ.filter fun j : Fin (L.length - 1) ↦ IsCrossingSegment L ℓ j.val
    let castFin : Fin n ↪ Fin (L.length - 1) :=
      ⟨fun j ↦ ⟨j.val, by omega⟩, fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hE_sub : E.map castFin ⊆ crossSet := by
      intro k hk
      obtain ⟨j, hjE, rfl⟩ := Finset.mem_map.mp hk
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hjE
      simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and, isCrossingSegment_iff]
      exact ⟨by dsimp [castFin]; omega, Or.inr (Or.inr
        ⟨(hmem_iff j.val (by omega)).not.mpr hjE.1, (hmem_iff (j.val + 1) (by omega)).mpr hjE.2⟩)⟩
    split_ifs with hS0
    · let j₀ : Fin n := ⟨0, hn_pos⟩
      have hj₀_notMem : j₀ ∉ E := by simp [E, j₀, hS0]
      have hj₀_cross : castFin j₀ ∈ crossSet := by
        simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and, isCrossingSegment_iff]
        exact ⟨by dsimp [castFin, j₀]; omega,
          Or.inr (Or.inl ⟨rfl, (hmem_iff 0 (by omega)).mpr hS0⟩)⟩
      have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hj₀_cross, hE_sub⟩)
      rwa [Finset.card_insert_of_notMem (by simpa using hj₀_notMem), Finset.card_map] at hcard
    · exact (Finset.card_map castFin).symm.trans_le (Finset.card_le_card hE_sub)
  have hvf_le : vfLine L ℓ ≤ vf L := vfLine_le_vf L ℓ
  have hsum_nat : E.card + D.card ≤ 2 * vf L := by omega
  rw [hcvar_eq]
  exact_mod_cast hsum_nat

/-- The singleton indicator `1_{z₀}` restricted to any `σ : Set ℂ` has extended planar variation at
most `2`. -/
theorem ePlanarVar_indicator_singleton_le {σ : Set ℂ} (z₀ : ℂ) :
    ePlanarVar (σ.domRestrict (Set.indicator {z₀} (1 : ℂ → ℂ))) ≤ 2 := by
  refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
  rcases S with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
  · exact absurd rfl hS
  · simp
  · set S' : List σ := x₀ :: x₁ :: rest
    have hS' : 2 ≤ S'.length := by simp [S']
    have hvf_pos : (0 : ℝ) < (vf (S'.map Subtype.val) : ℝ) := by
      exact_mod_cast vf_pos_of_ne_nil (by simp [S'])
    have hdiv : cvar (σ.domRestrict (Set.indicator {z₀} (1 : ℂ → ℂ))) S' /
        (vf (S'.map Subtype.val) : ℝ) ≤ 2 :=
      (div_le_iff₀ hvf_pos).mpr (cvar_indicator_singleton_le_two_mul_vf z₀ hS')
    exact (ENNReal.ofReal_le_ofReal hdiv).trans_eq (ENNReal.ofReal_ofNat 2)

/-- The singleton indicator `1_{z₀}` restricted to any `σ : Set ℂ` belongs to `BV(σ)`. -/
theorem memPlanarBV_indicator_singleton {σ : Set ℂ} (z₀ : ℂ) :
    MemPlanarBV (σ.domRestrict (Set.indicator {z₀} (1 : ℂ → ℂ))) := by
  classical
  rw [memPlanarBV_iff_lt_top]
  refine ⟨?_, (ePlanarVar_indicator_singleton_le z₀).trans_lt ENNReal.ofNat_lt_top⟩
  have hsup : eSupNorm (σ.domRestrict (Set.indicator {z₀} (1 : ℂ → ℂ))) ≤ 1 := by
    refine eSupNorm_le_iff.mpr fun z ↦ ?_
    rw [domRestrict_indicator_singleton_apply]
    split_ifs <;> simp
  exact hsup.trans_lt ENNReal.one_lt_top

namespace PlanarBV

/-- Characteristic function `χ_{z₀} : PlanarBV σ` of a singleton `{z₀}` in `σ`, taking value `1` at
`z₀` and `0` elsewhere on `σ`. -/
def charSingleton {σ : Set ℂ} (z₀ : σ) : PlanarBV σ where
  toFun z := by classical exact if z = z₀ then 1 else 0
  memPlanarBV' := by
    classical
    have heq : (fun z : σ ↦ if z = z₀ then (1 : ℂ) else 0) =
        σ.domRestrict (Set.indicator {(z₀ : ℂ)} (1 : ℂ → ℂ)) := by
      ext z
      rw [domRestrict_indicator_singleton_apply]
      simp [Subtype.ext_iff]
    exact heq.symm ▸ memPlanarBV_indicator_singleton (z₀ : ℂ)

theorem charSingleton_apply {σ : Set ℂ} (z₀ z : σ) [Decidable (z = z₀)] :
    charSingleton z₀ z = if z = z₀ then 1 else 0 := by
  simp only [charSingleton, mk_apply]; split_ifs <;> rfl

@[simp, grind =] theorem charSingleton_apply_self {σ : Set ℂ} (z₀ : σ) :
    charSingleton z₀ z₀ = 1 := by classical rw [charSingleton_apply]; simp

@[simp] theorem charSingleton_apply_of_ne {σ : Set ℂ} {z₀ z : σ} (hz : z ≠ z₀) :
    charSingleton z₀ z = 0 := by classical rw [charSingleton_apply]; simp [hz]

theorem coe_charSingleton {σ : Set ℂ} (z₀ : σ) :
    (charSingleton z₀ : σ → ℂ) = Set.indicator {z₀} 1 := by
  ext z; by_cases hz : z = z₀ <;> simp [hz]

/-- Every singleton characteristic function in `PlanarBV σ` has uniform supremum norm `1`. -/
@[simp, grind =]
theorem supNorm_charSingleton {σ : Set ℂ} (z₀ : σ) : (charSingleton z₀).supNorm = 1 := by
  refine le_antisymm ((supNorm_le_iff zero_le_one).mpr fun z ↦ ?_)
    (by simpa using norm_apply_le_supNorm (charSingleton z₀) z₀)
  by_cases hz : z = z₀ <;> simp [hz]

/-- Every singleton characteristic function in `PlanarBV σ` has planar total variation at most
`2`. -/
theorem variation_charSingleton_le {σ : Set ℂ} (z₀ : σ) :
    (charSingleton z₀).variation ≤ 2 := by
  classical
  have heq : (charSingleton z₀ : σ → ℂ) =
      σ.domRestrict (Set.indicator {(z₀ : ℂ)} (1 : ℂ → ℂ)) := by
    ext z; rw [charSingleton_apply, domRestrict_indicator_singleton_apply]; simp [Subtype.ext_iff]
  rw [variation_def, heq]
  have h := ENNReal.toReal_mono ENNReal.ofNat_ne_top
    (ePlanarVar_indicator_singleton_le (σ := σ) (z₀ : ℂ))
  rwa [ENNReal.toReal_ofNat] at h

/-- Every singleton characteristic function in `PlanarBV σ` has `BV` norm at most `3`. -/
theorem norm_charSingleton_le {σ : Set ℂ} (z₀ : σ) : ‖charSingleton z₀‖ ≤ 3 := by
  rw [norm_def, supNorm_charSingleton]
  linarith [variation_charSingleton_le z₀]

end PlanarBV

/-- Every function on a finite planar set `σ` has bounded planar variation. -/
theorem memPlanarBV_of_finite {σ : Set ℂ} (hσ : σ.Finite) (f : σ → ℂ) : MemPlanarBV f := by
  classical
  let g : PlanarBV σ := ∑ x ∈ hσ.toFinset.attach,
    f ⟨x.1, hσ.mem_toFinset.mp x.2⟩ • PlanarBV.charSingleton ⟨x.1, hσ.mem_toFinset.mp x.2⟩
  have hg : (g : σ → ℂ) = f := by
    ext z
    change PlanarBV.coeAlgHom σ g z = f z
    simp only [g, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      PlanarBV.coeAlgHom_apply]
    let z' : {w : ℂ // w ∈ hσ.toFinset} := ⟨z.1, hσ.mem_toFinset.mpr z.2⟩
    rw [Finset.sum_eq_single z']
    · have hz' : (⟨z'.1, hσ.mem_toFinset.mp z'.2⟩ : σ) = z := Subtype.ext rfl
      rw [hz', PlanarBV.charSingleton_apply_self, mul_one]
    · intro x _ hxz
      have hne : z ≠ (⟨x.1, hσ.mem_toFinset.mp x.2⟩ : σ) := fun heq ↦
        hxz (Subtype.ext (congrArg Subtype.val heq).symm)
      rw [PlanarBV.charSingleton_apply_of_ne hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_attach _ z') hmem
  exact hg ▸ g.memPlanarBV

/-! ### Infinite-dimensionality and discontinuity on infinite compact sets -/

namespace PlanarBV

/-- The family of singleton characteristic functions in `PlanarBV σ` is `ℂ`-linearly
independent. -/
theorem linearIndependent_charSingleton (σ : Set ℂ) :
    LinearIndependent ℂ (charSingleton (σ := σ)) := by
  refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
  have hval := DFunLike.congr_fun hc i
  change coeAlgHom σ (∑ j ∈ s, c j • charSingleton j) i = 0 at hval
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    coeAlgHom_apply] at hval
  rw [Finset.sum_eq_single i] at hval
  · simpa using hval
  · intro j _ hji
    rw [charSingleton_apply_of_ne hji.symm, mul_zero]
  · intro his
    exact absurd hi his

/-- On any infinite planar set `σ`, `PlanarBV σ` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_of_infinite {σ : Set ℂ} (hσ_inf : σ.Infinite) :
    ¬ FiniteDimensional ℂ (PlanarBV σ) := by
  intro hfd
  have hfin_sub : Finite σ := (linearIndependent_charSingleton σ).finite_of_isNoetherian
  exact hσ_inf (Set.finite_coe_iff.mp hfin_sub)

/-- On any infinite compact planar set `σ`, `PlanarBV σ` contains a discontinuous function. -/
theorem exists_not_continuous_of_infinite_isCompact {σ : Set ℂ} (hσ_inf : σ.Infinite)
    (hσ_comp : IsCompact σ) : ∃ f : PlanarBV σ, ¬ Continuous f := by
  by_contra! hcont
  have hopen_sing : ∀ z₀ : σ, IsOpen ({z₀} : Set σ) := by
    intro z₀
    have hpre : IsOpen ((charSingleton z₀) ⁻¹' Metric.ball (1 : ℂ) (1 / 2)) :=
      Metric.isOpen_ball.preimage (hcont (charSingleton z₀))
    have heq : (charSingleton z₀) ⁻¹' Metric.ball (1 : ℂ) (1 / 2) = ({z₀} : Set σ) := by
      ext z
      simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff]
      by_cases hz : z = z₀
      · subst hz; simp
      · simp [hz]; norm_num
    rwa [heq] at hpre
  choose V hV_open hV_pre using fun z₀ : σ ↦ isOpen_induced_iff.mp (hopen_sing z₀)
  have hcover : σ ⊆ ⋃ z₀ : σ, V z₀ := fun x hx ↦ Set.mem_iUnion.mpr
    ⟨⟨x, hx⟩, by change (⟨x, hx⟩ : σ) ∈ Subtype.val ⁻¹' V ⟨x, hx⟩; rw [hV_pre]; rfl⟩
  obtain ⟨t, ht⟩ := hσ_comp.elim_finite_subcover V hV_open hcover
  have hsub : σ ⊆ (t.image Subtype.val : Set ℂ) := by
    intro x hx
    obtain ⟨z₀, hz₀t, hxV⟩ := Set.mem_iUnion₂.mp (ht hx)
    have hxz₀ : (⟨x, hx⟩ : σ) = z₀ := by
      have hmem : (⟨x, hx⟩ : σ) ∈ Subtype.val ⁻¹' V z₀ := hxV
      rwa [hV_pre, Set.mem_singleton_iff] at hmem
    have hval : x = z₀.1 := congrArg Subtype.val hxz₀
    rw [hval]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hz₀t)
  exact hσ_inf ((t.image Subtype.val).finite_toSet.subset hsub)

/-- On any infinite compact subset `σ` of `ℂ`, `BV(σ)` is infinite-dimensional over `ℂ` and
contains a discontinuous function. -/
theorem not_finiteDimensional_and_exists_not_continuous {σ : Set ℂ} (hσ_inf : σ.Infinite)
    (hσ_comp : IsCompact σ) :
    ¬ FiniteDimensional ℂ (PlanarBV σ) ∧ ∃ f : PlanarBV σ, ¬ Continuous f :=
  ⟨not_finiteDimensional_of_infinite hσ_inf,
    exists_not_continuous_of_infinite_isCompact hσ_inf hσ_comp⟩

/-! ### Completeness of `BV(σ)` and `BV_ℝ(σ)` -/

private lemma supNorm_le_norm {σ : Set ℂ} (f : PlanarBV σ) : f.supNorm ≤ ‖f‖ := by
  rw [norm_def]; linarith [f.variation_nonneg]

private lemma variation_le_norm {σ : Set ℂ} (f : PlanarBV σ) : f.variation ≤ ‖f‖ := by
  rw [norm_def]; linarith [f.supNorm_nonneg]

private lemma norm_apply_le_norm {σ : Set ℂ} (f : PlanarBV σ) (z : σ) : ‖f z‖ ≤ ‖f‖ :=
  (f.norm_apply_le_supNorm z).trans f.supNorm_le_norm

private lemma tendsto_cvar_of_pointwise {σ : Set ℂ} {g : ℕ → σ → ℂ} {h : σ → ℂ}
    (hpt : ∀ z : σ, Tendsto (fun j ↦ g j z) atTop (𝓝 (h z))) (S : List σ) :
    Tendsto (fun j ↦ cvar (g j) S) atTop (𝓝 (cvar h S)) := by
  simp only [cvar_def]
  suffices ∀ s : Finset (Fin (S.length - 1)),
      Tendsto (fun j ↦ ∑ i ∈ s, ‖g j S[i.val + 1] - g j S[i.val]‖) atTop
        (𝓝 (∑ i ∈ s, ‖h S[i.val + 1] - h S[i.val]‖)) from this Finset.univ
  intro s; classical
  refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
  simp only [Finset.sum_insert hi]
  exact ((hpt S[i.val + 1]).sub (hpt S[i.val])).norm.add ih

private lemma eSupNorm_and_ePlanarVar_sub_le_of_cauchy_tail {σ : Set ℂ} {u : ℕ → PlanarBV σ}
    {f : σ → ℂ} (hpt : ∀ z : σ, Tendsto (fun j ↦ u j z) atTop (𝓝 (f z)))
    {k N : ℕ} {M : ℝ} (hM : ∀ j ≥ N, ‖u j - u k‖ ≤ M) :
    eSupNorm (f - ⇑(u k)) ≤ ENNReal.ofReal M ∧
      ePlanarVar (f - ⇑(u k)) ≤ ENNReal.ofReal M := by
  refine ⟨eSupNorm_le_iff.mpr fun z ↦ ?_, ePlanarVar_le_iff.mpr fun S hS ↦ ?_⟩
  · have hnorm_le : ‖(f - ⇑(u k)) z‖ ≤ M := by
      refine le_of_tendsto (((hpt z).sub tendsto_const_nhds).norm) ?_
      filter_upwards [eventually_ge_atTop N] with j hj
      exact ((u j - u k).norm_apply_le_norm z).trans (hM j hj)
    rw [show (‖(f - ⇑(u k)) z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖(f - ⇑(u k)) z‖ from
      (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  · have hpt_sub : ∀ z : σ, Tendsto (fun j ↦ (⇑(u j) - ⇑(u k)) z) atTop (𝓝 ((f - ⇑(u k)) z)) :=
      fun z ↦ (hpt z).sub tendsto_const_nhds
    refine ENNReal.ofReal_le_ofReal
      (le_of_tendsto ((tendsto_cvar_of_pointwise hpt_sub S).div_const _) ?_)
    filter_upwards [eventually_ge_atTop N] with j hj
    exact ((u j - u k).cvar_div_vf_le_variation hS).trans
      ((u j - u k).variation_le_norm.trans (hM j hj))

/-- `PlanarBV σ` is complete, hence a commutative Banach `ℂ`-algebra. -/
instance instCompleteSpace {σ : Set ℂ} : CompleteSpace (PlanarBV σ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ z : σ, CauchySeq (fun k ↦ u k z) := fun z ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hu ε hε; refine ⟨N, fun j hj k hk ↦ ?_⟩
    rw [dist_eq_norm]
    exact ((u j - u k).norm_apply_le_norm z).trans_lt (by simpa [dist_eq_norm] using hN j hj k hk)
  choose f hf_pt using fun z : σ ↦ cauchySeq_tendsto_of_complete (hpt_cauchy z)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have htail₁ : ∀ j ≥ N₀, ‖u j - u N₀‖ ≤ 1 := fun j hj ↦ by
    rw [← dist_eq_norm]; exact (hN₀ j hj N₀ le_rfl).le
  obtain ⟨hsup₁, hvar₁⟩ := eSupNorm_and_ePlanarVar_sub_le_of_cauchy_tail hf_pt htail₁
  let F : PlanarBV σ := ⟨f - ⇑(u N₀), memPlanarBV_iff_lt_top.mpr
    ⟨hsup₁.trans_lt ENNReal.ofReal_lt_top, hvar₁.trans_lt ENNReal.ofReal_lt_top⟩⟩ + u N₀
  have hF_coe : (F : σ → ℂ) = f := funext fun z ↦ sub_add_cancel (f z) (u N₀ z)
  refine ⟨F, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have htail : ∀ j ≥ N, ‖u j - u k‖ ≤ ε / 3 := fun j hj ↦ by
    rw [← dist_eq_norm]; exact (hN j hj k hk).le
  obtain ⟨hsup, hvar⟩ := eSupNorm_and_ePlanarVar_sub_le_of_cauchy_tail hf_pt htail
  have hsub_coe : (⇑(F - u k) : σ → ℂ) = f - ⇑(u k) := by
    ext z; change F z - u k z = f z - u k z; rw [← hF_coe]
  have hsup_real : (F - u k).supNorm ≤ ε / 3 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), (F - u k).ofReal_supNorm, hsub_coe]
    exact hsup
  have hvar_real : (F - u k).variation ≤ ε / 3 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), (F - u k).ofReal_variation, hsub_coe]
    exact hvar
  calc dist (u k) F = dist F (u k) := dist_comm _ _
    _ = ‖F - u k‖ := dist_eq_norm _ _
    _ = (F - u k).supNorm + (F - u k).variation := norm_def _
    _ ≤ ε / 3 + ε / 3 := add_le_add hsup_real hvar_real
    _ < ε := by linarith

end PlanarBV

namespace PlanarBVReal

/-- The range of the isometric embedding `PlanarBVReal.toPlanarBV` consists precisely of the
conjugation-invariant (`star f = f`) elements of `PlanarBV σ`. -/
theorem range_toPlanarBV (σ : Set ℂ) :
    Set.range (toPlanarBV (σ := σ)) = {f : PlanarBV σ | star f = f} := by
  ext f
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hstar ↦ ⟨f.reBV, ?_⟩⟩
  · rintro ⟨g, rfl⟩; ext z; simp
  · ext z
    have him : (f z).im = 0 := Complex.conj_eq_iff_im.mp (DFunLike.congr_fun hstar z)
    apply Complex.ext <;> simp [him]

/-- The image of `PlanarBVReal σ` inside `PlanarBV σ` is closed. -/
theorem isClosed_range_toPlanarBV (σ : Set ℂ) :
    IsClosed (Set.range (toPlanarBV (σ := σ))) := by
  rw [range_toPlanarBV]
  exact isClosed_eq continuous_star continuous_id

/-- `PlanarBVReal σ` is complete, hence a commutative Banach `ℝ`-algebra. -/
instance instCompleteSpace {σ : Set ℂ} : CompleteSpace (PlanarBVReal σ) :=
  (completeSpace_iff_isComplete_range toPlanarBV.isometry.isUniformInducing).mpr
    (isClosed_range_toPlanarBV σ).isComplete

end PlanarBVReal

/-! ### Pullback helpers, affine invariance, and restriction -/

private lemma cvar_comp {σ₁ σ₂ : Set ℂ} (π : σ₁ → σ₂) (g : σ₂ → ℂ) (L : List σ₁) :
    cvar (fun z ↦ g (π z)) L = cvar g (L.map π) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rcases xs with _ | ⟨y, rest⟩
    · simp
    · simp only [List.map_cons, cvar_cons_cons] at ih ⊢; rw [ih]

private lemma ePlanarVar_comp_le {σ₁ σ₂ : Set ℂ} (π : σ₁ → σ₂) (g : σ₂ → ℂ)
    (hvf : ∀ L : List σ₁, vf ((L.map π).map Subtype.val) = vf (L.map Subtype.val)) :
    ePlanarVar (fun z ↦ g (π z)) ≤ ePlanarVar g := by
  refine ePlanarVar_le_iff.mpr fun L hL ↦ ?_
  rw [cvar_comp π g L, ← hvf L]
  exact ofReal_cvar_div_vf_le_ePlanarVar g (fun h ↦ hL (List.map_eq_nil_iff.mp h))

private lemma eSupNorm_comp_affineEquiv_symm (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (f : σ → ℂ) :
    eSupNorm (fun w : ϕ '' σ ↦
      f ⟨ϕ.symm w.1, by obtain ⟨x, hx, hxw⟩ := w.2; rw [← hxw, ϕ.symm_apply_apply]; exact hx⟩) =
    eSupNorm f := by
  let pull : ϕ '' σ → σ := fun w ↦
    ⟨ϕ.symm w.1, by obtain ⟨x, hx, hxw⟩ := w.2; rw [← hxw, ϕ.symm_apply_apply]; exact hx⟩
  refine le_antisymm (eSupNorm_le_iff.mpr fun w ↦ coe_nnnorm_le_eSupNorm f (pull w)) ?_
  refine eSupNorm_le_iff.mpr fun z ↦ ?_
  let w : ϕ '' σ := ⟨ϕ z.1, ⟨z.1, z.2, rfl⟩⟩
  have hw : pull w = z := Subtype.ext (ϕ.symm_apply_apply z.1)
  simpa [hw] using coe_nnnorm_le_eSupNorm (fun w ↦ f (pull w)) w

private lemma ePlanarVar_comp_affineEquiv_symm (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (f : σ → ℂ) :
    ePlanarVar (fun w : ϕ '' σ ↦
      f ⟨ϕ.symm w.1, by obtain ⟨x, hx, hxw⟩ := w.2; rw [← hxw, ϕ.symm_apply_apply]; exact hx⟩) =
    ePlanarVar f := by
  let pull : ϕ '' σ → σ := fun w ↦
    ⟨ϕ.symm w.1, by obtain ⟨x, hx, hxw⟩ := w.2; rw [← hxw, ϕ.symm_apply_apply]; exact hx⟩
  let push : σ → ϕ '' σ := fun z ↦ ⟨ϕ z.1, ⟨z.1, z.2, rfl⟩⟩
  refine le_antisymm (ePlanarVar_comp_le pull f fun S' ↦ ?_) ?_
  · rw [List.map_map, show Subtype.val ∘ pull = ⇑ϕ.symm ∘ Subtype.val from rfl,
      ← List.map_map, vf_map]
  · nth_rw 1 [show f = fun z ↦ (fun w ↦ f (pull w)) (push z) from
      funext fun z ↦ congrArg f (Subtype.ext (ϕ.symm_apply_apply z.1)).symm]
    refine ePlanarVar_comp_le push (fun w ↦ f (pull w)) fun S ↦ ?_
    rw [List.map_map, show Subtype.val ∘ push = ⇑ϕ ∘ Subtype.val from rfl, ← List.map_map, vf_map]

namespace PlanarBV

/-- `ℂ`-algebra isomorphism `BV(σ) ≃ₐ[ℂ] BV(ϕ '' σ)` induced by an invertible real-affine
transformation `ϕ : ℂ ≃ᵃ[ℝ] ℂ` via `f ↦ f ∘ ϕ⁻¹`. -/
def affineCongr (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) : PlanarBV σ ≃ₐ[ℂ] PlanarBV (ϕ '' σ) where
  toFun f :=
    { toFun := fun w ↦
        f ⟨ϕ.symm w.1, by obtain ⟨x, hx, hxw⟩ := w.2; rw [← hxw, ϕ.symm_apply_apply]; exact hx⟩
      memPlanarBV' := by
        rw [memPlanarBV_iff_lt_top, eSupNorm_comp_affineEquiv_symm,
          ePlanarVar_comp_affineEquiv_symm]
        exact memPlanarBV_iff_lt_top.mp f.memPlanarBV }
  invFun g :=
    { toFun := fun z ↦ g ⟨ϕ z.1, ⟨z.1, z.2, rfl⟩⟩
      memPlanarBV' := by
        let push : σ → ϕ '' σ := fun z ↦ ⟨ϕ z.1, ⟨z.1, z.2, rfl⟩⟩
        have hsup : eSupNorm (fun z : σ ↦ g (push z)) ≤ eSupNorm (g : ϕ '' σ → ℂ) :=
          eSupNorm_le_iff.mpr fun z ↦ coe_nnnorm_le_eSupNorm (g : ϕ '' σ → ℂ) (push z)
        have hvar : ePlanarVar (fun z : σ ↦ g (push z)) ≤ ePlanarVar (g : ϕ '' σ → ℂ) :=
          ePlanarVar_comp_le push g fun S ↦ by
            rw [List.map_map]
            have hcomp : Subtype.val ∘ push = ⇑ϕ ∘ Subtype.val := rfl
            rw [hcomp, ← List.map_map, vf_map]
        rw [memPlanarBV_iff_lt_top]
        exact ⟨hsup.trans_lt (memPlanarBV_iff_lt_top.mp g.memPlanarBV).1,
          hvar.trans_lt (memPlanarBV_iff_lt_top.mp g.memPlanarBV).2⟩ }
  left_inv f := ext fun z ↦ congrArg f (Subtype.ext (ϕ.symm_apply_apply z.1))
  right_inv g := ext fun w ↦ congrArg g (Subtype.ext (ϕ.apply_symm_apply w.1))
  map_mul' _ _ := by ext w; rfl
  map_add' _ _ := by ext w; rfl
  commutes' _ := by ext w; rfl

@[simp, grind =] theorem affineCongr_apply (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (f : PlanarBV σ)
    (w : ϕ '' σ) : affineCongr ϕ σ f w =
      f ⟨ϕ.symm w.1, by obtain ⟨x, hx, hxw⟩ := w.2; rw [← hxw, ϕ.symm_apply_apply]; exact hx⟩ := rfl

@[simp, grind =] theorem affineCongr_symm_apply (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (g : PlanarBV (ϕ '' σ))
    (z : σ) : (affineCongr ϕ σ).symm g z = g ⟨ϕ z.1, ⟨z.1, z.2, rfl⟩⟩ := rfl

@[simp, grind =] theorem supNorm_affineCongr (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (f : PlanarBV σ) :
    (affineCongr ϕ σ f).supNorm = f.supNorm := by
  rw [supNorm_def, supNorm_def]
  exact congrArg ENNReal.toReal (eSupNorm_comp_affineEquiv_symm ϕ σ f)

@[simp, grind =] theorem variation_affineCongr (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (f : PlanarBV σ) :
    (affineCongr ϕ σ f).variation = f.variation := by
  rw [variation_def, variation_def]
  exact congrArg ENNReal.toReal (ePlanarVar_comp_affineEquiv_symm ϕ σ f)

@[simp, grind =] theorem norm_affineCongr (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (f : PlanarBV σ) :
    ‖affineCongr ϕ σ f‖ = ‖f‖ := by
  rw [norm_def, norm_def, supNorm_affineCongr, variation_affineCongr]

/-- Linear isometry equivalence `BV(σ) ≃ₗᵢ[ℂ] BV(ϕ '' σ)` induced by an invertible real-affine
transformation `ϕ : ℂ ≃ᵃ[ℝ] ℂ`. -/
def affineCongrLIE (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) : PlanarBV σ ≃ₗᵢ[ℂ] PlanarBV (ϕ '' σ) :=
  { (affineCongr ϕ σ).toLinearEquiv with norm_map' := norm_affineCongr ϕ σ }

@[simp, grind =] theorem coe_affineCongrLIE (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (f : PlanarBV σ) :
    affineCongrLIE ϕ σ f = affineCongr ϕ σ f := rfl

@[simp, grind =] theorem coe_affineCongrLIE_symm (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ)
    (g : PlanarBV (ϕ '' σ)) : (affineCongrLIE ϕ σ).symm g = (affineCongr ϕ σ).symm g := rfl

end PlanarBV

/-- The invertible real-affine transformation `z ↦ α * z + β` of `ℂ` for `α ≠ 0`. -/
def complexAffineEquiv {α : ℂ} (hα : α ≠ 0) (β : ℂ) : ℂ ≃ᵃ[ℝ] ℂ where
  toFun z := α * z + β
  invFun w := α⁻¹ * (w - β)
  left_inv z := by simp [← mul_assoc, inv_mul_cancel₀ hα]
  right_inv w := by simp [← mul_assoc, mul_inv_cancel₀ hα]
  linear :=
    { toFun := fun v ↦ α * v
      map_add' := fun u v ↦ mul_add α u v
      map_smul' := fun r v ↦ by simp [Complex.real_smul, mul_left_comm]
      invFun := fun w ↦ α⁻¹ * w
      left_inv := fun v ↦ by simp [← mul_assoc, inv_mul_cancel₀ hα]
      right_inv := fun w ↦ by simp [← mul_assoc, mul_inv_cancel₀ hα] }
  map_vadd' p v := by change α * (v + p) + β = α * v + (α * p + β); ring

@[simp, grind =] theorem complexAffineEquiv_apply {α : ℂ} (hα : α ≠ 0) (β z : ℂ) :
    complexAffineEquiv hα β z = α * z + β := rfl

@[simp, grind =] theorem complexAffineEquiv_symm_apply {α : ℂ} (hα : α ≠ 0) (β w : ℂ) :
    (complexAffineEquiv hα β).symm w = α⁻¹ * (w - β) := rfl

@[simp] theorem coe_complexAffineEquiv {α : ℂ} (hα : α ≠ 0) (β : ℂ) :
    (complexAffineEquiv hα β : ℂ → ℂ) = fun z ↦ α * z + β := rfl

namespace PlanarBV

/-- `ℂ`-algebra isomorphism `BV(σ) ≃ₐ[ℂ] BV((fun z ↦ α * z + β) '' σ)` induced by a nondegenerate
complex-affine map `z ↦ α * z + β` (`α ≠ 0`). -/
def complexAffineCongr {α : ℂ} (hα : α ≠ 0) (β : ℂ) (σ : Set ℂ) :
    PlanarBV σ ≃ₐ[ℂ] PlanarBV ((fun z ↦ α * z + β) '' σ) :=
  affineCongr (complexAffineEquiv hα β) σ

/-- Linear isometry equivalence `BV(σ) ≃ₗᵢ[ℂ] BV((fun z ↦ α * z + β) '' σ)` induced by a
nondegenerate complex-affine map `z ↦ α * z + β` (`α ≠ 0`). -/
def complexAffineCongrLIE {α : ℂ} (hα : α ≠ 0) (β : ℂ) (σ : Set ℂ) :
    PlanarBV σ ≃ₗᵢ[ℂ] PlanarBV ((fun z ↦ α * z + β) '' σ) :=
  affineCongrLIE (complexAffineEquiv hα β) σ

@[simp, grind =] theorem complexAffineCongr_apply {α : ℂ} (hα : α ≠ 0) (β : ℂ) (σ : Set ℂ)
    (f : PlanarBV σ) (w : (fun z ↦ α * z + β) '' σ) : complexAffineCongr hα β σ f w =
      f ⟨α⁻¹ * (w.1 - β), by
        obtain ⟨x, hx, hxw⟩ := w.2; dsimp at hxw
        rw [← hxw, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]; exact hx⟩ := rfl

@[simp, grind =] theorem complexAffineCongr_symm_apply {α : ℂ} (hα : α ≠ 0) (β : ℂ) (σ : Set ℂ)
    (g : PlanarBV ((fun z ↦ α * z + β) '' σ)) (z : σ) :
    (complexAffineCongr hα β σ).symm g z = g ⟨α * z.1 + β, ⟨z.1, z.2, rfl⟩⟩ := rfl

@[simp, grind =] theorem supNorm_complexAffineCongr {α : ℂ} (hα : α ≠ 0) (β : ℂ) (σ : Set ℂ)
    (f : PlanarBV σ) : (complexAffineCongr hα β σ f).supNorm = f.supNorm :=
  supNorm_affineCongr (complexAffineEquiv hα β) σ f

@[simp, grind =] theorem variation_complexAffineCongr {α : ℂ} (hα : α ≠ 0) (β : ℂ) (σ : Set ℂ)
    (f : PlanarBV σ) : (complexAffineCongr hα β σ f).variation = f.variation :=
  variation_affineCongr (complexAffineEquiv hα β) σ f

@[simp, grind =] theorem norm_complexAffineCongr {α : ℂ} (hα : α ≠ 0) (β : ℂ) (σ : Set ℂ)
    (f : PlanarBV σ) : ‖complexAffineCongr hα β σ f‖ = ‖f‖ :=
  norm_affineCongr (complexAffineEquiv hα β) σ f

@[simp, grind =] theorem coe_complexAffineCongrLIE {α : ℂ} (hα : α ≠ 0) (β : ℂ) (σ : Set ℂ)
    (f : PlanarBV σ) : complexAffineCongrLIE hα β σ f = complexAffineCongr hα β σ f := rfl

@[simp, grind =] theorem coe_complexAffineCongrLIE_symm {α : ℂ} (hα : α ≠ 0) (β : ℂ) (σ : Set ℂ)
    (g : PlanarBV ((fun z ↦ α * z + β) '' σ)) :
    (complexAffineCongrLIE hα β σ).symm g = (complexAffineCongr hα β σ).symm g := rfl

end PlanarBV

/-! ### Restriction of `BV(σ)` to subsets -/

/-- Monotonicity of the extended uniform supremum norm under restriction to `σ₁ ⊆ σ`. -/
theorem eSupNorm_restrict_le {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (f : σ → ℂ) :
    eSupNorm (fun z : σ₁ ↦ f ⟨z.1, hsub z.2⟩) ≤ eSupNorm f :=
  eSupNorm_le_iff.mpr fun z ↦ coe_nnnorm_le_eSupNorm f ⟨z.1, hsub z.2⟩

/-- Monotonicity of extended planar total variation under restriction to `σ₁ ⊆ σ`. -/
theorem ePlanarVar_restrict_le {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (f : σ → ℂ) :
    ePlanarVar (fun z : σ₁ ↦ f ⟨z.1, hsub z.2⟩) ≤ ePlanarVar f :=
  ePlanarVar_comp_le (fun z : σ₁ ↦ ⟨z.1, hsub z.2⟩) f fun S₁ ↦ by rw [List.map_map]; rfl

/-- Monotonicity of the extended `BV` norm under restriction to `σ₁ ⊆ σ`. -/
theorem eBVNorm_restrict_le {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (f : σ → ℂ) :
    eBVNorm (fun z : σ₁ ↦ f ⟨z.1, hsub z.2⟩) ≤ eBVNorm f :=
  add_le_add (eSupNorm_restrict_le hsub f) (ePlanarVar_restrict_le hsub f)

/-- Restriction of a function in `BV(σ)` to a subset `σ₁ ⊆ σ` lies in `BV(σ₁)`. -/
theorem MemPlanarBV.restrict {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) {f : σ → ℂ} (hf : MemPlanarBV f) :
    MemPlanarBV (fun z : σ₁ ↦ f ⟨z.1, hsub z.2⟩) :=
  (eBVNorm_restrict_le hsub f).trans_lt hf

namespace PlanarBV

/-- Restriction `ℂ`-algebra homomorphism `BV(σ) →ₐ[ℂ] BV(σ₁)` for `σ₁ ⊆ σ`. -/
def restrict {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) : PlanarBV σ →ₐ[ℂ] PlanarBV σ₁ where
  toFun f := ⟨fun z ↦ f ⟨z.1, hsub z.2⟩, f.memPlanarBV.restrict hsub⟩
  map_one' := by ext z; rfl
  map_mul' _ _ := by ext z; rfl
  map_zero' := by ext z; rfl
  map_add' _ _ := by ext z; rfl
  commutes' _ := by ext z; rfl

@[simp, grind =] theorem restrict_apply {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (f : PlanarBV σ) (z : σ₁) :
    restrict hsub f z = f ⟨z.1, hsub z.2⟩ := rfl
@[simp] theorem restrict_refl {σ : Set ℂ} (f : PlanarBV σ) : restrict (Subset.rfl : σ ⊆ σ) f = f :=
  rfl
@[simp] theorem restrict_trans {σ₁ σ₂ σ₃ : Set ℂ} (h₁₂ : σ₁ ⊆ σ₂) (h₂₃ : σ₂ ⊆ σ₃)
    (f : PlanarBV σ₃) : restrict h₁₂ (restrict h₂₃ f) = restrict (h₁₂.trans h₂₃) f := rfl

/-- Restriction does not increase the uniform supremum norm. -/
theorem supNorm_restrict_le {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (f : PlanarBV σ) :
    (restrict hsub f).supNorm ≤ f.supNorm :=
  ENNReal.toReal_mono f.eSupNorm_ne_top (eSupNorm_restrict_le hsub f)

/-- Restriction does not increase planar total variation. -/
theorem variation_restrict_le {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (f : PlanarBV σ) :
    (restrict hsub f).variation ≤ f.variation :=
  ENNReal.toReal_mono f.ePlanarVar_ne_top (ePlanarVar_restrict_le hsub f)

/-- Restriction is norm-nonexpansive: `‖restrict hsub f‖ ≤ ‖f‖`. -/
theorem norm_restrict_le {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (f : PlanarBV σ) :
    ‖restrict hsub f‖ ≤ ‖f‖ := by
  rw [norm_def, norm_def]
  exact add_le_add (supNorm_restrict_le hsub f) (variation_restrict_le hsub f)

/-- Continuous `ℂ`-linear restriction operator `BV(σ) →L[ℂ] BV(σ₁)` for `σ₁ ⊆ σ`. -/
def restrictCLM {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) : PlanarBV σ →L[ℂ] PlanarBV σ₁ :=
  LinearMap.mkContinuous (restrict hsub).toLinearMap 1 fun f ↦ by
    rw [one_mul]; exact norm_restrict_le hsub f

@[simp, grind =] theorem restrictCLM_apply {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (f : PlanarBV σ) :
    restrictCLM hsub f = restrict hsub f := rfl

/-- The operator norm of `restrictCLM hsub` is at most `1`. -/
theorem norm_restrictCLM_le {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) : ‖restrictCLM hsub‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end PlanarBV

/-! ### Lattice structure on `BV_ℝ(σ)` and failure of the Banach lattice property -/

/-- Pointwise modulus does not increase the extended `BV` norm. -/
theorem eBVNorm_norm_le {σ : Set ℂ} (f : σ → ℂ) :
    eBVNorm (fun z ↦ (‖f z‖ : ℂ)) ≤ eBVNorm f := by
  rw [eBVNorm_def, eBVNorm_def]
  have hsup : eSupNorm (fun z : σ ↦ (‖f z‖ : ℂ)) = eSupNorm f := by simp [eSupNorm_def]
  rw [hsup]; exact add_le_add_right (ePlanarVar_norm_le f) _

/-- If `f ∈ BV(σ)`, then `z ↦ (‖f z‖ : ℂ)` also belongs to `BV(σ)`. -/
theorem MemPlanarBV.norm {σ : Set ℂ} {f : σ → ℂ} (hf : MemPlanarBV f) :
    MemPlanarBV (fun z ↦ (‖f z‖ : ℂ)) := (eBVNorm_norm_le f).trans_lt hf

namespace PlanarBVReal

/-- Pointwise absolute value `|f| : PlanarBVReal σ` of `f : PlanarBVReal σ`. -/
def abs {σ : Set ℂ} (f : PlanarBVReal σ) : PlanarBVReal σ where
  toFun z := |f z|
  memPlanarBV' := by
    have heq : (fun z : σ ↦ ((|f z| : ℝ) : ℂ)) = ⇑f.toPlanarBV.normComp := by
      ext z; simp [Complex.norm_real]
    exact heq ▸ f.toPlanarBV.normComp.memPlanarBV

@[simp, grind =] theorem abs_apply {σ : Set ℂ} (f : PlanarBVReal σ) (z : σ) : f.abs z = |f z| := rfl
@[simp, grind =] theorem toPlanarBV_abs {σ : Set ℂ} (f : PlanarBVReal σ) :
    f.abs.toPlanarBV = f.toPlanarBV.normComp := by ext z; simp [Complex.norm_real]
@[simp, grind =] theorem supNorm_abs {σ : Set ℂ} (f : PlanarBVReal σ) :
    f.abs.supNorm = f.supNorm := by
  rw [← f.abs.supNorm_toPlanarBV, toPlanarBV_abs, PlanarBV.supNorm_normComp, f.supNorm_toPlanarBV]

/-- Pointwise absolute value in `PlanarBVReal σ` does not increase planar total variation. -/
theorem variation_abs_le {σ : Set ℂ} (f : PlanarBVReal σ) : f.abs.variation ≤ f.variation := by
  rw [← f.abs.variation_toPlanarBV, toPlanarBV_abs, ← f.variation_toPlanarBV]
  exact PlanarBV.variation_normComp_le f.toPlanarBV

/-- Pointwise absolute value in `PlanarBVReal σ` is norm-nonexpansive: `‖f.abs‖ ≤ ‖f‖`. -/
theorem norm_abs_le {σ : Set ℂ} (f : PlanarBVReal σ) : ‖f.abs‖ ≤ ‖f‖ := by
  rw [← toPlanarBV.norm_map f.abs, ← toPlanarBV.norm_map f, toPlanarBV_abs]
  exact PlanarBV.norm_normComp_le f.toPlanarBV

private lemma max_eq_half_add_abs_sub (a b : ℝ) : max a b = (2 : ℝ)⁻¹ * (a + b + |a - b|) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma min_eq_half_sub_abs_sub (a b : ℝ) : min a b = (2 : ℝ)⁻¹ * (a + b - |a - b|) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Pointwise lattice structure on `PlanarBVReal σ` with `(f ⊔ g) z = max (f z) (g z)` and
`(f ⊓ g) z = min (f z) (g z)`. -/
instance instLattice {σ : Set ℂ} : Lattice (PlanarBVReal σ) where
  le f g := ∀ z : σ, f z ≤ g z
  le_refl f z := le_rfl
  le_trans _ _ _ hfg hgh z := (hfg z).trans (hgh z)
  le_antisymm _ _ hfg hgf := ext fun z ↦ le_antisymm (hfg z) (hgf z)
  sup f g :=
    { toFun := fun z ↦ max (f z) (g z)
      memPlanarBV' := by
        let h : PlanarBVReal σ := (2 : ℝ)⁻¹ • (f + g + (f - g).abs)
        have heq : (fun z : σ ↦ ((max (f z) (g z) : ℝ) : ℂ)) = ⇑h.toPlanarBV := by
          ext z; simp only [toPlanarBV_apply, h, smul_apply, add_apply, abs_apply, sub_apply,
            max_eq_half_add_abs_sub]
        exact heq ▸ h.toPlanarBV.memPlanarBV }
  le_sup_left f g z := le_max_left (f z) (g z)
  le_sup_right f g z := le_max_right (f z) (g z)
  sup_le _ _ _ hfh hgh z := max_le (hfh z) (hgh z)
  inf f g :=
    { toFun := fun z ↦ min (f z) (g z)
      memPlanarBV' := by
        let h : PlanarBVReal σ := (2 : ℝ)⁻¹ • (f + g - (f - g).abs)
        have heq : (fun z : σ ↦ ((min (f z) (g z) : ℝ) : ℂ)) = ⇑h.toPlanarBV := by
          ext z; simp only [toPlanarBV_apply, h, smul_apply, sub_apply, add_apply, abs_apply,
            min_eq_half_sub_abs_sub]
        exact heq ▸ h.toPlanarBV.memPlanarBV }
  inf_le_left f g z := min_le_left (f z) (g z)
  inf_le_right f g z := min_le_right (f z) (g z)
  le_inf _ _ _ hhf hhg z := le_min (hhf z) (hhg z)

theorem le_def {σ : Set ℂ} {f g : PlanarBVReal σ} : f ≤ g ↔ ∀ z : σ, f z ≤ g z := Iff.rfl
@[simp, grind =] theorem sup_apply {σ : Set ℂ} (f g : PlanarBVReal σ) (z : σ) :
    (f ⊔ g) z = max (f z) (g z) := rfl
@[simp, grind =] theorem inf_apply {σ : Set ℂ} (f g : PlanarBVReal σ) (z : σ) :
    (f ⊓ g) z = min (f z) (g z) := rfl

/-- Algebraic formula `f ⊔ g = 2⁻¹ • (f + g + |f - g|)` in `PlanarBVReal σ`. -/
theorem sup_eq_half_smul {σ : Set ℂ} (f g : PlanarBVReal σ) :
    f ⊔ g = (2 : ℝ)⁻¹ • (f + g + (f - g).abs) := by
  ext z
  simp only [sup_apply, smul_apply, add_apply, abs_apply, sub_apply, max_eq_half_add_abs_sub]

/-- Algebraic formula `f ⊓ g = 2⁻¹ • (f + g - |f - g|)` in `PlanarBVReal σ`. -/
theorem inf_eq_half_smul {σ : Set ℂ} (f g : PlanarBVReal σ) :
    f ⊓ g = (2 : ℝ)⁻¹ • (f + g - (f - g).abs) := by
  ext z
  simp only [inf_apply, smul_apply, sub_apply, add_apply, abs_apply, min_eq_half_sub_abs_sub]

/-- Subadditive `BV` norm estimate `‖f ⊔ g‖ ≤ ‖f‖ + ‖g‖` on `PlanarBVReal σ`. -/
theorem norm_sup_le {σ : Set ℂ} (f g : PlanarBVReal σ) : ‖f ⊔ g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [sup_eq_half_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith [norm_add_le (f + g) (f - g).abs, norm_add_le f g,
    (norm_abs_le (f - g)).trans (norm_sub_le f g)]

/-- Subadditive `BV` norm estimate `‖f ⊓ g‖ ≤ ‖f‖ + ‖g‖` on `PlanarBVReal σ`. -/
theorem norm_inf_le {σ : Set ℂ} (f g : PlanarBVReal σ) : ‖f ⊓ g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [inf_eq_half_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith [norm_sub_le (f + g) (f - g).abs, norm_add_le f g,
    (norm_abs_le (f - g)).trans (norm_sub_le f g)]

private lemma variation_smul_real {σ : Set ℂ} (r : ℝ) (f : PlanarBVReal σ) :
    (r • f).variation = |r| * f.variation := by
  rw [← (r • f).variation_toPlanarBV, map_smul]
  change ((r : ℂ) • f.toPlanarBV).variation = |r| * f.variation
  rw [PlanarBV.variation_smul, Complex.norm_real, Real.norm_eq_abs, f.variation_toPlanarBV]

private lemma variation_add_le_real {σ : Set ℂ} (f g : PlanarBVReal σ) :
    (f + g).variation ≤ f.variation + g.variation := by
  rw [← (f + g).variation_toPlanarBV, map_add, ← f.variation_toPlanarBV, ← g.variation_toPlanarBV]
  exact PlanarBV.variation_add_le f.toPlanarBV g.toPlanarBV

private lemma variation_neg_real {σ : Set ℂ} (f : PlanarBVReal σ) :
    (-f).variation = f.variation := by
  rw [← (-f).variation_toPlanarBV, map_neg, PlanarBV.variation_neg, f.variation_toPlanarBV]

private lemma variation_sub_le_real {σ : Set ℂ} (f g : PlanarBVReal σ) :
    (f - g).variation ≤ f.variation + g.variation := by
  simpa [sub_eq_add_neg, variation_neg_real] using variation_add_le_real f (-g)

/-- Subadditive planar variation estimate `(f ⊔ g).variation ≤ f.variation + g.variation` on
`PlanarBVReal σ`. -/
theorem variation_sup_le {σ : Set ℂ} (f g : PlanarBVReal σ) :
    (f ⊔ g).variation ≤ f.variation + g.variation := by
  rw [sup_eq_half_smul, variation_smul_real, abs_of_nonneg (by positivity)]
  linarith [variation_add_le_real (f + g) (f - g).abs, variation_add_le_real f g,
    (variation_abs_le (f - g)).trans (variation_sub_le_real f g)]

/-- Subadditive planar variation estimate `(f ⊓ g).variation ≤ f.variation + g.variation` on
`PlanarBVReal σ`. -/
theorem variation_inf_le {σ : Set ℂ} (f g : PlanarBVReal σ) :
    (f ⊓ g).variation ≤ f.variation + g.variation := by
  rw [inf_eq_half_smul, variation_smul_real, abs_of_nonneg (by positivity)]
  linarith [variation_sub_le_real (f + g) (f - g).abs, variation_add_le_real f g,
    (variation_abs_le (f - g)).trans (variation_sub_le_real f g)]

/-- Real-valued singleton characteristic function `χ_{z₀} : PlanarBVReal σ`, equal to `1` at `z₀`
and `0` elsewhere on `σ`. -/
def charSingleton {σ : Set ℂ} (z₀ : σ) : PlanarBVReal σ := (PlanarBV.charSingleton z₀).reBV

@[simp, grind =] theorem toPlanarBV_charSingleton {σ : Set ℂ} (z₀ : σ) :
    (charSingleton z₀).toPlanarBV = PlanarBV.charSingleton z₀ := by
  ext z; by_cases hz : z = z₀ <;> simp [charSingleton, hz]

@[simp, grind =] theorem charSingleton_apply_self {σ : Set ℂ} (z₀ : σ) :
    charSingleton z₀ z₀ = 1 := by simp [charSingleton]

@[simp] theorem charSingleton_apply_of_ne {σ : Set ℂ} {z₀ z : σ} (hz : z ≠ z₀) :
    charSingleton z₀ z = 0 := by simp [charSingleton, hz]

@[simp, grind =] theorem supNorm_charSingleton {σ : Set ℂ} (z₀ : σ) :
    (charSingleton z₀).supNorm = 1 := by
  rw [← (charSingleton z₀).supNorm_toPlanarBV, toPlanarBV_charSingleton,
    PlanarBV.supNorm_charSingleton]

/-- Every real-valued singleton indicator in `PlanarBVReal σ` has planar variation at most `2`. -/
theorem variation_charSingleton_le {σ : Set ℂ} (z₀ : σ) :
    (charSingleton z₀).variation ≤ 2 := by
  rw [← (charSingleton z₀).variation_toPlanarBV, toPlanarBV_charSingleton]
  exact PlanarBV.variation_charSingleton_le z₀

/-- Every real-valued singleton indicator in `PlanarBVReal σ` has `BV` norm at most `3`. -/
theorem norm_charSingleton_le {σ : Set ℂ} (z₀ : σ) : ‖charSingleton z₀‖ ≤ 3 := by
  rw [← toPlanarBV.norm_map (charSingleton z₀), toPlanarBV_charSingleton]
  exact PlanarBV.norm_charSingleton_le z₀

private lemma vf_zero_half_one : vf [(0 : ℂ), (2⁻¹ : ℂ), (1 : ℂ)] = 1 := by
  classical
  set S : List ℂ := [(0 : ℂ), (2⁻¹ : ℂ), (1 : ℂ)]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (one_le_vf_of_ne_nil (by simp [S]))
  rintro _ ⟨ℓ, rfl⟩
  rw [vfLine_eq_card_filter (by simp [S]) ℓ]
  by_contra! hgt
  let cross : Finset (Fin (S.length - 1)) :=
    Finset.univ.filter fun j : Fin (S.length - 1) ↦ IsCrossingSegment S ℓ j.val
  have hcard_le : cross.card ≤ 2 := (Finset.card_le_univ _).trans_eq (by simp [S])
  have hcard_eq : cross.card = 2 := by change _ < cross.card at hgt; omega
  have huniv : cross = Finset.univ := Finset.eq_univ_of_card _ (by simpa [S] using hcard_eq)
  have hc0 : IsCrossingSegment S ℓ 0 := by
    have h0 : (⟨0, by simp [S]⟩ : Fin (S.length - 1)) ∈ Finset.univ := Finset.mem_univ _
    rw [← huniv, Finset.mem_filter] at h0; exact h0.2
  have hc1 : IsCrossingSegment S ℓ 1 := by
    have h1 : (⟨1, by simp [S]⟩ : Fin (S.length - 1)) ∈ Finset.univ := Finset.mem_univ _
    rw [← huniv, Finset.mem_filter] at h1; exact h1.2
  obtain ⟨u, _, c, hmem, hopp⟩ := ℓ.exists_unit_normal
  set a : ℝ := inner ℝ u 1
  have hi0 : inner ℝ u S[0] = 0 := by simp [S]
  have hi1 : inner ℝ u S[1] = a / 2 := by simp [S, a, Complex.inner]; ring
  have hi2 : inner ℝ u S[2] = a := by simp [S, a]
  obtain ⟨_, hc0⟩ := (isCrossingSegment_iff S ℓ 0).mp hc0
  obtain ⟨_, hc1⟩ := (isCrossingSegment_iff S ℓ 1).mp hc1
  simp only [hopp, hmem, hi0, hi1, hi2] at hc0 hc1
  have hsq : 0 ≤ (a / 2 - c) ^ 2 := sq_nonneg (a / 2 - c)
  rcases hc1 with h1_opp | ⟨h10, _⟩ | ⟨h1_not, h2_on⟩
  · rcases hc0 with h0_opp | ⟨_, h0_on⟩ | ⟨_, h1_on⟩
    · nlinarith
    · rw [← h0_on] at h1_opp hsq; nlinarith
    · rw [h1_on] at h1_opp; linarith
  · omega
  · rcases hc0 with h0_opp | ⟨_, h0_on⟩ | ⟨_, h1_on⟩
    · rw [h2_on] at h0_opp hsq; nlinarith
    · exact h1_not (by linarith)
    · exact h1_not h1_on

/-- Explicit counterexample on `[0, 1] ⊆ ℂ` to Banach-lattice norm monotonicity in `BV_ℝ([0, 1])`:
for `f = 3` and `g = 2 - χ_{1/2}`, one has `1 ≤ g < f` pointwise while `‖f‖ = 3 < 4 = ‖g‖`. -/
theorem norm_const_three_lt_two_sub_charSingleton :
    let σ : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
    let zHalf : σ := ⟨(2⁻¹ : ℂ), ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
    let f : PlanarBVReal σ := const 3
    let g : PlanarBVReal σ := const 2 - charSingleton zHalf
    (∀ z : σ, 1 ≤ g z ∧ g z < f z) ∧ ‖f‖ = 3 ∧ ‖g‖ = 4 ∧ ‖f‖ < ‖g‖ := by
  intro σ zHalf f g
  let z₀ : σ := ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero⟩⟩
  let z₁ : σ := ⟨1, ⟨1, ⟨zero_le_one, le_rfl⟩, Complex.ofReal_one⟩⟩
  have hne : Nonempty σ := ⟨z₀⟩
  have hz₀_ne : z₀ ≠ zHalf := fun h ↦ by
    have hval := congrArg Subtype.val h; norm_num [z₀, zHalf] at hval
  have hz₁_ne : z₁ ≠ zHalf := fun h ↦ by
    have hval := congrArg Subtype.val h; norm_num [z₁, zHalf] at hval
  have hpt : ∀ z : σ, 1 ≤ g z ∧ g z < f z := fun z ↦ by
    by_cases hz : z = zHalf
    · subst hz; simp [f, g]; norm_num
    · simp [f, g, hz]; norm_num
  have hf_norm : ‖f‖ = 3 := by
    rw [show f = (3 : ℝ) • (1 : PlanarBVReal σ) by ext z; simp [f], norm_smul, norm_one]; norm_num
  have hg_toBV : g.toPlanarBV = PlanarBV.const 2 - PlanarBV.charSingleton zHalf := by
    ext z; simp [g]
  have hg_sup : g.supNorm = 2 := by
    rw [← g.supNorm_toPlanarBV]
    refine le_antisymm ((PlanarBV.supNorm_le_iff (by norm_num)).mpr fun z ↦ ?_)
      (by simpa [g, hz₀_ne] using g.toPlanarBV.norm_apply_le_supNorm z₀)
    rw [hg_toBV]; by_cases hz : z = zHalf
    · subst hz; norm_num [PlanarBV.sub_apply]
    · simp [hz]
  have hg_var : g.variation = 2 := by
    rw [← g.variation_toPlanarBV]
    apply le_antisymm
    · rw [hg_toBV, sub_eq_add_neg]
      exact (PlanarBV.variation_add_le _ _).trans
        (by simpa using PlanarBV.variation_charSingleton_le zHalf)
    · let S : List σ := [z₀, zHalf, z₁]
      have hle := g.toPlanarBV.cvar_div_vf_le_variation (S := S) (by simp [S])
      have hmap : S.map Subtype.val = [(0 : ℂ), (2⁻¹ : ℂ), (1 : ℂ)] := rfl
      have hcvar : cvar g.toPlanarBV S = 2 := by
        rw [show S = [z₀, zHalf, z₁] from rfl, cvar_cons_cons, cvar_pair]
        simp [g, hz₀_ne, hz₁_ne]; norm_num
      rwa [hmap, vf_zero_half_one, hcvar, Nat.cast_one, div_one] at hle
  have hg_norm : ‖g‖ = 4 := by rw [norm_def, hg_sup, hg_var]; norm_num
  exact ⟨hpt, hf_norm, hg_norm, by linarith⟩

/-- `PlanarBVReal` on the unit interval `[0, 1] ⊆ ℂ` fails Banach-lattice norm monotonicity: there
exist `f, g` with `1 ≤ g < f` pointwise and `‖f‖ = 3 < 4 = ‖g‖`. -/
theorem exists_lt_and_norm_lt_unitInterval :
    ∃ f g : PlanarBVReal (Complex.ofReal '' Set.Icc (0 : ℝ) 1),
      (∀ z, 1 ≤ g z ∧ g z < f z) ∧ ‖f‖ = 3 ∧ ‖g‖ = 4 ∧ ‖f‖ < ‖g‖ :=
  ⟨_, _, norm_const_three_lt_two_sub_charSingleton⟩

end PlanarBVReal

end

end Papers.arxiv_2206_00986
