module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Simeon Ball, "On additive
   MDS codes with linear projections", arXiv:2209.09767, https://arxiv.org/abs/2209.09767, DOI:
   https://doi.org/10.1016/j.ffa.2023.102255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09767.CodesAndProjSystems
public import Papers.arxiv_2209_09767.StandardFormAndKLarge
public import Papers.arxiv_2209_09767.CaseK3
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Main Classification Theorem for `k = 3`, Result 4.6 Recovery, and Witnesses

Formalization of the remaining `k = 3` results of Sam Adriaensen and Simeon Ball,
*"On additive MDS codes with linear projections"* (`arXiv:2209.09767`), under standard Lean
axioms only:
1. **Lemma 5.10 (`LmProp`)**: `lmProp` (reducing `k = 3`, `n ≥ 3 + m` with 3 linear projections to
   monomial endomorphisms for `HasPropM m`).
2. **Theorem 1.1 / Theorem 5.15 (`ThmMainK=3`)**: `thmMainK3_h2`, `thmMainK3_h3`, and `thmMainK3`.
3. **Observation (`main.tex:570`)**: `resGamboaCodes_of_thmMainK3` (recovering Result 4.6).
4. **Non-degenerate witnesses**: `exists_nonvacuous_thmMainK3_h2` (`GF(9)/GF(3)`, `n = 10`) and
   `exists_nonvacuous_thmMainK3_h3` (`GF(8)/GF(2)`, `n = 9`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09767

/-! ### 1. Lemma 5.10 (`LmProp`) -/

section Lemma510

private theorem isEquivalentToLinear_top {F E ι : Type*} [Field F] [Field E] [Algebra F E] :
    IsEquivalentToLinear (⊤ : Submodule F (ι → E)) := by
  rw [isEquivalentToLinear_iff]
  refine ⟨⊤, ?_⟩
  rw [show ((⊤ : TauCeti.LinearCode E ι).restrictScalars F) = ⊤ from rfl]
  exact IsFqEquivalent.refl ⊤

private theorem isEquivalentToLinear_of_card_eq_three {F E ι : Type*}
    [Field F] [Field E] [Finite E] [Algebra F E] [Fintype ι] [DecidableEq E]
    {C : Submodule F (ι → E)} (hMDS : IsAdditiveMDS C 3) (hcard : Fintype.card ι = 3) :
    IsEquivalentToLinear C := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  have htop : C = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [(isAdditiveMDS_iff.mp hMDS).1, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, hcard]
  exact htop ▸ isEquivalentToLinear_top

private def insertZeroAt {E : Type*} [Zero E] (p : Fin 3) (u : Fin 2 → E) (j : Fin 3) : E :=
  if h : j = p then 0
  else u ⟨if j.1 < p.1 then j.1 else j.1 - 1, by
    have : j.1 ≠ p.1 := fun h1 ↦ h (Fin.ext h1); have := j.2; have := p.2; split_ifs <;> omega⟩

private theorem insertZeroAt_add {E : Type*} [AddCommMonoid E] (p : Fin 3) (u v : Fin 2 → E) :
    insertZeroAt p (u + v) = insertZeroAt p u + insertZeroAt p v := by
  ext j; by_cases h : j = p <;> simp [insertZeroAt, h]

private theorem insertZeroAt_smul {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : Fin 3) (c : F) (u : Fin 2 → E) :
    insertZeroAt p (c • u) = c • insertZeroAt p u := by
  ext j; by_cases h : j = p <;> simp [insertZeroAt, h]

private theorem insertZeroAt_apply_self {E : Type*} [Zero E] (p : Fin 3) (u : Fin 2 → E) :
    insertZeroAt p u p = 0 := by simp [insertZeroAt]

private theorem insertZeroAt_apply_succAbove {E : Type*} [Zero E]
    (p : Fin 3) (u : Fin 2 → E) (t : Fin 2) : insertZeroAt p u (p.succAbove t) = u t := by
  fin_cases p <;> fin_cases t <;> rfl

private theorem insertZeroAt_eq_of_eq_zero {E : Type*} [Zero E] (p : Fin 3) {x : Fin 3 → E}
    (hx : x p = 0) : insertZeroAt p (fun t ↦ x (p.succAbove t)) = x := by
  ext j; fin_cases p <;> dsimp at hx <;> fin_cases j <;> simp [insertZeroAt, Fin.succAbove, hx]

private theorem insertZeroAt_single {E : Type*} [Zero E] (p : Fin 3) (t : Fin 2) (x : E) :
    insertZeroAt p (Pi.single t x) = Pi.single (p.succAbove t) x := by
  classical
  ext j; fin_cases p <;> fin_cases t <;> fin_cases j <;> simp [insertZeroAt, Fin.succAbove]

private def projStd3Map {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ} (_hn : 4 ≤ n)
    (f : (Fin 3 → E) →ₗ[F] (Fin (n - 3) → E)) (p : Fin 3) :
    (Fin 2 → E) →ₗ[F] (Fin ((n - 1) - 2) → E) where
  toFun u r := f (insertZeroAt p u) ⟨r.1, by omega⟩
  map_add' u v := funext fun r ↦ by simp only [insertZeroAt_add, map_add, Pi.add_apply]
  map_smul' c u := funext fun r ↦ by
    simp only [insertZeroAt_smul, map_smul, Pi.smul_apply, RingHom.id_apply]

private def proj3CoordEquiv {n : ℕ} (hn : 4 ≤ n) (p : Fin 3) :
    Fin (n - 1) ≃ {i : Fin n // i ≠ ⟨p.1, by omega⟩} where
  toFun i := ⟨⟨if i.1 < p.1 then i.1 else i.1 + 1, by have := i.2; split_ifs <;> omega⟩,
    fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; split_ifs at hv <;> omega⟩
  invFun j := ⟨if j.1.1 < p.1 then j.1.1 else j.1.1 - 1, by
    have hne : j.1.1 ≠ p.1 := fun h ↦ j.2 (Fin.ext h)
    have := j.1.2; have := p.2; split_ifs <;> omega⟩
  left_inv i := Fin.ext (by dsimp; split_ifs <;> omega)
  right_inv j := Subtype.ext (Fin.ext (by
    have hne : j.1.1 ≠ p.1 := fun h ↦ j.2 (Fin.ext h)
    have := j.1.2; have := p.2; dsimp; split_ifs <;> omega))

private theorem proj3CoordEquiv_lt {n : ℕ} (hn : 4 ≤ n) (p : Fin 3)
    (i : Fin (n - 1)) (hi : i.1 < 2) :
    (proj3CoordEquiv hn p i).1 = ⟨(p.succAbove ⟨i.1, hi⟩).1,
      Nat.lt_of_lt_of_le (p.succAbove ⟨i.1, hi⟩).isLt (by omega)⟩ := by
  apply Fin.ext
  have hlt : (⟨i.1, hi⟩ : Fin 2).castSucc < p ↔ i.1 < p.1 := Iff.rfl
  by_cases h : i.1 < p.1
  · simp [proj3CoordEquiv, Fin.succAbove_of_castSucc_lt p ⟨i.1, hi⟩ (hlt.mpr h), h]
  · simp [proj3CoordEquiv, Fin.succAbove_of_le_castSucc p ⟨i.1, hi⟩ (not_lt.mp (hlt.not.mpr h)), h]

private theorem proj3CoordEquiv_ge {n : ℕ} (hn : 4 ≤ n) (p : Fin 3)
    (i : Fin (n - 1)) (_hi : ¬ i.1 < 2) :
    (proj3CoordEquiv hn p i).1 = ⟨i.1 + 1, by have := i.2; omega⟩ := by
  have := p.2; simp [proj3CoordEquiv, show ¬ i.1 < p.1 by omega]

private theorem isFqEquivalent_codeProj_standardFormCode_fin3
    {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ} (hn : 4 ≤ n)
    (f : (Fin 3 → E) →ₗ[F] (Fin (n - 3) → E)) (p : Fin 3) :
    IsFqEquivalent (codeProj (standardFormCode f) ⟨p.1, by omega⟩)
      (standardFormCode (projStd3Map hn f p)) := by
  have hgraph : ∀ (u : Fin 2 → E) (i : Fin (n - 1)),
      standardFormGraphMap f (insertZeroAt p u) (proj3CoordEquiv hn p i).1 =
        standardFormGraphMap (projStd3Map hn f p) u i := fun u i ↦ by
    by_cases hi : i.1 < 2
    · rw [proj3CoordEquiv_lt hn p i hi,
        standardFormGraphMap_apply_lt f _ _ (p.succAbove ⟨i.1, hi⟩).isLt,
        standardFormGraphMap_apply_lt (projStd3Map hn f p) u i hi]
      exact insertZeroAt_apply_succAbove p u ⟨i.1, hi⟩
    · rw [proj3CoordEquiv_ge hn p i hi, standardFormGraphMap_apply_ge f _ _ (by dsimp; omega),
        standardFormGraphMap_apply_ge (projStd3Map hn f p) u i hi]
      exact congrArg (f (insertZeroAt p u)) (Fin.ext (by dsimp; omega))
  rw [isFqEquivalent_iff]
  refine ⟨proj3CoordEquiv hn p, fun _ ↦ LinearEquiv.refl F E, ?_⟩
  ext z; simp only [Submodule.mem_map, mem_codeProj, mem_standardFormCode]
  constructor
  · rintro ⟨w, ⟨_, ⟨x, rfl⟩, hxp, hwx⟩, rfl⟩
    have hx0 : x p = 0 := by simpa [standardFormGraphMap_apply_lt] using hxp
    refine ⟨fun t ↦ x (p.succAbove t), funext fun i ↦ ?_⟩
    simp only [LinearEquiv.coe_coe, coordMap_apply, LinearEquiv.refl_apply, ← hwx]
    rw [← hgraph, insertZeroAt_eq_of_eq_zero p hx0]
  · rintro ⟨u, rfl⟩
    refine ⟨fun j ↦ standardFormGraphMap f (insertZeroAt p u) j.1,
      ⟨standardFormGraphMap f (insertZeroAt p u), ⟨insertZeroAt p u, rfl⟩, ?_, fun _ ↦ rfl⟩,
      funext fun i ↦ by simpa [coordMap_apply] using hgraph u i⟩
    rw [standardFormGraphMap_apply_lt f _ _ p.2, insertZeroAt_apply_self]

private theorem isStandardFormMap_projStd3Map
    {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ} (hn : 4 ≤ n)
    {f : (Fin 3 → E) →ₗ[F] (Fin (n - 3) → E)}
    (hf : IsStandardFormMap (by omega : 1 ≤ 3) (by omega : 3 + 1 ≤ n) f)
    {p : Fin 3} (hp : p ≠ 0) :
    IsStandardFormMap (by omega : 1 ≤ 2) (by omega : 2 + 1 ≤ n - 1) (projStd3Map hn f p) := by
  rw [isStandardFormMap_iff] at hf ⊢
  refine ⟨fun u ↦ ?_, fun r x ↦ ?_⟩
  · change f (insertZeroAt p u) ⟨0, by omega⟩ = ∑ t : Fin 2, u t
    rw [hf.1, Fin.sum_univ_three, Fin.sum_univ_two]
    fin_cases p <;> [exact absurd rfl hp; simp [insertZeroAt]; simp [insertZeroAt]]
  · change f (insertZeroAt p (Pi.single ⟨0, _⟩ x)) ⟨r.1, by omega⟩ = x
    rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, insertZeroAt_single,
      show p.succAbove 0 = 0 from by fin_cases p <;> [exact absurd rfl hp; rfl; rfl]]
    exact hf.2 ⟨r.1, by omega⟩ x

private def mulLeftLinearEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    (c : E) (hc : c ≠ 0) : E ≃ₗ[F] E where
  toFun := (c * ·); invFun := (c⁻¹ * ·)
  left_inv := inv_mul_cancel_left₀ hc; right_inv := mul_inv_cancel_left₀ hc
  map_add' := mul_add c; map_smul' _ _ := by simp [Algebra.smul_def, mul_left_comm]

private theorem eq_zero_of_three_zeros {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n : ℕ} {C : Submodule F (Fin n → E)}
    (hMDS : IsAdditiveMDS C 3) {w : Fin n → E} (hw : w ∈ C)
    {i₀ i₁ i₂ : Fin n} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hw0 : w i₀ = 0) (hw1 : w i₁ = 0) (hw2 : w i₂ = 0) : w = 0 := by
  by_contra hne
  have hge := (isAdditiveMDS_iff.mp hMDS).2 ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hw hne
  rw [Fintype.card_fin] at hge
  have hsub : Finset.univ.filter (fun i : Fin n ↦ w i ≠ 0) ⊆
      ({i₀, i₁, i₂} : Finset (Fin n))ᶜ := fun i hi ↦ by
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    have hwi := (Finset.mem_filter.mp hi).2
    exact ⟨fun h ↦ hwi (h ▸ hw0), fun h ↦ hwi (h ▸ hw1), fun h ↦ hwi (h ▸ hw2)⟩
  have hle : hammingNorm w ≤ ({i₀, i₁, i₂} : Finset (Fin n))ᶜ.card := Finset.card_le_card hsub
  rw [Finset.card_compl, Fintype.card_fin,
    Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12] at hle; omega

private theorem exists_fin_coordEquiv_of_card_three {ι : Type*} [Fintype ι]
    {S : Finset ι} (hS : S.card = 3) {n : ℕ} (hn : Fintype.card ι = n) (hn4 : 4 ≤ n) :
    ∃ σ : Fin n ≃ ι,
      σ ⟨0, by omega⟩ ∈ S ∧ σ ⟨1, by omega⟩ ∈ S ∧ σ ⟨2, by omega⟩ ∈ S := by
  classical
  let eS : Fin 3 ≃ ↥(S : Set ι) := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  have hcard_c : Fintype.card ↥((S : Set ι)ᶜ) = n - 3 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_iff _ _),
      Fintype.card_subtype_compl,
      show Fintype.card {x // x ∈ (S : Set ι)} = S.card from Fintype.card_coe S, hS, hn]
  let eSum : Fin 3 ⊕ Fin (n - 3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let σ : Fin n ≃ ι := eSum.symm.trans ((Equiv.sumCongr eS
    (Fintype.equivFinOfCardEq hcard_c).symm).trans (Equiv.Set.sumCompl (S : Set ι)))
  have hmem : ∀ j : Fin 3, σ ⟨j.1, by omega⟩ ∈ S := fun j ↦ by
    rw [show (⟨j.1, by omega⟩ : Fin n) = eSum (Sum.inl j) from Fin.ext rfl]
    dsimp only [σ]; rw [Equiv.trans_apply, Equiv.symm_apply_apply]; exact (eS j).2
  exact ⟨σ, hmem 0, hmem 1, hmem 2⟩

private theorem map_coordMap_refl_standardFormCode {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n k : ℕ} {fA fB : (Fin k → E) →ₗ[F] (Fin (n - k) → E)}
    (ψ : Fin n → (E ≃ₗ[F] E)) (e : (Fin k → E) ≃ (Fin k → E))
    (h : ∀ x i, ψ i (standardFormGraphMap fA x i) = standardFormGraphMap fB (e x) i) :
    (standardFormCode fA).map (coordMap (Equiv.refl (Fin n)) ψ).toLinearMap =
      standardFormCode fB := by
  ext z; simp only [Submodule.mem_map, mem_standardFormCode]
  refine ⟨fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨e x, funext fun i ↦ ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨_, ⟨e.symm y, rfl⟩, funext fun i ↦ ?_⟩⟩
  · rw [← hx, LinearEquiv.coe_coe, coordMap_apply, Equiv.refl_apply, h]
  · rw [← hy, LinearEquiv.coe_coe, coordMap_apply, Equiv.refl_apply, h, e.apply_symm_apply]

private theorem isEquivalentToLinear_of_exists_propM_step
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E] [DecidableEq E]
    {m n : ℕ} (hn4 : 4 ≤ n) (hmn : m ≤ n - 3)
    (hm : ∀ f g : E ≃ₗ[F] E, HasPropM m f g →
      IsMonomialEndo (F := F) f.toLinearMap ∧ IsMonomialEndo (F := F) g.toLinearMap)
    {f₀ : (Fin 3 → E) →ₗ[F] (Fin (n - 3) → E)}
    (hf₀_std : IsStandardFormMap (by omega : 1 ≤ 3) (by omega : 3 + 1 ≤ n) f₀)
    (hf₀_MDS : IsAdditiveMDS (standardFormCode f₀) 3)
    (hf₀_bij : ∀ r j, Function.Bijective (componentMap f₀ r j))
    (h0 : IsEquivalentToLinear (codeProj (standardFormCode f₀) ⟨0, by omega⟩))
    (h1 : IsEquivalentToLinear (codeProj (standardFormCode f₀) ⟨1, by omega⟩))
    (h2 : IsEquivalentToLinear (codeProj (standardFormCode f₀) ⟨2, by omega⟩)) :
    IsEquivalentToLinear (standardFormCode f₀) := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨g₁, a', ha'⟩ := (lmEqLin (by omega : 1 ≤ 2) (by omega : 2 + 1 ≤ n - 1)
    (projStd3Map hn4 f₀ 2) (isStandardFormMap_projStd3Map hn4 hf₀_std (by decide))).mp
    ((isEquivalentToLinear_iff_of_isFqEquivalent
      (isFqEquivalent_codeProj_standardFormCode_fin3 hn4 f₀ 2)).mp h2)
  obtain ⟨g₂, b', hb'⟩ := (lmEqLin (by omega : 1 ≤ 2) (by omega : 2 + 1 ≤ n - 1)
    (projStd3Map hn4 f₀ 1) (isStandardFormMap_projStd3Map hn4 hf₀_std (by decide))).mp
    ((isEquivalentToLinear_iff_of_isFqEquivalent
      (isFqEquivalent_codeProj_standardFormCode_fin3 hn4 f₀ 1)).mp h1)
  let a : Fin (n - 3) → E := fun r ↦ a' ⟨r.1, by omega⟩ 1
  let b : Fin (n - 3) → E := fun r ↦ b' ⟨r.1, by omega⟩ 1
  have ha_comp : ∀ r (y : E), componentMap f₀ r 1 y = g₁ (a r * g₁.symm y) := fun r y ↦ by
    have h := ha' ⟨r.1, by omega⟩ 1 y
    simp only [componentMap_apply, projStd3Map, LinearMap.coe_mk, AddHom.coe_mk,
      insertZeroAt_single, show (2 : Fin 3).succAbove 1 = 1 from rfl] at h
    exact h
  have hb_comp : ∀ r (z : E), componentMap f₀ r 2 z = g₂ (b r * g₂.symm z) := fun r z ↦ by
    have h := hb' ⟨r.1, by omega⟩ 1 z
    simp only [componentMap_apply, projStd3Map, LinearMap.coe_mk, AddHom.coe_mk,
      insertZeroAt_single, show (1 : Fin 3).succAbove 1 = 2 from rfl] at h
    exact h
  have hcomp_ne : ∀ {r} {j : Fin 3} {g' : E ≃ₗ[F] E} {v : E},
      (∀ y, componentMap f₀ r j y = g' (v * g'.symm y)) → v ≠ 0 := fun {r j g' v} hv hv0 ↦ by
    have h1' : componentMap f₀ r j (g' 1) = componentMap f₀ r j 0 := by
      rw [hv, hv0, zero_mul, map_zero, map_zero]
    exact one_ne_zero (g'.injective (by simpa using (hf₀_bij r j).1 h1'))
  have ha_ne : ∀ r, a r ≠ 0 := fun r ↦ hcomp_ne (ha_comp r)
  have hb_ne : ∀ r, b r ≠ 0 := fun r ↦ hcomp_ne (hb_comp r)
  have hcomp_one : ∀ {j : Fin 3} {g' : E ≃ₗ[F] E} {v : E},
      (∀ y, componentMap f₀ ⟨0, by omega⟩ j y = g' (v * g'.symm y)) → v = 1 := fun {j g' v} hv ↦ by
    have hstd := (isStandardFormMap_iff _ _).mp hf₀_std |>.1 (Pi.single j (g' 1))
    rw [Finset.sum_pi_single'] at hstd; simp only [Finset.mem_univ, ↓reduceIte] at hstd
    have hcmp := hv (g' 1); change f₀ (Pi.single j (g' 1)) ⟨0, by omega⟩ = _ at hcmp
    rw [hstd, g'.symm_apply_apply, mul_one] at hcmp; exact (g'.injective hcmp).symm
  have ha0 : a ⟨0, by omega⟩ = 1 := hcomp_one (ha_comp _)
  have hb0 : b ⟨0, by omega⟩ = 1 := hcomp_one (hb_comp _)
  let g : E ≃ₗ[F] E := g₂.trans g₁.symm
  let f₁ : (Fin 3 → E) →ₗ[F] (Fin (n - 3) → E) :=
    (LinearEquiv.piCongrRight fun _ ↦ g₁.symm).toLinearMap.comp
      (f₀.comp (LinearEquiv.piCongrRight fun _ ↦ g₁).toLinearMap)
  have hf₁_map : (standardFormCode f₀).map
      (coordMap (Equiv.refl (Fin n)) (fun _ ↦ g₁.symm)).toLinearMap = standardFormCode f₁ := by
    refine map_coordMap_refl_standardFormCode (fun _ ↦ g₁.symm)
      (LinearEquiv.piCongrRight fun _ ↦ g₁.symm).toEquiv fun x i ↦ ?_
    by_cases hi : i.1 < 3
    · simp [standardFormGraphMap_apply_lt, hi]
    · rw [standardFormGraphMap_apply_ge f₀ x i hi, standardFormGraphMap_apply_ge f₁ _ i hi]
      exact congrArg (fun u ↦ g₁.symm (f₀ u ⟨i.1 - 3, by omega⟩))
        (funext fun j ↦ (g₁.apply_symm_apply (x j)).symm)
  have hfq_f₀_f₁ : IsFqEquivalent (standardFormCode f₀) (standardFormCode f₁) :=
    isFqEquivalent_iff.mpr ⟨Equiv.refl (Fin n), fun _ ↦ g₁.symm, hf₁_map⟩
  have hf₁_MDS : IsAdditiveMDS (standardFormCode f₁) 3 := hfq_f₀_f₁.isAdditiveMDS_iff.mp hf₀_MDS
  have hf₁_apply : ∀ (x : Fin 3 → E) (r : Fin (n - 3)),
      f₁ x r = x 0 + a r * x 1 + g (b r * g.symm (x 2)) := fun x r ↦ by
    change g₁.symm (f₀ (fun j ↦ g₁ (x j)) r) = _
    rw [apply_eq_sum_componentMap, Fin.sum_univ_three, map_add, map_add]
    have hc0 : componentMap f₀ r 0 (g₁ (x 0)) = g₁ (x 0) :=
      (isStandardFormMap_iff _ _).mp hf₀_std |>.2 r (g₁ (x 0))
    rw [hc0, g₁.symm_apply_apply, ha_comp, g₁.symm_apply_apply, hb_comp]
    simp only [g, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_symm, g₁.symm_apply_apply]
  have h0_proj : IsEquivalentToLinear (standardFormCode (projStd3Map hn4 f₁ 0)) := by
    have hset : IsEquivalentToLinear (codeProjSet (standardFormCode f₀) {⟨0, by omega⟩}) :=
      (isEquivalentToLinear_iff_of_isFqEquivalent
        (isFqEquivalent_codeProj_codeProjSet (standardFormCode f₀) ⟨0, by omega⟩)).mp h0
    have hset₁ : IsEquivalentToLinear (codeProjSet (standardFormCode f₁) {⟨0, by omega⟩}) := by
      simpa using (isEquivalentToLinear_codeProjSet_of_map_coordMap
        (Equiv.refl (Fin n)) (fun _ ↦ g₁.symm) hf₁_map {⟨0, by omega⟩}).mp hset
    exact (isEquivalentToLinear_iff_of_isFqEquivalent
      (isFqEquivalent_codeProj_standardFormCode_fin3 hn4 f₁ 0)).mp
      ((isEquivalentToLinear_iff_of_isFqEquivalent
        (isFqEquivalent_codeProj_codeProjSet (standardFormCode f₁) ⟨0, by omega⟩)).mpr hset₁)
  let f₁₀ : (Fin 2 → E) →ₗ[F] (Fin ((n - 1) - 2) → E) :=
    { toFun := fun u r ↦ u 0 + (a ⟨r.1, by omega⟩)⁻¹ * g (b ⟨r.1, by omega⟩ * g.symm (u 1))
      map_add' := fun u v ↦ funext fun r ↦ by simp only [Pi.add_apply, map_add, mul_add]; ring
      map_smul' := fun c u ↦ funext fun r ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, Algebra.smul_def]
        have hs : ∀ (φ : E ≃ₗ[F] E) y, φ (algebraMap F E c * y) = algebraMap F E c * φ y :=
          fun φ y ↦ by simpa only [Algebra.smul_def] using map_smul φ c y
        rw [hs g.symm, mul_left_comm, hs g]; ring }
  let ψ_res : Fin (n - 1) → (E ≃ₗ[F] E) := fun i ↦
    if h : i.1 < 2 then LinearEquiv.refl F E
    else mulLeftLinearEquiv (a ⟨i.1 - 2, by omega⟩)⁻¹ (inv_ne_zero (ha_ne _))
  have hf₁₀_eval : ∀ (u : Fin 2 → E) (i : Fin (n - 1)),
      ψ_res i (standardFormGraphMap (projStd3Map hn4 f₁ 0) u i) =
        standardFormGraphMap f₁₀ u i := fun u i ↦ by
    by_cases hi : i.1 < 2
    · rw [show ψ_res i = LinearEquiv.refl F E by dsimp only [ψ_res]; split_ifs; rfl,
        standardFormGraphMap_apply_lt _ u i hi, standardFormGraphMap_apply_lt f₁₀ u i hi]; rfl
    · rw [show ψ_res i = mulLeftLinearEquiv (a ⟨i.1 - 2, by omega⟩)⁻¹
            (inv_ne_zero (ha_ne _)) by dsimp only [ψ_res]; split_ifs; rfl,
        standardFormGraphMap_apply_ge _ u i hi, standardFormGraphMap_apply_ge f₁₀ u i hi]
      change (a ⟨i.1 - 2, by omega⟩)⁻¹ * f₁ (insertZeroAt 0 u) ⟨i.1 - 2, by omega⟩ =
        u 0 + (a ⟨i.1 - 2, by omega⟩)⁻¹ * g (b ⟨i.1 - 2, by omega⟩ * g.symm (u 1))
      rw [hf₁_apply, insertZeroAt_apply_self,
        show insertZeroAt 0 u 1 = u 0 from insertZeroAt_apply_succAbove 0 u 0,
        show insertZeroAt 0 u 2 = u 1 from insertZeroAt_apply_succAbove 0 u 1,
        zero_add, mul_add, inv_mul_cancel_left₀ (ha_ne _)]
  have hf₁₀_eq : (standardFormCode (projStd3Map hn4 f₁ 0)).map
      (coordMap (Equiv.refl (Fin (n - 1))) ψ_res).toLinearMap = standardFormCode f₁₀ :=
    map_coordMap_refl_standardFormCode ψ_res (Equiv.refl (Fin 2 → E)) hf₁₀_eval
  have hf₁₀_std : IsStandardFormMap (by omega : 1 ≤ 2) (by omega : 2 + 1 ≤ n - 1) f₁₀ := by
    rw [isStandardFormMap_iff]
    refine ⟨fun u ↦ ?_, fun r x ↦ ?_⟩
    · change u 0 + (a ⟨0, by omega⟩)⁻¹ * g (b ⟨0, by omega⟩ * g.symm (u 1)) = ∑ t : Fin 2, u t
      rw [ha0, hb0, inv_one, one_mul, one_mul, g.apply_symm_apply, Fin.sum_univ_two]
    · change (Pi.single 0 x : Fin 2 → E) 0 + (a ⟨r.1, by omega⟩)⁻¹ *
          g (b ⟨r.1, by omega⟩ * g.symm ((Pi.single 0 x : Fin 2 → E) 1)) = x; simp
  have hf₁₀_lin : IsEquivalentToLinear (standardFormCode f₁₀) :=
    (isEquivalentToLinear_iff_of_isFqEquivalent
      (isFqEquivalent_iff.mpr ⟨Equiv.refl (Fin (n - 1)), ψ_res, hf₁₀_eq⟩)).mp h0_proj
  obtain ⟨f, c', hc'⟩ := (lmEqLin (by omega : 1 ≤ 2) (by omega : 2 + 1 ≤ n - 1)
    f₁₀ hf₁₀_std).mp hf₁₀_lin
  let c : Fin (n - 3) → E := fun r ↦ c' ⟨r.1, by omega⟩ 1
  have hrel : ∀ (r : Fin (n - 3)) (z : E), a r * f (c r * f.symm z) = g (b r * g.symm z) := by
    intro r z; have h := hc' ⟨r.1, by omega⟩ 1 z
    rw [show componentMap f₁₀ ⟨r.1, by omega⟩ 1 z = (a r)⁻¹ * g (b r * g.symm z) by
      simp [componentMap_apply, f₁₀]] at h
    have hmul := congrArg (a r * ·) h
    rw [mul_inv_cancel_left₀ (ha_ne r)] at hmul; exact hmul.symm
  have hc_ne : ∀ r, c r ≠ 0 := fun r hcr ↦ by
    have h := hrel r (f 1); rw [hcr, zero_mul, map_zero, mul_zero] at h
    exact (fun hz ↦ mul_ne_zero (hb_ne r) (fun hs ↦ one_ne_zero (f.injective (by
      simpa using g.symm.injective (hs.trans (map_zero g.symm).symm))))
      (g.injective (hz.trans (map_zero g).symm))) h.symm
  have h_mds_vanish : ∀ (u : Fin 3 → E) (p q : Fin 3), p ≠ q →
      ∀ (r₁ r₂ : Fin (n - 3)), r₁ ≠ r₂ → u p = 0 → f₁ u r₁ = 0 → f₁ u r₂ = 0 → u q = 0 := by
    intro u p q _ r₁ r₂ hne hup hr1 hr2
    have hw := eq_zero_of_three_zeros hf₁_MDS (mem_standardFormCode.mpr ⟨u, rfl⟩)
      (i₀ := ⟨p.1, by omega⟩) (i₁ := ⟨3 + r₁.1, by omega⟩) (i₂ := ⟨3 + r₂.1, by omega⟩)
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne fun h ↦ hne (Fin.ext (by dsimp at h; omega)))
      (by rw [standardFormGraphMap_apply_lt f₁ u _ p.2]; exact hup)
      (by rw [standardFormGraphMap_apply_ge f₁ u _ (by dsimp; omega)]; simpa using hr1)
      (by rw [standardFormGraphMap_apply_ge f₁ u _ (by dsimp; omega)]; simpa using hr2)
    have hq := congrFun hw ⟨q.1, by omega⟩
    rwa [standardFormGraphMap_apply_lt f₁ u _ q.2] at hq
  have ha_inj : Function.Injective a := fun r₁ r₂ heq ↦ by_contra fun hne ↦ one_ne_zero <|
    h_mds_vanish ![-(a r₁), 1, 0] 2 1 (by decide) r₁ r₂ hne rfl
      (by rw [hf₁_apply]; simp) (by rw [hf₁_apply, ← heq]; simp)
  have hb_inj : Function.Injective b := fun r₁ r₂ heq ↦ by_contra fun hne ↦ by
    have h2 := h_mds_vanish ![-(g (b r₁)), 0, g 1] 1 2 (by decide) r₁ r₂ hne rfl
      (by rw [hf₁_apply]; simp) (by rw [hf₁_apply, ← heq]; simp)
    simp at h2
  have hc_inj : Function.Injective c := fun r₁ r₂ heq ↦ by_contra fun hne ↦ by
    have h2 := h_mds_vanish ![0, -(f (c r₁)), f 1] 0 2 (by decide) r₁ r₂ hne rfl
      (by rw [hf₁_apply]; change 0 + a r₁ * -(f (c r₁)) + g (b r₁ * g.symm (f 1)) = 0
          rw [← hrel r₁ (f 1), f.symm_apply_apply, mul_one]; ring)
      (by rw [hf₁_apply]; change 0 + a r₂ * -(f (c r₁)) + g (b r₂ * g.symm (f 1)) = 0
          rw [← hrel r₂ (f 1), ← heq, f.symm_apply_apply, mul_one]; ring)
    simp at h2
  have hprop : HasPropM m f g := hasPropM_iff.mpr
    ⟨fun j ↦ Units.mk0 (a ⟨j.1, by omega⟩) (ha_ne _),
      fun j ↦ Units.mk0 (c ⟨j.1, by omega⟩) (hc_ne _),
      fun j ↦ Units.mk0 (b ⟨j.1, by omega⟩) (hb_ne _),
      fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val (ha_inj (congrArg Units.val h)); simpa),
      fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val (hc_inj (congrArg Units.val h)); simpa),
      fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val (hb_inj (congrArg Units.val h)); simpa),
      fun j z ↦ hrel ⟨j.1, by omega⟩ z⟩
  obtain ⟨_, hg_mono⟩ := hm f g hprop
  obtain ⟨c₀, s, hg_eq⟩ := isMonomialEndo_iff.mp hg_mono
  have hg_lin : ∀ r (z : E), g (b r * g.symm z) = b r ^ (Nat.card F ^ s) * z := fun r z ↦ by
    have h1 : g (b r * g.symm z) = c₀ * (b r * g.symm z) ^ (Nat.card F ^ s) := hg_eq _
    have h2 : c₀ * (g.symm z) ^ (Nat.card F ^ s) = z :=
      (hg_eq (g.symm z)).symm.trans (g.apply_symm_apply z)
    rw [h1, mul_pow, mul_left_comm, h2]
  let L : (Fin 3 → E) →ₗ[E] (Fin (n - 3) → E) :=
    { toFun := fun v r ↦ v 0 + a r * v 1 + b r ^ (Nat.card F ^ s) * v 2
      map_add' := fun u v ↦ funext fun r ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun α v ↦ funext fun r ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hgraph_L : ∀ (x : Fin 3 → E) (i : Fin n),
      standardFormGraphMap (F := E) L x i = standardFormGraphMap f₁ x i := fun x i ↦ by
    by_cases hi : i.1 < 3
    · simp [standardFormGraphMap_apply_lt, hi]
    · rw [standardFormGraphMap_apply_ge L x i hi, standardFormGraphMap_apply_ge f₁ x i hi,
        hf₁_apply, hg_lin]; rfl
  refine (isEquivalentToLinear_iff_of_isFqEquivalent hfq_f₀_f₁).mpr
    (isEquivalentToLinear_iff.mpr ⟨LinearMap.range (standardFormGraphMap (F := E) L), ?_⟩)
  rw [show (LinearMap.range (standardFormGraphMap (F := E) L)).restrictScalars F =
      standardFormCode f₁ from by
    ext y; simp only [Submodule.restrictScalars_mem, LinearMap.mem_range, mem_standardFormCode]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (funext (hgraph_L x)).symm.trans hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, (funext (hgraph_L x)).trans hx⟩⟩]
  exact IsFqEquivalent.refl _

/-- **Lemma 5.10** (`LmProp`): Suppose that for a given `m`, every pair `(f, g)` of
`F`-linear automorphisms of `E` satisfying `HasPropM m f g` consists of monomial endomorphisms.
Then every additive MDS code `C` of parameter `k = 3` and length `n ≥ 3 + m` having at least
three positions whose projections are equivalent to linear codes is itself equivalent to a linear
code. -/
theorem lmProp {F E ι : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq E] {m : ℕ}
    (hm : ∀ f g : E ≃ₗ[F] E, HasPropM m f g →
      IsMonomialEndo (F := F) f.toLinearMap ∧ IsMonomialEndo (F := F) g.toLinearMap)
    {C : Submodule F (ι → E)} (hMDS : IsAdditiveMDS C 3) (hn : 3 + m ≤ Fintype.card ι)
    (hproj : ∃ S : Finset ι, S.card = 3 ∧ ∀ i ∈ S, IsEquivalentToLinear (codeProj C i)) :
    IsEquivalentToLinear C := by
  classical
  set n := Fintype.card ι with hn_eq
  by_cases hn3 : n = 3
  · exact isEquivalentToLinear_of_card_eq_three hMDS hn3
  · have hn4 : 4 ≤ n := by omega
    obtain ⟨S, hS, hS_proj⟩ := hproj
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_fin_coordEquiv_of_card_three hS hn_eq.symm hn4
    obtain ⟨f₀, φ, hmap, hf₀_std, hf₀_MDS, hf₀_bij⟩ :=
      exists_standardForm_of_isAdditiveMDS C hn_eq.symm (by omega : 1 ≤ 3) (by omega : 3 + 1 ≤ n)
        hMDS σ
    have hproj_sf : ∀ p : Fin 3, σ ⟨p.1, by omega⟩ ∈ S →
        IsEquivalentToLinear (codeProj (standardFormCode f₀) ⟨p.1, by omega⟩) := fun p hpS ↦ by
      have hp_set : IsEquivalentToLinear (codeProjSet C {σ ⟨p.1, by omega⟩}) :=
        (isEquivalentToLinear_iff_of_isFqEquivalent
          (isFqEquivalent_codeProj_codeProjSet C (σ ⟨p.1, by omega⟩))).mp (hS_proj _ hpS)
      have hpre : σ ⁻¹' ({σ ⟨p.1, by omega⟩} : Set ι) = {⟨p.1, by omega⟩} := by
        ext j; simp [σ.injective.eq_iff]
      exact (isEquivalentToLinear_iff_of_isFqEquivalent
        (isFqEquivalent_codeProj_codeProjSet (standardFormCode f₀) ⟨p.1, by omega⟩)).mpr
        (hpre ▸ (isEquivalentToLinear_codeProjSet_of_map_coordMap σ φ hmap
          {σ ⟨p.1, by omega⟩}).mp hp_set)
    exact (isEquivalentToLinear_iff_of_isFqEquivalent (isFqEquivalent_iff.mpr ⟨σ, φ, hmap⟩)).mpr
      (isEquivalentToLinear_of_exists_propM_step hn4 (by omega) hm hf₀_std hf₀_MDS hf₀_bij
        (hproj_sf 0 hσ0) (hproj_sf 1 hσ1) (hproj_sf 2 hσ2))

end Lemma510

/-! ### 2. Main Theorem for `k = 3` (Theorem 1.1 / Theorem 5.15) -/

section MainK3

/-- **Theorem 1.1 / Theorem 5.15 (`h = 2`)**: An additive `k = 3` MDS code with `[E : F] = 2`,
`n ≥ 2q + 3`, and 3 linear-equivalent projections is equivalent to an `E`-linear code. -/
theorem thmMainK3_h2 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq E] {C : Submodule F (ι → E)}
    (hh : Module.finrank F E = 2) (hn : 2 * Fintype.card F + 3 ≤ Fintype.card ι)
    (hMDS : IsAdditiveMDS C 3)
    (hproj : ∃ S : Finset ι, S.card = 3 ∧ ∀ i ∈ S, IsEquivalentToLinear (codeProj C i)) :
    IsEquivalentToLinear C :=
  lmProp (m := 2 * Fintype.card F)
    (fun _ _ hp ↦ hasPropM_isMonomial_of_finrank_eq_two hh le_rfl hp) hMDS (by omega) hproj

/-- **Theorem 1.1 / Theorem 5.15 (`h = 3`)**: An additive `k = 3` MDS code with `[E : F] = 3`,
`n ≥ q^2 + 3 + δ_{2,q}`, and 3 linear-equivalent projections is equivalent to an `E`-linear code. -/
theorem thmMainK3_h3 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq E] {C : Submodule F (ι → E)}
    (hh : Module.finrank F E = 3)
    (hn : Fintype.card F ^ 2 + 3 + (if Fintype.card F = 2 then 1 else 0) ≤ Fintype.card ι)
    (hMDS : IsAdditiveMDS C 3)
    (hproj : ∃ S : Finset ι, S.card = 3 ∧ ∀ i ∈ S, IsEquivalentToLinear (codeProj C i)) :
    IsEquivalentToLinear C :=
  lmProp (m := Fintype.card F ^ 2)
    (fun _ _ hp ↦ hasPropM_isMonomial_of_finrank_eq_three hh le_rfl hp) hMDS (by omega) hproj

/-- **Theorem 1.1 / Theorem 5.15 (`ThmMainK=3`)**: Combined two-branch classification for `k = 3`
additive MDS codes with 3 linear-equivalent projections (`h = 2` or `h = 3`). -/
theorem thmMainK3 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq E] {C : Submodule F (ι → E)}
    (hcond : (Module.finrank F E = 2 ∧ 2 * Fintype.card F + 3 ≤ Fintype.card ι) ∨
      (Module.finrank F E = 3 ∧
        Fintype.card F ^ 2 + 3 + (if Fintype.card F = 2 then 1 else 0) ≤ Fintype.card ι))
    (hMDS : IsAdditiveMDS C 3)
    (hproj : ∃ S : Finset ι, S.card = 3 ∧ ∀ i ∈ S, IsEquivalentToLinear (codeProj C i)) :
    IsEquivalentToLinear C := by
  rcases hcond with ⟨hh, hn⟩ | ⟨hh, hn⟩ <;>
    [exact thmMainK3_h2 hh hn hMDS hproj; exact thmMainK3_h3 hh hn hMDS hproj]

end MainK3

/-! ### 3. Recovery of Result 4.6 (`ResGamboaCodes`) for `k = 3`, `h = 2`, `n ≥ 2q + 3` -/

section Result46Recovery

/-- Observation (`main.tex:570`): For `k = 3`, `[E : F] = 2`, and `n ≥ 2q + 3`, Result 4.6
(`ResGamboaCodes`, 4 linear-equivalent projections) follows from `thmMainK3_h2`. -/
theorem resGamboaCodes_of_thmMainK3 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [Fintype ι] [DecidableEq E] {C : Submodule F (ι → E)}
    (hh : Module.finrank F E = 2) (hn : 2 * Fintype.card F + 3 ≤ Fintype.card ι)
    (hMDS : IsAdditiveMDS C 3)
    (hproj : ∃ S₀ : Finset ι, S₀.card = 4 ∧ ∀ i ∈ S₀, IsEquivalentToLinear (codeProj C i)) :
    IsEquivalentToLinear C := by
  obtain ⟨S₀, hS₀, hS₀_proj⟩ := hproj
  obtain ⟨S, hsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S₀.card)
  exact thmMainK3_h2 hh hn hMDS ⟨S, hScard, fun i hi ↦ hS₀_proj i (hsub hi)⟩

end Result46Recovery

/-! ### 4. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

private theorem isAdditiveMDS_extendedRS3_restrictScalars
    (F E : Type*) [Field F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (h3 : 3 ≤ Fintype.card (Option E)) :
    ∃ C : Submodule F (Option E → E),
      IsAdditiveMDS C 3 ∧ ∀ i : Option E, IsEquivalentToLinear (codeProj C i) := by
  classical
  let ev : (Fin 3 → E) →ₗ[E] (Option E → E) :=
    { toFun := fun c o ↦ Option.elim o (c 2) fun a ↦ c 0 + c 1 * a + c 2 * a ^ 2
      map_add' := fun _ _ ↦ funext fun o ↦ by cases o <;> [simp; (simp; ring)]
      map_smul' := fun _ _ ↦ funext fun o ↦ by cases o <;> [simp; (simp; ring)] }
  have hnorm_ev : ∀ c : Fin 3 → E, c ≠ 0 →
      Fintype.card (Option E) - 3 + 1 ≤ hammingNorm (ev c) := fun c hc ↦ by
    let p : Polynomial E :=
      Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X + Polynomial.C (c 2) * Polynomial.X ^ 2
    have hp0 : p ≠ 0 := fun h ↦ hc <| funext fun i ↦ by
      have h0 := congrArg (fun q : Polynomial E ↦ q.coeff i.1) h
      fin_cases i <;> simpa [p] using h0
    have hroots_le : (Finset.univ.filter fun a : E ↦ p.eval a = 0).card ≤ p.natDegree :=
      (Finset.card_le_card fun a ha ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr
        (Finset.mem_filter.mp ha).2)).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
    let Z : Finset (Option E) := Finset.univ.filter fun o : Option E ↦ ev c o = 0
    have hZ_sub : Z ⊆ (if c 2 = 0 then {none} else ∅) ∪
        (Finset.univ.filter fun a : E ↦ p.eval a = 0).image some := fun o ho ↦ by
      have ho0 : ev c o = 0 := (Finset.mem_filter.mp ho).2
      cases o with
      | none => simp [show c 2 = 0 by simpa [ev] using ho0]
      | some a =>
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, by simpa [p, ev] using ho0, rfl⟩)
    have hdeg1 : (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
    have hZ_le : Z.card ≤ 2 := by
      refine (Finset.card_le_card hZ_sub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_image_of_injective _ (Option.some_injective E)]
      by_cases hc2 : c 2 = 0
      · have hdeg : p.natDegree ≤ 1 := by simpa [p, hc2] using hdeg1
        simp only [hc2, ↓reduceIte, Finset.card_singleton]; omega
      · have hdeg : p.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans
          (max_le (hdeg1.trans (by omega)) ((Polynomial.natDegree_mul_le).trans (by simp)))
        simp only [hc2, ↓reduceIte, Finset.card_empty, zero_add]; omega
    have hcomp : hammingNorm (ev c) + Z.card = Fintype.card (Option E) := by
      rw [hammingNorm, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ ↦ id),
        ← Finset.card_univ]
      exact congrArg Finset.card (by ext o; simp [ne_or_eq])
    omega
  have hev_inj : Function.Injective ev := (injective_iff_map_eq_zero ev).mpr fun c hc ↦
    by_contra fun hc0 ↦ by have := hnorm_ev c hc0; rw [hc, hammingNorm_zero] at this; omega
  let D : TauCeti.LinearCode E (Option E) := LinearMap.range ev
  let C : Submodule F (Option E → E) := D.restrictScalars F
  refine ⟨C, (isAdditiveMDS_iff_forall_hammingNorm_ge (by omega : 1 ≤ 3) h3).mpr ⟨?_, ?_⟩,
    fun i ↦ (isEquivalentToLinear_iff.mpr ⟨D, IsFqEquivalent.refl C⟩).codeProj i⟩
  · let eCD : C ≃ₗ[F] D :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hdimD : Module.finrank E D = 3 := by
      simpa [D] using (LinearEquiv.ofInjective ev hev_inj).finrank_eq.symm
    rw [eCD.finrank_eq, ← Module.finrank_mul_finrank F E D, hdimD, mul_comm]
  · intro y hy hy0; obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hy
    exact hnorm_ev c fun hc0 ↦ hy0 (by simp [hc0])

/-- Local `Fintype` instance on `GaloisField 3 2` for witness construction. -/
local instance instFintypeGaloisFieldThreeTwo : Fintype (GaloisField 3 2) :=
  Fintype.ofFinite (GaloisField 3 2)

/-- Local `DecidableEq` instance on `GaloisField 3 2` for witness construction. -/
local instance instDecidableEqGaloisFieldThreeTwo : DecidableEq (GaloisField 3 2) :=
  Classical.decEq (GaloisField 3 2)

/-- Local `Fintype` instance on `GaloisField 2 3` for witness construction. -/
local instance instFintypeGaloisFieldTwoThree : Fintype (GaloisField 2 3) :=
  Fintype.ofFinite (GaloisField 2 3)

/-- Local `DecidableEq` instance on `GaloisField 2 3` for witness construction. -/
local instance instDecidableEqGaloisFieldTwoThree : DecidableEq (GaloisField 2 3) :=
  Classical.decEq (GaloisField 2 3)

private theorem exists_extendedRS3_galoisField (p h : ℕ) [Fact p.Prime] (hh : h ≠ 0)
    [Fintype (GaloisField p h)] [DecidableEq (GaloisField p h)] (h3 : 3 ≤ p ^ h + 1) :
    ∃ (C : Submodule (ZMod p) (Option (GaloisField p h) → GaloisField p h))
      (S : Finset (Option (GaloisField p h))),
      Module.finrank (ZMod p) (GaloisField p h) = h ∧
        Fintype.card (Option (GaloisField p h)) = p ^ h + 1 ∧
        IsAdditiveMDS C 3 ∧ S.card = 3 ∧ ∀ i ∈ S, IsEquivalentToLinear (codeProj C i) := by
  have hcardOpt : Fintype.card (Option (GaloisField p h)) = p ^ h + 1 := by
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, GaloisField.card p h hh]
  obtain ⟨C, hMDS, hproj⟩ :=
    isAdditiveMDS_extendedRS3_restrictScalars (ZMod p) (GaloisField p h) (by omega)
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (by rw [Finset.card_univ, hcardOpt]; omega :
    3 ≤ (Finset.univ : Finset (Option (GaloisField p h))).card)
  exact ⟨C, S, GaloisField.finrank p hh, hcardOpt, hMDS, hS, fun i _ ↦ hproj i⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `thmMainK3_h2`, realized by a
`3`-dimensional extended Reed–Solomon code of length `10` over `GF(9) / GF(3)`. -/
theorem exists_nonvacuous_thmMainK3_h2 :
    ∃ (C : Submodule (ZMod 3) (Option (GaloisField 3 2) → GaloisField 3 2))
      (S : Finset (Option (GaloisField 3 2))),
      Module.finrank (ZMod 3) (GaloisField 3 2) = 2 ∧
        2 * Fintype.card (ZMod 3) + 3 ≤ Fintype.card (Option (GaloisField 3 2)) ∧
        IsAdditiveMDS C 3 ∧ S.card = 3 ∧
        ∀ i ∈ S, IsEquivalentToLinear (codeProj C i) := by
  obtain ⟨C, S, hfin, hcard, hMDS, hS, hproj⟩ :=
    exists_extendedRS3_galoisField 3 2 (by decide) (by decide)
  exact ⟨C, S, hfin, by rw [hcard, ZMod.card 3]; decide, hMDS, hS, hproj⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `thmMainK3_h3`, realized by a
`3`-dimensional extended Reed–Solomon code of length `9` over `GF(8) / GF(2)`. -/
theorem exists_nonvacuous_thmMainK3_h3 :
    ∃ (C : Submodule (ZMod 2) (Option (GaloisField 2 3) → GaloisField 2 3))
      (S : Finset (Option (GaloisField 2 3))),
      Module.finrank (ZMod 2) (GaloisField 2 3) = 3 ∧
        Fintype.card (ZMod 2) ^ 2 + 3 + (if Fintype.card (ZMod 2) = 2 then 1 else 0) ≤
          Fintype.card (Option (GaloisField 2 3)) ∧
        IsAdditiveMDS C 3 ∧ S.card = 3 ∧
        ∀ i ∈ S, IsEquivalentToLinear (codeProj C i) := by
  obtain ⟨C, S, hfin, hcard, hMDS, hS, hproj⟩ :=
    exists_extendedRS3_galoisField 2 3 (by decide) (by decide)
  exact ⟨C, S, hfin, by rw [hcard, ZMod.card 2]; decide, hMDS, hS, hproj⟩

end NonVacuityWitnesses

end Papers.arxiv_2209_09767
