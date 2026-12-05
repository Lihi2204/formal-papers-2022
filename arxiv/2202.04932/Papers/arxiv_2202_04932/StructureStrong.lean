module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shir Peleg, Amir Shpilka, "Robust
   Sylvester-Gallai type theorem for quadratic polynomials", arXiv:2202.04932,
   https://arxiv.org/abs/2202.04932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04932.StructureTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Strengthening Case (iii) of Shpilka's Structure Theorem

This module formalizes Claim 4.1 (`cla:case3-strong`) and the radical-ideal containment helper
(`cla:ideal-V`) from Section 4 of Peleg–Shpilka (`arXiv:2202.04932`). Corollaries 4.3–4.4
(`cor:unique-T`, `cor:case-3-strong`) and the counterexample for Corollary 4.4 without
irreducibility are formalized in `Papers.arxiv_2202_04932.StructureUnique`.

## Main results

* `Papers.arxiv_2202_04932.mem_ideal_of_mem_radical_pair_of_mem_polySubalg`: radical-ideal
  containment helper (`cla:ideal-V`).
* `Papers.arxiv_2202_04932.structure_case_iii_strong`: Claim 4.1 (`cla:case3-strong`).
-/

public section

namespace Papers.arxiv_2202_04932

open Finset MvPolynomial Matrix

/-! ### Helper lemmas for ideals of linear forms, projections, and evaluations -/

/-- A homogeneous linear form lying in `idealOf V` already lies in `V`. -/
lemma mem_of_mem_idealOf_of_linear {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) {a : MvPolynomial (Fin n) ℂ} (ha : a ∈ LinearForms n)
    (hmem : a ∈ idealOf V) : a ∈ V := by
  have h0 : restrictPerp V hV a = 0 := (restrictPerp_eq_zero_iff hV a).mpr hmem
  rw [restrictPerp_apply_linear hV ha] at h0
  exact (projPerp_eq_zero_iff hV ⟨a, ha⟩).mp (Subtype.ext h0)

/-- Any homogeneous quadratic `Q` in `idealOf (span {v₁, v₂})` can be written as
`v₁ * u₁ + v₂ * u₂` for homogeneous linear forms `u₁, u₂`. -/
lemma exists_quad_eq_mul_add_mul_of_mem_ideal_pair {n : ℕ}
    {Q v₁ v₂ : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2)
    (hv₁ : v₁ ∈ LinearForms n) (hv₂ : v₂ ∈ LinearForms n)
    (hQ_id : Q ∈ idealOf (Submodule.span ℂ ({v₁, v₂} : Set (MvPolynomial (Fin n) ℂ)))) :
    ∃ u₁ ∈ LinearForms n, ∃ u₂ ∈ LinearForms n, Q = v₁ * u₁ + v₂ * u₂ := by
  let V : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ ({v₁, v₂} : Set _)
  have hV : V ≤ LinearForms n := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  have := finiteDimensional_of_le_linearForms hV
  let b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasisOfFinrankEq ℂ V rfl
  obtain ⟨u, hu_lin, hQ_sum⟩ := exists_quad_eq_sum_basis_mul hV b hQ hQ_id
  have hcoeff : ∀ k : Fin (Module.finrank ℂ V), ∃ c₁ c₂ : ℂ, c₁ • v₁ + c₂ • v₂ = (b k).1 :=
    fun k => Submodule.mem_span_pair.mp (b k).2
  choose c₁ c₂ hc using hcoeff
  refine ⟨∑ k, c₁ k • u k, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hu_lin k),
    ∑ k, c₂ k • u k, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hu_lin k), ?_⟩
  rw [hQ_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hc k, add_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]

/-- If `W ≤ LinearForms n` is disjoint from `minSpace Q`, then `restrictPerp W hW` preserves
`sRank Q` and hence irreducibility of `Q`. -/
lemma irreducible_restrictPerp_of_disjoint_minSpace {n : ℕ}
    {W : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hW : W ≤ LinearForms n)
    {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) (hQ_irr : Irreducible Q)
    (hdisj : W ⊓ minSpace Q = ⊥) : Irreducible (restrictPerp W hW Q) := by
  have := finiteDimensional_linearForms n
  have := finiteDimensional_of_le_linearForms hW
  let U : Submodule ℂ (MvPolynomial (Fin n) ℂ) := minSpace Q
  have hU : U ≤ LinearForms n := minSpace_le_linearForms hQ
  have := finiteDimensional_of_le_linearForms hU
  -- Construct a linear map `L : LinearForms n →ₗ[ℂ] LinearForms n` inverting `projPerp W hW` on
  -- `U`.
  let Usub : Submodule ℂ (LinearForms n) := U.comap (LinearForms n).subtype
  let f : Usub →ₗ[ℂ] LinearForms n := (projPerp W hW).comp Usub.subtype
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    apply Subtype.ext; apply Subtype.ext
    have h0 : projPerp W hW x.1 = 0 := LinearMap.mem_ker.mp hx
    have hxW : x.1.1 ∈ W := (projPerp_eq_zero_iff hW x.1).mp h0
    have hmem : x.1.1 ∈ W ⊓ U := ⟨hxW, x.2⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    exact hmem
  let U' : Submodule ℂ (LinearForms n) := LinearMap.range f
  let U'poly : Submodule ℂ (MvPolynomial (Fin n) ℂ) := U'.map (LinearForms n).subtype
  have hU'poly : U'poly ≤ LinearForms n := by rintro _ ⟨a, _, rfl⟩; exact a.2
  have hcompl : IsCompl U' ((perpSpace U'poly).comap (LinearForms n).subtype) := by
    have heq : U' = U'poly.comap (LinearForms n).subtype := by
      ext a
      simp only [U'poly, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map]
      exact ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ => Subtype.ext hba ▸ hb⟩
    rw [heq]
    exact isCompl_comap_perpSpace U'poly hU'poly
  let invEquiv : U' ≃ₗ[ℂ] Usub := (LinearEquiv.ofInjective f hf_inj).symm
  let L : LinearForms n →ₗ[ℂ] LinearForms n :=
    Usub.subtype.comp (invEquiv.toLinearMap.comp (Submodule.projectionOnto _ _ hcompl))
  have hL_proj : ∀ u ∈ U, algHomOfLinearMap L (restrictPerp W hW u) = u := by
    intro u hu
    have hu_lin : u ∈ LinearForms n := hU hu
    rw [restrictPerp_apply_linear hW hu_lin,
      algHomOfLinearMap_apply_linear L (projPerp W hW ⟨u, hu_lin⟩).2]
    have hmem : projPerp W hW ⟨u, hu_lin⟩ ∈ U' := ⟨⟨⟨u, hu_lin⟩, hu⟩, rfl⟩
    have hpr := Submodule.projectionOnto_apply_left hcompl ⟨projPerp W hW ⟨u, hu_lin⟩, hmem⟩
    have hinv : invEquiv ⟨projPerp W hW ⟨u, hu_lin⟩, hmem⟩ = ⟨⟨u, hu_lin⟩, hu⟩ :=
      (LinearEquiv.ofInjective f hf_inj).symm_apply_apply ⟨⟨u, hu_lin⟩, hu⟩
    simp only [L, LinearMap.comp_apply, Submodule.coe_subtype]
    have hsub : Submodule.projectionOnto U' ((perpSpace U'poly).comap (LinearForms n).subtype)
        hcompl (projPerp W hW ⟨u, hu_lin⟩) = ⟨projPerp W hW ⟨u, hu_lin⟩, hmem⟩ := hpr
    rw [hsub]
    exact congrArg (fun z : Usub => z.1.1) hinv
  have hLQ : algHomOfLinearMap L (restrictPerp W hW Q) = Q := by
    have hQ_in : Q ∈ polySubalg U :=
      ((mem_quadInSubspace_iff_minSpace_le hU hQ).mpr le_rfl).1
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hQ_in
    · intro x hx; exact hL_proj x hx
    · intro c; simp
    · intro _ _ _ _ ha hb; rw [map_add, map_add, ha, hb]
    · intro _ _ _ _ ha hb; rw [map_mul, map_mul, ha, hb]
  -- Hence `sRank Q ≤ sRank (restrictPerp W hW Q)`.
  have hQ'2 : (restrictPerp W hW Q).IsHomogeneous 2 := restrictPerp_isHomogeneous hW hQ
  obtain ⟨a, b, ha, hb, hrep⟩ := hasQuadRep_sRank hQ'2
  have hrepQ : HasQuadRep Q (sRank (restrictPerp W hW Q)) := by
    refine ⟨fun k => algHomOfLinearMap L (a k), fun k => algHomOfLinearMap L (b k),
      fun k => algHomOfLinearMap_isHomogeneous L (ha k),
      fun k => algHomOfLinearMap_isHomogeneous L (hb k), ?_⟩
    conv_lhs => rw [← hLQ, hrep]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_mul _ _ _
  have hsr_le : sRank Q ≤ sRank (restrictPerp W hW Q) := sRank_le_of_hasQuadRep hrepQ
  have h2 : 2 ≤ sRank Q := (irreducible_iff_two_le_sRank hQ).mp hQ_irr
  exact (irreducible_iff_two_le_sRank hQ'2).mpr (h2.trans hsr_le)

/-- Given `m` linearly independent homogeneous linear forms `f : Fin m → MvPolynomial (Fin n) ℂ`
and any target values `val : Fin m → ℂ`, there exists `x : Fin n → ℂ` with
`∀ k, eval x (f k) = val k`. -/
lemma exists_eval_assign_of_linearIndependent {n m : ℕ}
    {f : Fin m → MvPolynomial (Fin n) ℂ} (hf_lin : ∀ k, f k ∈ LinearForms n)
    (hf_li : LinearIndependent ℂ f) (val : Fin m → ℂ) :
    ∃ x : Fin n → ℂ, ∀ k : Fin m, eval x (f k) = val k := by
  let M : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun k j => linearVec (f k) j
  have hMt_inj : Function.Injective Mᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [Submodule.mem_bot]
    have hvec : ∑ k : Fin m, c k • linearVec (f k) = 0 := by
      ext j
      have hj := congrFun (LinearMap.mem_ker.mp hc) j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M,
        Matrix.of_apply, Pi.zero_apply] at hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    have hcomb : ∑ k : Fin m, c k • f k = 0 := by
      have h1 : mkLinearForm (∑ k : Fin m, c k • linearVec (f k)) = 0 := by rw [hvec, map_zero]
      rw [map_sum] at h1
      simpa only [map_smul, mkLinearForm_linearVec (hf_lin _)] using h1
    exact funext ((Fintype.linearIndependent_iff.mp hf_li) c hcomb)
  have hrk_t : Mᵀ.rank = m := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hMt_inj, Module.finrank_fin_fun]
  have hrk : Module.finrank ℂ (LinearMap.range M.mulVecLin) = m := by
    change M.rank = m
    rw [← Matrix.rank_transpose, hrk_t]
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    by_contra hne
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    rw [finrank_top, Module.finrank_fin_fun] at hlt
    omega
  have hmem : val ∈ LinearMap.range M.mulVecLin := by rw [htop]; trivial
  rcases hmem with ⟨x, hx⟩
  refine ⟨x, fun k => ?_⟩
  rw [eval_linearForm (hf_lin k)]
  have hk := congrFun hx k
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, M] using hk

/-- For any two nonzero linear forms `a, b`, `minSpace (a * b) = span {a, b}`. -/
lemma minSpace_mul_eq_span {n : ℕ} {a b : MvPolynomial (Fin n) ℂ}
    (ha : a ∈ LinearForms n) (hb : b ∈ LinearForms n) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    minSpace (a * b) = Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) := by
  have hsr : sRank (a * b) = 1 := by
    have hle : sRank (a * b) ≤ 1 := sRank_mul_le_one ha hb
    have hne : sRank (a * b) ≠ 0 := fun h0 =>
      mul_ne_zero ha0 hb0 ((sRank_eq_zero_iff (ha.mul hb)).mp h0)
    omega
  have hsum : a * b = ∑ _k : Fin (sRank (a * b)), a * b := by
    simp [Finset.sum_const, hsr]
  have heq := minimal_rep_span_eq_minSpace (ha.mul hb)
    (a := fun _ : Fin (sRank (a * b)) => a) (b := fun _ : Fin (sRank (a * b)) => b)
    (fun _ => ha) (fun _ => hb) hsum
  rw [← heq]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨⟨0, by omega⟩, rfl⟩
    · exact Or.inr ⟨⟨0, by omega⟩, rfl⟩

/-- If `a * ℓ ∈ quadInSubspace V` with `a, ℓ ∈ LinearForms n` and `a ≠ 0`, then `ℓ ∈ V`. -/
lemma mem_of_mul_mem_quadInSubspace {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) {a ℓ : MvPolynomial (Fin n) ℂ}
    (ha : a ∈ LinearForms n) (hℓ : ℓ ∈ LinearForms n) (ha0 : a ≠ 0)
    (hmem : a * ℓ ∈ quadInSubspace V) : ℓ ∈ V := by
  by_cases hℓ0 : ℓ = 0
  · rw [hℓ0]; exact zero_mem V
  have hms : minSpace (a * ℓ) ≤ V := (mem_quadInSubspace_iff_minSpace_le hV (ha.mul hℓ)).mp hmem
  rw [minSpace_mul_eq_span ha hℓ ha0 hℓ0] at hms
  exact hms (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

/-- For an irreducible quadratic `Q = v₁ * u₁ + v₂ * u₂`, `minSpace Q = span {v₁, v₂, u₁, u₂}`. -/
lemma minSpace_eq_span_four_of_irreducible {n : ℕ} {Q v₁ v₂ u₁ u₂ : MvPolynomial (Fin n) ℂ}
    (hQ_irr : Irreducible Q) (hv₁ : v₁ ∈ LinearForms n) (hv₂ : v₂ ∈ LinearForms n)
    (hu₁ : u₁ ∈ LinearForms n) (hu₂ : u₂ ∈ LinearForms n)
    (hQ_eq : Q = v₁ * u₁ + v₂ * u₂) :
    minSpace Q = Submodule.span ℂ ({v₁, v₂, u₁, u₂} : Set (MvPolynomial (Fin n) ℂ)) := by
  have hQ : Q.IsHomogeneous 2 := by rw [hQ_eq]; exact (hv₁.mul hu₁).add (hv₂.mul hu₂)
  have hsr : sRank Q = 2 := by
    have hge : 2 ≤ sRank Q := (irreducible_iff_two_le_sRank hQ).mp hQ_irr
    have hle : sRank Q ≤ 2 := sRank_le_of_hasQuadRep ⟨![v₁, v₂], ![u₁, u₂],
      fun i => by fin_cases i <;> assumption, fun i => by fin_cases i <;> assumption,
      by simp [Fin.sum_univ_two, hQ_eq]⟩
    omega
  let f : Fin (sRank Q) → MvPolynomial (Fin n) ℂ := fun k => if k.val = 0 then v₁ else v₂
  let g : Fin (sRank Q) → MvPolynomial (Fin n) ℂ := fun k => if k.val = 0 then u₁ else u₂
  have hsum : Q = ∑ k : Fin (sRank Q), f k * g k := by
    have huniv : (univ : Finset (Fin (sRank Q))) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext k; simp only [mem_univ, mem_insert, mem_singleton, true_iff, Fin.ext_iff]; omega
    rw [huniv, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    simp [f, g, hQ_eq]
  have heq := minimal_rep_span_eq_minSpace hQ (a := f) (b := g)
    (fun k => by dsimp [f]; split_ifs <;> assumption)
    (fun k => by dsimp [g]; split_ifs <;> assumption) hsum
  rw [← heq]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · dsimp [f]; split_ifs <;> tauto
    · dsimp [g]; split_ifs <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨⟨0, by omega⟩, by simp [f]⟩
    · exact Or.inl ⟨⟨1, by omega⟩, by simp [f]⟩
    · exact Or.inr ⟨⟨0, by omega⟩, by simp [g]⟩
    · exact Or.inr ⟨⟨1, by omega⟩, by simp [g]⟩

/-- In an irreducible representation `Q = v₁ * u₁ + v₂ * u₂`, `v₁` and `v₂` are linearly
independent. -/
lemma linearIndependent_pair_of_irreducible_sum {n : ℕ} {Q v₁ v₂ u₁ u₂ : MvPolynomial (Fin n) ℂ}
    (hQ_irr : Irreducible Q) (hv₁ : v₁ ∈ LinearForms n) (hv₂ : v₂ ∈ LinearForms n)
    (hu₁ : u₁ ∈ LinearForms n) (hu₂ : u₂ ∈ LinearForms n)
    (hQ_eq : Q = v₁ * u₁ + v₂ * u₂) : LinearIndependent ℂ ![v₁, v₂] := by
  have hQ : Q.IsHomogeneous 2 := by rw [hQ_eq]; exact (hv₁.mul hu₁).add (hv₂.mul hu₂)
  have h2 : 2 ≤ sRank Q := (irreducible_iff_two_le_sRank hQ).mp hQ_irr
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hc, j, hj⟩ := hdep
  have hcomb : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hc
  have hle1 : sRank Q ≤ 1 := by
    by_cases hc0 : c 0 = 0
    · have hc1 : c 1 ≠ 0 := by
        fin_cases j
        · exact absurd hc0 hj
        · exact hj
      rw [hc0, zero_smul, zero_add] at hcomb
      have hv20 : v₂ = 0 := (smul_eq_zero.mp hcomb).resolve_left hc1
      rw [hQ_eq, hv20, zero_mul, add_zero]
      exact sRank_mul_le_one hv₁ hu₁
    · have hv1_eq : v₁ = (-(c 0)⁻¹ * c 1) • v₂ := by
        have h1 : c 0 • v₁ = (-c 1) • v₂ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hcomb
        have h2' := congrArg ((c 0)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_smul] at h2'
        simpa [neg_mul] using h2'
      have hfac : Q = v₂ * ((-(c 0)⁻¹ * c 1) • u₁ + u₂) := by
        rw [hQ_eq, hv1_eq]; simp only [Algebra.smul_def]; ring
      rw [hfac]
      exact sRank_mul_le_one hv₂ (add_mem (Submodule.smul_mem _ _ hu₁) hu₂)
  omega

/-! ### Claim `cla:ideal-V`: radical membership of a `ℂ[V]` polynomial in `⟨P, Q⟩` -/

/-- Claim `cla:ideal-V`: let `V ≤ LinearForms n`, let `Q ∈ ℂ[V]` be an irreducible quadratic, let
`P = v₁ * ℓ₁ + v₂ * v` with `v₁, v₂, v ∈ V`, `v₁ ≠ 0`, `ℓ₁ ∈ LinearForms n \ V`, and let
`A ∈ ℂ[V]` satisfy `A ∈ √⟨P, Q⟩`. Then `A ∈ ⟨Q⟩`. -/
theorem mem_ideal_of_mem_radical_pair_of_mem_polySubalg {n : ℕ}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hV : V ≤ LinearForms n)
    {P Q A v₁ v₂ v ℓ₁ : MvPolynomial (Fin n) ℂ}
    (hQ_quad : Q.IsHomogeneous 2) (hQ_irr : Irreducible Q) (hQ_in : Q ∈ polySubalg V)
    (hv₁ : v₁ ∈ V) (hv₁0 : v₁ ≠ 0) (hv₂ : v₂ ∈ V) (hv : v ∈ V)
    (hℓ₁ : ℓ₁ ∈ LinearForms n) (hℓ₁_notV : ℓ₁ ∉ V)
    (hP_eq : P = v₁ * ℓ₁ + v₂ * v)
    (hA_in : A ∈ polySubalg V)
    (hA_rad : A ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical) :
    A ∈ Ideal.span ({Q} : Set (MvPolynomial (Fin n) ℂ)) := by
  -- Find a direction `w : Fin n → ℂ` killing `V` with `eval w ℓ₁ = 1`.
  obtain ⟨w, hw_V, hw_l1⟩ := exists_eval_eq_one_and_zero_on hV hℓ₁ hℓ₁_notV
  have heval_shift : ∀ {F : MvPolynomial (Fin n) ℂ}, F ∈ polySubalg V →
      ∀ (x : Fin n → ℂ) (t : ℂ), eval (x + t • w) F = eval x F := by
    intro F hF x t
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hF
    · intro a ha
      rw [eval_linearForm (hV ha), eval_linearForm (hV ha), dotProduct_add, dotProduct_smul,
        ← eval_linearForm (hV ha) w, hw_V a ha, smul_zero, add_zero]
    · intro c; simp
    · intro _ _ _ _ ha hb; rw [map_add, map_add, ha, hb]
    · intro _ _ _ _ ha hb; rw [map_mul, map_mul, ha, hb]
  -- Show `v₁ * A ∈ √⟨Q⟩ = ⟨Q⟩` by Nullstellensatz.
  have hv1A_rad : v₁ * A ∈ (Ideal.span ({Q} : Set (MvPolynomial (Fin n) ℂ))).radical := by
    refine mem_radical_span_of_eval_eq_zero fun x hx => ?_
    have hQx : eval x Q = 0 := hx Q rfl
    rw [map_mul]
    by_cases hv1x : eval x v₁ = 0
    · rw [hv1x, zero_mul]
    · let t : ℂ := -eval x P / eval x v₁
      let x' := x + t • w
      have hQx' : eval x' Q = 0 := by rw [heval_shift hQ_in x t, hQx]
      have hPx' : eval x' P = 0 := by
        have h1 : eval x' ℓ₁ = eval x ℓ₁ + t := by
          rw [eval_linearForm hℓ₁, dotProduct_add, dotProduct_smul, ← eval_linearForm hℓ₁ x,
            ← eval_linearForm hℓ₁ w, hw_l1, smul_eq_mul, mul_one]
        rw [hP_eq, map_add, map_mul, map_mul, heval_shift (Algebra.subset_adjoin hv₁) x t,
          heval_shift (Algebra.subset_adjoin hv₂) x t,
          heval_shift (Algebra.subset_adjoin hv) x t, h1]
        have hPx : eval x P = eval x v₁ * eval x ℓ₁ + eval x v₂ * eval x v := by
          rw [hP_eq, map_add, map_mul, map_mul]
        dsimp [t]
        rw [hPx]; field_simp; ring
      have hAx' : eval x' A = 0 :=
        eval_eq_zero_of_mem_radical_span hA_rad (by rintro _ (rfl | rfl); exacts [hPx', hQx'])
      rw [heval_shift hA_in x t] at hAx'
      rw [hAx', mul_zero]
  have hQ_prime := isPrime_ideal_span_irreducible hQ_irr
  rw [hQ_prime.radical] at hv1A_rad
  rcases hQ_prime.mem_or_mem hv1A_rad with hv1_mem | hA_mem
  · exfalso
    rw [Ideal.mem_span_singleton] at hv1_mem
    exact hv₁0 (eq_zero_of_dvd_of_deg_lt (hV hv₁) hQ_quad hQ_irr.ne_zero (by omega) hv1_mem)
  · exact hA_mem


/-! ### Claim 4.1 (`cla:case3-strong`): strengthening Case (iii) of `thm:structure` -/

/-- Inner claim in Case 1 of `cla:case3-strong`: if `P = v₁ ℓ₁ + v₂ ℓ₂` and `Q = v₁ u₁ + v₂ u₂`
are irreducible with `span {ℓ₁, ℓ₂} ∩ minSpace Q = ⊥` and `T ∈ √⟨P, Q⟩ ∩ ⟨v₁, v₂⟩`, then
`T = α • Q + v' * ℓ₁ + v'' * ℓ₂` for some `α : ℂ` and `v', v'' ∈ span {v₁, v₂}`. -/
private lemma structure_case_iii_strong_inner {n : ℕ}
    {P Q T v₁ v₂ ℓ₁ ℓ₂ u₁ u₂ : MvPolynomial (Fin n) ℂ}
    (hT : T.IsHomogeneous 2) (hP_irr : Irreducible P) (hQ_irr : Irreducible Q)
    (hv₁ : v₁ ∈ LinearForms n) (hv₂ : v₂ ∈ LinearForms n)
    (hℓ₁ : ℓ₁ ∈ LinearForms n) (hℓ₂ : ℓ₂ ∈ LinearForms n)
    (hu₁ : u₁ ∈ LinearForms n) (hu₂ : u₂ ∈ LinearForms n)
    (hP_eq : P = v₁ * ℓ₁ + v₂ * ℓ₂) (hQ_eq : Q = v₁ * u₁ + v₂ * u₂)
    (hTrad : T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical)
    (hT_id : T ∈ idealOf (Submodule.span ℂ ({v₁, v₂} : Set _)))
    (hdisj : Submodule.span ℂ ({ℓ₁, ℓ₂} : Set _) ⊓ minSpace Q = ⊥) :
    ∃ (α : ℂ) (v' v'' : MvPolynomial (Fin n) ℂ),
      v' ∈ Submodule.span ℂ ({v₁, v₂} : Set _) ∧
      v'' ∈ Submodule.span ℂ ({v₁, v₂} : Set _) ∧
      T = α • Q + v' * ℓ₁ + v'' * ℓ₂ := by
  have hQ : Q.IsHomogeneous 2 := by rw [hQ_eq]; exact (hv₁.mul hu₁).add (hv₂.mul hu₂)
  let L : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ ({ℓ₁, ℓ₂} : Set _)
  have hL : L ≤ LinearForms n := by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  let W : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ ({v₁, v₂} : Set _)
  have hW : W ≤ LinearForms n := by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  have hQL_irr : Irreducible (restrictPerp L hL Q) :=
    irreducible_restrictPerp_of_disjoint_minSpace hL hQ hQ_irr hdisj
  have hTL_rad : restrictPerp L hL T ∈
      (Ideal.span ({restrictPerp L hL Q} : Set (MvPolynomial (Fin n) ℂ))).radical := by
    rcases hTrad with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hm := Ideal.mem_map_of_mem (restrictPerp L hL).toRingHom hk
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Ideal.map_span] at hm
    have hle : Ideal.span ((restrictPerp L hL).toRingHom '' {P, Q}) ≤
        Ideal.span {restrictPerp L hL Q} := by
      rw [Ideal.span_le]
      rintro _ ⟨q, hq | hq, rfl⟩
      · rw [hq]
        have hPL : restrictPerp L hL P = 0 := by
          rw [restrictPerp_eq_zero_iff hL, hP_eq]
          exact Ideal.add_mem _
            (Ideal.mul_mem_left _ v₁
              (Ideal.subset_span (Submodule.subset_span (Set.mem_insert _ _))))
            (Ideal.mul_mem_left _ v₂
              (Ideal.subset_span (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
        change restrictPerp L hL P ∈ _
        rw [hPL]; exact zero_mem _
      · rw [hq]; exact Ideal.subset_span rfl
    exact hle hm
  rw [(isPrime_ideal_span_irreducible hQL_irr).radical, Ideal.mem_span_singleton] at hTL_rad
  obtain ⟨α, hα⟩ := exists_smul_eq_of_dvd_same_deg (restrictPerp_isHomogeneous hL hT)
    (restrictPerp_isHomogeneous hL hQ) hQL_irr.ne_zero hTL_rad
  let T' : MvPolynomial (Fin n) ℂ := T - α • Q
  have hT'_quad : T'.IsHomogeneous 2 := hT.sub (Submodule.smul_mem (QuadForms n) α hQ)
  have hT'_inL : T' ∈ idealOf L := by
    rw [← restrictPerp_eq_zero_iff hL, map_sub, map_smul, hα, sub_self]
  obtain ⟨w', hw'_lin, w'', hw''_lin, hT'_eq⟩ :=
    exists_quad_eq_mul_add_mul_of_mem_ideal_pair hT'_quad hℓ₁ hℓ₂ hT'_inL
  -- Reduce `T' = ℓ₁ * w' + ℓ₂ * w'' ∈ idealOf W` modulo `W`.
  have hT'_inW : T' ∈ idealOf W := by
    have hQ_inW : Q ∈ idealOf W := by
      rw [hQ_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right u₁ _ (Ideal.subset_span (Submodule.subset_span (Set.mem_insert _ _))))
        (Ideal.mul_mem_right u₂ _
          (Ideal.subset_span (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
    exact Ideal.sub_mem _ hT_id (by rw [← C_mul']; exact Ideal.mul_mem_left _ (C α) hQ_inW)
  have hmodW : restrictPerp W hW ℓ₁ * restrictPerp W hW w' =
      -(restrictPerp W hW ℓ₂ * restrictPerp W hW w'') := by
    have h0 : restrictPerp W hW T' = 0 := (restrictPerp_eq_zero_iff hW T').mpr hT'_inW
    rw [hT'_eq, map_add, map_mul, map_mul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hW_le_msQ : W ≤ minSpace Q := by
    rw [minSpace_eq_span_four_of_irreducible hQ_irr hv₁ hv₂ hu₁ hu₂ hQ_eq]
    exact Submodule.span_mono (by rintro _ (rfl | rfl) <;> simp)
  have hLW_disj : L ⊓ W = ⊥ := eq_bot_iff.mpr ((inf_le_inf_left L hW_le_msQ).trans hdisj.le)
  have hℓ_li : LinearIndependent ℂ ![ℓ₁, ℓ₂] :=
    linearIndependent_pair_of_irreducible_sum hP_irr hℓ₁ hℓ₂ hv₁ hv₂
      (by rw [hP_eq]; ring)
  have hℓbar_li : LinearIndependent ℂ ![restrictPerp W hW ℓ₁, restrictPerp W hW ℓ₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcomb : restrictPerp W hW (c 0 • ℓ₁ + c 1 • ℓ₂) = 0 := by
      simpa [Fin.sum_univ_two, map_add, map_smul] using hc
    have hmemW : c 0 • ℓ₁ + c 1 • ℓ₂ ∈ W :=
      mem_of_mem_idealOf_of_linear hW (add_mem (Submodule.smul_mem _ _ hℓ₁)
        (Submodule.smul_mem _ _ hℓ₂)) ((restrictPerp_eq_zero_iff hW _).mp hcomb)
    have hmemL : c 0 • ℓ₁ + c 1 • ℓ₂ ∈ L :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have h0 : c 0 • ℓ₁ + c 1 • ℓ₂ = 0 := by
      have : c 0 • ℓ₁ + c 1 • ℓ₂ ∈ L ⊓ W := ⟨hmemL, hmemW⟩
      rwa [hLW_disj, Submodule.mem_bot] at this
    exact (Fintype.linearIndependent_iff.mp hℓ_li) c (by simpa [Fin.sum_univ_two] using h0)
  have hℓ1bar_ne : restrictPerp W hW ℓ₁ ≠ 0 := by
    intro h0; have :=
      (Fintype.linearIndependent_iff.mp hℓbar_li) ![1, 0] (by simp [h0]) 0; simp at this
  have hℓ2bar_ne : restrictPerp W hW ℓ₂ ≠ 0 := by
    intro h0; have :=
      (Fintype.linearIndependent_iff.mp hℓbar_li) ![0, 1] (by simp [h0]) 1; simp at this
  have hℓ2bar_prime : Prime (restrictPerp W hW ℓ₂) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_of_mem_linearForms (restrictPerp_isHomogeneous hW hℓ₂) hℓ2bar_ne)
  have hℓ2_not_ℓ1 : ¬ (restrictPerp W hW ℓ₂ ∣ restrictPerp W hW ℓ₁) := by
    intro hdvd
    obtain ⟨c, hc⟩ := exists_smul_eq_of_dvd_same_deg (restrictPerp_isHomogeneous hW hℓ₁)
      (restrictPerp_isHomogeneous hW hℓ₂) hℓ2bar_ne hdvd
    have := (Fintype.linearIndependent_iff.mp hℓbar_li) ![1, -c] (by
      simp [Fin.sum_univ_two, hc]) 0
    simp at this
  have hdvd_w' : restrictPerp W hW ℓ₂ ∣ restrictPerp W hW w' :=
    (hℓ2bar_prime.dvd_or_dvd ⟨-restrictPerp W hW w'', by rw [hmodW]; ring⟩).resolve_left hℓ2_not_ℓ1
  obtain ⟨β', hβ'⟩ := exists_smul_eq_of_dvd_same_deg (restrictPerp_isHomogeneous hW hw'_lin)
    (restrictPerp_isHomogeneous hW hℓ₂) hℓ2bar_ne hdvd_w'
  have hw''_bar : restrictPerp W hW w'' = (-β') • restrictPerp W hW ℓ₁ := by
    have hmul : restrictPerp W hW ℓ₂ * (restrictPerp W hW w'' + β' • restrictPerp W hW ℓ₁) = 0 := by
      rw [hβ'] at hmodW
      have h1 : restrictPerp W hW ℓ₂ * (restrictPerp W hW w'' + β' • restrictPerp W hW ℓ₁) =
          restrictPerp W hW ℓ₂ * restrictPerp W hW w'' +
            restrictPerp W hW ℓ₁ * (β' • restrictPerp W hW ℓ₂) := by
        simp only [Algebra.smul_def]; ring
      rw [h1, hmodW]; ring
    have h0 := (mul_eq_zero.mp hmul).resolve_left hℓ2bar_ne
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
  let v' : MvPolynomial (Fin n) ℂ := w' - β' • ℓ₂
  let v'' : MvPolynomial (Fin n) ℂ := w'' - (-β') • ℓ₁
  have hv'_W : v' ∈ W := mem_of_mem_idealOf_of_linear hW
    (sub_mem hw'_lin (Submodule.smul_mem _ _ hℓ₂))
    ((restrictPerp_eq_zero_iff hW _).mp (by simp [v', hβ']))
  have hv''_W : v'' ∈ W := mem_of_mem_idealOf_of_linear hW
    (sub_mem hw''_lin (Submodule.smul_mem _ _ hℓ₁))
    ((restrictPerp_eq_zero_iff hW _).mp (by simp [v'', hw''_bar]))
  refine ⟨α, v', v'', hv'_W, hv''_W, ?_⟩
  have hT'_rew : T - α • Q = v' * ℓ₁ + v'' * ℓ₂ := by
    change T' = v' * ℓ₁ + v'' * ℓ₂
    rw [hT'_eq]; simp only [v', v'', Algebra.smul_def, map_neg]; ring
  linear_combination hT'_rew

/-- **Claim 4.1 (`cla:case3-strong`)**: let `P, Q, T` be homogeneous quadratics with `P, Q`
irreducible, `T ∈ √⟨P, Q⟩`, `T ∉ span {P, Q}`, `P, Q, T ∈ ⟨v₁, v₂⟩`, and `Lin(P) ⊈ Lin(Q)`.
Then there exist `v₁', v₂' ∈ span {v₁, v₂}`, linear forms `ℓ, u`, and scalars `cQ, cT ≠ 0`,
`α, β ∈ ℂ` such that `P = v₁' * ℓ + v₂' ^ 2`, `cQ • Q = v₁' * u - v₂' ^ 2`, and
`cT • T = v₂' * (ℓ + u) + α • P + β • Q`. -/
theorem structure_case_iii_strong {n : ℕ} {P Q T v₁ v₂ : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous 2) (hQ : Q.IsHomogeneous 2) (hT : T.IsHomogeneous 2)
    (hP_irr : Irreducible P) (hQ_irr : Irreducible Q)
    (hTrad : T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical)
    (hnot1 : ¬ StructureCaseI P Q T)
    (hv₁ : v₁ ∈ LinearForms n) (hv₂ : v₂ ∈ LinearForms n)
    (hP_id : P ∈ idealOf (Submodule.span ℂ ({v₁, v₂} : Set _)))
    (hQ_id : Q ∈ idealOf (Submodule.span ℂ ({v₁, v₂} : Set _)))
    (hT_id : T ∈ idealOf (Submodule.span ℂ ({v₁, v₂} : Set _)))
    (hMS : ¬ minSpace P ≤ minSpace Q) :
    ∃ (v₁' v₂' ℓ u : MvPolynomial (Fin n) ℂ) (cQ cT α β : ℂ),
      v₁' ∈ Submodule.span ℂ ({v₁, v₂} : Set _) ∧
      v₂' ∈ Submodule.span ℂ ({v₁, v₂} : Set _) ∧
      ℓ ∈ LinearForms n ∧ u ∈ LinearForms n ∧
      cQ ≠ 0 ∧ cT ≠ 0 ∧
      P = v₁' * ℓ + v₂' ^ 2 ∧
      cQ • Q = v₁' * u - v₂' ^ 2 ∧
      cT • T = v₂' * (ℓ + u) + α • P + β • Q := by
  let W : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ ({v₁, v₂} : Set _)
  have hW : W ≤ LinearForms n := by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  let V : Submodule ℂ (MvPolynomial (Fin n) ℂ) := minSpace Q
  have hV : V ≤ LinearForms n := minSpace_le_linearForms hQ
  obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hP_eq⟩ :=
    exists_quad_eq_mul_add_mul_of_mem_ideal_pair hP hv₁ hv₂ hP_id
  obtain ⟨u₁, hu₁, u₂, hu₂, hQ_eq⟩ :=
    exists_quad_eq_mul_add_mul_of_mem_ideal_pair hQ hv₁ hv₂ hQ_id
  have hV_eq : V = Submodule.span ℂ ({v₁, v₂, u₁, u₂} : Set _) :=
    minSpace_eq_span_four_of_irreducible hQ_irr hv₁ hv₂ hu₁ hu₂ hQ_eq
  have hW_le_V : W ≤ V := by
    rw [hV_eq]; exact Submodule.span_mono (by rintro _ (rfl | rfl) <;> simp)
  have hv_li : LinearIndependent ℂ ![v₁, v₂] :=
    linearIndependent_pair_of_irreducible_sum hQ_irr hv₁ hv₂ hu₁ hu₂ hQ_eq
  -- Split into Case 1 (`span {ℓ₁, ℓ₂} ∩ V = ⊥`) and Case 2 (`span {ℓ₁, ℓ₂} ∩ V ≠ ⊥`).
  by_cases hdisj : Submodule.span ℂ ({ℓ₁, ℓ₂} : Set _) ⊓ V = ⊥
  · -- Case 1: derive a contradiction!
    exfalso
    -- WLOG `u₁ ∉ W`: since `finrank V ≥ 3` and `finrank W ≤ 2`, at least one of `u₁, u₂ ∉ W`.
    have hu_notW : u₁ ∉ W ∨ u₂ ∉ W := by
      by_contra hboth
      push Not at hboth
      have hV_le_W : V ≤ W := by
        rw [hV_eq, Submodule.span_le]
        rintro _ (rfl | rfl | rfl | rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        · exact hboth.1
        · exact hboth.2
      have := finiteDimensional_of_le_linearForms hW
      have hW_dim : Module.finrank ℂ W ≤ 2 := by
        classical
        let s : Finset (MvPolynomial (Fin n) ℂ) := {v₁, v₂}
        have hcoe : (s : Set (MvPolynomial (Fin n) ℂ)) = {v₁, v₂} := by simp [s]
        change Module.finrank ℂ (Submodule.span ℂ ({v₁, v₂} : Set _)) ≤ 2
        rw [← hcoe]
        exact (finrank_span_finset_le_card s).trans
          ((Finset.card_insert_le _ _).trans (by simp))
      have hV_dim : 3 ≤ Module.finrank ℂ V := by
        have hsr := (irreducible_iff_two_le_sRank hQ).mp hQ_irr
        rw [sRank_eq_rank_quadMatrix hQ, ← finrank_minSpace_eq_rank hQ] at hsr
        change 3 ≤ Module.finrank ℂ (minSpace Q)
        omega
      have hle := Submodule.finrank_mono hV_le_W
      omega
    -- Reduce to the symmetric helper assuming `u₁ ∉ W`.
    suffices hcase1 : ∀ {v₁ v₂ ℓ₁ ℓ₂ u₁ u₂ : MvPolynomial (Fin n) ℂ},
        v₁ ∈ LinearForms n → v₂ ∈ LinearForms n → ℓ₁ ∈ LinearForms n → ℓ₂ ∈ LinearForms n →
        u₁ ∈ LinearForms n → u₂ ∈ LinearForms n →
        P = v₁ * ℓ₁ + v₂ * ℓ₂ → Q = v₁ * u₁ + v₂ * u₂ →
        T ∈ idealOf (Submodule.span ℂ ({v₁, v₂} : Set _)) →
        Submodule.span ℂ ({ℓ₁, ℓ₂} : Set _) ⊓ V = ⊥ →
        u₁ ∉ Submodule.span ℂ ({v₁, v₂} : Set _) → False by
      rcases hu_notW with hu1 | hu2
      · exact hcase1 hv₁ hv₂ hℓ₁ hℓ₂ hu₁ hu₂ hP_eq hQ_eq hT_id hdisj hu1
      · exact hcase1 hv₂ hv₁ hℓ₂ hℓ₁ hu₂ hu₁ (by rw [hP_eq, add_comm])
          (by rw [hQ_eq, add_comm]) (by simpa [Set.pair_comm] using hT_id)
          (by simpa [Set.pair_comm] using hdisj) (by simpa [W, Set.pair_comm] using hu2)
    intro v₁ v₂ ℓ₁ ℓ₂ u₁ u₂ hv₁ hv₂ hℓ₁ hℓ₂ hu₁ hu₂ hP_eq hQ_eq hT_id hdisj hu1_notW
    obtain ⟨α, v', v'', hv'_W, hv''_W, hT_eq⟩ :=
      structure_case_iii_strong_inner hT hP_irr hQ_irr hv₁ hv₂ hℓ₁ hℓ₂ hu₁ hu₂ hP_eq hQ_eq
        hTrad hT_id hdisj
    have hv_li' : LinearIndependent ℂ ![v₁, v₂] :=
      linearIndependent_pair_of_irreducible_sum hQ_irr hv₁ hv₂ hu₁ hu₂ hQ_eq
    have hℓ_li' : LinearIndependent ℂ ![ℓ₁, ℓ₂] :=
      linearIndependent_pair_of_irreducible_sum hP_irr hℓ₁ hℓ₂ hv₁ hv₂ (by rw [hP_eq]; ring)
    -- Show `![u₁, v₁, v₂, ℓ₁, ℓ₂]` are linearly independent.
    have h5_li : LinearIndependent ℂ ![u₁, v₁, v₂, ℓ₁, ℓ₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcomb : c 0 • u₁ + c 1 • v₁ + c 2 • v₂ + c 3 • ℓ₁ + c 4 • ℓ₂ = 0 := by
        simpa [Fin.sum_univ_five, add_assoc] using hc
      have hV_mem : c 0 • u₁ + c 1 • v₁ + c 2 • v₂ ∈ V := by
        change c 0 • u₁ + c 1 • v₁ + c 2 • v₂ ∈ minSpace Q
        rw [minSpace_eq_span_four_of_irreducible hQ_irr hv₁ hv₂ hu₁ hu₂ hQ_eq]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl))))
      have hL_mem : (-(c 3)) • ℓ₁ + (-(c 4)) • ℓ₂ ∈ Submodule.span ℂ ({ℓ₁, ℓ₂} : Set _) :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      have heq : c 0 • u₁ + c 1 • v₁ + c 2 • v₂ = (-(c 3)) • ℓ₁ + (-(c 4)) • ℓ₂ := by
        simp only [Algebra.smul_def, map_neg] at hcomb ⊢
        linear_combination hcomb
      have hboth0 : c 0 • u₁ + c 1 • v₁ + c 2 • v₂ = 0 := by
        have : c 0 • u₁ + c 1 • v₁ + c 2 • v₂ ∈ Submodule.span ℂ ({ℓ₁, ℓ₂} : Set _) ⊓ V :=
          ⟨heq ▸ hL_mem, hV_mem⟩
        rwa [hdisj, Submodule.mem_bot] at this
      have hL0 : c 3 • ℓ₁ + c 4 • ℓ₂ = 0 := by linear_combination hcomb - hboth0
      have hc3 : c 3 = 0 := (Fintype.linearIndependent_iff.mp hℓ_li') ![c 3, c 4]
        (by simpa [Fin.sum_univ_two] using hL0) 0
      have hc4 : c 4 = 0 := (Fintype.linearIndependent_iff.mp hℓ_li') ![c 3, c 4]
        (by simpa [Fin.sum_univ_two] using hL0) 1
      have hc0 : c 0 = 0 := by
        by_contra h0
        apply hu1_notW
        have hu1_eq : u₁ = (-(c 0)⁻¹ * c 1) • v₁ + (-(c 0)⁻¹ * c 2) • v₂ := by
          have h1 : c 0 • u₁ = (-c 1) • v₁ + (-c 2) • v₂ := by
            simp only [Algebra.smul_def, map_neg] at hboth0 ⊢
            linear_combination hboth0
          have h2 := congrArg ((c 0)⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ h0, one_smul, smul_add, smul_smul, smul_smul] at h2
          simpa [neg_mul] using h2
        rw [hu1_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      have hv0 : c 1 • v₁ + c 2 • v₂ = 0 := by simpa [hc0] using hboth0
      have hc1 : c 1 = 0 := (Fintype.linearIndependent_iff.mp hv_li') ![c 1, c 2]
        (by simpa [Fin.sum_univ_two] using hv0) 0
      have hc2 : c 2 = 0 := (Fintype.linearIndependent_iff.mp hv_li') ![c 1, c 2]
        (by simpa [Fin.sum_univ_two] using hv0) 1
      intro i; fin_cases i <;> assumption
    -- Now `T' := T - α • Q = v' * ℓ₁ + v'' * ℓ₂ ∈ √⟨P, Q⟩ ⊆ ⟨v₂, u₁, ℓ₁⟩`.
    let U3 : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ ({v₂, u₁, ℓ₁} : Set _)
    have hU3 : U3 ≤ LinearForms n := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl) <;> assumption
    have hP_U3 : P ∈ idealOf U3 := by
      rw [hP_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ v₁ (Ideal.subset_span (Submodule.subset_span (Or.inr (Or.inr rfl)))))
        (Ideal.mul_mem_right ℓ₂ _ (Ideal.subset_span (Submodule.subset_span (Or.inl rfl))))
    have hQ_U3 : Q ∈ idealOf U3 := by
      rw [hQ_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ v₁ (Ideal.subset_span (Submodule.subset_span (Or.inr (Or.inl rfl)))))
        (Ideal.mul_mem_right u₂ _ (Ideal.subset_span (Submodule.subset_span (Or.inl rfl))))
    have hT_U3 : T ∈ idealOf U3 := by
      have hrad : (Ideal.span ({P, Q} : Set _)).radical ≤ idealOf U3 := by
        rw [← (isPrime_idealOf hU3).radical]
        exact Ideal.radical_mono (by rw [Ideal.span_le]; rintro _ (rfl | rfl) <;> assumption)
      exact hrad hTrad
    have hv''l2_U3 : v'' * ℓ₂ ∈ idealOf U3 := by
      have h1 : v'' * ℓ₂ = T - α • Q - v' * ℓ₁ := by linear_combination -hT_eq
      rw [h1]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ hT_U3
          (by rw [← C_mul']; exact Ideal.mul_mem_left _ (C α) hQ_U3))
        (Ideal.mul_mem_left _ v' (Ideal.subset_span (Submodule.subset_span (Or.inr (Or.inr rfl)))))
    have hℓ2_notU3 : ℓ₂ ∉ idealOf U3 := by
      intro hmem
      have hmem' : ℓ₂ ∈ U3 := mem_of_mem_idealOf_of_linear hU3 hℓ₂ hmem
      have hex : ∃ a b c : ℂ, ℓ₂ = a • v₂ + b • u₁ + c • ℓ₁ := by
        dsimp only [U3] at hmem'
        rw [Submodule.mem_span_insert] at hmem'
        rcases hmem' with ⟨a, y, hy, rfl⟩
        rcases Submodule.mem_span_pair.mp hy with ⟨b, c, rfl⟩
        exact ⟨a, b, c, by ring⟩
      rcases hex with ⟨a, b, c, heq⟩
      have h0 := (Fintype.linearIndependent_iff.mp h5_li) ![b, 0, a, c, -1] (by
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_smul, add_zero, neg_one_smul]; linear_combination -heq) 4
      simp at h0
    have hv''_U3 : v'' ∈ U3 :=
      mem_of_mem_idealOf_of_linear hU3 (by
        rcases Submodule.mem_span_pair.mp hv''_W with ⟨a, b, rfl⟩
        exact add_mem (Submodule.smul_mem _ _ hv₁) (Submodule.smul_mem _ _ hv₂))
        (((isPrime_idealOf hU3).mem_or_mem hv''l2_U3).resolve_right hℓ2_notU3)
    -- Write `v'' = β'' • v₂` and `v' = γ' • v₁ + δ • v₂`.
    rcases Submodule.mem_span_pair.mp hv''_W with ⟨a'', β'', hv''_eq⟩
    have ha''0 : a'' = 0 := by
      have hex : ∃ a b c : ℂ, v'' = a • v₂ + b • u₁ + c • ℓ₁ := by
        dsimp only [U3] at hv''_U3
        rw [Submodule.mem_span_insert] at hv''_U3
        rcases hv''_U3 with ⟨a, y, hy, rfl⟩
        rcases Submodule.mem_span_pair.mp hy with ⟨b, c, rfl⟩
        exact ⟨a, b, c, by ring⟩
      rcases hex with ⟨a, b, c, heq⟩
      have h0 := (Fintype.linearIndependent_iff.mp h5_li) ![b, -a'', a - β'', c, 0] (by
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Algebra.smul_def, map_neg, map_sub, map_zero, zero_mul, add_zero]
        simp only [Algebra.smul_def] at hv''_eq heq
        linear_combination -(heq + hv''_eq)) 1
      simpa using h0
    rw [ha''0, zero_smul, zero_add] at hv''_eq
    rcases Submodule.mem_span_pair.mp hv'_W with ⟨γ', δ, hv'_eq⟩
    let γ : ℂ := γ' - β''
    have hT''_eq : T - α • Q - β'' • P = (γ • v₁ + δ • v₂) * ℓ₁ := by
      rw [hT_eq, hP_eq, ← hv'_eq, ← hv''_eq]
      simp only [γ, Algebra.smul_def, map_sub]; ring
    have hγδ : γ ≠ 0 ∨ δ ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hnot1
      refine Submodule.mem_span_pair.mpr ⟨β'', α, ?_⟩
      have hT0 : T - α • Q - β'' • P = 0 := by rw [hT''_eq, h0.1, h0.2]; simp
      linear_combination -hT0
    -- Construct a common root `x` of `P, Q` with `eval x (T - α • Q - β'' • P) ≠ 0`.
    have h5_lin : ∀ k : Fin 5, (![u₁, v₁, v₂, ℓ₁, ℓ₂] k) ∈ LinearForms n := fun k => by
      fin_cases k <;> assumption
    by_cases hu2_in : u₂ ∈ Submodule.span ℂ ({u₁, v₁, v₂} : Set _)
    · have hex : ∃ c₁ c₂ c₃ : ℂ, u₂ = c₁ • u₁ + c₂ • v₁ + c₃ • v₂ := by
        rw [Submodule.mem_span_insert] at hu2_in
        rcases hu2_in with ⟨c₁, y, hy, rfl⟩
        rcases Submodule.mem_span_pair.mp hy with ⟨c₂, c₃, rfl⟩
        exact ⟨c₁, c₂, c₃, by ring⟩
      rcases hex with ⟨c₁, c₂, c₃, hu2_eq⟩
      -- Pick `λ : ℂ` with `γ * λ + δ ≠ 0` and `λ + c₁ ≠ 0`.
      have hlam_ex : ∃ lam : ℂ, γ * lam + δ ≠ 0 ∧ lam + c₁ ≠ 0 := by
        -- At most two values are forbidden, so one of `0, 1, 2` works!
        by_contra hall
        push Not at hall
        have hbad : ∀ t : ℂ, (γ * t + δ = 0) ∨ (t + c₁ = 0) := fun t => by
          by_cases h1 : γ * t + δ = 0
          · exact Or.inl h1
          · exact Or.inr (hall t h1)
        rcases hbad 0 with h0 | h0 <;> rcases hbad 1 with h1 | h1 <;> rcases hbad 2 with h2 | h2
        · rcases hγδ with hγ | hδ
          · exact hγ (by linear_combination h1 - h0)
          · exact hδ (by linear_combination h0)
        · rcases hγδ with hγ | hδ
          · exact hγ (by linear_combination h1 - h0)
          · exact hδ (by linear_combination h0)
        · rcases hγδ with hγ | hδ
          · exact hγ (by linear_combination (h2 - h0) / 2)
          · exact hδ (by linear_combination h0)
        · exact one_ne_zero (by linear_combination h2 - h1)
        · rcases hγδ with hγ | hδ
          · exact hγ (by linear_combination h2 - h1)
          · exact hδ (by linear_combination 2 * h1 - h2)
        · exact two_ne_zero (show (2 : ℂ) = 0 by linear_combination h2 - h0)
        · exact one_ne_zero (by linear_combination h1 - h0)
        · exact one_ne_zero (by linear_combination h1 - h0)
      obtain ⟨lam, hlam1, hlam2⟩ := hlam_ex
      let u1val : ℂ := -(c₂ * lam + c₃) / (lam + c₁)
      obtain ⟨x, hx⟩ := exists_eval_assign_of_linearIndependent h5_lin h5_li
        ![u1val, lam, 1, 1, -lam]
      have hxu1 : eval x u₁ = u1val := hx 0
      have hxv1 : eval x v₁ = lam := hx 1
      have hxv2 : eval x v₂ = 1 := hx 2
      have hxl1 : eval x ℓ₁ = 1 := hx 3
      have hxl2 : eval x ℓ₂ = -lam := hx 4
      have hPx : eval x P = 0 := by rw [hP_eq]; simp [hxv1, hxv2, hxl1, hxl2]
      have hQx : eval x Q = 0 := by
        rw [hQ_eq, hu2_eq]
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_mul, eval_C,
          hxu1, hxv1, hxv2]
        dsimp [u1val]; field_simp; ring
      have hTx := eval_eq_zero_of_mem_radical_span hTrad (x := x) (by
        rintro _ (rfl | rfl); exacts [hPx, hQx])
      have hT''x : eval x (T - α • Q - β'' • P) = γ * lam + δ := by
        rw [hT''_eq]
        simp [Algebra.smul_def, hxv1, hxv2, hxl1]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_mul, eval_C,
        hTx, hQx, hPx, mul_zero, sub_zero] at hT''x
      exact hlam1 hT''x.symm
    · -- `u₂ ∉ span {u₁, v₁, v₂}`, so `![u₂, u₁, v₁, v₂, ℓ₁, ℓ₂]` are linearly independent!
      have h6_li : LinearIndependent ℂ ![u₂, u₁, v₁, v₂, ℓ₁, ℓ₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hcomb : c 0 • u₂ + c 1 • u₁ + c 2 • v₁ + c 3 • v₂ + c 4 • ℓ₁ + c 5 • ℓ₂ = 0 := by
          simpa [Fin.sum_univ_six, add_assoc] using hc
        have hV_mem : c 0 • u₂ + c 1 • u₁ + c 2 • v₁ + c 3 • v₂ ∈ V := by
          change c 0 • u₂ + c 1 • u₁ + c 2 • v₁ + c 3 • v₂ ∈ minSpace Q
          rw [minSpace_eq_span_four_of_irreducible hQ_irr hv₁ hv₂ hu₁ hu₂ hQ_eq]
          exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl))))))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl))))
        have hL_mem : (-(c 4)) • ℓ₁ + (-(c 5)) • ℓ₂ ∈ Submodule.span ℂ ({ℓ₁, ℓ₂} : Set _) :=
          Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        have heq : c 0 • u₂ + c 1 • u₁ + c 2 • v₁ + c 3 • v₂ = (-(c 4)) • ℓ₁ + (-(c 5)) • ℓ₂ := by
          simp only [Algebra.smul_def, map_neg] at hcomb ⊢
          linear_combination hcomb
        have hV0 : c 0 • u₂ + c 1 • u₁ + c 2 • v₁ + c 3 • v₂ = 0 := by
          have : c 0 • u₂ + c 1 • u₁ + c 2 • v₁ + c 3 • v₂ ∈
              Submodule.span ℂ ({ℓ₁, ℓ₂} : Set _) ⊓ V := ⟨heq ▸ hL_mem, hV_mem⟩
          rwa [hdisj, Submodule.mem_bot] at this
        have hc0 : c 0 = 0 := by
          by_contra h0
          apply hu2_in
          have hu2_eq : u₂ = (-(c 0)⁻¹ * c 1) • u₁ + (-(c 0)⁻¹ * c 2) • v₁ +
              (-(c 0)⁻¹ * c 3) • v₂ := by
            have h1 : c 0 • u₂ = (-c 1) • u₁ + (-c 2) • v₁ + (-c 3) • v₂ := by
              simp only [Algebra.smul_def, map_neg] at hV0 ⊢
              linear_combination hV0
            have h2 := congrArg ((c 0)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ h0, one_smul, smul_add, smul_add, smul_smul,
              smul_smul, smul_smul] at h2
            simpa [neg_mul] using h2
          rw [hu2_eq]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr rfl))))
        have h50 := (Fintype.linearIndependent_iff.mp h5_li) ![c 1, c 2, c 3, c 4, c 5] (by
          simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hc0, zero_smul, zero_add] at hcomb
          simpa [add_assoc] using hcomb)
        intro i
        fin_cases i
        · exact hc0
        · exact h50 0
        · exact h50 1
        · exact h50 2
        · exact h50 3
        · exact h50 4
      have h6_lin : ∀ k : Fin 6, (![u₂, u₁, v₁, v₂, ℓ₁, ℓ₂] k) ∈ LinearForms n := fun k => by
        fin_cases k <;> assumption
      have hlam_ex : ∃ lam : ℂ, γ * lam + δ ≠ 0 := by
        rcases hγδ with hγ | hδ
        · by_cases h0 : δ = 0
          · exact ⟨1, by simp [h0, hγ]⟩
          · exact ⟨0, by simp [h0]⟩
        · exact ⟨0, by simp [hδ]⟩
      obtain ⟨lam, hlam1⟩ := hlam_ex
      obtain ⟨x, hx⟩ := exists_eval_assign_of_linearIndependent h6_lin h6_li
        ![0, 0, lam, 1, 1, -lam]
      have hxu2 : eval x u₂ = 0 := hx 0
      have hxu1 : eval x u₁ = 0 := hx 1
      have hxv1 : eval x v₁ = lam := hx 2
      have hxv2 : eval x v₂ = 1 := hx 3
      have hxl1 : eval x ℓ₁ = 1 := hx 4
      have hxl2 : eval x ℓ₂ = -lam := hx 5
      have hPx : eval x P = 0 := by rw [hP_eq]; simp [hxv1, hxv2, hxl1, hxl2]
      have hQx : eval x Q = 0 := by rw [hQ_eq]; simp [hxu1, hxu2]
      have hTx := eval_eq_zero_of_mem_radical_span hTrad (x := x) (by
        rintro _ (rfl | rfl); exacts [hPx, hQx])
      have hT''x : eval x (T - α • Q - β'' • P) = γ * lam + δ := by
        rw [hT''_eq]
        simp [Algebra.smul_def, hxv1, hxv2, hxl1]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_mul, eval_C,
        hTx, hQx, hPx, mul_zero, sub_zero] at hT''x
      exact hlam1 hT''x.symm
  · -- Case 2: `span {ℓ₁, ℓ₂} ∩ V ≠ ⊥`. First align basis of `W` so `P = w₁ ℓ₁' + w₂ v`,
    -- `Q = w₁ u₁' + w₂ u₂'` with `w₁, w₂ ∈ W`, `ℓ₁' ∉ V`, `v ∈ V`, and `u₁' ∉ W`.
    have halign : ∃ w₁ w₂ ℓ₁' v u₁' u₂' : MvPolynomial (Fin n) ℂ,
        w₁ ∈ W ∧ w₂ ∈ W ∧ ℓ₁' ∈ LinearForms n ∧ v ∈ V ∧ u₁' ∈ LinearForms n ∧ u₂' ∈ LinearForms n ∧
        ℓ₁' ∉ V ∧ u₁' ∉ W ∧
        P = w₁ * ℓ₁' + w₂ * v ∧ Q = w₁ * u₁' + w₂ * u₂' ∧
        Submodule.span ℂ ({w₁, w₂} : Set _) = W := by
      -- Since `¬ minSpace P ≤ V` and `v₁, v₂ ∈ V`, at least one of `ℓ₁, ℓ₂` is not in `V`.
      have hℓ_notV : ℓ₁ ∉ V ∨ ℓ₂ ∉ V := by
        by_contra hboth; push Not at hboth
        apply hMS
        rw [minSpace_eq_span_four_of_irreducible hP_irr hv₁ hv₂ hℓ₁ hℓ₂ hP_eq, Submodule.span_le]
        rintro _ (rfl | rfl | rfl | rfl)
        · exact hW_le_V (Submodule.subset_span (Set.mem_insert _ _))
        · exact hW_le_V (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
        · exact hboth.1
        · exact hboth.2
      have hu_notW : u₁ ∉ W ∨ u₂ ∉ W := by
        by_contra hboth; push Not at hboth
        have hV_le_W : V ≤ W := by
          rw [hV_eq, Submodule.span_le]
          rintro _ (rfl | rfl | rfl | rfl)
          · exact Submodule.subset_span (Set.mem_insert _ _)
          · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
          · exact hboth.1
          · exact hboth.2
        have := finiteDimensional_of_le_linearForms hW
        have hW_dim : Module.finrank ℂ W ≤ 2 := by
          classical
          let s : Finset (MvPolynomial (Fin n) ℂ) := {v₁, v₂}
          have hcoe : (s : Set (MvPolynomial (Fin n) ℂ)) = {v₁, v₂} := by simp [s]
          change Module.finrank ℂ (Submodule.span ℂ ({v₁, v₂} : Set _)) ≤ 2
          rw [← hcoe]
          exact (finrank_span_finset_le_card s).trans
            ((Finset.card_insert_le _ _).trans (by simp))
        have hV_dim : 3 ≤ Module.finrank ℂ V := by
          have hsr := (irreducible_iff_two_le_sRank hQ).mp hQ_irr
          rw [sRank_eq_rank_quadMatrix hQ, ← finrank_minSpace_eq_rank hQ] at hsr
          change 3 ≤ Module.finrank ℂ (minSpace Q); omega
        have := Submodule.finrank_mono hV_le_W; omega
      -- Helper: given a basis `(a₁, a₂)` of `W` with `P = a₁ l₁ + a₂ l₂`, `Q = a₁ r₁ + a₂ r₂`,
      -- `l₁ ∉ V`, `r₁ ∉ W`, and `span {l₁, l₂} ∩ V ≠ ⊥`, eliminate `l₁` from `l₂`.
      have helim : ∀ {a₁ a₂ l₁ l₂ r₁ r₂ : MvPolynomial (Fin n) ℂ},
          a₁ ∈ W → a₂ ∈ W → l₁ ∈ LinearForms n → l₂ ∈ LinearForms n →
          r₁ ∈ LinearForms n → r₂ ∈ LinearForms n →
          l₁ ∉ V → r₁ ∉ W →
          P = a₁ * l₁ + a₂ * l₂ → Q = a₁ * r₁ + a₂ * r₂ →
          Submodule.span ℂ ({a₁, a₂} : Set _) = W →
          Submodule.span ℂ ({l₁, l₂} : Set _) ⊓ V ≠ ⊥ →
          ∃ w₁ w₂ ℓ₁' v u₁' u₂' : MvPolynomial (Fin n) ℂ,
            w₁ ∈ W ∧ w₂ ∈ W ∧ ℓ₁' ∈ LinearForms n ∧ v ∈ V ∧ u₁' ∈ LinearForms n ∧
            u₂' ∈ LinearForms n ∧ ℓ₁' ∉ V ∧ u₁' ∉ W ∧
            P = w₁ * ℓ₁' + w₂ * v ∧ Q = w₁ * u₁' + w₂ * u₂' ∧
            Submodule.span ℂ ({w₁, w₂} : Set _) = W := by
        intro a₁ a₂ l₁ l₂ r₁ r₂ ha₁ ha₂ hl₁ hl₂ hr₁ hr₂ hl₁V hr₁W hP' hQ' hsp hne
        obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        rcases hz with ⟨hzL, hzV⟩
        rcases Submodule.mem_span_pair.mp hzL with ⟨c₁, c₂, hcz⟩
        have hc₂ : c₂ ≠ 0 := by
          intro h0
          rw [h0, zero_smul, add_zero] at hcz
          have hc₁ : c₁ ≠ 0 := fun h1 => hz0 (by rw [← hcz, h1, zero_smul])
          apply hl₁V
          have h1 := Submodule.smul_mem V c₁⁻¹ (hcz ▸ hzV)
          rwa [smul_smul, inv_mul_cancel₀ hc₁, one_smul] at h1
        let α' : ℂ := -c₂⁻¹ * c₁
        let v : MvPolynomial (Fin n) ℂ := c₂⁻¹ • z
        have hvV : v ∈ V := Submodule.smul_mem V c₂⁻¹ hzV
        have hl₂_eq : l₂ = α' • l₁ + v := by
          have h1 : c₂ • l₂ = (-c₁) • l₁ + z := by
            simp only [Algebra.smul_def, map_neg] at hcz ⊢
            linear_combination hcz
          have h2 := congrArg (c₂⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ hc₂, one_smul, smul_add, smul_smul] at h2
          simpa [α', v, neg_mul] using h2
        let w₁ := a₁ + α' • a₂
        let w₂ := a₂
        let u₂' := r₂ - α' • r₁
        refine ⟨w₁, w₂, l₁, v, r₁, u₂', add_mem ha₁ (Submodule.smul_mem W α' ha₂), ha₂, hl₁, hvV,
          hr₁, sub_mem hr₂ (Submodule.smul_mem _ α' hr₁), hl₁V, hr₁W, ?_, ?_, ?_⟩
        · rw [hP', hl₂_eq]; simp only [w₁, w₂, Algebra.smul_def]; ring
        · rw [hQ']; simp only [w₁, w₂, u₂', Algebra.smul_def]; ring
        · rw [← hsp]
          refine le_antisymm ?_ ?_
          · rw [Submodule.span_le]
            rintro _ (rfl | rfl)
            · exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
                (Submodule.smul_mem _ α' (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
            · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
          · rw [Submodule.span_le]
            rintro x (hx | hx)
            · rw [hx, show a₁ = w₁ - α' • w₂ by simp [w₁, w₂]]
              exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert _ _))
                (Submodule.smul_mem _ α' (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
            · rw [Set.mem_singleton_iff.mp hx]
              exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      by_cases h1 : ℓ₁ ∉ V ∧ u₁ ∉ W
      · exact helim (Submodule.subset_span (Set.mem_insert _ _))
          (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) hℓ₁ hℓ₂ hu₁ hu₂ h1.1 h1.2
          hP_eq hQ_eq rfl hdisj
      · by_cases h2 : ℓ₂ ∉ V ∧ u₂ ∉ W
        · exact helim (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
            (Submodule.subset_span (Set.mem_insert _ _)) hℓ₂ hℓ₁ hu₂ hu₁ h2.1 h2.2
            (by rw [hP_eq, add_comm]) (by rw [hQ_eq, add_comm]) (by simp [W, Set.pair_comm])
            (by simpa [Set.pair_comm] using hdisj)
        · -- Either `(ℓ₁ ∉ V, u₁ ∈ W, ℓ₂ ∈ V, u₂ ∉ W)` or swapped: shear `v₂' = v₂ - v₁`!
          rcases hℓ_notV with hℓ1V | hℓ2V
          · have hu1W : u₁ ∈ W := by by_contra hn; exact h1 ⟨hℓ1V, hn⟩
            have hu2W : u₂ ∉ W := hu_notW.resolve_left (not_not.mpr hu1W)
            have hℓ2V : ℓ₂ ∈ V := by by_contra hn; exact h2 ⟨hn, hu2W⟩
            refine ⟨v₁, v₂ - v₁, ℓ₁ + ℓ₂, ℓ₂, u₁ + u₂, u₂,
              Submodule.subset_span (Set.mem_insert _ _),
              sub_mem (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
                (Submodule.subset_span (Set.mem_insert _ _)),
              add_mem hℓ₁ hℓ₂, hℓ2V, add_mem hu₁ hu₂, hu₂,
              fun h => hℓ1V (by simpa using sub_mem h hℓ2V),
              fun h => hu2W (by simpa using sub_mem h hu1W),
              by rw [hP_eq]; ring, by rw [hQ_eq]; ring, ?_⟩
            refine le_antisymm ?_ ?_
            · rw [Submodule.span_le]
              rintro _ (rfl | rfl)
              · exact Submodule.subset_span (Set.mem_insert _ _)
              · exact sub_mem (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
                  (Submodule.subset_span (Set.mem_insert _ _))
            · rw [Submodule.span_le]
              rintro x (hx | hx)
              · rw [hx]; exact Submodule.subset_span (Set.mem_insert _ _)
              · rw [Set.mem_singleton_iff.mp hx]
                have hmem : (v₂ - v₁) + v₁ ∈ Submodule.span ℂ ({v₁, v₂ - v₁} : Set _) :=
                  add_mem (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
                    (Submodule.subset_span (Set.mem_insert _ _))
                simpa [sub_add_cancel] using hmem
          · have hu2W : u₂ ∈ W := by by_contra hn; exact h2 ⟨hℓ2V, hn⟩
            have hu1W : u₁ ∉ W := hu_notW.resolve_right (not_not.mpr hu2W)
            have hℓ1V : ℓ₁ ∈ V := by by_contra hn; exact h1 ⟨hn, hu1W⟩
            refine ⟨v₂, v₁ - v₂, ℓ₂ + ℓ₁, ℓ₁, u₂ + u₁, u₁,
              Submodule.subset_span (Set.mem_insert_of_mem _ rfl),
              sub_mem (Submodule.subset_span (Set.mem_insert _ _))
                (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)),
              add_mem hℓ₂ hℓ₁, hℓ1V, add_mem hu₂ hu₁, hu₁,
              fun h => hℓ2V (by simpa using sub_mem h hℓ1V),
              fun h => hu1W (by simpa using sub_mem h hu2W),
              by rw [hP_eq]; ring, by rw [hQ_eq]; ring, ?_⟩
            refine le_antisymm ?_ ?_
            · rw [Submodule.span_le]
              rintro _ (rfl | rfl)
              · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
              · exact sub_mem (Submodule.subset_span (Set.mem_insert _ _))
                  (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
            · rw [Submodule.span_le]
              rintro x (hx | hx)
              · rw [hx]
                have hmem : (v₁ - v₂) + v₂ ∈ Submodule.span ℂ ({v₂, v₁ - v₂} : Set _) :=
                  add_mem (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
                    (Submodule.subset_span (Set.mem_insert _ _))
                simpa [sub_add_cancel] using hmem
              · rw [Set.mem_singleton_iff.mp hx]; exact Submodule.subset_span (Set.mem_insert _ _)
    obtain ⟨w₁, w₂, ℓ₁', v, u₁', u₂', hw₁W, hw₂W, hℓ₁'_lin, hvV, hu₁'_lin, hu₂'_lin, hℓ₁'_notV,
      hu₁'_notW, hP_eq', hQ_eq', hspW⟩ := halign
    have hw₁_lin : w₁ ∈ LinearForms n := hW hw₁W
    have hw₂_lin : w₂ ∈ LinearForms n := hW hw₂W
    have hw₁V : w₁ ∈ V := hW_le_V hw₁W
    have hw₂V : w₂ ∈ V := hW_le_V hw₂W
    have hw_li : LinearIndependent ℂ ![w₁, w₂] :=
      linearIndependent_pair_of_irreducible_sum hP_irr hw₁_lin hw₂_lin hℓ₁'_lin (hV hvV) hP_eq'
    have hw₁0 : w₁ ≠ 0 := by
      intro h0; have :=
        (Fintype.linearIndependent_iff.mp hw_li) ![1, 0] (by simp [h0]) 0; simp at this
    have hw₂0 : w₂ ≠ 0 := by
      intro h0; have :=
        (Fintype.linearIndependent_iff.mp hw_li) ![0, 1] (by simp [h0]) 1; simp at this
    -- Write `T = w₁ * t₁ + w₂ * t₂`.
    have hT_id' : T ∈ idealOf (Submodule.span ℂ ({w₁, w₂} : Set _)) := hspW.symm ▸ hT_id
    obtain ⟨t₁, ht₁_lin, t₂, ht₂_lin, hT_eq'⟩ :=
      exists_quad_eq_mul_add_mul_of_mem_ideal_pair hT hw₁_lin hw₂_lin hT_id'
    -- `T ∈ √⟨P, Q⟩ ⊆ ⟨w₂, ℓ₁', u₁'⟩`, and `w₁ ∉ span {w₂, ℓ₁', u₁'}`, so `t₁ ∈ span {w₂, ℓ₁',
    -- u₁'}`.
    let U3 : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ ({w₂, ℓ₁', u₁'} : Set _)
    have hU3 : U3 ≤ LinearForms n := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl) <;> assumption
    have hP_U3 : P ∈ idealOf U3 := by
      rw [hP_eq']
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ w₁ (Ideal.subset_span (Submodule.subset_span (Or.inr (Or.inl rfl)))))
        (Ideal.mul_mem_right v _ (Ideal.subset_span (Submodule.subset_span (Or.inl rfl))))
    have hQ_U3 : Q ∈ idealOf U3 := by
      rw [hQ_eq']
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ w₁ (Ideal.subset_span (Submodule.subset_span (Or.inr (Or.inr rfl)))))
        (Ideal.mul_mem_right u₂' _ (Ideal.subset_span (Submodule.subset_span (Or.inl rfl))))
    have hT_U3 : T ∈ idealOf U3 := by
      have hrad : (Ideal.span ({P, Q} : Set _)).radical ≤ idealOf U3 := by
        rw [← (isPrime_idealOf hU3).radical]
        exact Ideal.radical_mono (by rw [Ideal.span_le]; rintro _ (rfl | rfl) <;> assumption)
      exact hrad hTrad
    have hw₁t₁_U3 : w₁ * t₁ ∈ idealOf U3 := by
      have h1 : w₁ * t₁ = T - w₂ * t₂ := by linear_combination -hT_eq'
      rw [h1]
      exact Ideal.sub_mem _ hT_U3
        (Ideal.mul_mem_right t₂ _ (Ideal.subset_span (Submodule.subset_span (Or.inl rfl))))
    have hw₁_notU3 : w₁ ∉ idealOf U3 := by
      intro hmem
      have hmem' : w₁ ∈ U3 := mem_of_mem_idealOf_of_linear hU3 hw₁_lin hmem
      dsimp only [U3] at hmem'
      rw [Submodule.mem_span_insert] at hmem'
      rcases hmem' with ⟨a, y, hy, heq⟩
      rcases Submodule.mem_span_pair.mp hy with ⟨b, c, rfl⟩
      have hu1V : u₁' ∈ V := by
        change u₁' ∈ minSpace Q
        rw [minSpace_eq_span_four_of_irreducible hQ_irr hw₁_lin hw₂_lin hu₁'_lin hu₂'_lin hQ_eq']
        exact Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))
      have hb0 : b = 0 := by
        by_contra hb
        apply hℓ₁'_notV
        have h1 : ℓ₁' = b⁻¹ • (w₁ - a • w₂ - c • u₁') := by
          have h2 : b • ℓ₁' = w₁ - a • w₂ - c • u₁' := by linear_combination -heq
          rw [← h2, smul_smul, inv_mul_cancel₀ hb, one_smul]
        rw [h1]
        exact Submodule.smul_mem V _ (sub_mem (sub_mem hw₁V (Submodule.smul_mem V _ hw₂V))
          (Submodule.smul_mem V _ hu1V))
      rw [hb0, zero_smul, zero_add] at heq
      have hc0 : c = 0 := by
        by_contra hc
        apply hu₁'_notW
        have h1 : u₁' = c⁻¹ • (w₁ - a • w₂) := by
          have h2 : c • u₁' = w₁ - a • w₂ := by linear_combination -heq
          rw [← h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [h1]
        exact Submodule.smul_mem W _ (sub_mem hw₁W (Submodule.smul_mem W _ hw₂W))
      rw [hc0, zero_smul, add_zero] at heq
      have h0 := (Fintype.linearIndependent_iff.mp hw_li) ![1, -a] (by
        simp [Fin.sum_univ_two, heq]) 0
      simp at h0
    have ht₁_U3 : t₁ ∈ U3 :=
      mem_of_mem_idealOf_of_linear hU3 ht₁_lin
        (((isPrime_idealOf hU3).mem_or_mem hw₁t₁_U3).resolve_left hw₁_notU3)
    dsimp only [U3] at ht₁_U3
    rw [Submodule.mem_span_insert] at ht₁_U3
    rcases ht₁_U3 with ⟨γ, y, hy, ht₁_eq⟩
    rcases Submodule.mem_span_pair.mp hy with ⟨α, β, rfl⟩
    let t : MvPolynomial (Fin n) ℂ := γ • w₁ + t₂ - α • v - β • u₂'
    have ht_lin : t ∈ LinearForms n :=
      sub_mem (sub_mem (add_mem (Submodule.smul_mem _ _ hw₁_lin) ht₂_lin)
        (Submodule.smul_mem _ _ (hV hvV))) (Submodule.smul_mem _ _ hu₂'_lin)
    let T' : MvPolynomial (Fin n) ℂ := T - α • P - β • Q
    have hT'_eq : T' = w₂ * t := by
      simp only [T', hT_eq', ht₁_eq, hP_eq', hQ_eq', t, Algebra.smul_def]; ring
    have hT'_rad : T' ∈ (Ideal.span ({P, Q} : Set _)).radical :=
      Ideal.sub_mem _ (Ideal.sub_mem _ hTrad
        (Ideal.le_radical (by
          rw [← C_mul']
          exact Ideal.mul_mem_left _ (C α) (Ideal.subset_span (Set.mem_insert _ _)))))
        (Ideal.le_radical (by
          rw [← C_mul']
          exact Ideal.mul_mem_left _ (C β) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
    have ht0 : t ≠ 0 := by
      intro h0
      apply hnot1
      refine Submodule.mem_span_pair.mpr ⟨α, β, ?_⟩
      have hT0 : T - α • P - β • Q = 0 := by
        rw [show T - α • P - β • Q = T' from rfl, hT'_eq, h0, mul_zero]
      linear_combination -hT0
    have hQ_inV : Q ∈ polySubalg V :=
      ((mem_quadInSubspace_iff_minSpace_le hV hQ).mpr le_rfl).1
    -- Apply `cla:ideal-V` to `V' = V ⊔ span {t}` to deduce `ℓ₁' ∈ V ⊔ span {t}`!
    have hℓ₁'_in_Vt : ℓ₁' ∈ V ⊔ Submodule.span ℂ ({t} : Set _) := by
      by_contra hnot
      let V' : Submodule ℂ (MvPolynomial (Fin n) ℂ) := V ⊔ Submodule.span ℂ ({t} : Set _)
      have hV' : V' ≤ LinearForms n :=
        sup_le hV (by rw [Submodule.span_singleton_le_iff_mem]; exact ht_lin)
      have hQ_inV' : Q ∈ polySubalg V' := Algebra.adjoin_mono (le_sup_left : V ≤ V') hQ_inV
      have hT'_inV' : T' ∈ polySubalg V' := by
        rw [hT'_eq]
        exact mul_mem (Algebra.subset_adjoin (Submodule.mem_sup_left hw₂V))
          (Algebra.subset_adjoin (Submodule.mem_sup_right (Submodule.subset_span rfl)))
      have hT'_inQ := mem_ideal_of_mem_radical_pair_of_mem_polySubalg hV' hQ hQ_irr hQ_inV'
        (Submodule.mem_sup_left hw₁V) hw₁0 (Submodule.mem_sup_left hw₂V)
          (Submodule.mem_sup_left hvV)
        hℓ₁'_lin hnot hP_eq' hT'_inV' hT'_rad
      rw [Ideal.mem_span_singleton] at hT'_inQ
      obtain ⟨c, hc⟩ := exists_smul_eq_of_dvd_same_deg (by rw [hT'_eq]; exact hw₂_lin.mul ht_lin)
        hQ hQ_irr.ne_zero hT'_inQ
      have hc0 : c ≠ 0 := fun h0 => mul_ne_zero hw₂0 ht0 (by rw [← hT'_eq, hc, h0, zero_smul])
      have hQ_red : sRank Q ≤ 1 := by
        have h1 : Q = (c⁻¹ • w₂) * t := by
          rw [smul_mul_assoc, ← hT'_eq, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [h1]; exact sRank_mul_le_one (Submodule.smul_mem _ _ hw₂_lin) ht_lin
      have h2 := (irreducible_iff_two_le_sRank hQ).mp hQ_irr
      omega
    -- Hence `t = c_t • ℓ₁' + w₀` with `c_t ≠ 0` and `w₀ ∈ V`.
    rcases Submodule.mem_sup.mp hℓ₁'_in_Vt with ⟨w₀', hw₀'V, y, hy, hly⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨ct_inv, rfl⟩
    have hct_inv0 : ct_inv ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hly
      exact hℓ₁'_notV (hly ▸ hw₀'V)
    let w : MvPolynomial (Fin n) ℂ := (-w₀')
    have hwV : w ∈ V := neg_mem hw₀'V
    have ht_eq : ct_inv • t = ℓ₁' + w := by
      simp only [w]; linear_combination hly
    -- Set `A := w₂ * P - w₁ * (ct_inv • T') = w₂ * (w₂ * v - w₁ * w) ∈ ℂ[V] ∩ √⟨P, Q⟩`.
    let A : MvPolynomial (Fin n) ℂ := w₂ * P - w₁ * (ct_inv • T')
    have hA_eq : A = w₂ * (w₂ * v - w₁ * w) := by
      simp only [A, hP_eq', hT'_eq, ← mul_smul_comm, ht_eq]; ring
    have hA_inV : A ∈ polySubalg V := by
      rw [hA_eq]
      exact mul_mem (Algebra.subset_adjoin hw₂V)
        (sub_mem (mul_mem (Algebra.subset_adjoin hw₂V) (Algebra.subset_adjoin hvV))
          (mul_mem (Algebra.subset_adjoin hw₁V) (Algebra.subset_adjoin hwV)))
    have hA_rad : A ∈ (Ideal.span ({P, Q} : Set _)).radical :=
      Ideal.sub_mem _
        (Ideal.le_radical (Ideal.mul_mem_left _ w₂ (Ideal.subset_span (Set.mem_insert _ _))))
        (Ideal.mul_mem_left _ w₁
          (by rw [← C_mul']; exact Ideal.mul_mem_left _ (C ct_inv) hT'_rad))
    have hA_inQ := mem_ideal_of_mem_radical_pair_of_mem_polySubalg hV hQ hQ_irr hQ_inV
      hw₁V hw₁0 hw₂V hvV hℓ₁'_lin hℓ₁'_notV hP_eq' hA_inV hA_rad
    rw [Ideal.mem_span_singleton] at hA_inQ
    have hA_ne : w₂ * v - w₁ * w ≠ 0 := by
      intro h0
      have hw1_prime : Prime w₁ :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (irreducible_of_mem_linearForms hw₁_lin hw₁0)
      have hw1_not_w2 : ¬ (w₁ ∣ w₂) := by
        intro hdvd
        obtain ⟨c, hc⟩ := exists_smul_eq_of_dvd_same_deg hw₂_lin hw₁_lin hw₁0 hdvd
        have := (Fintype.linearIndependent_iff.mp hw_li) ![c, -1] (by
          simp [Fin.sum_univ_two, hc]) 1
        simp at this
      have hw1_dvd_v : w₁ ∣ v :=
        (hw1_prime.dvd_or_dvd ⟨w, by linear_combination h0⟩).resolve_left hw1_not_w2
      obtain ⟨c, hc⟩ := exists_smul_eq_of_dvd_same_deg (hV hvV) hw₁_lin hw₁0 hw1_dvd_v
      have hP_fac : P = w₁ * (ℓ₁' + c • w₂) := by
        rw [hP_eq', hc]; simp only [Algebra.smul_def]; ring
      have hle1 : sRank P ≤ 1 := by
        rw [hP_fac]
        exact sRank_mul_le_one hw₁_lin (add_mem hℓ₁'_lin (Submodule.smul_mem _ c hw₂_lin))
      have h2 := (irreducible_iff_two_le_sRank hP).mp hP_irr
      omega
    have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ_irr
    have hQ_not_w2 : ¬ (Q ∣ w₂) := fun hdvd =>
      hw₂0 (eq_zero_of_dvd_of_deg_lt hw₂_lin hQ hQ_irr.ne_zero (by omega) hdvd)
    have hQ_dvd_fac : Q ∣ w₁ * w - w₂ * v := by
      rw [hA_eq] at hA_inQ
      have h1 : Q ∣ w₂ * v - w₁ * w := (hQ_prime.dvd_or_dvd hA_inQ).resolve_left hQ_not_w2
      exact (dvd_neg.mp (by simpa [neg_sub] using h1))
    obtain ⟨cQ, hcQ_eq⟩ := exists_smul_eq_of_dvd_same_deg
      ((hw₁_lin.mul (hV hwV)).sub (hw₂_lin.mul (hV hvV))) hQ hQ_irr.ne_zero hQ_dvd_fac
    have hcQ0 : cQ ≠ 0 := fun h0 => hA_ne (by
      have : w₁ * w - w₂ * v = 0 := by rw [hcQ_eq, h0, zero_smul]
      linear_combination -this)
    -- Now `P, Q ∈ ⟨w₁, v⟩` and `ℓ₁' + w ∉ span {w₁, v}` force `w₂ ∈ span {w₁, v}`!
    let U2 : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ ({w₁, v} : Set _)
    have hU2 : U2 ≤ LinearForms n := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl); exacts [hw₁_lin, hV hvV]
    have hP_U2 : P ∈ idealOf U2 := by
      rw [hP_eq']
      exact Ideal.add_mem _
        (Ideal.mul_mem_right ℓ₁' _ (Ideal.subset_span (Submodule.subset_span (Set.mem_insert _ _))))
        (Ideal.mul_mem_left _ w₂
          (Ideal.subset_span (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
    have hQ_U2 : Q ∈ idealOf U2 := by
      have hcQ_in : cQ • Q ∈ idealOf U2 := by
        rw [← hcQ_eq]
        exact Ideal.sub_mem _
          (Ideal.mul_mem_right w _ (Ideal.subset_span (Submodule.subset_span (Set.mem_insert _ _))))
          (Ideal.mul_mem_left _ w₂
            (Ideal.subset_span (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
      have h1 : cQ⁻¹ • (cQ • Q) ∈ idealOf U2 := by
        rw [← C_mul']; exact Ideal.mul_mem_left _ (C cQ⁻¹) hcQ_in
      rwa [smul_smul, inv_mul_cancel₀ hcQ0, one_smul] at h1
    have hT'_U2 : w₂ * (ℓ₁' + w) ∈ idealOf U2 := by
      have h1 : w₂ * (ℓ₁' + w) = ct_inv • T' := by rw [← ht_eq, hT'_eq, mul_smul_comm]
      rw [h1]
      have hrad : (Ideal.span ({P, Q} : Set _)).radical ≤ idealOf U2 := by
        rw [← (isPrime_idealOf hU2).radical]
        exact Ideal.radical_mono (by rw [Ideal.span_le]; rintro _ (rfl | rfl) <;> assumption)
      rw [← C_mul']; exact Ideal.mul_mem_left _ (C ct_inv) (hrad hT'_rad)
    have hlw_notU2 : ℓ₁' + w ∉ idealOf U2 := by
      intro hmem
      have hmem' : ℓ₁' + w ∈ U2 := mem_of_mem_idealOf_of_linear hU2 (add_mem hℓ₁'_lin (hV hwV)) hmem
      have hU2_le_V : U2 ≤ V := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl); exacts [hw₁V, hvV]
      exact hℓ₁'_notV (by simpa using sub_mem (hU2_le_V hmem') hwV)
    have hw₂_U2 : w₂ ∈ U2 :=
      mem_of_mem_idealOf_of_linear hU2 hw₂_lin
        (((isPrime_idealOf hU2).mem_or_mem hT'_U2).resolve_right hlw_notU2)
    rcases Submodule.mem_span_pair.mp hw₂_U2 with ⟨a₂, b₂, hw₂_eq⟩
    have hb₂0 : b₂ ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hw₂_eq
      have := (Fintype.linearIndependent_iff.mp hw_li) ![a₂, -1] (by
        simp [Fin.sum_univ_two, hw₂_eq]) 1
      simp at this
    -- Write `v = δ • w₂ + γ' • w₁` with `δ = b₂⁻¹ ≠ 0`.
    let δ : ℂ := b₂⁻¹
    let γ' : ℂ := -b₂⁻¹ * a₂
    have hδ0 : δ ≠ 0 := inv_ne_zero hb₂0
    have hv_eq : v = δ • w₂ + γ' • w₁ := by
      have h1 : b₂ • v = w₂ + (-a₂) • w₁ := by
        simp only [Algebra.smul_def, map_neg] at hw₂_eq ⊢
        linear_combination hw₂_eq
      have h2 := congrArg (b₂⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hb₂0, one_smul, smul_add, smul_smul] at h2
      simpa [δ, γ', neg_mul] using h2
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq δ (show 0 < 2 by omega)
    have hs0 : s ≠ 0 := fun h0 => hδ0 (by rw [← hs, h0, zero_pow two_ne_zero])
    refine ⟨w₁, s • w₂, ℓ₁' + γ' • w₂, w - γ' • w₂, cQ, s * ct_inv,
      s * ct_inv * α, s * ct_inv * β,
      hw₁W, Submodule.smul_mem W s hw₂W,
      add_mem hℓ₁'_lin (Submodule.smul_mem _ γ' hw₂_lin),
      sub_mem (hV hwV) (Submodule.smul_mem _ γ' hw₂_lin),
      hcQ0, mul_ne_zero hs0 hct_inv0, ?_, ?_, ?_⟩
    · rw [hP_eq', hv_eq, smul_pow, hs]
      simp only [Algebra.smul_def]; ring
    · rw [← hcQ_eq, hv_eq, smul_pow, hs]
      simp only [Algebra.smul_def]; ring
    · have h1 : s • (ct_inv • T') = (s • w₂) * ((ℓ₁' + γ' • w₂) + (w - γ' • w₂)) := by
        rw [hT'_eq, ← mul_smul_comm, ht_eq]
        simp only [Algebra.smul_def]; ring
      have h2 : s • (ct_inv • T') = (s * ct_inv) • T - (s * ct_inv * α) • P -
          (s * ct_inv * β) • Q := by
        simp only [T', smul_sub, smul_smul, mul_assoc]
      linear_combination h1 - h2

end Papers.arxiv_2202_04932

end
