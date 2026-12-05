module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Application of superalgebra homology groups to distinguish Engel-like structures",
   arXiv:2212.14495, https://arxiv.org/abs/2212.14495. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14495.SixTypes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Characteristic Foliations of Engel-Like Four-Dimensional Lie Algebras

This module formalizes Section 5 of `engel-like-w3.tex`, characterizing the characteristic
subspace (characteristic foliation) `Char(D) = {x ∈ D | [x, D²] ⊆ D²}` of an Engel-like
structure `(L, D)`:

1. General properties: `Char(D) ≤ D`, `[Char(D), D²] ≤ D²`, and `finrank K (Char(D)) = 1` for any
   Engel-like structure `(L, D)` over a field `K`.
2. Adapted coordinate characterization: for any adapted `c : StructConst4 K` (with
   `[y₁, y₂] = y₃` and `[y₁, y₃] = y₄`), `x ∈ Char(D)` holds if and only if `x₂ = x₃ = 0` and
   `x₀ + c₂₃₄ x₁ = 0`, so `Char(D) = span {c₂₃₄ y₁ - y₂}` has dimension `1`.
3. Explicit formulas for all six adapted families (`Type1Lie` through `Type6Lie`), together with
   the Case 1 refutation and sharp repair of the printed Type 3 (`mySol[3]`) formula `a y₁ + b y₂`:
   `y₁ ∉ Char(D)` for every admissible Type 3 parameter tuple, and `Char(D)` is the 1-dimensional
   line spanned by `(c₂₄₄ / c₁₄₄) y₁ - y₂`, equivalently by `c₂₄₄ y₁ - c₁₄₄ y₂`.
-/

public section

namespace Papers.arxiv_2212_14495

section GeneralCharSubspace

variable (K : Type*) {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The characteristic subspace of `D` is contained in `D`. -/
lemma charSubspace_le (D : Submodule K L) : charSubspace K D ≤ D :=
  fun _ hx ↦ ((mem_charSubspace_iff K).mp hx).1

/-- The Lie bracket of the characteristic subspace with `D²` stays inside `D²`. -/
lemma bracketSpan_charSubspace_derivedStep_le (D : Submodule K L) :
    bracketSpan K (charSubspace K D) (derivedStep K D) ≤ derivedStep K D := by
  rw [bracketSpan_le_iff]
  intro x hx y hy
  exact ((mem_charSubspace_iff K).mp hx).2 y hy

/-- Every Engel-like structure on a 4-dimensional Lie algebra has a 1-dimensional characteristic
subspace. -/
theorem finrank_charSubspace_of_isEngelLike [Module.Finite K L] {D : Submodule K L}
    (hD : IsEngelLike K D) :
    Module.finrank K (charSubspace K D) = 1 := by
  obtain ⟨y₁, hy₁D, y₂, hy₂D, hli⟩ := exists_adapted_vectors_of_isEngelLike K hD
  let y₃ : L := ⁅y₁, y₂⁆
  let y₄ : L := ⁅y₁, y₃⁆
  let v : Fin 4 → L := ![y₁, y₂, y₃, y₄]
  have hD_parts := hD
  rw [isEngelLike_def] at hD_parts
  rcases hD_parts with ⟨hL, hD1, hD2, -⟩
  have hsp_top : ⊤ ≤ Submodule.span K (Set.range v) := by
    have hcard : Module.finrank K (Submodule.span K (Set.range v)) = Module.finrank K L := by
      rw [finrank_span_eq_card hli, Fintype.card_fin, hL]
    rw [Submodule.eq_top_of_finrank_eq hcard]
  let b : Module.Basis (Fin 4) K L := Module.Basis.mk hli hsp_top
  have hb0 : b 0 = y₁ := Module.Basis.mk_apply hli hsp_top 0
  have hb1 : b 1 = y₂ := Module.Basis.mk_apply hli hsp_top 1
  have hb2 : b 2 = y₃ := Module.Basis.mk_apply hli hsp_top 2
  have hb3 : b 3 = y₄ := Module.Basis.mk_apply hli hsp_top 3
  have hD_eq : D = Submodule.span K ({y₁, y₂} : Set L) := by
    have hle : Submodule.span K ({y₁, y₂} : Set L) ≤ D := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl) <;> assumption
    have hrange : ({y₁, y₂} : Set L) = Set.range ![y₁, y₂] := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    have hli2 : LinearIndependent K ![y₁, y₂] := by
      have hc : v ∘ (![0, 1] : Fin 2 → Fin 4) = ![y₁, y₂] := by
        ext i; fin_cases i <;> rfl
      rw [← hc]
      exact hli.comp _ (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    have hfin : Module.finrank K (Submodule.span K ({y₁, y₂} : Set L)) = Module.finrank K D := by
      rw [hrange, finrank_span_eq_card hli2, Fintype.card_fin, hD1]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
  have hD2_eq : derivedStep K D = Submodule.span K ({y₁, y₂, y₃} : Set L) := by
    have hle : Submodule.span K ({y₁, y₂, y₃} : Set L) ≤ derivedStep K D := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl | rfl)
      · exact le_derivedStep K D hy₁D
      · exact le_derivedStep K D hy₂D
      · exact bracketSpan_le_derivedStep K D (bracket_mem_bracketSpan K hy₁D hy₂D)
    have hrange : ({y₁, y₂, y₃} : Set L) = Set.range ![y₁, y₂, y₃] := by
      ext x
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
    have hli3 : LinearIndependent K ![y₁, y₂, y₃] := by
      have hc : v ∘ (![0, 1, 2] : Fin 3 → Fin 4) = ![y₁, y₂, y₃] := by
        ext i; fin_cases i <;> rfl
      rw [← hc]
      exact hli.comp _ (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    have hfin : Module.finrank K (Submodule.span K ({y₁, y₂, y₃} : Set L)) =
        Module.finrank K (derivedStep K D) := by
      rw [hrange, finrank_span_eq_card hli3, Fintype.card_fin, hD2]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
  have hmem_D2 : ∀ z : L, z ∈ derivedStep K D ↔ b.repr z 3 = 0 := by
    intro z
    rw [hD2_eq]
    constructor
    · intro hz
      rw [Submodule.mem_span_insert] at hz
      rcases hz with ⟨a₀, z', hz', rfl⟩
      rw [Submodule.mem_span_pair] at hz'
      rcases hz' with ⟨a₁, a₂, rfl⟩
      rw [← hb0, ← hb1, ← hb2]
      simp [Module.Basis.repr_self]
    · intro hz3
      have hsum := (b.sum_repr z).symm
      rw [Fin.sum_univ_four, hz3, zero_smul, add_zero, hb0, hb1, hb2] at hsum
      rw [hsum]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  let α : K := b.repr ⁅y₂, y₃⁆ 3
  let u : L := α • y₁ - y₂
  have hchar_eq : charSubspace K D = Submodule.span K ({u} : Set L) := by
    ext x
    rw [mem_charSubspace_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨hxD, hxbr⟩
      rw [hD_eq, Submodule.mem_span_pair] at hxD
      rcases hxD with ⟨r₁, r₂, rfl⟩
      have hy3D2 : y₃ ∈ derivedStep K D := by
        rw [hD2_eq]; exact Submodule.subset_span (by simp)
      have h3 := (hmem_D2 _).mp (hxbr y₃ hy3D2)
      have hcalc : b.repr ⁅r₁ • y₁ + r₂ • y₂, y₃⁆ 3 = r₁ + r₂ * α := by
        rw [add_lie, smul_lie, smul_lie, map_add, map_smul, map_smul]
        change r₁ * b.repr y₄ 3 + r₂ * α = r₁ + r₂ * α
        rw [← hb3, b.repr_self]
        simp
      rw [hcalc] at h3
      refine ⟨-r₂, ?_⟩
      have hr1 : r₁ = (-r₂) * α := by linear_combination h3
      rw [hr1]
      dsimp only [u]
      module
    · rintro ⟨t, rfl⟩
      have huD : t • u ∈ D := by
        rw [hD_eq]
        exact Submodule.smul_mem _ t (Submodule.sub_mem _
          (Submodule.smul_mem _ α (Submodule.subset_span (by simp)))
          (Submodule.subset_span (by simp)))
      refine ⟨huD, fun z hz ↦ ?_⟩
      rw [hD2_eq, Submodule.mem_span_insert] at hz
      rcases hz with ⟨a₀, z', hz', rfl⟩
      rw [Submodule.mem_span_pair] at hz'
      rcases hz' with ⟨a₁, a₂, rfl⟩
      rw [hmem_D2]
      have hbr : ⁅t • u, a₀ • y₁ + (a₁ • y₂ + a₂ • y₃)⁆ =
          (t * a₀) • y₃ + (t * a₁ * α) • y₃ + (t * a₂) • (α • y₄ - ⁅y₂, y₃⁆) := by
        dsimp only [u]
        simp only [smul_lie, lie_add, lie_smul, sub_lie, lie_self, smul_zero, sub_zero, zero_sub]
        have h21 : ⁅y₂, y₁⁆ = -y₃ := by rw [← lie_skew]
        have h12 : ⁅y₁, y₂⁆ = y₃ := rfl
        have h13 : ⁅y₁, y₃⁆ = y₄ := rfl
        rw [h21, h12, h13]
        module
      have hy3_3 : b.repr y₃ 3 = 0 := by rw [← hb2, b.repr_self]; simp
      have hy4_3 : b.repr y₄ 3 = 1 := by rw [← hb3, b.repr_self]; simp
      rw [hbr]
      simp only [map_add, map_sub, map_smul, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy3_3, hy4_3]
      change t * a₀ * 0 + t * a₁ * α * 0 + t * a₂ * (α * 1 - α) = 0
      ring
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x ↦ b.repr x 1) h0
    dsimp only [u] at h1
    rw [← hb0, ← hb1] at h1
    simp [Module.Basis.repr_self] at h1
  rw [hchar_eq, finrank_span_singleton hu_ne]

end GeneralCharSubspace

section AdaptedCharSubspace

variable {K : Type*} [Field K]

/-- Coordinate characterization of `Lie4.canonicalD`: a vector lies in `D = span {y₁, y₂}` if and
only if its last two coordinates vanish. -/
lemma mem_canonicalD_iff {c : StructConst4 K} (hc : c.IsJacobi) (x : Lie4 c hc) :
    x ∈ Lie4.canonicalD c hc ↔ x.val 2 = 0 ∧ x.val 3 = 0 := by
  rw [Lie4.canonicalD_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [stdVec_apply]
  · rintro ⟨hx2, hx3⟩
    refine ⟨x.val 0, x.val 1, ?_⟩
    ext k
    fin_cases k <;> simp [stdVec_apply, hx2, hx3]

/-- Coordinate characterization of `D² = derivedStep K (Lie4.canonicalD c hc)` for adapted
structure constants: a vector lies in `D²` if and only if its fourth coordinate vanishes. -/
lemma mem_derivedStep_canonicalD_iff {c : StructConst4 K} (hc : c.IsJacobi)
    (h12 : c.c12 = stdVec 2) (x : Lie4 c hc) :
    x ∈ derivedStep K (Lie4.canonicalD c hc) ↔ x.val 3 = 0 := by
  let b := Lie4.basis c hc
  have hb01 : ⁅b 0, b 1⁆ = b 2 := by
    ext k
    simp only [b, Lie4.val_lie, Lie4.basis_val, StructConst4.bracket_apply, h12, stdVec_apply]
    norm_num
  have hle : derivedStep K (Lie4.canonicalD c hc) ≤
      { carrier := {z : Lie4 c hc | z.val 3 = 0}
        add_mem' := fun {u v} hu hv ↦ by
          change u.val 3 + v.val 3 = 0
          change u.val 3 = 0 at hu
          change v.val 3 = 0 at hv
          rw [hu, hv, add_zero]
        zero_mem' := rfl
        smul_mem' := fun r u hu ↦ by
          change r * u.val 3 = 0
          change u.val 3 = 0 at hu
          rw [hu, mul_zero] } := by
    rw [derivedStep_def, sup_le_iff]
    refine ⟨?_, ?_⟩
    · intro z hz
      exact ((mem_canonicalD_iff hc z).mp hz).2
    · rw [bracketSpan_le_iff]
      intro u hu v hv
      rcases (mem_canonicalD_iff hc u).mp hu with ⟨hu2, hu3⟩
      rcases (mem_canonicalD_iff hc v).mp hv with ⟨hv2, hv3⟩
      change c.bracket u.val v.val 3 = 0
      simp only [StructConst4.bracket_apply, hu2, hu3, hv2, hv3, h12, stdVec_apply]
      norm_num
  constructor
  · intro hx
    exact hle hx
  · intro hx3
    have hx_eq : x = (x.val 0 • b 0 + x.val 1 • b 1) + x.val 2 • b 2 := by
      ext k
      fin_cases k <;> simp [b, stdVec_apply, hx3]
    rw [hx_eq]
    have hb0D : b 0 ∈ Lie4.canonicalD c hc := by
      rw [Lie4.canonicalD_def]
      exact Submodule.subset_span (by simp [b])
    have hb1D : b 1 ∈ Lie4.canonicalD c hc := by
      rw [Lie4.canonicalD_def]
      exact Submodule.subset_span (by simp [b])
    have h01 : x.val 0 • b 0 + x.val 1 • b 1 ∈ derivedStep K (Lie4.canonicalD c hc) :=
      le_derivedStep K _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hb0D)
        (Submodule.smul_mem _ _ hb1D))
    have h2 : x.val 2 • b 2 ∈ derivedStep K (Lie4.canonicalD c hc) := by
      rw [← hb01]
      exact Submodule.smul_mem _ _ (bracketSpan_le_derivedStep K _
        (bracket_mem_bracketSpan K hb0D hb1D))
    exact Submodule.add_mem _ h01 h2

/-- Coordinate characterization of the characteristic subspace for any adapted `StructConst4 K`:
`x ∈ Char(D)` if and only if `x₂ = 0`, `x₃ = 0`, and `x₀ + c₂₃₄ x₁ = 0`. -/
theorem mem_charSubspace_adapted {c : StructConst4 K} (hc : c.IsJacobi)
    (h12 : c.c12 = stdVec 2) (h13 : c.c13 = stdVec 3) (x : Lie4 c hc) :
    x ∈ charSubspace K (Lie4.canonicalD c hc) ↔
      x.val 2 = 0 ∧ x.val 3 = 0 ∧ x.val 0 + c.c23 3 * x.val 1 = 0 := by
  rw [mem_charSubspace_iff, mem_canonicalD_iff hc x]
  constructor
  · rintro ⟨⟨hx2, hx3⟩, hbr⟩
    refine ⟨hx2, hx3, ?_⟩
    have hb2_mem : Lie4.basis c hc 2 ∈ derivedStep K (Lie4.canonicalD c hc) := by
      rw [mem_derivedStep_canonicalD_iff hc h12]
      simp [stdVec_apply]
    have h3 := (mem_derivedStep_canonicalD_iff hc h12 _).mp (hbr _ hb2_mem)
    rw [Lie4.val_lie, Lie4.basis_val] at h3
    simp only [StructConst4.bracket_apply, hx2, hx3, h12, h13, stdVec_apply] at h3
    norm_num at h3
    linear_combination h3
  · rintro ⟨hx2, hx3, hlin⟩
    refine ⟨⟨hx2, hx3⟩, fun y hy ↦ ?_⟩
    have hy3 : y.val 3 = 0 := (mem_derivedStep_canonicalD_iff hc h12 y).mp hy
    rw [mem_derivedStep_canonicalD_iff hc h12, Lie4.val_lie]
    simp only [StructConst4.bracket_apply, hx2, hx3, hy3, h12, h13, stdVec_apply]
    norm_num
    linear_combination y.val 2 * hlin

/-- Explicit spanning generator of the characteristic subspace for any adapted `StructConst4 K`:
`Char(D) = span {c₂₃₄ y₁ - y₂}`. -/
theorem charSubspace_adapted_eq_span {c : StructConst4 K} (hc : c.IsJacobi)
    (h12 : c.c12 = stdVec 2) (h13 : c.c13 = stdVec 3) :
    charSubspace K (Lie4.canonicalD c hc) =
      Submodule.span K {c.c23 3 • Lie4.basis c hc 0 - Lie4.basis c hc 1} := by
  ext x
  rw [mem_charSubspace_adapted hc h12 h13, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hx2, hx3, hlin⟩
    refine ⟨-x.val 1, ?_⟩
    ext k
    fin_cases k
    · simp only [Lie4.val_smul, Lie4.val_sub, Lie4.basis_val, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, stdVec_apply]
      norm_num
      linear_combination -hlin
    · simp only [Lie4.val_smul, Lie4.val_sub, Lie4.basis_val, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, stdVec_apply]
      norm_num
    · simp [hx2, stdVec_apply]
    · simp [hx3, stdVec_apply]
  · rintro ⟨a, rfl⟩
    refine ⟨by simp [stdVec_apply], by simp [stdVec_apply], ?_⟩
    simp only [Lie4.val_smul, Lie4.val_sub, Lie4.basis_val, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, stdVec_apply]
    norm_num
    ring

/-- The characteristic subspace of any adapted `StructConst4 K` has dimension `1`. -/
theorem finrank_charSubspace_adapted {c : StructConst4 K} (hc : c.IsJacobi)
    (h12 : c.c12 = stdVec 2) (h13 : c.c13 = stdVec 3) :
    Module.finrank K (charSubspace K (Lie4.canonicalD c hc)) = 1 := by
  rw [charSubspace_adapted_eq_span hc h12 h13]
  apply finrank_span_singleton
  intro h0
  have h1 := congrArg (fun v : Lie4 c hc ↦ v.val 1) h0
  simp [stdVec_apply] at h1

end AdaptedCharSubspace

section SixTypesCharSubspace

variable {K : Type*} [Field K]

/-- Characteristic subspace for Type 1: `Char(D) = span {c₂₃₄ y₁ - y₂}`. -/
theorem charSubspace_type1 (c143 c144 c234 c244 : K) :
    charSubspace K (Lie4.canonicalD (type1Struct c143 c144 c234 c244)
      (type1_isJacobi c143 c144 c234 c244)) =
    Submodule.span K
      {c234 • Lie4.basis (type1Struct c143 c144 c234 c244)
          (type1_isJacobi c143 c144 c234 c244) 0 -
        Lie4.basis (type1Struct c143 c144 c234 c244)
          (type1_isJacobi c143 c144 c234 c244) 1} := by
  simpa [type1Struct_c23] using
    charSubspace_adapted_eq_span (type1_isJacobi c143 c144 c234 c244)
      (type1Struct_c12 c143 c144 c234 c244) (type1Struct_c13 c143 c144 c234 c244)

/-- Dimension of the characteristic subspace for Type 1. -/
theorem finrank_charSubspace_type1 (c143 c144 c234 c244 : K) :
    Module.finrank K (charSubspace K (Lie4.canonicalD (type1Struct c143 c144 c234 c244)
      (type1_isJacobi c143 c144 c234 c244))) = 1 :=
  finrank_charSubspace_adapted (type1_isJacobi c143 c144 c234 c244)
    (type1Struct_c12 c143 c144 c234 c244) (type1Struct_c13 c143 c144 c234 c244)

/-- Characteristic subspace for Type 2: `Char(D) = span {c₂₃₄ y₁ - y₂}`. -/
theorem charSubspace_type2 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) :
    charSubspace K (Lie4.canonicalD (type2Struct c143 c144 c234 c244)
      (type2_isJacobi c143 c144 c234 c244 h2 hc144)) =
    Submodule.span K
      {c234 • Lie4.basis (type2Struct c143 c144 c234 c244)
          (type2_isJacobi c143 c144 c234 c244 h2 hc144) 0 -
        Lie4.basis (type2Struct c143 c144 c234 c244)
          (type2_isJacobi c143 c144 c234 c244 h2 hc144) 1} := by
  simpa [type2Struct_c23] using
    charSubspace_adapted_eq_span (type2_isJacobi c143 c144 c234 c244 h2 hc144)
      (type2Struct_c12 c143 c144 c234 c244) (type2Struct_c13 c143 c144 c234 c244)

/-- Dimension of the characteristic subspace for Type 2. -/
theorem finrank_charSubspace_type2 (c143 c144 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) :
    Module.finrank K (charSubspace K (Lie4.canonicalD (type2Struct c143 c144 c234 c244)
      (type2_isJacobi c143 c144 c234 c244 h2 hc144))) = 1 :=
  finrank_charSubspace_adapted (type2_isJacobi c143 c144 c234 c244 h2 hc144)
    (type2Struct_c12 c143 c144 c234 c244) (type2Struct_c13 c143 c144 c234 c244)

/-- Characteristic subspace for Type 3: `Char(D) = span {(c₂₄₄ / c₁₄₄) y₁ - y₂}`. -/
theorem charSubspace_type3 (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) :
    charSubspace K (Lie4.canonicalD (type3Struct c142 c143 c144 c244)
      (type3_isJacobi c142 c143 c144 c244 hc144)) =
    Submodule.span K
      {(c244 / c144) • Lie4.basis (type3Struct c142 c143 c144 c244)
          (type3_isJacobi c142 c143 c144 c244 hc144) 0 -
        Lie4.basis (type3Struct c142 c143 c144 c244)
          (type3_isJacobi c142 c143 c144 c244 hc144) 1} := by
  simpa [type3Struct_c23] using
    charSubspace_adapted_eq_span (type3_isJacobi c142 c143 c144 c244 hc144)
      (type3Struct_c12 c142 c143 c144 c244) (type3Struct_c13 c142 c143 c144 c244)

/-- Dimension of the characteristic subspace for Type 3. -/
theorem finrank_charSubspace_type3 (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) :
    Module.finrank K (charSubspace K (Lie4.canonicalD (type3Struct c142 c143 c144 c244)
      (type3_isJacobi c142 c143 c144 c244 hc144))) = 1 :=
  finrank_charSubspace_adapted (type3_isJacobi c142 c143 c144 c244 hc144)
    (type3Struct_c12 c142 c143 c144 c244) (type3Struct_c13 c142 c143 c144 c244)

/-- Characteristic subspace for Type 4: `Char(D) = span {c₂₃₄ y₁ - y₂}`. -/
theorem charSubspace_type4 (c231 c234 c244 : K) :
    charSubspace K (Lie4.canonicalD (type4Struct c231 c234 c244)
      (type4_isJacobi c231 c234 c244)) =
    Submodule.span K
      {c234 • Lie4.basis (type4Struct c231 c234 c244)
          (type4_isJacobi c231 c234 c244) 0 -
        Lie4.basis (type4Struct c231 c234 c244)
          (type4_isJacobi c231 c234 c244) 1} := by
  simpa [type4Struct_c23] using
    charSubspace_adapted_eq_span (type4_isJacobi c231 c234 c244)
      (type4Struct_c12 c231 c234 c244) (type4Struct_c13 c231 c234 c244)

/-- Dimension of the characteristic subspace for Type 4. -/
theorem finrank_charSubspace_type4 (c231 c234 c244 : K) :
    Module.finrank K (charSubspace K (Lie4.canonicalD (type4Struct c231 c234 c244)
      (type4_isJacobi c231 c234 c244))) = 1 :=
  finrank_charSubspace_adapted (type4_isJacobi c231 c234 c244)
    (type4Struct_c12 c231 c234 c244) (type4Struct_c13 c231 c234 c244)

/-- Characteristic subspace for Type 5: `Char(D) = span {c₂₃₄ y₁ - y₂}`. -/
theorem charSubspace_type5 (c142 c143 c234 : K) :
    charSubspace K (Lie4.canonicalD (type5Struct c142 c143 c234)
      (type5_isJacobi c142 c143 c234)) =
    Submodule.span K
      {c234 • Lie4.basis (type5Struct c142 c143 c234)
          (type5_isJacobi c142 c143 c234) 0 -
        Lie4.basis (type5Struct c142 c143 c234)
          (type5_isJacobi c142 c143 c234) 1} := by
  simpa [type5Struct_c23] using
    charSubspace_adapted_eq_span (type5_isJacobi c142 c143 c234)
      (type5Struct_c12 c142 c143 c234) (type5Struct_c13 c142 c143 c234)

/-- Dimension of the characteristic subspace for Type 5. -/
theorem finrank_charSubspace_type5 (c142 c143 c234 : K) :
    Module.finrank K (charSubspace K (Lie4.canonicalD (type5Struct c142 c143 c234)
      (type5_isJacobi c142 c143 c234))) = 1 :=
  finrank_charSubspace_adapted (type5_isJacobi c142 c143 c234)
    (type5Struct_c12 c142 c143 c234) (type5Struct_c13 c142 c143 c234)

/-- Characteristic subspace for Type 6: `Char(D) = span {c₂₃₄ y₁ - y₂}`. -/
theorem charSubspace_type6 (c143 c231 c234 c344 : K) :
    charSubspace K (Lie4.canonicalD (type6Struct c143 c231 c234 c344)
      (type6_isJacobi c143 c231 c234 c344)) =
    Submodule.span K
      {c234 • Lie4.basis (type6Struct c143 c231 c234 c344)
          (type6_isJacobi c143 c231 c234 c344) 0 -
        Lie4.basis (type6Struct c143 c231 c234 c344)
          (type6_isJacobi c143 c231 c234 c344) 1} := by
  simpa [type6Struct_c23] using
    charSubspace_adapted_eq_span (type6_isJacobi c143 c231 c234 c344)
      (type6Struct_c12 c143 c231 c234 c344) (type6Struct_c13 c143 c231 c234 c344)

/-- Dimension of the characteristic subspace for Type 6. -/
theorem finrank_charSubspace_type6 (c143 c231 c234 c344 : K) :
    Module.finrank K (charSubspace K (Lie4.canonicalD (type6Struct c143 c231 c234 c344)
      (type6_isJacobi c143 c231 c234 c344))) = 1 :=
  finrank_charSubspace_adapted (type6_isJacobi c143 c231 c234 c344)
    (type6Struct_c12 c143 c231 c234 c344) (type6Struct_c13 c143 c231 c234 c344)

/-! ### Refutation and Repair of the Printed Type 3 Characteristic Foliation -/

/-- Refutation of the printed Type 3 characteristic foliation claim (`a y₁ + b y₂` for arbitrary
`a, b`): the basis vector `y₁` never lies in the characteristic subspace for any admissible Type 3
parameters (`c144 ≠ 0`), since `[y₁, y₃] = y₄ ∉ D²`. -/
theorem type3_charSubspace_printed_false (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) :
    Lie4.basis (type3Struct c142 c143 c144 c244)
        (type3_isJacobi c142 c143 c144 c244 hc144) 0 ∉
      charSubspace K (Lie4.canonicalD (type3Struct c142 c143 c144 c244)
        (type3_isJacobi c142 c143 c144 c244 hc144)) := by
  rw [mem_charSubspace_adapted (type3_isJacobi c142 c143 c144 c244 hc144)
    (type3Struct_c12 c142 c143 c144 c244) (type3Struct_c13 c142 c143 c144 c244)]
  simp [stdVec_apply]

/-- Consequently, the Type 3 characteristic subspace is strictly smaller than `D = span {y₁, y₂}`.
-/
theorem type3_charSubspace_ne_canonicalD (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) :
    charSubspace K (Lie4.canonicalD (type3Struct c142 c143 c144 c244)
      (type3_isJacobi c142 c143 c144 c244 hc144)) ≠
    Lie4.canonicalD (type3Struct c142 c143 c144 c244)
      (type3_isJacobi c142 c143 c144 c244 hc144) := by
  intro heq
  apply type3_charSubspace_printed_false c142 c143 c144 c244 hc144
  rw [heq, Lie4.canonicalD_def]
  exact Submodule.subset_span (by simp)

/-- Sharp repair for Type 3 without denominators: for any `c144 ≠ 0`, the characteristic subspace
is the 1-dimensional line spanned by `c₂₄₄ y₁ - c₁₄₄ y₂`. -/
theorem charSubspace_type3_eq_span_scaled (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) :
    charSubspace K (Lie4.canonicalD (type3Struct c142 c143 c144 c244)
      (type3_isJacobi c142 c143 c144 c244 hc144)) =
    Submodule.span K
      {c244 • Lie4.basis (type3Struct c142 c143 c144 c244)
          (type3_isJacobi c142 c143 c144 c244 hc144) 0 -
        c144 • Lie4.basis (type3Struct c142 c143 c144 c244)
          (type3_isJacobi c142 c143 c144 c244 hc144) 1} := by
  rw [charSubspace_type3 c142 c143 c144 c244 hc144]
  set b := Lie4.basis (type3Struct c142 c143 c144 c244)
    (type3_isJacobi c142 c143 c144 c244 hc144)
  have hscale : c144 • ((c244 / c144) • b 0 - b 1) = c244 • b 0 - c144 • b 1 := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ hc144]
  rw [← hscale]
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨c144⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc144, one_smul]⟩
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨c144, rfl⟩

/-- Non-vacuity witness for the Type 3 characteristic foliation over any field `K` at
`(c142, c143, c144, c244) = (0, 0, 1, 1)`: `y₁` fails membership while `y₁ - y₂` generates the
1-dimensional characteristic subspace. -/
theorem type3_charSubspace_nonvacuous :
    let hc := type3_isJacobi (0 : K) 0 1 1 one_ne_zero
    Lie4.basis (type3Struct (0 : K) 0 1 1) hc 0 ∉
      charSubspace K (Lie4.canonicalD (type3Struct (0 : K) 0 1 1) hc) ∧
    charSubspace K (Lie4.canonicalD (type3Struct (0 : K) 0 1 1) hc) =
      Submodule.span K
        {Lie4.basis (type3Struct (0 : K) 0 1 1) hc 0 -
          Lie4.basis (type3Struct (0 : K) 0 1 1) hc 1} := by
  refine ⟨type3_charSubspace_printed_false 0 0 1 1 one_ne_zero, ?_⟩
  simpa using charSubspace_type3_eq_span_scaled (0 : K) 0 1 1 one_ne_zero

end SixTypesCharSubspace

end Papers.arxiv_2212_14495
