module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanmin Guo, Ruihu Li, Yang Liu, Hao Song,
   "Duality of generalized twisted Reed-Solomon codes and Hermitian self-dual MDS or NMDS
   codes", arXiv:2202.11457 (v1), https://arxiv.org/abs/2202.11457. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Coding.TwistedReedSolomon.Basic
public import PaperLib.InformationTheory.Coding.AlmostMDS
public import PaperLib.InformationTheory.Coding.HermitianDual

/-!
# Shared Definitions for `arXiv:2202.11457v1`

Recalls Section 2 (Definitions 1–3) on canonical `Mathlib`/`TauCeti`/`PaperLib` carriers and
defines the paper's specializations and auxiliary matrices:

* **Section 2.1 (Euclidean & Hermitian duality)**: `euclideanDualCode`, `hermitianInner`,
  `hermitianDualCode`, `IsHermitianSelfOrthogonalCode`, `IsHermitianSelfDualCode`.
* **Definition 1 (`[k, t, h, η]`-twisted polynomials)**: `twistedPolys`.
* **Definition 2 (`GTRS_{k,n}[α, v, t, h, η]`)**: `gtrsCode` (and `(+)`-GTRS `gtrsPlusCode`).
* **Definition 3 (`AMDS` and `NMDS` codes)**: `IsAlmostMDSCode` and `IsNearMDSCode`.
* **Auxiliary matrices & affine cosets**: `gtrsHookTwistMatrix`, `affineCoset`,
  `scaledAffineCoset`.
-/

public section

namespace Papers.arxiv_2202_11457

noncomputable section

open Polynomial TauCeti PaperLib.InformationTheory.Coding

/-! ### Section 2: Preliminaries and Definitions 1–3 -/

section Preliminaries

/-- Euclidean dual code `C^{⊥_E}` of a linear code `C : LinearCode F ι` (Section 2.1). -/
abbrev euclideanDualCode {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) :
    LinearCode F ι :=
  Submodule.euclideanDual C

/-- Hermitian inner product `⟨x, y⟩_H = ∑ i, (x i) ^ q * y i` over `𝔽_{q^2}` (Section 2.1).
Note that `⟨x, y⟩_H = ∑ i, x i * (y i) ^ q` swaps arguments up to Frobenius conjugation, so
orthogonality `⟨x, y⟩_H = 0` is symmetric (`CodingTheory.hermitianInner_eq_zero_comm`). -/
abbrev hermitianInner {F ι : Type*} [CommSemiring F] [Fintype ι] (q : ℕ) (x y : ι → F) : F :=
  CodingTheory.hermitianInner q x y

/-- Hermitian dual code `C^{⊥_H}` over `𝔽_{q^2}` (Section 2.1). -/
abbrev hermitianDualCode {F ι : Type*} [Field F] [Finite F] [Fintype ι] (q : ℕ)
    (hq : Nat.card F = q ^ 2) (C : LinearCode F ι) : LinearCode F ι :=
  Submodule.hermitianDual q hq C

/-- Hermitian self-orthogonality `C ⊆ C^{⊥_H}` (Section 2.1). -/
abbrev IsHermitianSelfOrthogonalCode {F ι : Type*} [Field F] [Finite F] [Fintype ι] (q : ℕ)
    (hq : Nat.card F = q ^ 2) (C : LinearCode F ι) : Prop :=
  Submodule.IsHermitianSelfOrthogonal q hq C

/-- Hermitian self-duality `C = C^{⊥_H}` (Section 2.1). -/
abbrev IsHermitianSelfDualCode {F ι : Type*} [Field F] [Finite F] [Fintype ι] (q : ℕ)
    (hq : Nat.card F = q ^ 2) (C : LinearCode F ι) : Prop :=
  Submodule.IsHermitianSelfDual q hq C

/-- Definition 1: `[k, t, h, η]`-twisted polynomials `𝒫_{k,n}[t, h, η]` over `F`. -/
abbrev twistedPolys {F : Type*} [Field F] (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) : Submodule F F[X] :=
  twistedPolySubspace k t h η

/-- Definition 2: Generalized twisted Reed–Solomon code `GTRS_{k,n}[α, v, t, h, η]`. -/
abbrev gtrsCode {F ι : Type*} [Field F] (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ}
    (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) : LinearCode F ι :=
  tgrsCode α v k t h η

/-- Definition 3 (Dodunekov–Landgev): Almost MDS (`AMDS`) linear code `[n, k, n - k]`. -/
abbrev IsAlmostMDSCode {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) : Prop :=
  IsAMDS C

/-- Definition 3 (Dodunekov–Landgev): Near MDS (`NMDS`) linear code (`C` and `C^{⊥_E}` AMDS). -/
abbrev IsNearMDSCode {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) : Prop :=
  IsNMDS C

end Preliminaries

/-! ### `(+)`-generalized twisted Reed–Solomon codes -/

section PlusGTRS

variable {F ι : Type*} [Field F]

/-- The `(+)`-generalized twisted Reed–Solomon code `GTRS_{k, n}[α, v, 1, k - 1, η]`, obtained as
the single-twist specialization `ℓ = 1`, `t = 1`, `h = k - 1` of `TauCeti.tgrsCode`. -/
def gtrsPlusCode (α : ι → F) (v : ι → Fˣ) (k : ℕ) (η : Fˣ) : LinearCode F ι :=
  tgrsCode α v k (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ k - 1) (fun _ : Fin 1 ↦ η)

/-- Definitional equation for `gtrsPlusCode`. -/
theorem gtrsPlusCode_def (α : ι → F) (v : ι → Fˣ) (k : ℕ) (η : Fˣ) :
    gtrsPlusCode α v k η =
      tgrsCode α v k (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ k - 1) (fun _ : Fin 1 ↦ η) := (rfl)

/-- Membership characterization for `gtrsPlusCode` when `1 ≤ k`: a word lies in
`gtrsPlusCode α v k η` if and only if it is the `v`-weighted evaluation of
`f + C ((η : F) * f.coeff (k - 1)) * X ^ k` for some `f ∈ Polynomial.degreeLT F k`. -/
@[simp, grind =]
theorem mem_gtrsPlusCode {α : ι → F} {v : ι → Fˣ} {k : ℕ} (hk : 1 ≤ k) {η : Fˣ}
    {x : ι → F} :
    x ∈ gtrsPlusCode α v k η ↔
      ∃ f ∈ Polynomial.degreeLT F k,
        ∀ i : ι, (v i : F) * (f + C ((η : F) * f.coeff (k - 1)) * X ^ k).eval (α i) = x i := by
  rw [gtrsPlusCode_def, mem_tgrsCode]
  have hpow : k - 1 + 1 = k := Nat.sub_add_cancel hk
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.1, p.2, fun i ↦ ?_⟩
    simpa [twistedPolyLinearMap_apply, hpow, ← Polynomial.C_mul_X_pow_eq_monomial] using hp i
  · rintro ⟨f, hf, hfx⟩
    refine ⟨⟨f, hf⟩, fun i ↦ ?_⟩
    simpa [twistedPolyLinearMap_apply, hpow, ← Polynomial.C_mul_X_pow_eq_monomial] using hfx i

/-- A `(+)`-GTRS code `gtrsPlusCode α v k η` contains the lower-degree GRS code
`grsCode α v (k - 1)`. -/
theorem grsCode_pred_le_gtrsPlusCode (α : ι → F) (v : ι → Fˣ) {k : ℕ} (hk : 1 ≤ k) (η : Fˣ) :
    grsCode α v (k - 1) ≤ gtrsPlusCode α v k η := by
  intro x hx
  rw [mem_grsCode] at hx
  obtain ⟨f, hf, hfx⟩ := hx
  rw [mem_gtrsPlusCode hk]
  have hf_lt : f ∈ Polynomial.degreeLT F k := Polynomial.degreeLT_mono (Nat.sub_le k 1) hf
  have hcoeff : f.coeff (k - 1) = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hf)
  refine ⟨f, hf_lt, fun i ↦ ?_⟩
  simpa [hcoeff] using hfx i

section Dimension

variable [Fintype ι]

/-- Under `1 ≤ k < Fintype.card ι` and injective `α`, `gtrsPlusCode α v k η` has dimension `k`. -/
theorem finrank_gtrsPlusCode {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) (η : Fˣ) :
    Module.finrank F (gtrsPlusCode α v k η) = k := by
  rw [gtrsPlusCode_def]
  exact finrank_tgrsCode hα v _ _ _ hk1 hk.le (le_refl _) (fun _ ↦ ⟨le_rfl, by omega⟩)

/-- Under `1 ≤ k < Fintype.card ι` and injective `α`, `gtrsPlusCode α v k η ≠ ⊥`. -/
theorem gtrsPlusCode_ne_bot {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) (η : Fˣ) :
    gtrsPlusCode α v k η ≠ ⊥ := by
  intro hbot
  have hdim := finrank_gtrsPlusCode hα v hk1 hk η
  rw [hbot, finrank_bot] at hdim
  omega

/-- Under `1 ≤ k < Fintype.card ι` and injective `α`, `gtrsPlusCode α v k η ≠ ⊤`. -/
theorem gtrsPlusCode_ne_top {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) (η : Fˣ) :
    gtrsPlusCode α v k η ≠ ⊤ := by
  intro htop
  have hdim := finrank_gtrsPlusCode hα v hk1 hk η
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hdim
  omega

end Dimension

end PlusGTRS

/-! ### Hook–twist block matrix for GTRS generator matrices -/

section HookTwistMatrix

variable {F : Type*} [Field F]

/-- The `k × m` right-hand hook–twist block matrix `L` appearing in `[I_k | L] * V_n(α, v)`,
with `(r, c)`-entry `∑ j, if h j = r ∧ t j = c + 1 then η j else 0`. -/
def gtrsHookTwistMatrix (k m : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    Matrix (Fin k) (Fin m) F :=
  Matrix.of fun r : Fin k ↦ fun c : Fin m ↦
    ∑ j : Fin ℓ, if h j = (r : ℕ) ∧ t j = (c : ℕ) + 1 then (η j : F) else 0

/-- Definitional formula for `gtrsHookTwistMatrix`. -/
theorem gtrsHookTwistMatrix_def (k m : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    gtrsHookTwistMatrix (F := F) k m t h η =
      Matrix.of fun r : Fin k ↦ fun c : Fin m ↦
        ∑ j : Fin ℓ, if h j = (r : ℕ) ∧ t j = (c : ℕ) + 1 then (η j : F) else 0 := (rfl)

/-- Entrywise formula for `gtrsHookTwistMatrix`. -/
@[simp, grind =]
theorem gtrsHookTwistMatrix_apply (k m : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ)
    (r : Fin k) (c : Fin m) :
    gtrsHookTwistMatrix (F := F) k m t h η r c =
      ∑ j : Fin ℓ, if h j = (r : ℕ) ∧ t j = (c : ℕ) + 1 then (η j : F) else 0 := (rfl)

end HookTwistMatrix

/-! ### `𝔽_q`-affine evaluation cosets in `𝔽_{q^2}` -/

section AffineCosets

/-- The `𝔽_q`-affine coset `A_l = a_l * β + 𝔽_q` inside a field `F` of cardinality `q ^ 2`,
where `𝔽_q` is realized as the fixed subfield `{x : F | x ^ q = x}`. -/
def affineCoset {F : Type*} [Field F] (q : ℕ) (a_l β : F) : Set F :=
  {y : F | ∃ x : F, x ^ q = x ∧ y = a_l * β + x}

/-- Membership characterization for `affineCoset`. -/
@[simp]
theorem mem_affineCoset {F : Type*} [Field F] {q : ℕ} {a_l β y : F} :
    y ∈ affineCoset q a_l β ↔ ∃ x : F, x ^ q = x ∧ y = a_l * β + x := Iff.rfl

/-- The scaled `𝔽_q`-affine coset `A_{l,m} = a_l + β * 𝔽_q` inside a field `F` of cardinality
`q ^ 2`, where `𝔽_q` is realized as the fixed subfield `{x : F | x ^ q = x}`. -/
def scaledAffineCoset {F : Type*} [Field F] (q : ℕ) (a_l β : F) : Set F :=
  {y : F | ∃ x : F, x ^ q = x ∧ y = a_l + β * x}

/-- Membership characterization for `scaledAffineCoset`. -/
@[simp]
theorem mem_scaledAffineCoset {F : Type*} [Field F] {q : ℕ} {a_l β y : F} :
    y ∈ scaledAffineCoset q a_l β ↔ ∃ x : F, x ^ q = x ∧ y = a_l + β * x := Iff.rfl

end AffineCosets

end

end Papers.arxiv_2202_11457
