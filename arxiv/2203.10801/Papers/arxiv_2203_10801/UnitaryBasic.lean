module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.Basic
public import PaperLib.LinearAlgebra.SesquilinearForm.WittExtension
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.Four

/-!
# Unitary 3-Transposition Foundations and Witt Chain Extension over $\mathbb{F}_4$

This module formalizes the unitary 3-transposition geometry over $\mathbb{F}_4$ (Section 2, line
88), Witt chain conjugacy and extension (Lemma 4 / `main`, unitary case), equality
$\varphi(SU_n(2)) = \varphi(U_n(2))$, and the Section 2 line 88 generation boundary witness
(`closure_unitaryTransvectionSet_ne_top`) of `arXiv:2203.10801v1`.

## Main declarations

- `F4`, `HF4`, `U4`, `σF4`
- `unitaryTransvectionSet`, `specialUnitaryTransvectionSet`, `unitaryTransvectionElem`,
  `specialUnitaryTransvectionElem`, `commute_unitaryTransvection_iff`,
  `exists_extend_unitaryF4Chain`
- `symEmbedBound_specialUnitary_eq`, `closure_unitaryTransvectionSet_ne_top`

## Source correspondence

- `main.tex`: Section 2 unitary notation (lines 88, 92); Lemma 4
  (`main`, lines 117–122).

## Implementation notes

- `main.tex:88`: unitary transvections have determinant `1`, so never generate `GU_n(2)` for
  `n ≥ 1` (`closure_unitaryTransvectionSet_ne_top`), while `symEmbedBound` coincides across
  `GU_n(2)` and `SU_n(2)` (`symEmbedBound_specialUnitary_eq`).
-/

public section

namespace Papers.arxiv_2203_10801

section UnitaryF4

lemma commute_conj_iff {G : Type*} [Group G] (g a b : G) :
    Commute (g * a * g⁻¹) (g * b * g⁻¹) ↔ Commute a b :=
  ⟨fun h ↦ mul_left_cancel (mul_right_cancel (by
      calc g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
        _ = (g * b * g⁻¹) * (g * a * g⁻¹) := h.eq
        _ = g * (b * a) * g⁻¹ := by group)),
   fun h ↦ by
     calc (g * a * g⁻¹) * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group
       _ = (g * b * g⁻¹) * (g * a * g⁻¹) := by rw [h.eq]; group⟩

lemma subgroup_commute_iff {G : Type*} [Group G] (H : Subgroup G) (a b : H) :
    Commute a b ↔ Commute (a : G) (b : G) :=
  ⟨fun h ↦ congrArg Subtype.val h.eq, fun h ↦ Subtype.ext h.eq⟩

lemma isTranspositionChain_conj_iff {G : Type*} [Group G] {D : Set G}
    (hD : ∀ g d, d ∈ D → g * d * g⁻¹ ∈ D) (g : G) {m : ℕ} (c : Fin m → G) :
    IsTranspositionChain D (fun i ↦ g * c i * g⁻¹) ↔ IsTranspositionChain D c :=
  ⟨fun hc ↦ ⟨fun i ↦ by
      have h := hD g⁻¹ _ (hc.1 i)
      simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel_right,
        inv_mul_cancel_right] using h, fun i j h ↦ hc.2.1 (congrArg (fun x ↦ g * x * g⁻¹) h :
      (fun k ↦ g * c k * g⁻¹) i = (fun k ↦ g * c k * g⁻¹) j),
    fun i j hij ↦ (commute_conj_iff g (c i) (c j)).symm.trans (hc.2.2 i j hij)⟩,
  fun hc ↦ ⟨fun i ↦ hD g _ (hc.1 i), fun i j h ↦ hc.2.1 (mul_left_cancel (mul_right_cancel h)),
    fun i j hij ↦ (commute_conj_iff g (c i) (c j)).trans (hc.2.2 i j hij)⟩⟩

private noncomputable def spanBasisConstr {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {m : ℕ} {v : Fin m → V} (hv : LinearIndependent K v) (w : Fin m → V) :
    Submodule.span K (Set.range v) →ₗ[K] V := (Module.Basis.span hv).constr ℕ w

private lemma spanBasisConstr_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} {v : Fin m → V} (hv : LinearIndependent K v) (w : Fin m → V) (i : Fin m) :
    spanBasisConstr hv w (Module.Basis.span hv i) = w i :=
  (Module.Basis.span hv).constr_basis ℕ w i

private lemma basis_span_val {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} {v : Fin m → V} (hv : LinearIndependent K v) (i : Fin m) :
    ((Module.Basis.span hv i : Submodule.span K (Set.range v)) : V) = v i :=
  congrArg Subtype.val (Module.Basis.span_apply hv i)

private lemma spanBasisConstr_injective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} {v : Fin m → V} (hv : LinearIndependent K v) {w : Fin m → V}
    (hw : LinearIndependent K w) : Function.Injective (spanBasisConstr hv w) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; let b := Module.Basis.span hv
  rw [LinearMap.mem_ker, ← b.sum_repr x, map_sum] at hx
  simp only [map_smul, b, spanBasisConstr_basis] at hx
  have hcoeff := Fintype.linearIndependent_iff.mp hw (fun i ↦ b.repr x i) hx
  rw [← b.sum_repr x]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hcoeff i]

/-- The four-element finite field $\mathbb{F}_4 = \mathrm{GF}(4)$. -/
abbrev F4 := GaloisField 2 2

/-- The standard Hermitian form on $\mathbb{F}_4^n$. -/
noncomputable abbrev HF4 (n : ℕ) := LinearMap.stdHermitianFormF4 n

/-- The unitary isometry group $U_n(2)$ of the standard Hermitian form on $\mathbb{F}_4^n$. -/
noncomputable abbrev U4 (n : ℕ) := (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup

/-- The involutive Frobenius automorphism $x \mapsto x^2$ of $\mathbb{F}_4$. -/
noncomputable abbrev σF4 : F4 →+* F4 := iterateFrobeniusEquiv F4 2 1

lemma f4_card_eq_four : Nat.card F4 = 4 := GaloisField.card 2 2 two_ne_zero

lemma f4_two_eq_zero : (2 : F4) = 0 :=
  TauCeti.two_eq_zero_of_natCard_eq_four f4_card_eq_four

lemma f4_one_add_one : (1 + 1 : F4) = 0 :=
  by simpa [one_add_one_eq_two] using f4_two_eq_zero

lemma f4_frob_apply (x : F4) : σF4 x = x ^ 2 := by
  simp [σF4, iterateFrobeniusEquiv, frobenius_def, sq]

private lemma f4_frob_involutive : Function.Involutive σF4 := fun x ↦ by
  have : Finite F4 := Nat.finite_of_card_ne_zero (by rw [f4_card_eq_four]; decide)
  let _ : Fintype F4 := Fintype.ofFinite F4
  rw [f4_frob_apply, f4_frob_apply, ← pow_mul]
  simpa [← Nat.card_eq_fintype_card, f4_card_eq_four] using FiniteField.pow_card x

private lemma f4_frob_ne_id : σF4 ≠ RingHom.id F4 := fun heq ↦ by
  obtain ⟨α, hα⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four f4_card_eq_four
  have h1 : α ^ 2 = α := by simpa [f4_frob_apply] using DFunLike.congr_fun heq α
  exact one_ne_zero (by linear_combination hα - h1 - α * f4_one_add_one)

lemma f4_frob_mul_self_eq_zero_iff (c : F4) : σF4 c * c = 0 ↔ c = 0 := by
  rw [f4_frob_apply, ← pow_succ]; exact pow_eq_zero_iff (by decide)

lemma f4_root_props {α : F4} (hα : α ^ 2 + α + 1 = 0) :
    α ≠ 0 ∧ α ≠ 1 ∧ α ^ 3 = 1 ∧ α + 1 ≠ 0 ∧ 1 + α ≠ 0 := by
  have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0] at hα; simp at hα
  have hα1 : α ≠ 1 := fun h1 ↦ by
    rw [h1, one_pow] at hα; exact one_ne_zero (by linear_combination hα - f4_one_add_one)
  have hα3 : α ^ 3 = 1 := by linear_combination (α - 1) * hα
  have hαp1 : α + 1 ≠ 0 := fun h0 ↦ hα1 (by linear_combination h0 - f4_one_add_one)
  exact ⟨hα0, hα1, hα3, hαp1, by rwa [add_comm]⟩

lemma f4_natCast_eq_zero_of_even {k : ℕ} (hk : Even k) : (k : F4) = 0 := by
  obtain ⟨r, rfl⟩ := hk; rw [Nat.cast_add, ← two_mul, f4_two_eq_zero, zero_mul]

lemma f4_natCast_eq_one_of_odd {k : ℕ} (hk : Odd k) : (k : F4) = 1 := by
  obtain ⟨r, rfl⟩ := hk
  rw [Nat.cast_add, Nat.cast_one, f4_natCast_eq_zero_of_even (even_two_mul r), zero_add]

/-- The set of singular unitary transvections $\tau_{v, 1}$ in
$U_n(2) = \mathrm{sesqIsometryGroup}(\mathrm{stdHermitianFormF4}\ n)$. -/
@[expose] def unitaryTransvectionSet (n : ℕ) :
    Set (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup :=
  {g | ∃ (v : Fin n → GaloisField 2 2) (hv : LinearMap.stdHermitianFormF4 n v v = 0),
    v ≠ 0 ∧ (g : (Fin n → GaloisField 2 2) ≃ₗ[GaloisField 2 2] (Fin n → GaloisField 2 2)) =
      LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) v 1 hv}

/-- Membership characterization for `unitaryTransvectionSet`. -/
@[simp, grind =] theorem mem_unitaryTransvectionSet_iff {n : ℕ}
    (g : (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup) :
    g ∈ unitaryTransvectionSet n ↔
      ∃ (v : Fin n → GaloisField 2 2) (hv : LinearMap.stdHermitianFormF4 n v v = 0),
        v ≠ 0 ∧ (g : (Fin n → GaloisField 2 2) ≃ₗ[GaloisField 2 2] (Fin n → GaloisField 2 2)) =
          LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) v 1 hv := Iff.rfl

/-- The set of singular unitary transvections $\tau_{v, 1}$ in
$SU_n(2) = \mathrm{specialSesqIsometryGroup}(\mathrm{stdHermitianFormF4}\ n)$. -/
@[expose] def specialUnitaryTransvectionSet (n : ℕ) :
    Set (LinearMap.stdHermitianFormF4 n).specialSesqIsometryGroup :=
  {g | ∃ (v : Fin n → GaloisField 2 2) (hv : LinearMap.stdHermitianFormF4 n v v = 0),
    v ≠ 0 ∧ (g : (Fin n → GaloisField 2 2) ≃ₗ[GaloisField 2 2] (Fin n → GaloisField 2 2)) =
      LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) v 1 hv}

/-- Membership characterization for `specialUnitaryTransvectionSet`. -/
@[simp, grind =] theorem mem_specialUnitaryTransvectionSet_iff {n : ℕ}
    (g : (LinearMap.stdHermitianFormF4 n).specialSesqIsometryGroup) :
    g ∈ specialUnitaryTransvectionSet n ↔
      ∃ (v : Fin n → GaloisField 2 2) (hv : LinearMap.stdHermitianFormF4 n v v = 0),
        v ≠ 0 ∧ (g : (Fin n → GaloisField 2 2) ≃ₗ[GaloisField 2 2] (Fin n → GaloisField 2 2)) =
          LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) v 1 hv := Iff.rfl

/-- A singular unitary transvection bundled as an element of
`(LinearMap.stdHermitianFormF4 n).sesqIsometryGroup`. -/
@[expose] noncomputable def unitaryTransvectionElem {n : ℕ} (v : Fin n → GaloisField 2 2)
    (hv : LinearMap.stdHermitianFormF4 n v v = 0) :
    (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup :=
  ⟨LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) v 1 hv,
    LinearMap.unitaryTransvection_mem_sesqIsometryGroup (LinearMap.isSymm_stdHermitianFormF4 n) hv
      (by simpa [map_one] using f4_one_add_one)⟩

/-- Underlying linear equivalence of `unitaryTransvectionElem`. -/
@[simp, grind =] theorem coe_unitaryTransvectionElem {n : ℕ} (v : Fin n → GaloisField 2 2)
    (hv : LinearMap.stdHermitianFormF4 n v v = 0) :
    ((unitaryTransvectionElem v hv : (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup) :
      (Fin n → GaloisField 2 2) ≃ₗ[GaloisField 2 2] (Fin n → GaloisField 2 2)) =
      LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) v 1 hv := rfl

/-- A singular unitary transvection bundled as an element of
`(LinearMap.stdHermitianFormF4 n).specialSesqIsometryGroup`. -/
@[expose] noncomputable def specialUnitaryTransvectionElem {n : ℕ} (v : Fin n → GaloisField 2 2)
    (hv : LinearMap.stdHermitianFormF4 n v v = 0) :
    (LinearMap.stdHermitianFormF4 n).specialSesqIsometryGroup :=
  ⟨LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) v 1 hv,
    LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup hv⟩

/-- Underlying linear equivalence of `specialUnitaryTransvectionElem`. -/
@[simp, grind =] theorem coe_specialUnitaryTransvectionElem {n : ℕ} (v : Fin n → GaloisField 2 2)
    (hv : LinearMap.stdHermitianFormF4 n v v = 0) :
    ((specialUnitaryTransvectionElem v hv :
      (LinearMap.stdHermitianFormF4 n).specialSesqIsometryGroup) :
      (Fin n → GaloisField 2 2) ≃ₗ[GaloisField 2 2] (Fin n → GaloisField 2 2)) =
      LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) v 1 hv := rfl

theorem unitaryTransvectionElem_mem {n : ℕ} {v : Fin n → GaloisField 2 2}
    (hv : LinearMap.stdHermitianFormF4 n v v = 0) (hv0 : v ≠ 0) :
    unitaryTransvectionElem v hv ∈ unitaryTransvectionSet n := ⟨v, hv, hv0, rfl⟩

theorem specialUnitaryTransvectionElem_mem {n : ℕ} {v : Fin n → GaloisField 2 2}
    (hv : LinearMap.stdHermitianFormF4 n v v = 0) (hv0 : v ≠ 0) :
    specialUnitaryTransvectionElem v hv ∈ specialUnitaryTransvectionSet n := ⟨v, hv, hv0, rfl⟩

/-- **Section 2 line 88 boundary witness**: for every `n ≥ 1`, singular unitary transvections all
have determinant `1`, whereas `(stdHermitianFormF4 n).sesqIsometryGroup` contains diagonal
reflections of determinant `α ≠ 1`, so `Subgroup.closure (unitaryTransvectionSet n) ≠ ⊤`. -/
theorem closure_unitaryTransvectionSet_ne_top {n : ℕ} (hn : 1 ≤ n) :
    Subgroup.closure (unitaryTransvectionSet n) ≠ ⊤ := by
  intro htop
  obtain ⟨α, hα⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four f4_card_eq_four
  obtain ⟨hα0, hα1, hα3, _, _⟩ := f4_root_props hα
  let d : (Fin n → F4) ≃ₗ[F4] (Fin n → F4) :=
    { toFun := fun x i ↦ if i.1 = 0 then α * x i else x i
      invFun := fun x i ↦ if i.1 = 0 then α⁻¹ * x i else x i
      left_inv := fun x ↦ funext fun i ↦ by
        dsimp only; split_ifs <;> simp [inv_mul_cancel_left₀ hα0]
      right_inv := fun x ↦ funext fun i ↦ by
        dsimp only; split_ifs <;> simp [mul_inv_cancel_left₀ hα0]
      map_add' := fun x y ↦ funext fun i ↦ by simp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
      map_smul' := fun c x ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hd_mem : d ∈ (HF4 n).sesqIsometryGroup := by
    rw [LinearMap.mem_sesqIsometryGroup_iff, LinearMap.isSesqIsometry_iff]
    intro x y
    simp only [LinearMap.stdHermitianFormF4_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change σF4 (if i.1 = 0 then α * x i else x i) * (if i.1 = 0 then α * y i else y i) = _
    split_ifs
    · rw [map_mul, f4_frob_apply]
      calc α ^ 2 * σF4 (x i) * (α * y i) = α ^ 3 * (σF4 (x i) * y i) := by ring
        _ = σF4 (x i) * y i := by rw [hα3, one_mul]
    · rfl
  have hdet1 : ∀ g ∈ Subgroup.closure (unitaryTransvectionSet n), LinearEquiv.det g.1 = 1 := by
    intro g hg
    refine Subgroup.closure_induction (p := fun x _ ↦ LinearEquiv.det x.1 = 1) ?_ ?_ ?_ ?_ hg
    · rintro x ⟨v, hv, _, hxeq⟩
      have hmem := LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup hv
      rw [hxeq]
      exact LinearMap.det_coe_specialSesqIsometryGroup ⟨_, hmem⟩
    · exact map_one LinearEquiv.det
    · intro x y _ _ hx hy
      change LinearEquiv.det (x.1 * y.1) = 1
      rw [map_mul, hx, hy, one_mul]
    · intro x _ hx
      change LinearEquiv.det x.1⁻¹ = 1
      rw [map_inv, hx, inv_one]
  have hd_det1 : LinearEquiv.det d = 1 :=
    hdet1 ⟨d, hd_mem⟩ (htop ▸ Subgroup.mem_top _)
  let b : Module.Basis (Fin n) F4 (Fin n → F4) := Pi.basisFun F4 (Fin n)
  have hdiag : (d : (Fin n → F4) →ₗ[F4] (Fin n → F4)).toMatrix b b =
      Matrix.diagonal (fun i : Fin n ↦ if i.1 = 0 then α else 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, Pi.basisFun_repr, Pi.basisFun_apply, d, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hij : i = j <;> by_cases hi0 : i.1 = 0 <;> simp [hij, hi0]
  have hdet_val : ((LinearEquiv.det d : F4ˣ) : F4) = α := by
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix b, hdiag, Matrix.det_diagonal]
    rw [Finset.prod_eq_single ⟨0, hn⟩]
    · simp
    · intro i _ hi0
      have hi_ne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      simp [hi_ne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hd_det1, Units.val_one] at hdet_val
  exact hα1 hdet_val.symm

/-- `symEmbedBound` coincides on `SU_n(2)` and `U_n(2)`, because swaps generate `Perm (Fin k)` and
every singular unitary transvection lies in `SU_n(2)`. -/
theorem symEmbedBound_specialUnitary_eq (n : ℕ) :
    symEmbedBound (LinearMap.stdHermitianFormF4 n).specialSesqIsometryGroup
      (specialUnitaryTransvectionSet n) =
    symEmbedBound (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup
      (unitaryTransvectionSet n) := by
  let ι : (HF4 n).specialSesqIsometryGroup →* U4 n :=
    { toFun := fun g ↦ ⟨g.1, g.2.1⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι := fun _ _ hab ↦
    Subtype.ext (congrArg (fun x : U4 n ↦ x.1) hab)
  have hset_eq :
      {k : ℕ | ∃ ψ : Equiv.Perm (Fin k) →* (HF4 n).specialSesqIsometryGroup,
        Function.Injective ψ ∧ ∀ τ : Equiv.Perm (Fin k), τ.IsSwap →
          ψ τ ∈ specialUnitaryTransvectionSet n} =
      {k : ℕ | ∃ ψ : Equiv.Perm (Fin k) →* U4 n,
        Function.Injective ψ ∧ ∀ τ : Equiv.Perm (Fin k), τ.IsSwap →
          ψ τ ∈ unitaryTransvectionSet n} := by
    ext k
    refine ⟨fun ⟨ψ, hψ_inj, hψ_swap⟩ ↦ ⟨ι.comp ψ, hι_inj.comp hψ_inj, fun τ hτ ↦ hψ_swap τ hτ⟩,
      fun ⟨ψ, hψ_inj, hψ_swap⟩ ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | _
    · exact ⟨1, fun a b _ ↦ Subsingleton.elim a b, fun τ ⟨i, _, _, _⟩ ↦ i.elim0⟩
    · have hmem_su : ∀ σ : Equiv.Perm (Fin k),
          (ψ σ).1 ∈ (HF4 n).specialSesqIsometryGroup := by
        intro σ
        have htop : σ ∈ Subgroup.closure {τ : Equiv.Perm (Fin k) | τ.IsSwap} := by
          rw [(PaperLib.Group.Equiv.Perm.isThreeTranspositionGroup_isSwap k).closure_eq_top]
          exact Subgroup.mem_top _
        refine Subgroup.closure_induction
          (p := fun x _ ↦ (ψ x).1 ∈ (HF4 n).specialSesqIsometryGroup)
          (fun τ hτ ↦ ?_)
          (by rw [map_one]; exact Subgroup.one_mem _)
          (fun x y _ _ hx hy ↦ by rw [map_mul]; exact Subgroup.mul_mem _ hx hy)
          (fun x _ hx ↦ by rw [map_inv]; exact Subgroup.inv_mem _ hx) htop
        rcases hψ_swap τ hτ with ⟨v, hv, _, hveq⟩
        rw [hveq]
        exact LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup hv
      let ψ' : Equiv.Perm (Fin k) →* (HF4 n).specialSesqIsometryGroup :=
        { toFun := fun σ ↦ ⟨(ψ σ).1, hmem_su σ⟩
          map_one' := Subtype.ext (show (ψ 1).1 = 1 from congrArg Subtype.val (map_one ψ))
          map_mul' := fun a b ↦ Subtype.ext
            (show (ψ (a * b)).1 = (ψ a).1 * (ψ b).1 from congrArg Subtype.val (map_mul ψ a b)) }
      refine ⟨ψ', fun a b hab ↦ hψ_inj (Subtype.ext
          (congrArg (fun x : (HF4 n).specialSesqIsometryGroup ↦ x.1) hab)),
        fun τ hτ ↦ hψ_swap τ hτ⟩
  change PaperLib.Group.symEmbedBound _ _ = PaperLib.Group.symEmbedBound _ _
  rw [PaperLib.Group.symEmbedBound_def, PaperLib.Group.symEmbedBound_def, hset_eq]

/-- Commutation of two singular unitary transvections over $\mathbb{F}_4$ is equivalent to
orthogonality of their centers. -/
theorem commute_unitaryTransvection_iff {n : ℕ} {v u : Fin n → GaloisField 2 2}
    (hv : LinearMap.stdHermitianFormF4 n v v = 0) (hu : LinearMap.stdHermitianFormF4 n u u = 0) :
    Commute (LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) v 1 hv)
      (LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) u 1 hu) ↔
      LinearMap.stdHermitianFormF4 n v u = 0 := by
  rw [← LinearMap.commutator_unitaryTransvection_stdHermitianFormF4_eq_one_iff hv hu,
    commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]; rfl

/-- Conjugating a singular unitary transvection by an isometry transforms its center. -/
theorem unitaryTransvection_conj {n : ℕ} (g : (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup)
    {v : Fin n → GaloisField 2 2} (hv : LinearMap.stdHermitianFormF4 n v v = 0) :
    (g : (Fin n → GaloisField 2 2) ≃ₗ[GaloisField 2 2] (Fin n → GaloisField 2 2)) *
        LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) v 1 hv *
        (g⁻¹ : (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup) =
      LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) (g.1 v) 1
        ((LinearMap.isSesqIsometry_iff.mp
          (LinearMap.mem_sesqIsometryGroup_iff.mp g.2) v v).trans hv) := by
  refine LinearEquiv.ext fun x ↦ ?_
  have hginv := LinearMap.isSesqIsometry_iff.mp
    (LinearMap.mem_sesqIsometryGroup_iff.mp (inv_mem g.2)) (g.1 v) x
  change HF4 n (g.1.symm (g.1 v)) (g.1.symm x) = HF4 n (g.1 v) x at hginv
  rw [LinearEquiv.symm_apply_apply] at hginv
  simp only [mul_apply_eq_comp, LinearMap.unitaryTransvection_apply, one_mul, map_add, map_smul]
  have hinv_eq : ((g⁻¹ : U4 n) : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) = g.1.symm := rfl
  rw [hinv_eq, hginv, LinearEquiv.apply_symm_apply]

lemma u4_isometry_iso {n : ℕ} (g : U4 n) {v : Fin n → F4} (hv : HF4 n v v = 0) :
    HF4 n (g.1 v) (g.1 v) = 0 :=
  (LinearMap.isSesqIsometry_iff.mp (LinearMap.mem_sesqIsometryGroup_iff.mp g.2) v v).trans hv

lemma unitaryTransvectionElem_congr {n : ℕ} {v w : Fin n → F4}
    (hv : HF4 n v v = 0) (hw : HF4 n w w = 0) (hvw : v = w) :
    unitaryTransvectionElem v hv = unitaryTransvectionElem w hw := by subst hvw; rfl

lemma unitaryTransvectionElem_conj {n : ℕ} (g : U4 n) {v : Fin n → F4}
    (hv : HF4 n v v = 0) : g * unitaryTransvectionElem v hv * g⁻¹ =
      unitaryTransvectionElem (g.1 v) (u4_isometry_iso g hv) :=
  Subtype.ext (unitaryTransvection_conj g hv)

lemma u4_conj_chain_eq {n m : ℕ} (Φg : U4 n) (c : Fin m → U4 n)
    {v w : Fin m → (Fin n → F4)} (hv_iso : ∀ i, HF4 n (v i) (v i) = 0)
    (hw_iso : ∀ i, HF4 n (w i) (w i) = 0) (hv_eq : ∀ i, (c i : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) =
      LinearMap.unitaryTransvection (HF4 n) (v i) 1 (hv_iso i))
    (hΦ : ∀ i, Φg.1 * LinearMap.unitaryTransvection (HF4 n) (v i) 1 (hv_iso i) *
      (Φg⁻¹ : U4 n) = LinearMap.unitaryTransvection (HF4 n) (w i) 1 (hw_iso i)) (i : Fin m) :
    Φg * c i * Φg⁻¹ = unitaryTransvectionElem (w i) (hw_iso i) := by
  apply Subtype.ext; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rw [hv_eq i]; exact hΦ i

/-- Every proper initial segment of a chain of nonzero isotropic vectors in a sesquilinear space
is linearly independent. -/
theorem linearIndependent_of_isoSesqChain {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K →+* K} (B : V →ₛₗ[σ] V →ₗ[K] K) {m : ℕ} (w : Fin (m + 1) → V)
    (hortho : ∀ i j : Fin (m + 1), i.1 + 1 < j.1 → B (w i) (w j) = 0)
    (hnext : ∀ i j : Fin (m + 1), i.1 + 1 = j.1 → B (w i) (w j) ≠ 0) :
    LinearIndependent K (fun i : Fin m ↦ w i.castSucc) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hcex; push Not at hcex
  let S := Finset.univ.filter (fun i : Fin m ↦ c i ≠ 0); have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hcex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let r : Fin m := S.max' hS
  have hr_ne : c r ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hgt : ∀ i : Fin m, r < i → c i = 0 := fun i hi ↦ by
    by_contra hci
    exact not_lt_of_ge (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)) hi
  let r' : Fin (m + 1) := ⟨r.1 + 1, Nat.succ_lt_succ r.isLt⟩
  have hpair : ∑ i : Fin m, (B (c i • w i.castSucc)) (w r') = 0 := by
    rw [← LinearMap.sum_apply, ← map_sum, hc, map_zero, LinearMap.zero_apply]
  rw [Finset.sum_eq_single r (fun i _ hir ↦ by
      simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]; by_cases hir_gt : r < i
      · rw [hgt i hir_gt, map_zero, zero_mul]
      · have hlt_i : i.1 < r.1 :=
          Nat.lt_of_le_of_ne (Nat.not_lt.mp hir_gt) (fun h ↦ hir (Fin.ext h))
        have hlt_r' : i.castSucc.1 + 1 < r'.1 := Nat.succ_lt_succ (Nat.succ_le_of_lt hlt_i)
        rw [hortho i.castSucc r' hlt_r', mul_zero])
    (fun h ↦ absurd (Finset.mem_univ r) h)] at hpair
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, map_eq_zero] at hpair
  exact hpair.elim hr_ne (hnext r.castSucc r' rfl)

lemma linearIndependent_of_isoSesqPair {n m : ℕ} (w : Fin (m + 1) → (Fin n → F4))
    (hw_pair : ∀ i j : Fin (m + 1), i ≠ j →
      (HF4 n (w i) (w j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) :
    LinearIndependent F4 (fun i : Fin m ↦ w i.castSucc) :=
  linearIndependent_of_isoSesqChain (HF4 n) w
    (fun i j hij ↦ (hw_pair i j (by simp only [ne_eq, Fin.ext_iff]; omega)).mpr (by omega))
    (fun i j hadj h0 ↦ by
      have hbad := (hw_pair i j (by simp only [ne_eq, Fin.ext_iff]; omega)).mp h0; omega)

/-- **Lemma 4 (`main`) for unitary spaces over $\mathbb{F}_4$**: any two linearly independent
chains of singular unitary transvections of the same length in $U_n(2)$ are conjugate under
$U_n(2)$. -/
theorem exists_extend_unitaryF4Chain {n m : ℕ} {v w : Fin m → (Fin n → GaloisField 2 2)}
    (hv_li : LinearIndependent (GaloisField 2 2) v)
    (hw_li : LinearIndependent (GaloisField 2 2) w)
    (hv_iso : ∀ i, LinearMap.stdHermitianFormF4 n (v i) (v i) = 0)
    (hw_iso : ∀ i, LinearMap.stdHermitianFormF4 n (w i) (w i) = 0)
    (_hv_ne : ∀ i, v i ≠ 0) (hw_ne : ∀ i, w i ≠ 0) (hv_pair : ∀ i j : Fin m, i ≠ j →
      (LinearMap.stdHermitianFormF4 n (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1))
    (hw_pair : ∀ i j : Fin m, i ≠ j →
      (LinearMap.stdHermitianFormF4 n (w i) (w j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) :
    ∃ Φ ∈ (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup, ∀ i : Fin m,
        Φ * LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) (v i) 1 (hv_iso i) *
          Φ⁻¹ =
        LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) (w i) 1 (hw_iso i) := by
  have hB := LinearMap.isSymm_stdHermitianFormF4 n
  have hnd := LinearMap.nondegenerate_stdHermitianFormF4 n
  let c : ℕ → F4 := Nat.rec 1 fun k ck ↦ if hk : k + 1 < m then
      HF4 n (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) * (HF4 n (ck • w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))⁻¹
    else 1
  have hstep_ne : ∀ (k : ℕ) (hk : k + 1 < m) (ck : F4), ck ≠ 0 →
      HF4 n (ck • w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩) ≠ 0 := fun k hk ck hck ↦ by
    rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    refine mul_ne_zero (fun h ↦ hck ((map_eq_zero _).mp h)) fun h0 ↦ ?_
    have hbad := (hw_pair ⟨k, by
      omega⟩ ⟨k + 1, hk⟩ (by simp only [ne_eq, Fin.ext_iff]; omega)).mp h0; dsimp at hbad; omega
  have hc_ne : ∀ k : ℕ, k < m → c k ≠ 0 := by
    intro k; induction k with | zero => intro _; exact one_ne_zero | succ k ih =>
      intro hk1; dsimp [c]; rw [dite_eq_left hk1]
      refine mul_ne_zero (fun h0 ↦ ?_) (inv_ne_zero (hstep_ne k hk1 (c k) (ih (by omega))))
      have hbad := (hv_pair ⟨k, by omega⟩ ⟨k + 1, hk1⟩
        (by simp only [ne_eq, Fin.ext_iff]; omega)).mp h0; dsimp at hbad; omega
  let w' : Fin m → (Fin n → F4) := fun i ↦ c i.1 • w i
  have hw'_iso : ∀ i, HF4 n (w' i) (w' i) = 0 := fun i ↦ by simp [w', map_smulₛₗ, hw_iso i]
  have hw'_ne : ∀ i, w' i ≠ 0 := fun i ↦ smul_ne_zero (hc_ne i.1 i.2) (hw_ne i)
  have hw'_pair : ∀ i j : Fin m, i ≠ j →
      (HF4 n (w' i) (w' j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := fun i j hij ↦ by
    simp only [w', map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, map_eq_zero,
      hc_ne i.1 i.2, hc_ne j.1 j.2, false_or]; exact hw_pair i j hij
  have hlt_eq : ∀ i j : Fin m, i.1 < j.1 → HF4 n (w' i) (w' j) = HF4 n (v i) (v j) := by
    intro i j hij; by_cases hadj : i.1 + 1 = j.1
    · have hj1 : i.1 + 1 < m := hadj ▸ j.2; have hj_eq : j = ⟨i.1 + 1, hj1⟩ := Fin.ext hadj.symm
      rw [hj_eq]; change HF4 n (c i.1 • w i) (c (i.1 + 1) • w ⟨i.1 + 1, hj1⟩) = _
      simp only [map_smul, smul_eq_mul]
      have hck1 : c (i.1 + 1) = HF4 n (v i) (v ⟨i.1 + 1, hj1⟩) *
          (HF4 n (c i.1 • w i) (w ⟨i.1 + 1, hj1⟩))⁻¹ := by dsimp [c]; rw [dite_eq_left hj1]
      rw [hck1, mul_assoc, inv_mul_cancel₀ (hstep_ne i.1 hj1 (c i.1) (hc_ne i.1 i.2)), mul_one]
    · have hne : i ≠ j := fun h ↦ by subst h; omega
      rw [(hw'_pair i j hne).mpr (by omega), (hv_pair i j hne).mpr (by omega)]
  have hform_eq : ∀ i j : Fin m, HF4 n (w' i) (w' j) = HF4 n (v i) (v j) := fun i j ↦ by
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact hlt_eq i j hlt
    · obtain rfl : i = j := Fin.ext heq; rw [hw'_iso i, hv_iso i]
    · rw [← hB.eq (w' j) (w' i), ← hB.eq (v j) (v i), hlt_eq j i hgt]
  have hw'_li : LinearIndependent F4 w' := Fintype.linearIndependent_iff.mpr fun a ha i ↦ by
    have ha' : ∑ j : Fin m, (a j * c j.1) • w j = 0 := by simpa only [w', smul_smul] using ha
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hw_li _ ha' i)).resolve_right
      (hc_ne i.1 i.2)
  let bv := Module.Basis.span hv_li; let f := spanBasisConstr hv_li w'
  obtain ⟨Φ, hΦ_mem, hΦ⟩ := hB.exists_sesqIsometryGroup_extend
    f4_frob_involutive f4_frob_ne_id hnd f (spanBasisConstr_injective hv_li hw'_li) fun x y ↦ by
      rw [← bv.sum_repr x, ← bv.sum_repr y]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, LinearMap.sum_apply,
        map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, f, bv,
        spanBasisConstr_basis hv_li, basis_span_val hv_li, hform_eq]
  refine ⟨Φ, hΦ_mem, fun i ↦ ?_⟩; have hΦvi : Φ (v i) = w' i := by
    have h1 := hΦ (bv i); rwa [basis_span_val hv_li, spanBasisConstr_basis hv_li] at h1
  have hconj := unitaryTransvection_conj ⟨Φ, hΦ_mem⟩ (hv_iso i)
  change Φ * LinearMap.unitaryTransvection (HF4 n) (v i) 1 (hv_iso i) * Φ⁻¹ =
    LinearMap.unitaryTransvection (HF4 n) (Φ (v i)) 1 _ at hconj
  rw [hconj]; simp_rw [hΦvi, w']
  exact LinearMap.unitaryTransvection_stdHermitianFormF4_smul (hw_iso i) (hc_ne i.1 i.2) _

lemma unitaryChain_pair {n m : ℕ} {c : Fin m → U4 n}
    (hc : IsTranspositionChain (unitaryTransvectionSet n) c) :
    ∃ (v : Fin m → (Fin n → F4)) (hv_iso : ∀ i, HF4 n (v i) (v i) = 0), (∀ i, v i ≠ 0) ∧
      (∀ i, (c i : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) =
        LinearMap.unitaryTransvection (HF4 n) (v i) 1 (hv_iso i)) ∧
      (∀ i j : Fin m, i ≠ j → (HF4 n (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) := by
  choose v hv_iso hv_ne hv_eq using fun i : Fin m ↦ hc.1 i
  refine ⟨v, hv_iso, hv_ne, hv_eq, fun i j hij ↦ ?_⟩
  rw [← commute_unitaryTransvection_iff (hv_iso i) (hv_iso j), ← hv_eq i, ← hv_eq j,
    ← subgroup_commute_iff _]; exact hc.2.2 i j hij

theorem symEmbedBound_unitaryF4_eq_of_chain_bounds {n m : ℕ}
    (hex : ∃ c : Fin m → U4 n, IsTranspositionChain (unitaryTransvectionSet n) c)
    (hno : ∀ c : Fin (m + 1) → U4 n, ¬ IsTranspositionChain (unitaryTransvectionSet n) c) :
    symEmbedBound (U4 n) (unitaryTransvectionSet n) = m + 1 := by
  let H := Subgroup.closure (specialUnitaryTransvectionSet n)
  let DH : Set H := {d | d.1 ∈ specialUnitaryTransvectionSet n}; let ι : H →* U4 n :=
    { toFun := fun d ↦ ⟨d.1.1, d.1.2.1⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : U4 n ↦ x.1) hab))
  have hH3t : IsThreeTranspositionGroup H DH := by
    refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
    · rintro d ⟨v, hv, hv0, hdeq⟩
      rw [← orderOf_injective ι hι_inj, ← Subgroup.orderOf_coe]
      change orderOf (d : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) = 2
      rw [hdeq]; exact LinearMap.orderOf_unitaryTransvection_stdHermitianFormF4 hv0 hv
    · rintro g d ⟨v, hv, hv0, hdeq⟩
      refine ⟨g.1.1 v, u4_isometry_iso ⟨g.1.1, g.1.2.1⟩ hv,
        fun h0 ↦ hv0 ((g.1.1.map_eq_zero_iff).mp h0), ?_⟩
      have hconj := unitaryTransvection_conj ⟨g.1.1, g.1.2.1⟩ hv
      change g.1.1 * (d : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) *
        ((⟨g.1.1, g.1.2.1⟩ : U4 n)⁻¹ : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) = _
      rw [hdeq]; exact hconj
    · rw [eq_top_iff]; exact fun x _ ↦ Subgroup.closure_induction
        (p := fun y hy ↦ (⟨y, hy⟩ : H) ∈ Subgroup.closure DH)
        (fun _ hy ↦ Subgroup.subset_closure hy) (Subgroup.one_mem _)
        (fun _ _ _ _ ha hb ↦ Subgroup.mul_mem _ ha hb) (fun _ _ ha ↦ Subgroup.inv_mem _ ha) x.2
    · rintro d₁ ⟨v₁, hv₁, _, hd₁⟩ d₂ ⟨v₂, hv₂, _, hd₂⟩
      rw [← orderOf_injective ι hι_inj, ← Subgroup.orderOf_coe]
      have hmul : (ι (d₁ * d₂)).1 = LinearMap.unitaryTransvection (HF4 n) v₁ 1 hv₁ *
          LinearMap.unitaryTransvection (HF4 n) v₂ 1 hv₂ := by
        change (d₁ : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) *
          (d₂ : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) = _; rw [hd₁, hd₂]
      rw [hmul]
      exact LinearMap.orderOf_unitaryTransvection_stdHermitianFormF4_mul_pos_and_le_three hv₁ hv₂
  have hex_H : ∃ c : Fin m → H, IsTranspositionChain DH c := by
    obtain ⟨c, hc⟩ := hex; choose v hv hv0 hceq using fun i : Fin m ↦ hc.1 i
    let cH : Fin m → H := fun i ↦ ⟨specialUnitaryTransvectionElem (v i) (hv i),
      Subgroup.subset_closure ⟨v i, hv i, hv0 i, rfl⟩⟩
    have hcH : ∀ i, ι (cH i) = c i := fun i ↦ Subtype.ext (hceq i).symm
    refine ⟨cH, fun i ↦ show ι (cH i) ∈ unitaryTransvectionSet n by rw [hcH i]; exact hc.1 i,
      fun i j h ↦ hc.2.1 ((hcH i).symm.trans ((congrArg ι h).trans (hcH j))), fun i j hij ↦ ?_⟩
    rw [← hc.2.2 i j hij, ← hcH i, ← hcH j]; exact ⟨fun hc' ↦ congrArg ι hc', fun hc' ↦ hι_inj hc'⟩
  have hno_H : ∀ c : Fin (m + 1) → H, ¬ IsTranspositionChain DH c := fun c hc ↦
    hno (ι ∘ c) ⟨fun i ↦ hc.1 i, fun i j h ↦ hc.2.1 (hι_inj h), fun i j hij ↦ by
      rw [← hc.2.2 i j hij]; exact ⟨fun hc' ↦ hι_inj hc', fun hc' ↦ congrArg ι hc'⟩⟩
  have htrunc : ∀ {k : ℕ} (c : Fin k → U4 n), IsTranspositionChain (unitaryTransvectionSet n) c →
      k ≤ m := fun {k} c hc ↦ by
    by_contra hlt; push Not at hlt
    exact hno (fun i : Fin (m + 1) ↦ c ⟨i.1, by omega⟩)
      ⟨fun i ↦ hc.1 _, fun i j h ↦ Fin.ext (Fin.mk.inj (hc.2.1 h)),
      fun i j hij ↦ hc.2.2 _ _ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))⟩
  have hB_U : PaperLib.Group.HasBoundedChainLength (unitaryTransvectionSet n) :=
    ⟨m, fun _ c hc ↦ htrunc c hc⟩
  apply le_antisymm
  · obtain ⟨cmax, hcmax⟩ := PaperLib.Group.exists_maxChain hB_U
    exact (PaperLib.Group.symEmbedBound_le_of_hasBoundedChainLength hB_U).trans
      (Nat.add_le_add_right (htrunc cmax hcmax) 1)
  · rw [← symEmbedBound_eq_of_chain_bounds hH3t hex_H hno_H]
    exact csSup_le (PaperLib.Group.symEmbedSet_nonempty H DH) fun k ⟨ψ, hψ_inj, hψ_swap⟩ ↦
      le_csSup (PaperLib.Group.bddAbove_symEmbedSet hB_U) ⟨ι.comp ψ, hι_inj.comp hψ_inj, hψ_swap⟩

theorem isTranspositionChain_unitaryF4Vec {n m : ℕ} (hm : m ≠ 3)
    (u : Fin m → (Fin n → F4)) (hu_iso : ∀ i, HF4 n (u i) (u i) = 0) (hu_ne : ∀ i, u i ≠ 0)
    (hu_pair : ∀ i j : Fin m, i ≠ j → (HF4 n (u i) (u j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) :
    IsTranspositionChain (unitaryTransvectionSet n)
      (fun i ↦ unitaryTransvectionElem (u i) (hu_iso i)) := by
  refine ⟨fun i ↦ unitaryTransvectionElem_mem (hu_iso i) (hu_ne i), fun a b hab ↦ ?_,
    fun a b hab ↦ ?_⟩
  · by_contra hne
    have heq : LinearMap.unitaryTransvection (HF4 n) (u a) 1 (hu_iso a) =
        LinearMap.unitaryTransvection (HF4 n) (u b) 1 (hu_iso b) := congrArg Subtype.val hab
    have hidx := (hu_pair a b hne).mp
      ((commute_unitaryTransvection_iff (hu_iso a) (hu_iso b)).mp (by rw [heq]))
    by_cases hadj : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
    · omega
    · have hspan := (LinearMap.unitaryTransvection_stdHermitianFormF4_eq_iff
        (hu_ne a) (hu_ne b) (hu_iso a) (hu_iso b)).mp heq
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (hspan ▸ Submodule.mem_span_singleton_self (u b))
      have ha_lt := a.isLt; have hb_lt := b.isLt
      have hne_val : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
      have hsep : ∃ x y : Fin m, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧
          ∃ j : Fin m, (j.1 + 1 = y.1 ∨ y.1 + 1 = j.1) ∧ j.1 + 1 ≠ x.1 ∧ x.1 + 1 ≠ j.1 := by
        have hlt_sep : ∀ (p q : Fin m), p.1 + 2 ≤ q.1 →
            ∃ j : Fin m, ((j.1 + 1 = p.1 ∨ p.1 + 1 = j.1) ∧ j.1 + 1 ≠ q.1 ∧ q.1 + 1 ≠ j.1) ∨
              ((j.1 + 1 = q.1 ∨ q.1 + 1 = j.1) ∧ j.1 + 1 ≠ p.1 ∧ p.1 + 1 ≠ j.1) := by
          intro p q hpq
          have hql := q.isLt
          by_cases hp0 : 0 < p.1
          · exact ⟨⟨p.1 - 1, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩
          · by_cases hqm : q.1 + 1 < m
            · exact ⟨⟨q.1 + 1, hqm⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩
            · exact ⟨⟨1, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩
        by_cases hab_lt : a.1 < b.1
        · obtain ⟨j, hj | hj⟩ := hlt_sep a b (by omega)
          · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, j, hj⟩
          · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, j, hj⟩
        · obtain ⟨j, hj | hj⟩ := hlt_sep b a (by omega)
          · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, j, hj⟩
          · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, j, hj⟩
      obtain ⟨x, y, hxy, j, hjy, hjx⟩ := hsep
      have hj_ne_y : j ≠ y := fun h ↦ by subst h; omega
      have hj_ne_x : j ≠ x := fun h ↦ by subst h; omega
      have hjy_ne : HF4 n (u j) (u y) ≠ 0 := fun h0 ↦ by
        have := (hu_pair j y hj_ne_y).mp h0; omega
      have hjx_eq : HF4 n (u j) (u x) = 0 := (hu_pair j x hj_ne_x).mpr hjx
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hcontra := congrArg (HF4 n (u j)) hc
        rw [map_smul, smul_eq_mul, hjx_eq, mul_zero] at hcontra; exact hjy_ne hcontra.symm
      · have hcontra := congrArg (HF4 n (u j)) hc
        rw [map_smul, smul_eq_mul] at hcontra
        have hc0 : c = 0 := (mul_eq_zero.mp (hcontra.trans hjx_eq)).resolve_right hjy_ne
        exact hu_ne x (by rw [← hc, hc0, zero_smul])
  · rw [subgroup_commute_iff _]
    exact (commute_unitaryTransvection_iff (hu_iso a) (hu_iso b)).trans (hu_pair a b hab)

theorem not_isTranspositionChain_unitaryF4_of_finrank_lt {n m : ℕ} (hnm : n + 1 < m)
    (c : Fin m → U4 n) : ¬ IsTranspositionChain (unitaryTransvectionSet n) c := by
  intro hc; obtain ⟨v, _, _, _, hv_pair⟩ := unitaryChain_pair hc
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hcard := (linearIndependent_of_isoSesqPair v hv_pair).fintype_card_le_finrank
  simp at hcard; omega

end UnitaryF4

end Papers.arxiv_2203_10801
