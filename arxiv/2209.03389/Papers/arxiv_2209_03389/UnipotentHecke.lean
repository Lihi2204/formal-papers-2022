module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuantong Qu, "On explicit computation of
   Curtis homomorphisms for $GL(n,\mathbb{F}_q)$", arXiv:2209.03389 (v1),
   https://arxiv.org/abs/2209.03389. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_2209_03389.GelfandGraevSpace

import TauCeti.RepresentationTheory.FDRep.Endomorphism

/-!
# The Unipotent Hecke Algebra and Corner Algebra

Formalization of the idempotent $e_{\psi_n} \in \mathbb{C}[G_n]$, the corner algebra
$e_{\psi_n}\mathbb{C}[G_n]e_{\psi_n}$, the unipotent Hecke algebra $\mathcal{H}_\psi(G_n, U_n)$,
their opposite-algebra isomorphism `(HeckeCorner n ψ)ᵐᵒᵖ ≃ₐ[ℂ] UnipotentHecke n ψ`, the exact
coefficient formula for $e_{\psi_n} g e_{\psi_n}$, and the isomorphism
$\mathcal{H}_\psi(G_n, U_n) \simeq \mathrm{End}_{G_n}(\mathrm{Ind}_{U_n}^{G_n}\psi)$
(`arXiv:2209.03389v1`).

## Main declarations

* `ePsi`: the idempotent $|U_n|^{-1}\sum_{u \in U_n} \overline{\psi_{U_n}(u)} u$.
* `IsUnipotentHeckeSupported`, `coeff_ePsi_mul_single_mul_ePsi_self_of_supported`: support
  characterization and exact coefficient $(|U_n|\cdot \mathrm{ind}(g))^{-1}$ of
  $e_{\psi_n} g e_{\psi_n}$.
* `HeckeCorner`, `heckeCornerBasisGen`: the corner algebra $e_{\psi_n}\mathbb{C}[G_n]e_{\psi_n}$.
* `UnipotentHecke`, `heckeCornerOpAlgEquivUnipotentHecke`, `doubleCosetIndicator`,
  `unipotentHeckeConv`, `unipotentHeckeAlgEquivIntertwining`, `unipotentHeckeAlgEquivEnd`:
  the unipotent Hecke algebra and its isomorphisms with `(HeckeCorner n ψ)ᵐᵒᵖ` and
  `End(gelfandGraevFDRep n ψ)`.

## Source correspondence

* Section 2.1 (`arXiv:2209.03389v1`, `main.tex` lines 506–526): `ePsi`, `HeckeCorner`,
  `UnipotentHecke`, `heckeCornerOpAlgEquivUnipotentHecke`,
  `coeff_ePsi_mul_single_mul_ePsi_self_of_supported`, `unipotentHeckeAlgEquivEnd`.

## Formalization Notes

* Equation (2.1) of `arXiv:2209.03389v1` (`main.tex` line 520) writes
  `e_{\psi_n} g e_{\psi_n} ↦ |U_n|^2 C_{g⁻¹}`.
  In the corner algebra $e_{\psi_n}\mathbb{C}[G_n]e_{\psi_n}$ with
  $e_{\psi_n} = |U_n|^{-1} \sum_{u \in U_n} \overline{\psi_n(u)} u$, the exact coefficient of
  $e_{\psi_n} g e_{\psi_n}$ at $g$ when supported is $(|U_n| \cdot \mathrm{ind}(g))^{-1}$
  (`coeff_ePsi_mul_single_mul_ePsi_self_of_supported`).
-/

public section

namespace Papers.arxiv_2209_03389

open scoped BigOperators ComplexConjugate

open TauCeti

/-! ### 1. The Idempotent $e_{\psi_n}$, Corner Algebra, and Unipotent Hecke Algebra -/

section UnipotentHeckeAlgebra

variable (n : ℕ) {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ)

/-- The group-algebra idempotent $e_{\psi_n} = |U_n|^{-1}\sum_{u \in U_n} \overline{\psi_n(u)} u$
in $\mathbb{C}[G_n]$. -/
noncomputable def ePsi : MonoidAlgebra ℂ (GL (Fin n) F) :=
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ •
    ∑ u : upperUnitriangularGroup (Fin n) F,
      star (unipotentChar n ψ u) • MonoidAlgebra.single (u : GL (Fin n) F) (1 : ℂ)

theorem ePsi_def [Fintype (upperUnitriangularGroup (Fin n) F)] :
    ePsi n ψ = (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ •
      ∑ u : upperUnitriangularGroup (Fin n) F,
        star (unipotentChar n ψ u) • MonoidAlgebra.single (u : GL (Fin n) F) (1 : ℂ) := by
  dsimp only [ePsi]; convert rfl

@[simp] theorem ePsi_coeff [DecidablePred (· ∈ upperUnitriangularGroup (Fin n) F)]
    (g : GL (Fin n) F) :
    (ePsi n ψ).coeff g = if hg : g ∈ upperUnitriangularGroup (Fin n) F then
      (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ * star (unipotentChar n ψ ⟨g, hg⟩)
    else 0 := by
  classical
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  rw [ePsi_def, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    smul_eq_mul]
  by_cases hg : g ∈ upperUnitriangularGroup (Fin n) F
  · simp only [hg, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨g, hg⟩]
    · simp
    · intro u _ hu; rw [ite_eq_right fun (h : (u : GL (Fin n) F) = g) ↦ hu (Subtype.ext h),
        mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hg, ↓reduceDIte]; rw [Finset.sum_eq_zero, mul_zero]
    intro u _; rw [ite_eq_right fun (h : (u : GL (Fin n) F) = g) ↦ hg (h ▸ u.2), mul_zero]

@[simp] theorem single_mul_ePsi (u : upperUnitriangularGroup (Fin n) F) :
    MonoidAlgebra.single (u : GL (Fin n) F) (1 : ℂ) * ePsi n ψ =
      unipotentChar n ψ u • ePsi n ψ := by
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  rw [ePsi_def, mul_smul_comm, Finset.mul_sum, smul_comm (unipotentChar n ψ u)]
  congr 1; rw [Finset.smul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun v ↦ ?_
  simp only [Equiv.coe_mulLeft, MonoidAlgebra.smul_single, MonoidAlgebra.single_mul_single,
    one_mul, Subgroup.coe_mul, smul_eq_mul, star_unipotentChar_eq_inv]
  rw [mul_inv_rev, map_mul]; congr 1; simp only [unipotentChar_inv, mul_one]
  rw [mul_left_comm, mul_inv_cancel₀ (unipotentChar_ne_zero n ψ u), mul_one]

@[simp] theorem ePsi_mul_single (u : upperUnitriangularGroup (Fin n) F) :
    ePsi n ψ * MonoidAlgebra.single (u : GL (Fin n) F) (1 : ℂ) =
      unipotentChar n ψ u • ePsi n ψ := by
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  rw [ePsi_def, smul_mul_assoc, Finset.sum_mul, smul_comm (unipotentChar n ψ u)]
  congr 1; rw [Finset.smul_sum]; refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun v ↦ ?_
  simp only [Equiv.coe_mulRight, MonoidAlgebra.smul_single, MonoidAlgebra.single_mul_single,
    mul_one, Subgroup.coe_mul, smul_eq_mul, star_unipotentChar_eq_inv]
  rw [mul_inv_rev, map_mul]; congr 1; simp only [unipotentChar_inv]
  rw [mul_inv_cancel_left₀ (unipotentChar_ne_zero n ψ u)]

@[simp] theorem isIdempotentElem_ePsi : IsIdempotentElem (ePsi n ψ) := by
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  rw [IsIdempotentElem]; nth_rw 1 [ePsi_def]; rw [smul_mul_assoc, Finset.sum_mul]
  simp_rw [smul_mul_assoc, single_mul_ePsi, smul_smul, star_unipotentChar_mul_self, one_smul]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    one_smul]

/-- `g` supports a nonzero `(U_n, ψ)`-bi-equivariant function on `U_n g U_n` iff
`ψ_{U_n}(g⁻¹ k g) = ψ_{U_n}(k)` whenever `k ∈ U_n ∩ g U_n g⁻¹`. -/
@[expose] def IsUnipotentHeckeSupported (g : GL (Fin n) F) : Prop :=
  ∀ (k : upperUnitriangularGroup (Fin n) F)
    (hk : g⁻¹ * (k : GL (Fin n) F) * g ∈ upperUnitriangularGroup (Fin n) F),
    unipotentChar n ψ ⟨g⁻¹ * (k : GL (Fin n) F) * g, hk⟩ = unipotentChar n ψ k

omit [Finite F] in
theorem isUnipotentHeckeSupported_def (g : GL (Fin n) F) :
    IsUnipotentHeckeSupported n ψ g ↔ ∀ (k : upperUnitriangularGroup (Fin n) F)
      (hk : g⁻¹ * (k : GL (Fin n) F) * g ∈ upperUnitriangularGroup (Fin n) F),
      unipotentChar n ψ ⟨g⁻¹ * (k : GL (Fin n) F) * g, hk⟩ = unipotentChar n ψ k := Iff.rfl

omit [Finite F] in
theorem isUnipotentHeckeSupported_inv_iff (g : GL (Fin n) F) :
    IsUnipotentHeckeSupported n ψ g⁻¹ ↔ IsUnipotentHeckeSupported n ψ g := by
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · simpa [mul_assoc] using (h ⟨g⁻¹ * (k : GL (Fin n) F) * g, hk⟩ (by simp [mul_assoc])).symm
  · rw [inv_inv] at hk
    simpa [mul_assoc] using (h ⟨g * (k : GL (Fin n) F) * g⁻¹, hk⟩ (by simp [mul_assoc])).symm

theorem doubleCosetIndex_inv (g : GL (Fin n) F) : doubleCosetIndex g⁻¹ = doubleCosetIndex g := by
  let U := upperUnitriangularGroup (Fin n) F
  let e : (U ⊓ U.map (MulAut.conj g⁻¹).toMonoidHom : Subgroup (GL (Fin n) F)) ≃
      (U ⊓ U.map (MulAut.conj g).toMonoidHom : Subgroup (GL (Fin n) F)) :=
    { toFun := fun x ↦ ⟨g * x.1 * g⁻¹, let ⟨y, hy, hyx⟩ := x.2.2; by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hyx
        exact ⟨(show g * x.1 * g⁻¹ = y by rw [← hyx]; group) ▸ hy,
          ⟨x.1, x.2.1, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]⟩⟩⟩
      invFun := fun y ↦ ⟨g⁻¹ * y.1 * g, let ⟨x, hx, hxy⟩ := y.2.2; by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hxy
        exact ⟨(show g⁻¹ * y.1 * g = x by rw [← hxy]; group) ▸ hx,
          ⟨y.1, y.2.1, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]⟩⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by group)
      right_inv := fun _ ↦ Subtype.ext (by group) }
  rw [doubleCosetIndex_eq_natCard_div, doubleCosetIndex_eq_natCard_div, ← Nat.card_congr e]

theorem ePsi_mul_single_mul_ePsi_eq_zero_of_not_supported {g : GL (Fin n) F}
    (hg : ¬ IsUnipotentHeckeSupported n ψ g) :
    ePsi n ψ * MonoidAlgebra.single g (1 : ℂ) * ePsi n ψ = 0 := by
  rw [isUnipotentHeckeSupported_def] at hg; push Not at hg; obtain ⟨k, hk, hne⟩ := hg
  let v : upperUnitriangularGroup (Fin n) F := ⟨g⁻¹ * (k : GL (Fin n) F) * g, hk⟩
  have h1 : unipotentChar n ψ k • (ePsi n ψ * MonoidAlgebra.single g (1 : ℂ) * ePsi n ψ) =
      ePsi n ψ * MonoidAlgebra.single ((k : GL (Fin n) F) * g) (1 : ℂ) * ePsi n ψ := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← ePsi_mul_single, mul_assoc (ePsi n ψ),
      MonoidAlgebra.single_mul_single, one_mul]
  have h2 : unipotentChar n ψ v • (ePsi n ψ * MonoidAlgebra.single g (1 : ℂ) * ePsi n ψ) =
      ePsi n ψ * MonoidAlgebra.single (g * (v : GL (Fin n) F)) (1 : ℂ) * ePsi n ψ := by
    rw [← mul_smul_comm, ← single_mul_ePsi, ← mul_assoc, ← mul_assoc, mul_assoc (ePsi n ψ),
      MonoidAlgebra.single_mul_single, one_mul, ← mul_assoc]
  have h0 : (unipotentChar n ψ k - unipotentChar n ψ v) •
      (ePsi n ψ * MonoidAlgebra.single g (1 : ℂ) * ePsi n ψ) = 0 := by
    rw [sub_smul, h1, h2, show (k : GL (Fin n) F) * g = g * (v : GL (Fin n) F) by
      simp [v, mul_assoc], sub_self]
  exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne.symm)

theorem coeff_ePsi_mul_single_mul_ePsi_self_of_supported {g : GL (Fin n) F}
    (hg : IsUnipotentHeckeSupported n ψ g) :
    (ePsi n ψ * MonoidAlgebra.single g (1 : ℂ) * ePsi n ψ).coeff g =
      (Nat.card (upperUnitriangularGroup (Fin n) F) * doubleCosetIndex g : ℂ)⁻¹ := by
  classical
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  let U := upperUnitriangularGroup (Fin n) F
  let K := (U.map (MulAut.conj g).toMonoidHom).subgroupOf U
  let _ : Fintype K := Fintype.ofFinite _
  have hcoeff : (ePsi n ψ * MonoidAlgebra.single g (1 : ℂ) * ePsi n ψ).coeff g =
      (Nat.card U : ℂ)⁻¹ ^ 2 * ∑ u₁ : U, ∑ u₂ : U,
        if (u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F) = g then
          star (unipotentChar n ψ u₁) * star (unipotentChar n ψ u₂) else 0 := by
    rw [ePsi_def]
    simp only [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
      MonoidAlgebra.smul_single, MonoidAlgebra.single_mul_single, mul_one,
      MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_sum, Finset.sum_apply',
      MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_; split_ifs <;> ring
  have hK_iff : ∀ u₁ : U, u₁ ∈ K ↔ g⁻¹ * (u₁ : GL (Fin n) F) * g ∈ U := fun u₁ ↦ by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ (show g⁻¹ * (u₁ : GL (Fin n) F) * g = (v : GL (Fin n) F) by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hvu; rw [← hvu]; group) ▸ hv,
      fun h ↦ ⟨g⁻¹ * (u₁ : GL (Fin n) F) * g, h, by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩⟩
  have hinner : ∀ u₁ : U, (∑ u₂ : U,
      if (u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F) = g then
        star (unipotentChar n ψ u₁) * star (unipotentChar n ψ u₂) else 0) =
      if u₁ ∈ K then (1 : ℂ) else 0 := fun u₁ ↦ by
    by_cases hu : u₁ ∈ K
    · rw [ite_eq_left hu]; have hconj := (hK_iff u₁).mp hu
      let u₂₀ : U := ⟨g⁻¹ * (u₁ : GL (Fin n) F)⁻¹ * g, by simpa [mul_assoc] using U.inv_mem hconj⟩
      rw [Finset.sum_eq_single u₂₀]
      · rw [ite_eq_left (by simp only [u₂₀]; group)]
        have : u₂₀ = ⟨g⁻¹ * (u₁ : GL (Fin n) F) * g, hconj⟩⁻¹ :=
          Subtype.ext (by simp only [u₂₀, Subgroup.coe_inv]; group)
        rw [this, unipotentChar_inv, star_inv₀, hg u₁ hconj, star_unipotentChar, inv_inv,
          inv_mul_cancel₀ (unipotentChar_ne_zero n ψ u₁)]
      · intro u₂ _ hu₂; exact ite_eq_right fun h ↦ hu₂ (Subtype.ext (by
          simpa [u₂₀, mul_assoc] using congrArg (fun x : GL (Fin n) F ↦
            g⁻¹ * (u₁ : GL (Fin n) F)⁻¹ * x) h))
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hu, Finset.sum_eq_zero]
      exact fun u₂ _ ↦ ite_eq_right fun h ↦ hu ((hK_iff u₁).mpr <| by
        have h' : g⁻¹ * (u₁ : GL (Fin n) F) * g = (u₂ : GL (Fin n) F)⁻¹ := by
          calc g⁻¹ * (u₁ : GL (Fin n) F) * g =
                g⁻¹ * ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) * (u₂ : GL (Fin n) F)⁻¹ := by
                group
            _ = (u₂ : GL (Fin n) F)⁻¹ := by rw [h]; simp
        exact h' ▸ U.inv_mem u₂.2)
  simp_rw [hinner] at hcoeff
  have hsumK : ∑ u₁ : U, (if u₁ ∈ K then (1 : ℂ) else 0) = Nat.card K := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card]; exact_mod_cast (Fintype.card_subtype _).symm
  have hcardK_C : (Nat.card K : ℂ) * (doubleCosetIndex g : ℂ) = (Nat.card U : ℂ) := by
    exact_mod_cast (show Nat.card K * doubleCosetIndex g = Nat.card U by
      rw [doubleCosetIndex_def, ← Subgroup.index_eq_card]; exact Subgroup.card_mul_index K)
  have hU_ne : (Nat.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hind_ne : (doubleCosetIndex g : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hcardK_C; exact hU_ne hcardK_C.symm
  rw [hcoeff, hsumK, ← hcardK_C]; field_simp [hU_ne, hind_ne]

/-- The corner algebra $e_{\psi_n}\mathbb{C}[G_n]e_{\psi_n}$. -/
@[expose] def HeckeCorner : Type _ :=
  {a : MonoidAlgebra ℂ (GL (Fin n) F) // ePsi n ψ * a * ePsi n ψ = a}

namespace HeckeCorner

variable {n ψ}

private lemma ePsi_mul (a : HeckeCorner n ψ) : ePsi n ψ * a.1 = a.1 := by
  calc ePsi n ψ * a.1 = (ePsi n ψ * ePsi n ψ) * a.1 * ePsi n ψ := by
        nth_rw 1 [← a.2]; simp only [mul_assoc]
    _ = a.1 := by rw [(isIdempotentElem_ePsi n ψ).eq, a.2]

private lemma mul_ePsi (a : HeckeCorner n ψ) : a.1 * ePsi n ψ = a.1 := by
  calc a.1 * ePsi n ψ = ePsi n ψ * a.1 * (ePsi n ψ * ePsi n ψ) := by
        nth_rw 1 [← a.2]; simp only [mul_assoc]
    _ = a.1 := by rw [(isIdempotentElem_ePsi n ψ).eq, a.2]

@[ext] theorem ext {a b : HeckeCorner n ψ} (h : a.1 = b.1) : a = b := Subtype.ext h
noncomputable instance instZero : Zero (HeckeCorner n ψ) := ⟨⟨0, by simp⟩⟩
noncomputable instance instOne : One (HeckeCorner n ψ) :=
  ⟨⟨ePsi n ψ, by rw [(isIdempotentElem_ePsi n ψ).eq, (isIdempotentElem_ePsi n ψ).eq]⟩⟩
noncomputable instance instAdd : Add (HeckeCorner n ψ) :=
  ⟨fun a b ↦ ⟨a.1 + b.1, by simp [mul_add, add_mul, a.2, b.2]⟩⟩
noncomputable instance instNeg : Neg (HeckeCorner n ψ) := ⟨fun a ↦ ⟨-a.1, by simp [a.2]⟩⟩
noncomputable instance instSub : Sub (HeckeCorner n ψ) :=
  ⟨fun a b ↦ ⟨a.1 - b.1, by simp [mul_sub, sub_mul, a.2, b.2]⟩⟩
noncomputable instance instMul : Mul (HeckeCorner n ψ) :=
  ⟨fun a b ↦ ⟨a.1 * b.1, by rw [← mul_assoc, ePsi_mul a, mul_assoc, mul_ePsi b]⟩⟩
noncomputable instance instSMul : SMul ℂ (HeckeCorner n ψ) :=
  ⟨fun c a ↦ ⟨c • a.1, by simp [a.2]⟩⟩

@[simp] theorem val_zero : (0 : HeckeCorner n ψ).1 = 0 := rfl
@[simp] theorem val_one : (1 : HeckeCorner n ψ).1 = ePsi n ψ := rfl
@[simp] theorem val_add (a b : HeckeCorner n ψ) : (a + b).1 = a.1 + b.1 := rfl
@[simp] theorem val_neg (a : HeckeCorner n ψ) : (-a).1 = -a.1 := rfl
@[simp] theorem val_sub (a b : HeckeCorner n ψ) : (a - b).1 = a.1 - b.1 := rfl
@[simp] theorem val_mul (a b : HeckeCorner n ψ) : (a * b).1 = a.1 * b.1 := rfl
@[simp] theorem val_smul (c : ℂ) (a : HeckeCorner n ψ) : (c • a).1 = c • a.1 := rfl

noncomputable instance instRing : Ring (HeckeCorner n ψ) where
  add_assoc a b c := ext (add_assoc a.1 b.1 c.1); zero_add a := ext (zero_add a.1)
  add_zero a := ext (add_zero a.1); nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.1); add_comm a b := ext (add_comm a.1 b.1)
  mul_assoc a b c := ext (mul_assoc a.1 b.1 c.1); one_mul a := ext (by exact ePsi_mul a)
  mul_one a := ext (by exact mul_ePsi a); zero_mul a := ext (zero_mul a.1)
  mul_zero a := ext (mul_zero a.1); left_distrib a b c := ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := ext (right_distrib a.1 b.1 c.1)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.1 b.1)

noncomputable instance instModule : Module ℂ (HeckeCorner n ψ) where
  mul_smul r s a := ext (mul_smul r s a.1); one_smul a := ext (one_smul ℂ a.1)
  smul_zero _ := ext (smul_zero _); smul_add r a b := ext (smul_add r a.1 b.1)
  add_smul r s a := ext (add_smul r s a.1); zero_smul a := ext (zero_smul ℂ a.1)

noncomputable instance instAlgebra : Algebra ℂ (HeckeCorner n ψ) :=
  Algebra.ofModule (fun _ a b ↦ ext (smul_mul_assoc _ a.1 b.1))
    (fun _ a b ↦ ext (mul_smul_comm _ a.1 b.1))

@[simp] theorem val_algebraMap (c : ℂ) : (algebraMap ℂ (HeckeCorner n ψ) c).1 = c • ePsi n ψ := by
  rw [Algebra.algebraMap_eq_smul_one]; rfl

end HeckeCorner

/-- The generator $e_{\psi_n} g e_{\psi_n} \in e_{\psi_n}\mathbb{C}[G_n]e_{\psi_n}$. -/
@[expose] noncomputable def heckeCornerBasisGen (g : GL (Fin n) F) : HeckeCorner n ψ :=
  ⟨ePsi n ψ * MonoidAlgebra.single g (1 : ℂ) * ePsi n ψ, by
    calc ePsi n ψ * (ePsi n ψ * MonoidAlgebra.single g (1 : ℂ) * ePsi n ψ) * ePsi n ψ
        = (ePsi n ψ * ePsi n ψ) * MonoidAlgebra.single g (1 : ℂ) * (ePsi n ψ * ePsi n ψ) := by
          simp only [mul_assoc]
      _ = ePsi n ψ * MonoidAlgebra.single g (1 : ℂ) * ePsi n ψ := by
          rw [(isIdempotentElem_ePsi n ψ).eq]⟩

@[simp] theorem heckeCornerBasisGen_val (g : GL (Fin n) F) :
    (heckeCornerBasisGen n ψ g).1 = ePsi n ψ * MonoidAlgebra.single g (1 : ℂ) * ePsi n ψ := rfl

@[simp] theorem heckeCornerBasisGen_one : heckeCornerBasisGen n ψ 1 = 1 := by
  apply HeckeCorner.ext; rw [heckeCornerBasisGen_val, HeckeCorner.val_one, ← MonoidAlgebra.one_def,
    mul_one, (isIdempotentElem_ePsi n ψ).eq]

theorem heckeCornerBasisGen_mul_unit (u₁ u₂ : upperUnitriangularGroup (Fin n) F)
    (g : GL (Fin n) F) :
    heckeCornerBasisGen n ψ ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) =
      (unipotentChar n ψ u₁ * unipotentChar n ψ u₂) • heckeCornerBasisGen n ψ g := by
  apply HeckeCorner.ext
  have hsing : MonoidAlgebra.single ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) (1 : ℂ) =
      MonoidAlgebra.single (u₁ : GL (Fin n) F) (1 : ℂ) * MonoidAlgebra.single g (1 : ℂ) *
        MonoidAlgebra.single (u₂ : GL (Fin n) F) (1 : ℂ) := by
    simp [MonoidAlgebra.single_mul_single]
  simp only [heckeCornerBasisGen_val, HeckeCorner.val_smul]; rw [hsing]; simp only [mul_assoc]
  rw [← mul_assoc (ePsi n ψ), ePsi_mul_single, smul_mul_assoc, single_mul_ePsi,
    mul_smul_comm, mul_smul_comm, smul_smul]

/-- The **unipotent Hecke algebra** $\mathcal{H}_\psi(G_n, U_n)$ with convolution
`(f₁ * f₂) g = ∑ x, f₁ x * f₂ (x⁻¹ * g)`. -/
@[expose] def UnipotentHecke : Type _ :=
  {f : GL (Fin n) F → ℂ // ∀ (u₁ u₂ : upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F),
    f ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) =
      unipotentChar n ψ u₁ * f g * unipotentChar n ψ u₂}

namespace UnipotentHecke

variable {n ψ}

omit [Finite F] in instance instFunLike : FunLike (UnipotentHecke n ψ) (GL (Fin n) F) ℂ where
  coe f := f.1; coe_injective _ _ h := Subtype.ext h
omit [Finite F] in @[ext] theorem ext {f₁ f₂ : UnipotentHecke n ψ} (h : ∀ g, f₁ g = f₂ g) :
    f₁ = f₂ := DFunLike.ext f₁ f₂ h
omit [Finite F] in theorem biEquiv (f : UnipotentHecke n ψ)
    (u₁ u₂ : upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F) :
    f ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) =
      unipotentChar n ψ u₁ * f g * unipotentChar n ψ u₂ := f.2 u₁ u₂ g
omit [Finite F] in theorem left_equiv (f : UnipotentHecke n ψ)
    (u : upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F) :
    f ((u : GL (Fin n) F) * g) = unipotentChar n ψ u * f g := by
  have h := f.2 u 1 g; simp only [OneMemClass.coe_one, mul_one, map_one] at h; exact h
omit [Finite F] in theorem right_equiv (f : UnipotentHecke n ψ)
    (u : upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F) :
    f (g * (u : GL (Fin n) F)) = f g * unipotentChar n ψ u := by
  have h := f.2 1 u g; simp only [OneMemClass.coe_one, one_mul, map_one] at h; exact h

omit [Finite F] in noncomputable instance instZero : Zero (UnipotentHecke n ψ) :=
  ⟨⟨0, fun _ _ _ ↦ by simp⟩⟩
omit [Finite F] in noncomputable instance instOne : One (UnipotentHecke n ψ) := by
  classical
  refine ⟨⟨fun g ↦ if hg : g ∈ upperUnitriangularGroup (Fin n) F then
    (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ * unipotentChar n ψ ⟨g, hg⟩ else 0,
    fun u₁ u₂ g ↦ ?_⟩⟩
  by_cases hg : g ∈ upperUnitriangularGroup (Fin n) F
  · have hmem := (upperUnitriangularGroup (Fin n) F).mul_mem
      ((upperUnitriangularGroup (Fin n) F).mul_mem u₁.2 hg) u₂.2
    simp only [hmem, hg, ↓reduceDIte]
    have : (⟨(u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F), hmem⟩ :
        upperUnitriangularGroup (Fin n) F) = u₁ * ⟨g, hg⟩ * u₂ := Subtype.ext rfl
    rw [this, map_mul, map_mul]; ring
  · have hmem : (u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F) ∉
        upperUnitriangularGroup (Fin n) F := fun h ↦ hg <| by
      have h1 := (upperUnitriangularGroup (Fin n) F).mul_mem
        ((upperUnitriangularGroup (Fin n) F).inv_mem u₁.2) h
      simpa [mul_assoc] using (upperUnitriangularGroup (Fin n) F).mul_mem h1
        ((upperUnitriangularGroup (Fin n) F).inv_mem u₂.2)
    simp only [hmem, hg, ↓reduceDIte]; ring
omit [Finite F] in noncomputable instance instAdd : Add (UnipotentHecke n ψ) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁.1 + f₂.1, fun u₁ u₂ g ↦ by
    simp only [Pi.add_apply, f₁.2 u₁ u₂ g, f₂.2 u₁ u₂ g]; ring⟩⟩
omit [Finite F] in noncomputable instance instNeg : Neg (UnipotentHecke n ψ) :=
  ⟨fun f ↦ ⟨-f.1, fun u₁ u₂ g ↦ by simp only [Pi.neg_apply, f.2 u₁ u₂ g]; ring⟩⟩
omit [Finite F] in noncomputable instance instSub : Sub (UnipotentHecke n ψ) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁.1 - f₂.1, fun u₁ u₂ g ↦ by
    simp only [Pi.sub_apply, f₁.2 u₁ u₂ g, f₂.2 u₁ u₂ g]; ring⟩⟩
omit [Finite F] in noncomputable instance instSMul : SMul ℂ (UnipotentHecke n ψ) :=
  ⟨fun c f ↦ ⟨c • f.1, fun u₁ u₂ g ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, f.2 u₁ u₂ g]; ring⟩⟩

noncomputable instance instMul : Mul (UnipotentHecke n ψ) :=
  ⟨fun f₁ f₂ ↦
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ⟨fun g ↦ ∑ x : GL (Fin n) F, f₁ x * f₂ (x⁻¹ * g), fun u₁ u₂ g ↦ by
      dsimp only
      refine (Fintype.sum_equiv (Equiv.mulLeft (u₁ : GL (Fin n) F)).symm _
        (fun x ↦ unipotentChar n ψ u₁ * (f₁ x * f₂ (x⁻¹ * g)) * unipotentChar n ψ u₂)
        fun x ↦ ?_).trans (by rw [Finset.mul_sum]; simp_rw [Finset.sum_mul])
      simp only [Equiv.mulLeft_symm_apply, mul_inv_rev, inv_inv]
      have hf1 := f₁.left_equiv u₁⁻¹ x; rw [Subgroup.coe_inv, unipotentChar_inv] at hf1
      rw [show x⁻¹ * ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) =
        (x⁻¹ * (u₁ : GL (Fin n) F) * g) * (u₂ : GL (Fin n) F) by group,
        f₂.right_equiv u₂ _, hf1,
        show x⁻¹ * (u₁ : GL (Fin n) F) * g = ((u₁ : GL (Fin n) F)⁻¹ * x)⁻¹ * g by group,
        ← mul_assoc (unipotentChar n ψ u₁),
        mul_inv_cancel_left₀ (unipotentChar_ne_zero n ψ u₁)]; ring⟩⟩

omit [Finite F] in @[simp] theorem zero_apply (g : GL (Fin n) F) :
    (0 : UnipotentHecke n ψ) g = 0 := rfl
omit [Finite F] in @[simp] theorem add_apply (f₁ f₂ : UnipotentHecke n ψ) (g : GL (Fin n) F) :
    (f₁ + f₂) g = f₁ g + f₂ g := rfl
omit [Finite F] in @[simp] theorem neg_apply (f : UnipotentHecke n ψ) (g : GL (Fin n) F) :
    (-f) g = -f g := rfl
omit [Finite F] in @[simp] theorem sub_apply (f₁ f₂ : UnipotentHecke n ψ) (g : GL (Fin n) F) :
    (f₁ - f₂) g = f₁ g - f₂ g := rfl
omit [Finite F] in @[simp] theorem smul_apply (c : ℂ) (f : UnipotentHecke n ψ) (g : GL (Fin n) F) :
    (c • f) g = c * f g := rfl
omit [Finite F] in private theorem one_apply_dite
    [DecidablePred (· ∈ upperUnitriangularGroup (Fin n) F)] (g : GL (Fin n) F) :
    (1 : UnipotentHecke n ψ) g =
      if hg : g ∈ upperUnitriangularGroup (Fin n) F then
        (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ * unipotentChar n ψ ⟨g, hg⟩
      else 0 := by
  classical dsimp only [OfNat.ofNat, One.one, instOne, DFunLike.coe]; split_ifs <;> rfl
omit [Finite F] in
/-- Value of `(1 : UnipotentHecke n ψ)` on `upperUnitriangularGroup (Fin n) F`. -/
@[simp] theorem one_apply_of_mem {g : GL (Fin n) F}
    (hg : g ∈ upperUnitriangularGroup (Fin n) F) :
    (1 : UnipotentHecke n ψ) g =
      (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ * unipotentChar n ψ ⟨g, hg⟩ := by
  classical simp [one_apply_dite, hg]
omit [Finite F] in
/-- Evaluation of `(1 : UnipotentHecke n ψ)` outside `upperUnitriangularGroup (Fin n) F`. -/
@[simp] theorem one_apply_of_notMem {g : GL (Fin n) F}
    (hg : g ∉ upperUnitriangularGroup (Fin n) F) :
    (1 : UnipotentHecke n ψ) g = 0 := by
  classical simp [one_apply_dite, hg]
omit [Finite F] in
/-- Pointwise formula for the multiplicative identity `1 : UnipotentHecke n ψ`. -/
theorem one_apply (g : GL (Fin n) F) :
    let _ : DecidablePred (· ∈ upperUnitriangularGroup (Fin n) F) := Classical.decPred _
    (1 : UnipotentHecke n ψ) g =
      if hg : g ∈ upperUnitriangularGroup (Fin n) F then
        (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ * unipotentChar n ψ ⟨g, hg⟩
      else 0 := by
  let _ : DecidablePred (· ∈ upperUnitriangularGroup (Fin n) F) := Classical.decPred _
  exact one_apply_dite g
private theorem mul_apply_fintype [Fintype (GL (Fin n) F)] (f₁ f₂ : UnipotentHecke n ψ)
    (g : GL (Fin n) F) :
    (f₁ * f₂) g = ∑ x : GL (Fin n) F, f₁ x * f₂ (x⁻¹ * g) := by
  dsimp only [HMul.hMul, Mul.mul, instMul, DFunLike.coe]; convert rfl
/-- Pointwise convolution formula for multiplication in `UnipotentHecke n ψ`. -/
theorem mul_apply (f₁ f₂ : UnipotentHecke n ψ) (g : GL (Fin n) F) :
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    (f₁ * f₂) g = ∑ x : GL (Fin n) F, f₁ x * f₂ (x⁻¹ * g) := by
  let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
  exact mul_apply_fintype f₁ f₂ g

noncomputable instance instRing : Ring (UnipotentHecke n ψ) where
  add_assoc a b c := ext fun g ↦ add_assoc (a g) (b g) (c g)
  zero_add a := ext fun g ↦ zero_add (a g); add_zero a := ext fun g ↦ add_zero (a g)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := ext fun g ↦ neg_add_cancel (a g)
  add_comm a b := ext fun g ↦ add_comm (a g) (b g)
  mul_assoc a b c := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext g; simp only [mul_apply_fintype, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Fintype.sum_equiv (Equiv.mulLeft x).symm _ _ fun y ↦ ?_
    simp only [Equiv.mulLeft_symm_apply, mul_inv_rev, inv_inv]
    rw [show y⁻¹ * x * (x⁻¹ * g) = y⁻¹ * g by group, mul_assoc]
  one_mul a := by
    classical
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext g; simp only [mul_apply_fintype, one_apply_dite]
    have hterm : ∀ x : GL (Fin n) F,
        (if hx : x ∈ upperUnitriangularGroup (Fin n) F then
          (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ *
            unipotentChar n ψ ⟨x, hx⟩ else 0) * a (x⁻¹ * g) =
        if _ : x ∈ upperUnitriangularGroup (Fin n) F then
          (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ * a g else 0 := fun x ↦ by
      by_cases hx : x ∈ upperUnitriangularGroup (Fin n) F
      · have ha := a.left_equiv ⟨x, hx⟩⁻¹ g; rw [Subgroup.coe_inv, unipotentChar_inv] at ha
        simp only [hx, ↓reduceDIte, ha, mul_assoc]
        rw [← mul_assoc (unipotentChar n ψ ⟨x, hx⟩),
          mul_inv_cancel₀ (unipotentChar_ne_zero n ψ ⟨x, hx⟩), one_mul]
      · simp only [hx, ↓reduceDIte, zero_mul]
    simp_rw [hterm]; rw [sum_ite_mem_upperUnitriangular_const n, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
  mul_one a := by
    classical
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext g; simp only [mul_apply_fintype, one_apply_dite]
    refine (Fintype.sum_equiv ((Equiv.inv (GL (Fin n) F)).trans (Equiv.mulRight g)) _
      (fun u : GL (Fin n) F ↦ if _ : u ∈ upperUnitriangularGroup (Fin n) F then
        (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ * a g else 0) fun x ↦ ?_).trans ?_
    · simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]
      by_cases hx : x⁻¹ * g ∈ upperUnitriangularGroup (Fin n) F
      · have hx' : x = g * ((⟨x⁻¹ * g, hx⟩⁻¹ : upperUnitriangularGroup (Fin n) F) :
            GL (Fin n) F) := by simp
        have ha := a.right_equiv ⟨x⁻¹ * g, hx⟩⁻¹ g; rw [unipotentChar_inv] at ha
        simp only [hx, ↓reduceDIte]; nth_rw 1 [hx']; rw [ha, mul_comm
          ((Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹), mul_assoc (a g),
          inv_mul_cancel_left₀ (unipotentChar_ne_zero n ψ ⟨x⁻¹ * g, hx⟩), mul_comm]
      · simp only [hx, ↓reduceDIte, mul_zero]
    · rw [sum_ite_mem_upperUnitriangular_const n, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
  zero_mul a := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _; ext g; simp [mul_apply_fintype]
  mul_zero a := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _; ext g; simp [mul_apply_fintype]
  left_distrib a b c := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext g; simp [mul_apply_fintype, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext g; simp [mul_apply_fintype, add_mul, Finset.sum_add_distrib]
  sub_eq_add_neg a b := ext fun g ↦ sub_eq_add_neg (a g) (b g)

noncomputable instance instModule : Module ℂ (UnipotentHecke n ψ) where
  mul_smul r s a := ext fun g ↦ mul_smul r s (a g); one_smul a := ext fun g ↦ one_smul ℂ (a g)
  smul_zero r := ext fun g ↦ by rw [smul_apply, zero_apply, mul_zero]
  smul_add r a b := ext fun g ↦ smul_add r (a g) (b g)
  add_smul r s a := ext fun g ↦ add_smul r s (a g)
  zero_smul a := ext fun g ↦ zero_smul ℂ (a g)

noncomputable instance instAlgebra : Algebra ℂ (UnipotentHecke n ψ) :=
  Algebra.ofModule
    (fun r a b ↦ by
      let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
      ext g; rw [mul_apply_fintype, smul_apply, mul_apply_fintype, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply, mul_assoc])
    (fun r a b ↦ by
      let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
      ext g; rw [mul_apply_fintype, smul_apply, mul_apply_fintype, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply]; ring)

@[simp] theorem algebraMap_apply (c : ℂ) (g : GL (Fin n) F) :
    (algebraMap ℂ (UnipotentHecke n ψ) c) g = c * (1 : UnipotentHecke n ψ) g := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply]

end UnipotentHecke

/-- Algebra isomorphism `(HeckeCorner n ψ)ᵐᵒᵖ ≃ₐ[ℂ] UnipotentHecke n ψ` sending
`MulOpposite.op a` to `(g ↦ a.1.coeff g⁻¹)`. -/
noncomputable def heckeCornerOpAlgEquivUnipotentHecke :
    (HeckeCorner n ψ)ᵐᵒᵖ ≃ₐ[ℂ] UnipotentHecke n ψ where
  toFun a := ⟨fun g ↦ a.unop.1.coeff g⁻¹, fun u₁ u₂ g ↦ by
    dsimp only; have heq := a.unop.2
    have hmul : a.unop.1.coeff ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F))⁻¹ =
        ((MonoidAlgebra.single (u₂ : GL (Fin n) F) (1 : ℂ) * a.unop.1 *
          MonoidAlgebra.single (u₁ : GL (Fin n) F) (1 : ℂ))).coeff g⁻¹ := by
      rw [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply]
      simp [mul_inv_rev, mul_assoc]
    have hact : MonoidAlgebra.single (u₂ : GL (Fin n) F) (1 : ℂ) * a.unop.1 *
        MonoidAlgebra.single (u₁ : GL (Fin n) F) (1 : ℂ) =
        (unipotentChar n ψ u₁ * unipotentChar n ψ u₂) • a.unop.1 := by
      calc MonoidAlgebra.single (u₂ : GL (Fin n) F) (1 : ℂ) * a.unop.1 *
              MonoidAlgebra.single (u₁ : GL (Fin n) F) (1 : ℂ)
          = (MonoidAlgebra.single (u₂ : GL (Fin n) F) (1 : ℂ) * ePsi n ψ) * a.unop.1 *
              (ePsi n ψ * MonoidAlgebra.single (u₁ : GL (Fin n) F) (1 : ℂ)) := by
            nth_rw 1 [← heq]; simp only [mul_assoc]
        _ = (unipotentChar n ψ u₂ • ePsi n ψ) * a.unop.1 *
              (unipotentChar n ψ u₁ • ePsi n ψ) := by rw [single_mul_ePsi, ePsi_mul_single]
        _ = (unipotentChar n ψ u₁ * unipotentChar n ψ u₂) • a.unop.1 := by
            simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
            rw [← mul_assoc (ePsi n ψ) a.unop.1, heq, smul_smul, mul_comm]
    rw [hmul, hact, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]; ring⟩
  invFun f :=
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    MulOpposite.op ⟨∑ g : GL (Fin n) F, f g⁻¹ • MonoidAlgebra.single g (1 : ℂ), by
      let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
      have hU_ne : (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.card_pos (α := upperUnitriangularGroup (Fin n) F)).ne'
      have hl : ePsi n ψ * ∑ g : GL (Fin n) F, f g⁻¹ • MonoidAlgebra.single g (1 : ℂ) =
          ∑ g : GL (Fin n) F, f g⁻¹ • MonoidAlgebra.single g (1 : ℂ) := by
        rw [ePsi_def, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum]
        have hterm : ∀ u : upperUnitriangularGroup (Fin n) F,
            (star (unipotentChar n ψ u) • MonoidAlgebra.single (u : GL (Fin n) F) (1 : ℂ)) *
              ∑ g : GL (Fin n) F, f g⁻¹ • MonoidAlgebra.single g (1 : ℂ) =
            ∑ g : GL (Fin n) F, f g⁻¹ • MonoidAlgebra.single g (1 : ℂ) := fun u ↦ by
          rw [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
          refine Fintype.sum_equiv (Equiv.mulLeft (u : GL (Fin n) F)) _ _ fun g ↦ ?_
          simp only [Equiv.coe_mulLeft, MonoidAlgebra.smul_single, MonoidAlgebra.single_mul_single,
            one_mul, mul_inv_rev, smul_eq_mul, mul_one]
          have hu : ((u⁻¹ : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) =
              (u : GL (Fin n) F)⁻¹ := rfl
          rw [← hu, f.right_equiv u⁻¹ g⁻¹, unipotentChar_inv, star_unipotentChar, mul_comm]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hU_ne, one_smul]
      have hr : (∑ g : GL (Fin n) F, f g⁻¹ • MonoidAlgebra.single g (1 : ℂ)) * ePsi n ψ =
          ∑ g : GL (Fin n) F, f g⁻¹ • MonoidAlgebra.single g (1 : ℂ) := by
        rw [ePsi_def, mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
        have hterm : ∀ u : upperUnitriangularGroup (Fin n) F,
            (∑ g : GL (Fin n) F, f g⁻¹ • MonoidAlgebra.single g (1 : ℂ)) *
              (star (unipotentChar n ψ u) • MonoidAlgebra.single (u : GL (Fin n) F) (1 : ℂ)) =
            ∑ g : GL (Fin n) F, f g⁻¹ • MonoidAlgebra.single g (1 : ℂ) := fun u ↦ by
          rw [mul_smul_comm, Finset.sum_mul, Finset.smul_sum]
          refine Fintype.sum_equiv (Equiv.mulRight (u : GL (Fin n) F)) _ _ fun g ↦ ?_
          simp only [Equiv.coe_mulRight, MonoidAlgebra.smul_single, MonoidAlgebra.single_mul_single,
            mul_one, mul_inv_rev, smul_eq_mul]
          have hu : ((u⁻¹ : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) =
              (u : GL (Fin n) F)⁻¹ := rfl
          rw [← hu, f.left_equiv u⁻¹ g⁻¹, unipotentChar_inv, star_unipotentChar]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hU_ne, one_smul]
      rw [hl, hr]⟩
  left_inv a := by
    classical
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    apply MulOpposite.unop_injective; ext g
    change (∑ x : GL (Fin n) F, a.unop.1.coeff x • MonoidAlgebra.single x (1 : ℂ)).coeff g =
      a.unop.1.coeff g
    rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  right_inv f := by
    classical
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext g; change (∑ x : GL (Fin n) F, f x⁻¹ • MonoidAlgebra.single x (1 : ℂ)).coeff g⁻¹ = f g
    rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  map_mul' a b := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext g; change (b.unop.1 * a.unop.1).coeff g⁻¹ =
      ∑ x : GL (Fin n) F, a.unop.1.coeff x⁻¹ * b.unop.1.coeff (x⁻¹ * g)⁻¹
    rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Fintype.sum_equiv (Equiv.inv (GL (Fin n) F)) _ _ fun h ↦ ?_; simp [mul_inv_rev, mul_comm]
  map_add' _ _ := rfl
  commutes' r := by
    classical
    ext g; change (algebraMap ℂ (HeckeCorner n ψ) r).1.coeff g⁻¹ =
      (algebraMap ℂ (UnipotentHecke n ψ) r) g
    rw [HeckeCorner.val_algebraMap, MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      UnipotentHecke.algebraMap_apply, ePsi_coeff, UnipotentHecke.one_apply_dite]
    by_cases hg : g ∈ upperUnitriangularGroup (Fin n) F
    · have hginv := (upperUnitriangularGroup (Fin n) F).inv_mem hg
      simp only [hginv, hg, ↓reduceDIte]
      rw [star_unipotentChar_eq_inv, show (⟨g⁻¹, hginv⟩ : upperUnitriangularGroup (Fin n) F)⁻¹ =
        ⟨g, hg⟩ from Subtype.ext (inv_inv g)]
    · have hginv : g⁻¹ ∉ upperUnitriangularGroup (Fin n) F := fun h ↦
        hg (by simpa using (upperUnitriangularGroup (Fin n) F).inv_mem h)
      simp only [hginv, hg, ↓reduceDIte, mul_zero]

@[simp] theorem heckeCornerOpAlgEquivUnipotentHecke_apply (a : (HeckeCorner n ψ)ᵐᵒᵖ)
    (g : GL (Fin n) F) :
    heckeCornerOpAlgEquivUnipotentHecke n ψ a g = a.unop.1.coeff g⁻¹ := by
  dsimp only [heckeCornerOpAlgEquivUnipotentHecke]; rfl

/-- The canonical `(U_n, ψ)`-bi-equivariant function `C_g ∈ UnipotentHecke n ψ` supported on
`U_n g U_n` with `C_g g = 1`, defined whenever `IsUnipotentHeckeSupported n ψ g`. -/
noncomputable def doubleCosetIndicator (g : GL (Fin n) F)
    (_ : IsUnipotentHeckeSupported n ψ g) : UnipotentHecke n ψ :=
  (Nat.card (upperUnitriangularGroup (Fin n) F) * doubleCosetIndex g : ℂ) •
    heckeCornerOpAlgEquivUnipotentHecke n ψ (MulOpposite.op (heckeCornerBasisGen n ψ g⁻¹))

theorem doubleCosetIndicator_def (g : GL (Fin n) F) (hg : IsUnipotentHeckeSupported n ψ g) :
    doubleCosetIndicator n ψ g hg =
      (Nat.card (upperUnitriangularGroup (Fin n) F) * doubleCosetIndex g : ℂ) •
        heckeCornerOpAlgEquivUnipotentHecke n ψ (MulOpposite.op (heckeCornerBasisGen n ψ g⁻¹)) := by
  rw [doubleCosetIndicator]

@[simp] theorem doubleCosetIndicator_apply_self (g : GL (Fin n) F)
    (hg : IsUnipotentHeckeSupported n ψ g) :
    doubleCosetIndicator n ψ g hg g = 1 := by
  rw [doubleCosetIndicator, UnipotentHecke.smul_apply,
    heckeCornerOpAlgEquivUnipotentHecke_apply, MulOpposite.unop_op, heckeCornerBasisGen_val,
    coeff_ePsi_mul_single_mul_ePsi_self_of_supported n ψ
      ((isUnipotentHeckeSupported_inv_iff n ψ g).mpr hg), doubleCosetIndex_inv]
  have hU_ne : (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hind_ne : (doubleCosetIndex g : ℂ) ≠ 0 := by
    rw [doubleCosetIndex_def]; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact mul_inv_cancel₀ (mul_ne_zero hU_ne hind_ne)

theorem doubleCosetIndicator_apply_doubleCoset (g : GL (Fin n) F)
    (hg : IsUnipotentHeckeSupported n ψ g) (u₁ u₂ : upperUnitriangularGroup (Fin n) F) :
    doubleCosetIndicator n ψ g hg ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) =
      unipotentChar n ψ u₁ * unipotentChar n ψ u₂ := by
  rw [(doubleCosetIndicator n ψ g hg).biEquiv u₁ u₂ g, doubleCosetIndicator_apply_self, mul_one]

theorem doubleCosetIndicator_apply_eq_zero_of_notMem (g x : GL (Fin n) F)
    (hg : IsUnipotentHeckeSupported n ψ g)
    (hx : x ∉ DoubleCoset.doubleCoset g
      (upperUnitriangularGroup (Fin n) F : Set _)
      (upperUnitriangularGroup (Fin n) F : Set _)) :
    doubleCosetIndicator n ψ g hg x = 0 := by
  classical
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  rw [doubleCosetIndicator, UnipotentHecke.smul_apply,
    heckeCornerOpAlgEquivUnipotentHecke_apply, MulOpposite.unop_op, heckeCornerBasisGen_val,
    ePsi_def]
  simp only [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
    MonoidAlgebra.smul_single, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_sum, Finset.sum_apply', smul_eq_mul]
  suffices hzero : ∀ u₁ u₂ : upperUnitriangularGroup (Fin n) F,
      (u₁ : GL (Fin n) F) * g⁻¹ * (u₂ : GL (Fin n) F) ≠ x⁻¹ by
    refine Finset.sum_eq_zero fun u₂ _ ↦ Finset.sum_eq_zero fun u₁ _ ↦ ?_
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (hzero u₁ u₂),
      mul_zero, mul_zero, mul_zero]
  intro u₁ u₂ heq; apply hx
  refine DoubleCoset.mem_doubleCoset.mpr ⟨(u₂ : GL (Fin n) F)⁻¹,
    (upperUnitriangularGroup (Fin n) F).inv_mem u₂.2, (u₁ : GL (Fin n) F)⁻¹,
    (upperUnitriangularGroup (Fin n) F).inv_mem u₁.2, ?_⟩
  simpa [mul_inv_rev, mul_assoc] using (congrArg Inv.inv heq).symm

/-- Left convolution action of `UnipotentHecke n ψ` on `gelfandGraevRep n ψ`. -/
noncomputable def unipotentHeckeConv (k : UnipotentHecke n ψ) :
    Representation.IntertwiningMap (gelfandGraevRep n ψ) (gelfandGraevRep n ψ) where
  toFun f :=
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ⟨fun g ↦ ∑ x : GL (Fin n) F, k x * (f : GL (Fin n) F → ℂ) (x⁻¹ * g), fun u g ↦ by
      dsimp only
      refine (Fintype.sum_equiv (Equiv.mulLeft (u : GL (Fin n) F)).symm _
        (fun x ↦ unipotentChar n ψ u * (k x * (f : GL (Fin n) F → ℂ) (x⁻¹ * g)))
        fun x ↦ ?_).trans (Finset.mul_sum _ _ _).symm
      simp only [Equiv.mulLeft_symm_apply, mul_inv_rev, inv_inv]
      have hk := k.left_equiv u⁻¹ x; rw [Subgroup.coe_inv, unipotentChar_inv] at hk
      rw [hk, mul_assoc, mul_assoc, mul_inv_cancel_left₀ (unipotentChar_ne_zero n ψ u)]⟩
  map_add' f₁ f₂ := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext g; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext g
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  isIntertwining' g' := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext f g; simp only [LinearMap.comp_apply, coe_gelfandGraevRep_apply]
    change ∑ x : GL (Fin n) F, k x * (f : GL (Fin n) F → ℂ) (x⁻¹ * g * g') =
      ∑ x : GL (Fin n) F, k x * (f : GL (Fin n) F → ℂ) (x⁻¹ * (g * g'))
    simp_rw [mul_assoc]

@[simp] theorem unipotentHeckeConv_apply [Fintype (GL (Fin n) F)] (k : UnipotentHecke n ψ)
    (f : gelfandGraevSpace n ψ) (g : GL (Fin n) F) :
    (unipotentHeckeConv n ψ k f : GL (Fin n) F → ℂ) g =
      ∑ x : GL (Fin n) F, k x * (f : GL (Fin n) F → ℂ) (x⁻¹ * g) := by
  dsimp only [unipotentHeckeConv, DFunLike.coe]; convert rfl

private noncomputable def unipotentHeckeOfIntertwining
    (T : Representation.IntertwiningMap (gelfandGraevRep n ψ) (gelfandGraevRep n ψ)) :
    UnipotentHecke n ψ :=
  ⟨fun g ↦ (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ *
    (T (gelfandGraevBaseVec n ψ) : GL (Fin n) F → ℂ) g, fun u₁ u₂ g ↦ by
    dsimp only; have hleft := (T (gelfandGraevBaseVec n ψ)).2 u₁ (g * (u₂ : GL (Fin n) F))
    have hcomm := LinearMap.congr_fun (T.isIntertwining' (u₂ : GL (Fin n) F))
      (gelfandGraevBaseVec n ψ)
    have hcomm' := congrArg (fun v : gelfandGraevSpace n ψ ↦ (v : GL (Fin n) F → ℂ) g) hcomm
    dsimp only [LinearMap.comp_apply, coe_gelfandGraevRep_apply] at hcomm'
    rw [gelfandGraevRep_gelfandGraevBaseVec_of_mem, map_smul, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hcomm'
    change _ * (T (gelfandGraevBaseVec n ψ) : GL (Fin n) F → ℂ) (↑u₁ * g * ↑u₂) = _
    rw [mul_assoc, hleft]; dsimp only [Representation.IntertwiningMap.coe_toLinearMap] at hcomm'
    rw [← hcomm']; ring⟩

/-- `UnipotentHecke n ψ` is algebraically isomorphic to `End_G(Ind_{U_n}^{G_n} ψ)`. -/
noncomputable def unipotentHeckeAlgEquivIntertwining :
    UnipotentHecke n ψ ≃ₐ[ℂ]
      Representation.IntertwiningMap (gelfandGraevRep n ψ) (gelfandGraevRep n ψ) where
  toFun := unipotentHeckeConv n ψ
  invFun := unipotentHeckeOfIntertwining n ψ
  left_inv k := by
    classical
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext g; change (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ *
      ((unipotentHeckeConv n ψ k) (gelfandGraevBaseVec n ψ) : GL (Fin n) F → ℂ) g = k g
    rw [unipotentHeckeConv_apply]; simp only [gelfandGraevBaseVec_apply]
    refine Eq.trans (congrArg _ <| (Fintype.sum_equiv ((Equiv.inv (GL (Fin n) F)).trans
        (Equiv.mulRight g)) _
      (fun u : GL (Fin n) F ↦ if _ : u ∈ upperUnitriangularGroup (Fin n) F then k g else 0)
      fun x ↦ ?_).trans (sum_ite_mem_upperUnitriangular_const n (k g))) ?_
    · simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]
      by_cases hx : x⁻¹ * g ∈ upperUnitriangularGroup (Fin n) F
      · have hx' : x = g * ((⟨x⁻¹ * g, hx⟩⁻¹ : upperUnitriangularGroup (Fin n) F) :
            GL (Fin n) F) := by simp
        have hk := k.right_equiv ⟨x⁻¹ * g, hx⟩⁻¹ g; rw [unipotentChar_inv] at hk
        simp only [hx, ↓reduceDIte]; nth_rw 1 [hx']; rw [hk]
        rw [mul_assoc, inv_mul_cancel₀ (unipotentChar_ne_zero n ψ _), mul_one]
      · simp only [hx, ↓reduceDIte, mul_zero]
    · rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
  right_inv T := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext f g; change (unipotentHeckeConv n ψ (unipotentHeckeOfIntertwining n ψ T) f :
      GL (Fin n) F → ℂ) g = (T f : GL (Fin n) F → ℂ) g
    rw [unipotentHeckeConv_apply]; dsimp only [unipotentHeckeOfIntertwining]
    have hTf : T f = (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ •
        ∑ x : GL (Fin n) F, (f : GL (Fin n) F → ℂ) x •
          gelfandGraevRep n ψ x⁻¹ (T (gelfandGraevBaseVec n ψ)) := by
      conv_lhs => rw [eq_smul_sum_gelfandGraevRep_baseVec n ψ f]
      rw [map_smul, map_sum]; congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [map_smul]; congr 1
      have hx := LinearMap.congr_fun (T.isIntertwining' x⁻¹) (gelfandGraevBaseVec n ψ)
      dsimp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap] at hx
      exact hx
    have hTfg := congrArg (fun v : gelfandGraevSpace n ψ ↦ (v : GL (Fin n) F → ℂ) g) hTf
    simp only [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, coe_gelfandGraevRep_apply] at hTfg
    rw [hTfg]
    refine (Fintype.sum_equiv ((Equiv.inv (GL (Fin n) F)).trans (Equiv.mulRight g)) _
      (fun c : GL (Fin n) F ↦ (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ *
        ((f : GL (Fin n) F → ℂ) c * (T (gelfandGraevBaseVec n ψ) : GL (Fin n) F → ℂ) (g * c⁻¹)))
      fun x ↦ ?_).trans (Finset.mul_sum _ _ _).symm
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight, mul_inv_rev, inv_inv,
      ← mul_assoc, mul_inv_cancel, one_mul]; dsimp only [DFunLike.coe]; ring
  map_mul' k₁ k₂ := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext f g; change ∑ x : GL (Fin n) F, (k₁ * k₂) x * (f : GL (Fin n) F → ℂ) (x⁻¹ * g) =
      ∑ x : GL (Fin n) F, k₁ x *
        ∑ y : GL (Fin n) F, k₂ y * (f : GL (Fin n) F → ℂ) (y⁻¹ * (x⁻¹ * g))
    simp only [UnipotentHecke.mul_apply_fintype, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Fintype.sum_equiv (Equiv.mulLeft x).symm _ _ fun y ↦ by
      simp only [Equiv.mulLeft_symm_apply]; rw [show (x⁻¹ * y)⁻¹ * (x⁻¹ * g) = y⁻¹ * g by group]
      ring
  map_add' k₁ k₂ := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext f g; change ∑ x : GL (Fin n) F, (k₁ + k₂) x * (f : GL (Fin n) F → ℂ) (x⁻¹ * g) =
      ∑ x : GL (Fin n) F, k₁ x * (f : GL (Fin n) F → ℂ) (x⁻¹ * g) +
        ∑ x : GL (Fin n) F, k₂ x * (f : GL (Fin n) F → ℂ) (x⁻¹ * g)
    simp [UnipotentHecke.add_apply, add_mul, Finset.sum_add_distrib]
  commutes' r := by
    classical
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    ext f g; simp only [Algebra.algebraMap_eq_smul_one]
    change ((unipotentHeckeConv n ψ (r • (1 : UnipotentHecke n ψ))) f : GL (Fin n) F → ℂ) g =
      (r • (f : GL (Fin n) F → ℂ)) g
    rw [unipotentHeckeConv_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ x : GL (Fin n) F, (r • (1 : UnipotentHecke n ψ)) x *
          (f : GL (Fin n) F → ℂ) (x⁻¹ * g) =
        if _ : x ∈ upperUnitriangularGroup (Fin n) F then
          (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ * (r * (f : GL (Fin n) F → ℂ) g)
        else 0 := fun x ↦ by
      rw [UnipotentHecke.smul_apply, UnipotentHecke.one_apply_dite]
      by_cases hx : x ∈ upperUnitriangularGroup (Fin n) F
      · have hf := f.2 ⟨x, hx⟩⁻¹ g; rw [Subgroup.coe_inv, unipotentChar_inv] at hf
        simp only [hx, ↓reduceDIte, hf]
        rw [mul_assoc r, mul_assoc (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹,
          mul_inv_cancel_left₀ (unipotentChar_ne_zero n ψ ⟨x, hx⟩)]; ring
      · simp only [hx, ↓reduceDIte, mul_zero, zero_mul]
    simp_rw [hterm]; rw [sum_ite_mem_upperUnitriangular_const n, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

@[simp] theorem unipotentHeckeAlgEquivIntertwining_apply (k : UnipotentHecke n ψ) :
    unipotentHeckeAlgEquivIntertwining n ψ k = unipotentHeckeConv n ψ k := by
  dsimp only [unipotentHeckeAlgEquivIntertwining]; rfl

@[simp] theorem unipotentHeckeConv_one :
    unipotentHeckeConv n ψ (1 : UnipotentHecke n ψ) = 1 :=
  (unipotentHeckeAlgEquivIntertwining n ψ).map_one

@[simp] theorem unipotentHeckeConv_mul (k₁ k₂ : UnipotentHecke n ψ) :
    unipotentHeckeConv n ψ (k₁ * k₂) =
      (unipotentHeckeConv n ψ k₁).comp (unipotentHeckeConv n ψ k₂) :=
  (unipotentHeckeAlgEquivIntertwining n ψ).map_mul k₁ k₂

@[simp] theorem unipotentHeckeConv_smul (c : ℂ) (k : UnipotentHecke n ψ) :
    unipotentHeckeConv n ψ (c • k) = c • unipotentHeckeConv n ψ k :=
  map_smul (unipotentHeckeAlgEquivIntertwining n ψ) c k

@[simp] theorem unipotentHeckeConv_baseVec (k : UnipotentHecke n ψ) (g : GL (Fin n) F) :
    (unipotentHeckeConv n ψ k (gelfandGraevBaseVec n ψ) : GL (Fin n) F → ℂ) g =
      (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) * k g := by
  have hk := congrArg (fun f : UnipotentHecke n ψ ↦ f g)
    ((unipotentHeckeAlgEquivIntertwining n ψ).left_inv k)
  change (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ *
    (unipotentHeckeConv n ψ k (gelfandGraevBaseVec n ψ) : GL (Fin n) F → ℂ) g = k g at hk
  have hU : (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← hk, ← mul_assoc, mul_inv_cancel₀ hU, one_mul]

/-- `ℂ`-algebra isomorphism
`CategoryTheory.End (gelfandGraevFDRep n ψ) ≃ₐ[ℂ] IntertwiningMap ...`. -/
noncomputable def endGelfandGraevAlgEquiv :
    CategoryTheory.End (gelfandGraevFDRep n ψ) ≃ₐ[ℂ]
      Representation.IntertwiningMap (gelfandGraevRep n ψ) (gelfandGraevRep n ψ) :=
  AlgEquiv.ofLinearEquiv
    ((FDRep.endIntertwiningAlgEquiv (gelfandGraevFDRep n ψ)).toLinearEquiv.trans
      { toFun := fun T ↦
          (gelfandGraevFDRepEquiv n ψ).toIntertwiningMap.comp
            (T.comp (gelfandGraevFDRepEquiv n ψ).symm.toIntertwiningMap)
        invFun := fun T ↦
          (gelfandGraevFDRepEquiv n ψ).symm.toIntertwiningMap.comp
            (T.comp (gelfandGraevFDRepEquiv n ψ).toIntertwiningMap)
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp
        left_inv := fun T ↦ by ext; simp
        right_inv := fun T ↦ by ext; simp })
    (by ext; simp) (fun T₁ T₂ ↦ by ext; simp)

/-- `UnipotentHecke n ψ ≃ₐ[ℂ] CategoryTheory.End (gelfandGraevFDRep n ψ)`. -/
noncomputable def unipotentHeckeAlgEquivEnd :
    UnipotentHecke n ψ ≃ₐ[ℂ] CategoryTheory.End (gelfandGraevFDRep n ψ) :=
  (unipotentHeckeAlgEquivIntertwining n ψ).trans (endGelfandGraevAlgEquiv n ψ).symm

end UnipotentHeckeAlgebra

end Papers.arxiv_2209_03389
