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

public import Papers.arxiv_2209_03389.UnipotentHecke

import TauCeti.Algebra.Group.AddChar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.FDRep.Endomorphism
import TauCeti.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Support of the Unipotent Hecke Algebra and Steinberg's Multiplicity-Free Theorem

Formalization of Gelfand's support characterization for $\mathcal{H}_\psi(G_n, U_n)$ on block
anti-diagonal double cosets, Gelfand's anti-automorphism $g \mapsto w_0 g^T w_0$, commutativity of
$\mathcal{H}_\psi(G_n, U_n)$ and $e_{\psi_n}\mathbb{C}[G_n]e_{\psi_n}$, and Steinberg's
multiplicity-free theorem for $\mathrm{Ind}_{U_n}^{G_n}\psi$ (`arXiv:2209.03389v1`).

## Main declarations

* `isUnipotentHeckeSupported_blockAntiDiagGL`,
  `exists_mem_doubleCoset_blockAntiDiagGL_of_isUnipotentHeckeSupported`,
  `support_of_mem_unipotentHecke`: characterization of the support of
  $\mathcal{H}_\psi(G_n, U_n)$ on block anti-diagonal double cosets.
* `transposeGL`, `gelfandTranspose`, `gelfandTranspose_blockAntiDiagGL`,
  `gelfandHeckeAntiAut`, `unipotentHecke_mul_comm`, `heckeCornerAlgEquivUnipotentHecke`,
  `isMultiplicityFree_gelfandGraevFDRep`: Gelfand's anti-automorphism and Steinberg's
  multiplicity-free theorem.

## Source correspondence

* Section 1.1 (`arXiv:2209.03389v1`, `main.tex` lines 290–350): `support_of_mem_unipotentHecke`,
  `isMultiplicityFree_gelfandGraevFDRep`.
* Section 2.1 (`arXiv:2209.03389v1`, `main.tex` lines 506–526):
  `heckeCornerAlgEquivUnipotentHecke`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_03389

open scoped BigOperators Matrix ComplexConjugate

open CategoryTheory TauCeti

/-! ### 1. Support of the Unipotent Hecke Algebra (Gelfand's Theorem) -/

private theorem coe_permutationGL_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (σ : Equiv.Perm ι) (i j : ι) :
    (TauCeti.permutationGL (k := R) σ : Matrix ι ι R) i j = if j = σ⁻¹ i then 1 else 0 := by
  have h := TauCeti.coe_mul_permutationGL_apply (k := R) 1 σ i j
  simp only [one_mul, Units.val_one, Matrix.one_apply] at h
  have hiff : i = σ j ↔ j = σ⁻¹ i := by rw [Equiv.Perm.inv_def, eq_comm, ← Equiv.eq_symm_apply]
  rw [h, if_congr hiff rfl rfl]

section Support

variable (n : ℕ) {F : Type*} [Field F] (ψ : AddChar F ℂ)

omit [Field F] in
private lemma unipotentChar_conj_mem {R : Type*} [CommRing R] (ψ : AddChar R ℂ)
    (u k : upperUnitriangularGroup (Fin n) R) :
    unipotentChar n ψ
      ⟨(u : GL (Fin n) R)⁻¹ * (k : GL (Fin n) R) * (u : GL (Fin n) R),
        (upperUnitriangularGroup (Fin n) R).mul_mem
          ((upperUnitriangularGroup (Fin n) R).mul_mem
            ((upperUnitriangularGroup (Fin n) R).inv_mem u.2) k.2) u.2⟩ =
      unipotentChar n ψ k := by
  have h : (⟨(u : GL (Fin n) R)⁻¹ * (k : GL (Fin n) R) * (u : GL (Fin n) R),
      (upperUnitriangularGroup (Fin n) R).mul_mem
        ((upperUnitriangularGroup (Fin n) R).mul_mem
          ((upperUnitriangularGroup (Fin n) R).inv_mem u.2) k.2) u.2⟩ :
      upperUnitriangularGroup (Fin n) R) = u⁻¹ * k * u := Subtype.ext rfl
  rw [h, map_mul, map_mul, unipotentChar_inv, mul_comm _ (unipotentChar n ψ k), mul_assoc,
    inv_mul_cancel₀ (unipotentChar_ne_zero n ψ u), mul_one]

theorem isUnipotentHeckeSupported_mul_unit_iff
    (u₁ u₂ : upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F) :
    IsUnipotentHeckeSupported n ψ ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) ↔
      IsUnipotentHeckeSupported n ψ g := by
  let U := upperUnitriangularGroup (Fin n) F
  have fwd : ∀ (v₁ v₂ : U) (x : GL (Fin n) F), IsUnipotentHeckeSupported n ψ x →
      IsUnipotentHeckeSupported n ψ ((v₁ : GL (Fin n) F) * x * (v₂ : GL (Fin n) F)) := by
    intro v₁ v₂ x hx k hk
    have hk1 : x⁻¹ * ((v₁ : GL (Fin n) F)⁻¹ * (k : GL (Fin n) F) * (v₁ : GL (Fin n) F)) * x ∈
        U := by
      have h : x⁻¹ * ((v₁ : GL (Fin n) F)⁻¹ * (k : GL (Fin n) F) * (v₁ : GL (Fin n) F)) * x =
          (v₂ : GL (Fin n) F) * (((v₁ : GL (Fin n) F) * x * (v₂ : GL (Fin n) F))⁻¹ *
            (k : GL (Fin n) F) * ((v₁ : GL (Fin n) F) * x * (v₂ : GL (Fin n) F))) *
          (v₂ : GL (Fin n) F)⁻¹ := by group
      exact h ▸ U.mul_mem (U.mul_mem v₂.2 hk) (U.inv_mem v₂.2)
    have hconj1 := hx ⟨(v₁ : GL (Fin n) F)⁻¹ * (k : GL (Fin n) F) * (v₁ : GL (Fin n) F),
      U.mul_mem (U.mul_mem (U.inv_mem v₁.2) k.2) v₁.2⟩ hk1
    rw [unipotentChar_conj_mem] at hconj1
    have hconj2 := unipotentChar_conj_mem n ψ v₂⁻¹
      ⟨((v₁ : GL (Fin n) F) * x * (v₂ : GL (Fin n) F))⁻¹ * (k : GL (Fin n) F) *
        ((v₁ : GL (Fin n) F) * x * (v₂ : GL (Fin n) F)), hk⟩
    have hsub : (⟨((v₂⁻¹ : U) : GL (Fin n) F)⁻¹ *
          (((v₁ : GL (Fin n) F) * x * (v₂ : GL (Fin n) F))⁻¹ *
            (k : GL (Fin n) F) * ((v₁ : GL (Fin n) F) * x * (v₂ : GL (Fin n) F))) *
          ((v₂⁻¹ : U) : GL (Fin n) F),
          U.mul_mem (U.mul_mem (U.inv_mem (U.inv_mem v₂.2)) hk) (U.inv_mem v₂.2)⟩ : U) =
        ⟨x⁻¹ * ((v₁ : GL (Fin n) F)⁻¹ * (k : GL (Fin n) F) * (v₁ : GL (Fin n) F)) * x, hk1⟩ := by
      apply Subtype.ext
      change (v₂ : GL (Fin n) F)⁻¹⁻¹ * (((v₁ : GL (Fin n) F) * x * (v₂ : GL (Fin n) F))⁻¹ *
          (k : GL (Fin n) F) * ((v₁ : GL (Fin n) F) * x * (v₂ : GL (Fin n) F))) *
          (v₂ : GL (Fin n) F)⁻¹ =
        x⁻¹ * ((v₁ : GL (Fin n) F)⁻¹ * (k : GL (Fin n) F) * (v₁ : GL (Fin n) F)) * x
      group
    rw [hsub] at hconj2; exact hconj2.symm.trans hconj1
  refine ⟨fun h ↦ ?_, fwd u₁ u₂ g⟩
  simpa [mul_assoc] using fwd u₁⁻¹ u₂⁻¹ ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) h

private lemma blockAntiDiagPerm_succ_step {R : Type*} [Semiring R] :
    ∀ (blocks : List ℕ) (_hb : ∀ b ∈ blocks, 0 < b) (c : Fin blocks.length → Rˣ)
      (a : Fin blocks.sum) (ha : a.1 + 1 < blocks.sum),
      let a' : Fin blocks.sum := ⟨a.1 + 1, ha⟩
      (blockAntiDiagPerm blocks a').1 < (blockAntiDiagPerm blocks a).1 ∨
        ((blockAntiDiagPerm blocks a').1 = (blockAntiDiagPerm blocks a).1 + 1 ∧
          blockAntiDiagScalars R blocks c (blockAntiDiagPerm blocks a') =
            blockAntiDiagScalars R blocks c (blockAntiDiagPerm blocks a))
  | [], _, _, a, ha => absurd ha (by simp)
  | b :: rest, hb, c, a, ha => by
    intro a'
    by_cases h1 : a.1 + 1 < rest.sum
    · have ha_lt : a.1 < rest.sum := by omega
      rw [blockAntiDiagPerm_cons_of_lt ha_lt, blockAntiDiagPerm_cons_of_lt (by simpa [a'] using h1)]
      rcases blockAntiDiagPerm_succ_step rest (fun x hx ↦ hb x (List.mem_cons_of_mem b hx))
          (fun i ↦ c i.succ) ⟨a.1, ha_lt⟩ h1 with hlt | ⟨heq, hsc⟩
      · exact Or.inl (by simpa [Fin.val_natAdd] using hlt)
      · have ha' : (⟨a'.1, by simpa [a'] using h1⟩ : Fin rest.sum) = ⟨a.1 + 1, h1⟩ := Fin.ext rfl
        refine Or.inr ⟨by rw [Fin.val_natAdd, Fin.val_natAdd, ha', heq, add_assoc], ?_⟩
        change Fin.append (fun _ : Fin b ↦ c 0)
            (blockAntiDiagScalars R rest fun i ↦ c i.succ) (Fin.natAdd b _) =
          Fin.append (fun _ : Fin b ↦ c 0)
            (blockAntiDiagScalars R rest fun i ↦ c i.succ) (Fin.natAdd b _)
        simp only [Fin.append_right, ha']; exact hsc
    · by_cases h2 : a.1 < rest.sum
      · have hle : rest.sum ≤ a'.1 := by simp [a']; omega
        have hbpos : 0 < b := hb b List.mem_cons_self
        rw [blockAntiDiagPerm_cons_of_lt h2, blockAntiDiagPerm_cons_of_le hle,
          Fin.val_natAdd, Fin.val_castAdd]
        exact Or.inl (by change a'.1 - rest.sum < b + _; dsimp [a']; omega)
      · have hle1 : rest.sum ≤ a.1 := by omega
        have hle2 : rest.sum ≤ a'.1 := by simp [a']; omega
        rw [blockAntiDiagPerm_cons_of_le hle1, blockAntiDiagPerm_cons_of_le hle2,
          Fin.val_castAdd, Fin.val_castAdd]
        refine Or.inr ⟨by dsimp [a']; omega, ?_⟩
        change Fin.append (fun _ : Fin b ↦ c 0)
            (blockAntiDiagScalars R rest fun i ↦ c i.succ) (Fin.castAdd rest.sum _) =
          Fin.append (fun _ : Fin b ↦ c 0)
            (blockAntiDiagScalars R rest fun i ↦ c i.succ) (Fin.castAdd rest.sum _)
        simp only [Fin.append_left]

private lemma blockAntiDiagPerm_symm_cons_of_lt {b : ℕ} {rest : List ℕ}
    {i : Fin (b :: rest).sum} (hi : (i : ℕ) < b) :
    (blockAntiDiagPerm (b :: rest))⁻¹ i =
      finCongr (by simp [Nat.add_comm]) (Fin.natAdd rest.sum ⟨i.1, hi⟩) := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  have hle : rest.sum ≤ (finCongr (by simp [Nat.add_comm] : rest.sum + b = (b :: rest).sum)
      (Fin.natAdd rest.sum ⟨i.1, hi⟩)).1 := by
    change rest.sum ≤ rest.sum + i.1; omega
  rw [blockAntiDiagPerm_cons_of_le hle]
  ext; change i.1 = (rest.sum + i.1) - rest.sum; omega

private lemma blockAntiDiagPerm_symm_cons_of_le {b : ℕ} {rest : List ℕ}
    {i : Fin (b :: rest).sum} (hi : b ≤ (i : ℕ)) :
    (blockAntiDiagPerm (b :: rest))⁻¹ i =
      finCongr (by simp [Nat.add_comm]) (Fin.castAdd b ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, by
        have := i.isLt; simp only [List.sum_cons] at this; omega⟩)) := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  have hi' : (finCongr (by simp [Nat.add_comm] : rest.sum + b = (b :: rest).sum)
      (Fin.castAdd b ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, by
        have := i.isLt; simp only [List.sum_cons] at this; omega⟩))).1 < rest.sum :=
    ((blockAntiDiagPerm rest)⁻¹ _).isLt
  rw [blockAntiDiagPerm_cons_of_lt hi']
  have hlt_sub : i.1 - b < rest.sum := by
    have := i.isLt; simp only [List.sum_cons] at this; omega
  have hcast_eq : (⟨(finCongr (by simp [Nat.add_comm] : rest.sum + b = (b :: rest).sum)
      (Fin.castAdd b ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hlt_sub⟩))).1, hi'⟩ : Fin rest.sum) =
      (blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hlt_sub⟩ := rfl
  have happ : blockAntiDiagPerm rest ⟨(finCongr (by simp [Nat.add_comm] :
      rest.sum + b = (b :: rest).sum)
      (Fin.castAdd b ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hlt_sub⟩))).1, hi'⟩ =
      ⟨i.1 - b, hlt_sub⟩ := by
    rw [hcast_eq]; exact Equiv.apply_symm_apply (blockAntiDiagPerm rest) _
  ext; change i.1 = (Fin.natAdd b (blockAntiDiagPerm rest _)).1
  rw [Fin.val_natAdd, happ]; dsimp only; omega

private lemma blockAntiDiagPerm_symm_succ_step {R : Type*} [Semiring R] :
    ∀ (blocks : List ℕ) (_hb : ∀ b ∈ blocks, 0 < b) (c : Fin blocks.length → Rˣ)
      (i : Fin blocks.sum) (hi : i.1 + 1 < blocks.sum),
      let i' : Fin blocks.sum := ⟨i.1 + 1, hi⟩
      ((blockAntiDiagPerm blocks)⁻¹ i').1 < ((blockAntiDiagPerm blocks)⁻¹ i).1 ∨
        (((blockAntiDiagPerm blocks)⁻¹ i').1 = ((blockAntiDiagPerm blocks)⁻¹ i).1 + 1 ∧
          blockAntiDiagScalars R blocks c i' = blockAntiDiagScalars R blocks c i)
  | [], _, _, i, hi => absurd hi (by simp)
  | b :: rest, hb, c, i, hi => by
    intro i'
    by_cases h1 : i.1 + 1 < b
    · have hi_lt : i.1 < b := by omega
      rw [blockAntiDiagPerm_symm_cons_of_lt hi_lt,
        blockAntiDiagPerm_symm_cons_of_lt (by simpa [i'] using h1)]
      refine Or.inr ⟨by change rest.sum + i'.1 = rest.sum + i.1 + 1; dsimp [i']; omega, ?_⟩
      have hi1 : i = Fin.castAdd rest.sum ⟨i.1, hi_lt⟩ := Fin.ext rfl
      have hi2 : i' = Fin.castAdd rest.sum ⟨i'.1, by simpa [i'] using h1⟩ := Fin.ext rfl
      rw [hi1, hi2]; change Fin.append (fun _ : Fin b ↦ c 0)
          (blockAntiDiagScalars R rest fun j ↦ c j.succ) (Fin.castAdd rest.sum _) =
        Fin.append (fun _ : Fin b ↦ c 0)
          (blockAntiDiagScalars R rest fun j ↦ c j.succ) (Fin.castAdd rest.sum _)
      simp only [Fin.append_left]
    · by_cases h2 : i.1 < b
      · have hle : b ≤ i'.1 := by simp [i']; omega
        rw [blockAntiDiagPerm_symm_cons_of_lt h2, blockAntiDiagPerm_symm_cons_of_le hle]
        exact Or.inl (by
          change ((blockAntiDiagPerm rest)⁻¹ ⟨i'.1 - b, _⟩).1 < rest.sum + i.1
          have := ((blockAntiDiagPerm rest)⁻¹ ⟨i'.1 - b, by
            have := i'.isLt; simp only [List.sum_cons] at this; omega⟩).isLt
          omega)
      · have hle1 : b ≤ i.1 := by omega
        have hle2 : b ≤ i'.1 := by simp [i']; omega
        have hsub : i.1 - b + 1 < rest.sum := by
          have := hi; simp only [List.sum_cons] at this; omega
        rw [blockAntiDiagPerm_symm_cons_of_le hle1, blockAntiDiagPerm_symm_cons_of_le hle2]
        have heq_sub : (⟨i'.1 - b, by have := i'.isLt; simp only [List.sum_cons] at this; omega⟩ :
            Fin rest.sum) = ⟨i.1 - b + 1, hsub⟩ := Fin.ext (by dsimp [i']; omega)
        rw [heq_sub]
        rcases blockAntiDiagPerm_symm_succ_step rest (fun x hx ↦ hb x (List.mem_cons_of_mem b hx))
            (fun j ↦ c j.succ) ⟨i.1 - b, by omega⟩ hsub with hlt | ⟨heq, hsc⟩
        · exact Or.inl (by
            change ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b + 1, hsub⟩).1 <
              ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, _⟩).1
            exact hlt)
        · refine Or.inr ⟨by
            change ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b + 1, hsub⟩).1 =
              ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, _⟩).1 + 1
            exact heq, ?_⟩
          have hi_lt : i.1 < b + rest.sum := by simpa only [List.sum_cons] using i.isLt
          have hsub_lt : i.1 - b < rest.sum := by omega
          have hi1 : i = Fin.natAdd b ⟨i.1 - b, hsub_lt⟩ := by
            ext; change i.1 = b + (i.1 - b); exact (Nat.add_sub_of_le hle1).symm
          have hi2 : i' = Fin.natAdd b ⟨i.1 - b + 1, hsub⟩ := by
            ext; change i'.1 = b + (i.1 - b + 1)
            have hi'_val : i'.1 = i.1 + 1 := rfl
            rw [hi'_val, ← add_assoc, Nat.add_sub_of_le hle1]
          rw [hi1, hi2]; change Fin.append (fun _ : Fin b ↦ c 0)
              (blockAntiDiagScalars R rest fun j ↦ c j.succ) (Fin.natAdd b _) =
            Fin.append (fun _ : Fin b ↦ c 0)
              (blockAntiDiagScalars R rest fun j ↦ c j.succ) (Fin.natAdd b _)
          simp only [Fin.append_right]; exact hsc

private theorem coe_diagGL_mul_perm_conj_apply {m : ℕ} {R : Type*} [CommRing R]
    (d : Fin m → Rˣ) (σ : Equiv.Perm (Fin m)) (g : GL (Fin m) R) (a b : Fin m) :
    (((TauCeti.diagGL d * TauCeti.permutationGL (k := R) σ)⁻¹ * g *
        (TauCeti.diagGL d * TauCeti.permutationGL (k := R) σ) : GL (Fin m) R) :
        Matrix (Fin m) (Fin m) R) a b =
      (((d (σ a))⁻¹ : Rˣ) : R) * (g : Matrix (Fin m) (Fin m) R) (σ a) (σ b) *
        (d (σ b) : R) := by
  have hrew : (TauCeti.diagGL d * TauCeti.permutationGL (k := R) σ)⁻¹ * g *
      (TauCeti.diagGL d * TauCeti.permutationGL (k := R) σ) =
      (TauCeti.permutationGL (k := R) σ)⁻¹ *
        ((TauCeti.diagGL d)⁻¹ * g * TauCeti.diagGL d) * TauCeti.permutationGL (k := R) σ := by
    group
  rw [hrew, TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply,
    Units.val_mul, Units.val_mul, ← map_inv, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
    Matrix.mul_diagonal, Matrix.diagonal_mul]; simp

theorem isUnipotentHeckeSupported_blockAntiDiagGL (blocks : List ℕ)
    (hb : ∀ b ∈ blocks, 0 < b) (c : Fin blocks.length → Fˣ) :
    IsUnipotentHeckeSupported blocks.sum ψ (blockAntiDiagGL blocks hb c) := by
  classical
  let m := blocks.sum
  let s := blockAntiDiagScalars F blocks c
  let σ := blockAntiDiagPerm blocks
  intro k hk
  change ψ (unipotentSuperdiagSum m ⟨_, hk⟩) = ψ (unipotentSuperdiagSum m k)
  congr 1; simp only [unipotentSuperdiagSum_def]
  have hkU := UpperUnitriangularGroup.isUpperUnitriangular k
  have hconjU := UpperUnitriangularGroup.isUpperUnitriangular ⟨_, hk⟩
  let pa : Fin (m - 1) → Prop := fun a ↦ (σ ⟨a.1, by omega⟩).1 < (σ ⟨a.1 + 1, by omega⟩).1
  let pi : Fin (m - 1) → Prop := fun i ↦ (σ⁻¹ ⟨i.1, by omega⟩).1 < (σ⁻¹ ⟨i.1 + 1, by omega⟩).1
  have hm_eq : ∀ a : Fin (m - 1), a.1 + 1 < m := fun a ↦ by omega
  have hL : ∀ a : Fin (m - 1),
      (((blockAntiDiagGL blocks hb c)⁻¹ * (k : GL (Fin m) F) * blockAntiDiagGL blocks hb c :
          GL (Fin m) F) : Matrix (Fin m) (Fin m) F) ⟨a.1, by omega⟩ ⟨a.1 + 1, by omega⟩ =
        if pa a then ((k : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)
          (σ ⟨a.1, by omega⟩) (σ ⟨a.1 + 1, by omega⟩) else 0 := fun a ↦ by
    rw [blockAntiDiagGL_def, coe_diagGL_mul_perm_conj_apply]
    by_cases hpa : pa a
    · rw [ite_eq_left hpa]
      rcases blockAntiDiagPerm_succ_step blocks hb c ⟨a.1, by omega⟩ (hm_eq a) with
        hlt | ⟨_, hsc⟩
      · exact absurd hpa (not_lt.mpr (le_of_lt hlt))
      · have hsc' : s (σ ⟨a.1 + 1, by omega⟩) = s (σ ⟨a.1, by omega⟩) := hsc
        change (((s (σ ⟨a.1, by omega⟩))⁻¹ : Fˣ) : F) *
            ((k : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)
              (σ ⟨a.1, by omega⟩) (σ ⟨a.1 + 1, by omega⟩) *
            (s (σ ⟨a.1 + 1, by omega⟩) : F) =
          ((k : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)
            (σ ⟨a.1, by omega⟩) (σ ⟨a.1 + 1, by omega⟩)
        have hu1 : (((s (σ ⟨a.1, by omega⟩))⁻¹ : Fˣ) : F) * (s (σ ⟨a.1, by omega⟩) : F) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [hsc', mul_assoc,
          mul_comm (((k : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) _ _),
          ← mul_assoc, hu1, one_mul]
    · rw [ite_eq_right hpa]
      have hgt : σ ⟨a.1 + 1, by omega⟩ < σ ⟨a.1, by omega⟩ := lt_of_le_of_ne
        (Fin.le_def.mpr (not_lt.mp hpa)) fun heq ↦
          Fin.ne_of_lt (show (⟨a.1, by omega⟩ : Fin m) < ⟨a.1 + 1, by omega⟩ by simp)
            (σ.injective heq).symm
      rw [hkU.isUpperTriangular hgt, mul_zero, zero_mul]
  have hR : ∀ i : Fin (m - 1),
      ((k : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ =
        if pi i then ((k : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)
          ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ else 0 := fun i ↦ by
    by_cases hpi : pi i
    · rw [ite_eq_left hpi]
    · rw [ite_eq_right hpi]
      have hgt : σ⁻¹ ⟨i.1 + 1, by omega⟩ < σ⁻¹ ⟨i.1, by omega⟩ := lt_of_le_of_ne
        (Fin.le_def.mpr (not_lt.mp hpi)) fun heq ↦
          Fin.ne_of_lt (show (⟨i.1, by omega⟩ : Fin m) < ⟨i.1 + 1, by omega⟩ by simp)
            (σ⁻¹.injective heq).symm
      have hzero := hconjU.isUpperTriangular hgt
      change (((blockAntiDiagGL blocks hb c)⁻¹ * (k : GL (Fin m) F) * blockAntiDiagGL blocks hb c :
          GL (Fin m) F) : Matrix (Fin m) (Fin m) F) _ _ = 0 at hzero
      rw [blockAntiDiagGL_def, coe_diagGL_mul_perm_conj_apply] at hzero
      have hs0 : σ (σ⁻¹ ⟨i.1, by omega⟩) = ⟨i.1, by omega⟩ := σ.apply_symm_apply _
      have hs1 : σ (σ⁻¹ ⟨i.1 + 1, by omega⟩) = ⟨i.1 + 1, by omega⟩ := σ.apply_symm_apply _
      have hzero' : (((s ⟨i.1, by omega⟩)⁻¹ : Fˣ) : F) *
          ((k : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ *
          (s ⟨i.1 + 1, by omega⟩ : F) = 0 := by
        change (((s (σ (σ⁻¹ ⟨i.1, by omega⟩)))⁻¹ : Fˣ) : F) *
            ((k : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)
              (σ (σ⁻¹ ⟨i.1, by omega⟩)) (σ (σ⁻¹ ⟨i.1 + 1, by omega⟩)) *
            (s (σ (σ⁻¹ ⟨i.1 + 1, by omega⟩)) : F) = 0 at hzero
        rwa [hs0, hs1] at hzero
      rcases mul_eq_zero.mp hzero' with hzeroL | hne_s
      · rcases mul_eq_zero.mp hzeroL with hne_s1 | hres
        · exact absurd hne_s1 (Units.ne_zero _)
        · exact hres
      · exact absurd hne_s (Units.ne_zero _)
  have hsumL : (∑ i : Fin (m - 1), (((blockAntiDiagGL blocks hb c)⁻¹ * (k : GL (Fin m) F) *
      blockAntiDiagGL blocks hb c : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)
      ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) =
      ∑ a ∈ Finset.univ.filter pa, ((k : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)
        (σ ⟨a.1, by omega⟩) (σ ⟨a.1 + 1, by omega⟩) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ ↦ hL a
  have hsumR : (∑ i : Fin (m - 1), ((k : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)
      ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) =
      ∑ i ∈ Finset.univ.filter pi, ((k : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)
        ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ hR i
  rw [hsumL, hsumR]
  let fa : Fin (m - 1) → Fin (m - 1) := fun a ↦
    ⟨if h : (σ ⟨a.1, by omega⟩).1 < m - 1 then (σ ⟨a.1, by omega⟩).1 else 0, by
      by_cases h : (σ ⟨a.1, by omega⟩).1 < m - 1
      · rw [dite_eq_left h]; exact h
      · rw [dite_eq_right h]; exact Nat.pos_of_ne_zero (Fin.pos a).ne'⟩
  let fi : Fin (m - 1) → Fin (m - 1) := fun i ↦
    ⟨if h : (σ⁻¹ ⟨i.1, by omega⟩).1 < m - 1 then (σ⁻¹ ⟨i.1, by omega⟩).1 else 0, by
      by_cases h : (σ⁻¹ ⟨i.1, by omega⟩).1 < m - 1
      · rw [dite_eq_left h]; exact h
      · rw [dite_eq_right h]; exact Nat.pos_of_ne_zero (Fin.pos i).ne'⟩
  refine Finset.sum_nbij' fa fi ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pa] at ha
    have ha_lt : (σ ⟨a.1, by omega⟩).1 < m - 1 := by
      have := (σ ⟨a.1 + 1, by omega⟩).isLt; omega
    rcases blockAntiDiagPerm_succ_step blocks hb c ⟨a.1, by omega⟩ (hm_eq a) with hlt | ⟨heq, _⟩
    · exact absurd ha (not_lt.mpr (le_of_lt hlt))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pi, fa, dite_eq_left ha_lt]
      have h0 : σ⁻¹ ⟨(σ ⟨a.1, by omega⟩).1, by omega⟩ = ⟨a.1, by omega⟩ := by
        have h : (⟨(σ ⟨a.1, by omega⟩).1, by omega⟩ : Fin m) = σ ⟨a.1, by omega⟩ := Fin.ext rfl
        rw [h]; exact Equiv.symm_apply_apply σ _
      have h1 : σ⁻¹ ⟨(σ ⟨a.1, by omega⟩).1 + 1, by omega⟩ = ⟨a.1 + 1, by omega⟩ := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact Fin.ext heq.symm
      rw [h0, h1]; dsimp only; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pi] at hi
    have hi_lt : (σ⁻¹ ⟨i.1, by omega⟩).1 < m - 1 := by
      have := (σ⁻¹ ⟨i.1 + 1, by omega⟩).isLt; omega
    rcases blockAntiDiagPerm_symm_succ_step blocks hb c ⟨i.1, by omega⟩ (hm_eq i) with
      hlt | ⟨heq, _⟩
    · exact absurd hi (not_lt.mpr (le_of_lt hlt))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pa, fi, dite_eq_left hi_lt]
      have h0 : σ ⟨(σ⁻¹ ⟨i.1, by omega⟩).1, by omega⟩ = ⟨i.1, by omega⟩ := by
        have h : (⟨(σ⁻¹ ⟨i.1, by omega⟩).1, by omega⟩ : Fin m) = σ⁻¹ ⟨i.1, by omega⟩ := Fin.ext rfl
        rw [h]; exact Equiv.apply_symm_apply σ _
      have h1 : σ ⟨(σ⁻¹ ⟨i.1, by omega⟩).1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by
        rw [← Equiv.eq_symm_apply]; exact Fin.ext heq.symm
      rw [h0, h1]; dsimp only; omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pa] at ha
    have ha_lt : (σ ⟨a.1, by omega⟩).1 < m - 1 := by
      have := (σ ⟨a.1 + 1, by omega⟩).isLt; omega
    ext; simp only [fa, fi, dite_eq_left ha_lt]
    have h0 : (σ⁻¹ ⟨(σ ⟨a.1, by omega⟩).1, by omega⟩).1 = a.1 := by
      have h : (⟨(σ ⟨a.1, by omega⟩).1, by omega⟩ : Fin m) = σ ⟨a.1, by omega⟩ := Fin.ext rfl
      rw [h]; exact congrArg Fin.val (Equiv.symm_apply_apply σ _)
    rw [dite_eq_left (by rw [h0]; exact a.isLt), h0]
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pi] at hi
    have hi_lt : (σ⁻¹ ⟨i.1, by omega⟩).1 < m - 1 := by
      have := (σ⁻¹ ⟨i.1 + 1, by omega⟩).isLt; omega
    ext; simp only [fa, fi, dite_eq_left hi_lt]
    have h0 : (σ ⟨(σ⁻¹ ⟨i.1, by omega⟩).1, by omega⟩).1 = i.1 := by
      have h : (⟨(σ⁻¹ ⟨i.1, by omega⟩).1, by omega⟩ : Fin m) = σ⁻¹ ⟨i.1, by omega⟩ := Fin.ext rfl
      rw [h]; exact congrArg Fin.val (Equiv.apply_symm_apply σ _)
    rw [dite_eq_left (by rw [h0]; exact i.isLt), h0]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pa] at ha
    have ha_lt : (σ ⟨a.1, by omega⟩).1 < m - 1 := by
      have := (σ ⟨a.1 + 1, by omega⟩).isLt; omega
    rcases blockAntiDiagPerm_succ_step blocks hb c ⟨a.1, by omega⟩ (hm_eq a) with
      hlt | ⟨heq, _⟩
    · exact absurd ha (not_lt.mpr (le_of_lt hlt))
    · have hfa : (fa a).1 = (σ ⟨a.1, by omega⟩).1 := by simp [fa, dite_eq_left ha_lt]
      have h1 : σ ⟨a.1, by omega⟩ = ⟨(fa a).1, by rw [hfa]; exact (σ _).isLt⟩ := Fin.ext hfa.symm
      have h2 : σ ⟨a.1 + 1, by omega⟩ = ⟨(fa a).1 + 1, by omega⟩ := by
        ext; change (σ ⟨a.1 + 1, by omega⟩).1 = (fa a).1 + 1; rw [hfa]; exact heq
      exact congrArg₂ (fun x y ↦ ((k : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) x y) h1 h2

omit [Field F] in
private lemma exists_blockAntiDiag_of_perm_diag_cond {R : Type*} [Semiring R] :
    ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)) (t : Fin m → Rˣ),
      (∀ (a : Fin m) (ha : a.1 + 1 < m), σ a < σ ⟨a.1 + 1, ha⟩ →
        (σ ⟨a.1 + 1, ha⟩).1 = (σ a).1 + 1 ∧ t (σ a) = t (σ ⟨a.1 + 1, ha⟩)) →
      ∃ (blocks : List ℕ) (_ : ∀ b ∈ blocks, 0 < b) (hsum : blocks.sum = m)
        (c : Fin blocks.length → Rˣ),
        (∀ i : Fin m, σ i = finCongr hsum (blockAntiDiagPerm blocks ((finCongr hsum).symm i))) ∧
        (∀ i : Fin m, t i = blockAntiDiagScalars R blocks c ((finCongr hsum).symm i))
  | m, σ, t, hcond => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨[], by simp, rfl, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · let k := σ⁻¹ ⟨0, hm⟩
      let b := m - k.1
      have hb_pos : 0 < b := Nat.sub_pos_of_lt k.isLt
      have hrun : ∀ (j : ℕ) (hj : k.1 + j < m),
          (σ ⟨k.1 + j, hj⟩).1 = j ∧ t ⟨j, by omega⟩ = t ⟨0, hm⟩ := by
        intro j; induction j using Nat.strongRecOn with
        | ind j ih =>
          rcases j with _ | j
          · intro hj; have hk : σ ⟨k.1 + 0, hj⟩ = ⟨0, hm⟩ := by
              convert σ.apply_symm_apply ⟨0, hm⟩
            exact ⟨by rw [hk], rfl⟩
          · intro hj
            have hk_j : k.1 + j < m := by omega
            obtain ⟨hσj, htj⟩ := ih j (Nat.lt_succ_self j) hk_j
            have hlt : σ ⟨k.1 + j, hk_j⟩ < σ ⟨k.1 + j + 1, hj⟩ := by
              by_contra hle; rw [not_lt] at hle
              let j' := (σ ⟨k.1 + j + 1, hj⟩).1
              have hj'le : j' ≤ j := by
                change (σ ⟨k.1 + j + 1, hj⟩).1 ≤ (σ ⟨k.1 + j, hk_j⟩).1 at hle
                omega
              have hk_j' : k.1 + j' < m := by omega
              have hσj' : (σ ⟨k.1 + j', hk_j'⟩).1 = j' := by
                by_cases heqj : j' = j
                · have hfeq : (⟨k.1 + j', hk_j'⟩ : Fin m) = ⟨k.1 + j, hk_j⟩ :=
                    Fin.ext (by simp [heqj])
                  rw [hfeq, hσj, heqj]
                · exact (ih j' (Nat.lt_succ_of_lt (lt_of_le_of_ne hj'le heqj)) hk_j').1
              have heq : σ ⟨k.1 + j', hk_j'⟩ = σ ⟨k.1 + j + 1, hj⟩ :=
                Fin.ext (by change (σ ⟨k.1 + j', _⟩).1 = j'; exact hσj')
              have hinj := congrArg Fin.val (σ.injective heq); simp only at hinj; omega
            have hlt' : σ ⟨k.1 + j, hk_j⟩ < σ ⟨(⟨k.1 + j, hk_j⟩ : Fin m).1 + 1, hj⟩ := hlt
            obtain ⟨hsucc, hts⟩ := hcond ⟨k.1 + j, hk_j⟩ hj hlt'
            have hσj_fin : σ ⟨k.1 + j, hk_j⟩ = ⟨j, by omega⟩ := Fin.ext hσj
            have hσj1_fin : σ ⟨k.1 + j + 1, hj⟩ = ⟨j + 1, by omega⟩ :=
              Fin.ext (by change (σ ⟨k.1 + j + 1, hj⟩).1 = j + 1; rw [hsucc, hσj])
            rw [hσj_fin, hσj1_fin] at hts
            exact ⟨by
              have h0 : (⟨k.1 + (j + 1), hj⟩ : Fin m) = ⟨k.1 + j + 1, hj⟩ := rfl
              rw [h0, hsucc, hσj], hts.symm.trans htj⟩
      have hge_b : ∀ x : Fin k.1, b ≤ (σ ⟨x.1, by omega⟩).1 := by
        intro x; by_contra hlt; rw [not_le] at hlt
        have hlt_m : k.1 + (σ ⟨x.1, by omega⟩).1 < m := by
          have : (σ ⟨x.1, by omega⟩).1 < m - k.1 := hlt; omega
        obtain ⟨hσj, -⟩ := hrun (σ ⟨x.1, by omega⟩).1 hlt_m
        have heq := σ.injective (Fin.ext hσj :
          σ ⟨k.1 + (σ ⟨x.1, by omega⟩).1, hlt_m⟩ = σ ⟨x.1, by omega⟩)
        have := congrArg Fin.val heq; simp only at this; omega
      let f' : Fin k.1 → Fin k.1 := fun x ↦ ⟨(σ ⟨x.1, by omega⟩).1 - b, by
        have := (σ ⟨x.1, by omega⟩).isLt; have := hge_b x; omega⟩
      have hf'_inj : Function.Injective f' := fun x y hxy ↦ by
        have hx := hge_b x; have hy := hge_b y
        have heq : (σ ⟨x.1, by omega⟩).1 = (σ ⟨y.1, by omega⟩).1 := by
          have := congrArg Fin.val hxy; simp only [f'] at this; omega
        exact Fin.ext (by
          have := congrArg Fin.val (σ.injective (Fin.ext heq)); simp only at this; exact this)
      let σ' : Equiv.Perm (Fin k.1) :=
        Equiv.ofBijective f' (Finite.injective_iff_bijective.mp hf'_inj)
      let t' : Fin k.1 → Rˣ := fun i ↦ t ⟨b + i.1, by omega⟩
      have hcond' : ∀ (a : Fin k.1) (ha : a.1 + 1 < k.1), σ' a < σ' ⟨a.1 + 1, ha⟩ →
          (σ' ⟨a.1 + 1, ha⟩).1 = (σ' a).1 + 1 ∧ t' (σ' a) = t' (σ' ⟨a.1 + 1, ha⟩) := by
        intro a ha hlt
        have ha_m : a.1 + 1 < m := lt_trans ha k.isLt
        have h1 := hge_b a; have h2 := hge_b ⟨a.1 + 1, ha⟩
        have hlt_σ : σ ⟨a.1, by omega⟩ < σ ⟨a.1 + 1, ha_m⟩ := by
          change (σ' a).1 < (σ' ⟨a.1 + 1, ha⟩).1 at hlt
          change (σ ⟨a.1, by omega⟩).1 < (σ ⟨a.1 + 1, ha_m⟩).1
          simp only [σ', Equiv.ofBijective_apply, f'] at hlt; omega
        obtain ⟨hsucc, hts⟩ := hcond ⟨a.1, by omega⟩ ha_m hlt_σ
        refine ⟨by simp only [σ', Equiv.ofBijective_apply, f'] at *; omega, ?_⟩
        have e1 : (⟨b + (σ' a).1, by omega⟩ : Fin m) = σ ⟨a.1, by omega⟩ := by
          ext; change b + (σ' a).1 = (σ ⟨a.1, by omega⟩).1
          simp only [σ', Equiv.ofBijective_apply, f']; omega
        have e2 : (⟨b + (σ' ⟨a.1 + 1, ha⟩).1, by omega⟩ : Fin m) = σ ⟨a.1 + 1, ha_m⟩ := by
          ext; change b + (σ' ⟨a.1 + 1, ha⟩).1 = (σ ⟨a.1 + 1, ha_m⟩).1
          simp only [σ', Equiv.ofBijective_apply, f']; omega
        simp only [t', e1, e2]; exact hts
      obtain ⟨rest, hb_rest, hsum_rest, c_rest, hσ_rest, ht_rest⟩ :=
        exists_blockAntiDiag_of_perm_diag_cond k.1 σ' t' hcond'
      have hsum : (b :: rest).sum = m := by simp only [List.sum_cons, hsum_rest]; omega
      let c : Fin (b :: rest).length → Rˣ := Fin.cons (t ⟨0, hm⟩) c_rest
      refine ⟨b :: rest, fun x hx ↦ ?_, hsum, c, fun i ↦ ?_, fun i ↦ ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hb_pos
        · exact hb_rest x hx
      · ext; change (σ i).1 = (blockAntiDiagPerm (b :: rest) ((finCongr hsum).symm i)).1
        have hic : ((finCongr hsum).symm i).1 = i.1 := by rfl
        by_cases hi : i.1 < rest.sum
        · have hi' : ((finCongr hsum).symm i).1 < rest.sum := hi
          rw [blockAntiDiagPerm_cons_of_lt hi', Fin.val_natAdd]
          have hσr := congrArg Fin.val (hσ_rest ⟨i.1, by omega⟩)
          have hcast_r2 : (finCongr hsum_rest (blockAntiDiagPerm rest
              ((finCongr hsum_rest).symm ⟨i.1, by omega⟩))).1 =
              (blockAntiDiagPerm rest ((finCongr hsum_rest).symm ⟨i.1, by omega⟩)).1 := rfl
          rw [hcast_r2] at hσr
          have hperm_eq : (blockAntiDiagPerm rest ⟨((finCongr hsum).symm i).1, hi'⟩).1 =
              (blockAntiDiagPerm rest ((finCongr hsum_rest).symm ⟨i.1, by omega⟩)).1 := by
            congr 1
          have hsub_eq : (σ ⟨i.1, by omega⟩).1 = b + (σ' ⟨i.1, by omega⟩).1 := by
            have h1 := hge_b ⟨i.1, by omega⟩
            have hsp : (σ' ⟨i.1, by omega⟩).1 = (σ ⟨i.1, by omega⟩).1 - b := rfl
            rw [hsp]; exact (Nat.add_sub_of_le h1).symm
          have hi_eq : (⟨i.1, by omega⟩ : Fin m) = i := Fin.ext rfl
          rw [hperm_eq, ← hσr, ← hsub_eq, hi_eq]
        · have hi' : rest.sum ≤ ((finCongr hsum).symm i).1 := le_of_not_gt hi
          rw [blockAntiDiagPerm_cons_of_le hi', Fin.val_castAdd]
          have hlt_m : k.1 + (i.1 - rest.sum) < m := by omega
          obtain ⟨hσj, -⟩ := hrun (i.1 - rest.sum) hlt_m
          have heq : (⟨k.1 + (i.1 - rest.sum), hlt_m⟩ : Fin m) = i := by
            ext; change k.1 + (i.1 - rest.sum) = i.1; omega
          rw [heq] at hσj; exact hσj
      · by_cases hi : i.1 < b
        · have heq : (finCongr hsum).symm i = Fin.castAdd rest.sum ⟨i.1, hi⟩ := Fin.ext rfl
          rw [heq]; change t i = Fin.append (fun _ : Fin b ↦ c 0)
            (blockAntiDiagScalars R rest fun j ↦ c j.succ) (Fin.castAdd rest.sum ⟨i.1, hi⟩)
          rw [Fin.append_left]
          have hlt_m : k.1 + i.1 < m := by
            have : i.1 < m - k.1 := hi; omega
          have htr := (hrun i.1 hlt_m).2
          have hi_eq : (⟨i.1, by omega⟩ : Fin m) = i := Fin.ext rfl
          rw [hi_eq] at htr; exact htr
        · have hi_ge : b ≤ i.1 := le_of_not_gt hi
          have hsub_lt_k : i.1 - b < k.1 := by
            have : i.1 < m := i.isLt; have : b = m - k.1 := rfl; omega
          have hsub_lt : i.1 - b < rest.sum := hsum_rest ▸ hsub_lt_k
          have heq : (finCongr hsum).symm i = Fin.natAdd b ⟨i.1 - b, hsub_lt⟩ := by
            ext; change i.1 = b + (i.1 - b); exact (Nat.add_sub_of_le hi_ge).symm
          rw [heq]; change t i = Fin.append (fun _ : Fin b ↦ c 0)
            (blockAntiDiagScalars R rest fun j ↦ c j.succ) (Fin.natAdd b _)
          rw [Fin.append_right]
          have htr := ht_rest ⟨i.1 - b, hsub_lt_k⟩
          have hc : (fun j : Fin rest.length ↦ c j.succ) = c_rest := by ext j; rfl
          have hfin_eq : (finCongr hsum_rest).symm ⟨i.1 - b, hsub_lt_k⟩ = ⟨i.1 - b, hsub_lt⟩ :=
            Fin.ext rfl
          rw [hc]; rw [hfin_eq] at htr; rw [← htr]; simp only [t']
          have hi_eq : (⟨b + (i.1 - b), by omega⟩ : Fin m) = i := by
            ext; change b + (i.1 - b) = i.1; exact Nat.add_sub_of_le hi_ge
          exact congrArg t hi_eq.symm
termination_by m => m
decreasing_by exact k.isLt

theorem exists_mem_doubleCoset_blockAntiDiagGL_of_isUnipotentHeckeSupported
    (hψ : ψ ≠ 1) {g : GL (Fin n) F} (hg : IsUnipotentHeckeSupported n ψ g) :
    ∃ (blocks : List ℕ) (hb : ∀ b ∈ blocks, 0 < b) (hsum : blocks.sum = n)
      (c : Fin blocks.length → Fˣ),
      g ∈ DoubleCoset.doubleCoset
        ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c))
        (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F))
        (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F)) := by
  obtain ⟨u₁, hu₁, t, σ, u₂, hu₂, hfac⟩ :=
    exists_mem_upperUnitriangular_diagonal_perm_upperUnitriangular g
  have hdt : IsUnipotentHeckeSupported n ψ (TauCeti.diagGL t * TauCeti.permutationGL (k := F) σ) :=
    (isUnipotentHeckeSupported_mul_unit_iff n ψ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
      (TauCeti.diagGL t * TauCeti.permutationGL (k := F) σ)).mp (by
      convert hg using 1; rw [hfac]; group)
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hcond : ∀ (a : Fin n) (ha : a.1 + 1 < n), σ a < σ ⟨a.1 + 1, ha⟩ →
      (σ ⟨a.1 + 1, ha⟩).1 = (σ a).1 + 1 ∧ t (σ a) = t (σ ⟨a.1 + 1, ha⟩) := by
    intro a ha hlt
    let i := σ a; let j := σ ⟨a.1 + 1, ha⟩
    have hconj_eq : ∀ c : F,
        (TauCeti.diagGL t * TauCeti.permutationGL (k := F) σ)⁻¹ *
          transvectionUnit hlt.ne c * (TauCeti.diagGL t * TauCeti.permutationGL (k := F) σ) =
          transvectionUnit (σ.symm.injective.ne hlt.ne) (((t i)⁻¹ : Fˣ) * c * (t j : Fˣ)) := by
      intro c
      have hdiag : (TauCeti.diagGL t)⁻¹ = TauCeti.diagGL t⁻¹ := (map_inv TauCeti.diagGL t).symm
      calc (TauCeti.diagGL t * TauCeti.permutationGL (k := F) σ)⁻¹ * transvectionUnit hlt.ne c *
              (TauCeti.diagGL t * TauCeti.permutationGL (k := F) σ)
          = (TauCeti.permutationGL (k := F) σ)⁻¹ *
              ((TauCeti.diagGL t)⁻¹ * transvectionUnit hlt.ne c * ((TauCeti.diagGL t)⁻¹)⁻¹) *
              TauCeti.permutationGL (k := F) σ := by group
        _ = (TauCeti.permutationGL (k := F) σ)⁻¹ *
              (TauCeti.diagGL t⁻¹ * transvectionUnit hlt.ne c * (TauCeti.diagGL t⁻¹)⁻¹) *
              TauCeti.permutationGL (k := F) σ := by rw [hdiag]
        _ = transvectionUnit (σ.symm.injective.ne hlt.ne)
              (((t⁻¹ i : Fˣ) : F) * c * (((t⁻¹ j)⁻¹ : Fˣ) : F)) := by
            rw [TauCeti.diagGL_mul_transvectionUnit_mul_inv,
              TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL]
        _ = transvectionUnit (σ.symm.injective.ne hlt.ne) (((t i)⁻¹ : Fˣ) * c * (t j : Fˣ)) := rfl
    have hlt_symm : σ.symm i < σ.symm j := by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact Fin.lt_def.mpr (by simp)
    have hmem : ∀ c : F,
        (TauCeti.diagGL t * TauCeti.permutationGL (k := F) σ)⁻¹ *
          transvectionUnit hlt.ne c * (TauCeti.diagGL t * TauCeti.permutationGL (k := F) σ) ∈
          upperUnitriangularGroup (Fin n) F := fun c ↦ by
      rw [hconj_eq c]; exact transvectionUnit_mem_upperUnitriangularGroup hlt_symm _
    have hψ_eq : ∀ c : F, ψ ((((t i)⁻¹ * t j : Fˣ) : F) * c) =
        if i.1 + 1 = j.1 then ψ c else 1 := fun c ↦ by
      have hsupp := hdt
        ⟨transvectionUnit hlt.ne c, transvectionUnit_mem_upperUnitriangularGroup hlt c⟩ (hmem c)
      have hsub : (⟨(TauCeti.diagGL t * TauCeti.permutationGL (k := F) σ)⁻¹ *
          transvectionUnit hlt.ne c * (TauCeti.diagGL t * TauCeti.permutationGL (k := F) σ),
          hmem c⟩ : upperUnitriangularGroup (Fin n) F) =
          ⟨transvectionUnit hlt_symm.ne (((t i)⁻¹ : Fˣ) * c * (t j : Fˣ)),
            transvectionUnit_mem_upperUnitriangularGroup hlt_symm _⟩ :=
        Subtype.ext (hconj_eq c)
      rw [hsub] at hsupp
      have hL : unipotentChar n ψ ⟨transvectionUnit hlt_symm.ne (((t i)⁻¹ : Fˣ) * c * (t j : Fˣ)),
          transvectionUnit_mem_upperUnitriangularGroup hlt_symm _⟩ =
          ψ (((t i)⁻¹ : Fˣ) * c * (t j : Fˣ)) := by
        rw [unipotentChar_transvectionUnit ψ hlt_symm]
        have hadj1 : (σ.symm i).1 + 1 = (σ.symm j).1 := by
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact ite_eq_left hadj1
      have hR : unipotentChar n ψ ⟨transvectionUnit hlt.ne c,
          transvectionUnit_mem_upperUnitriangularGroup hlt c⟩ =
          if i.1 + 1 = j.1 then ψ c else 1 :=
        unipotentChar_transvectionUnit ψ hlt c
      rw [hL, hR] at hsupp
      have hcomm : (((t i)⁻¹ : Fˣ) : F) * c * (t j : Fˣ) = (((t i)⁻¹ * t j : Fˣ) : F) * c := by
        rw [Units.val_mul]; ring
      rw [← hcomm]; exact hsupp
    by_cases hadj : i.1 + 1 = j.1
    · refine ⟨by change j.1 = i.1 + 1; omega, ?_⟩
      by_contra hne_t
      have hdiff : (((t i)⁻¹ * t j : Fˣ) : F) - 1 ≠ 0 :=
        sub_ne_zero.mpr fun h1 ↦ hne_t <| eq_of_inv_mul_eq_one (Units.ext h1)
      have hshift : ψ.mulShift ((((t i)⁻¹ * t j : Fˣ) : F) - 1) = 1 := by
        ext c; rw [AddChar.mulShift_apply, one_apply]
        have h := hψ_eq c; rw [ite_eq_left hadj] at h
        rw [sub_mul, one_mul, AddChar.map_sub_eq_div, h, div_self (ψ.val_isUnit c).ne_zero]
      exact hprim hdiff hshift
    · exfalso
      have hshift : ψ.mulShift (((t i)⁻¹ * t j : Fˣ) : F) = 1 := by
        ext c; rw [AddChar.mulShift_apply, one_apply]
        have h := hψ_eq c; rw [ite_eq_right hadj] at h; exact h
      exact hprim (Units.ne_zero _) hshift
  obtain ⟨blocks, hb, hsum, c, hσ, ht⟩ := exists_blockAntiDiag_of_perm_diag_cond n σ t hcond
  refine ⟨blocks, hb, hsum, c, DoubleCoset.mem_doubleCoset.mpr ⟨u₁, hu₁, u₂, hu₂, ?_⟩⟩
  have hre : (finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c) =
      TauCeti.diagGL t * TauCeti.permutationGL (k := F) σ := by
    apply Units.ext; ext x y
    rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, blockAntiDiagGL_def, Units.val_mul,
      Units.val_mul, TauCeti.diagGL_coe, TauCeti.diagGL_coe, Matrix.diagonal_mul,
      Matrix.diagonal_mul, coe_permutationGL_apply, coe_permutationGL_apply]
    have hperm : (finCongr hsum).symm y = (blockAntiDiagPerm blocks)⁻¹ ((finCongr hsum).symm x) ↔
        y = σ⁻¹ x := by
      rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, Equiv.Perm.inv_def, Equiv.eq_symm_apply]
      have hx : σ y = x ↔ blockAntiDiagPerm blocks ((finCongr hsum).symm y) =
          (finCongr hsum).symm x := by
        rw [hσ y]
        exact ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply],
          fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
      have hx' : (finCongr hsum) (blockAntiDiagPerm blocks ((finCongr hsum).symm y)) = x ↔
          y = σ.symm x := by
        rw [← Equiv.eq_symm_apply (finCongr hsum), hx.symm, Equiv.eq_symm_apply]
      exact hx'
    rw [if_congr hperm rfl rfl]; split_ifs with h
    · simp only [mul_one]; exact congrArg Units.val (ht x).symm
    · simp
  rw [hre, hfac]; group

/-- **Gelfand's Support Theorem**: for a nontrivial additive character `ψ ≠ 1`, every
function in `UnipotentHecke n ψ` is supported on the double cosets of block anti-diagonal
matrices `g_{n₁,...,nₛ}(c₁,...,cₛ)`. -/
theorem support_of_mem_unipotentHecke (hψ : ψ ≠ 1) (f : UnipotentHecke n ψ)
    {g : GL (Fin n) F} (hg : f g ≠ 0) :
    ∃ (blocks : List ℕ) (hb : ∀ b ∈ blocks, 0 < b) (hsum : blocks.sum = n)
      (c : Fin blocks.length → Fˣ),
      g ∈ DoubleCoset.doubleCoset
        ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c))
        (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F))
        (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F)) := by
  refine exists_mem_doubleCoset_blockAntiDiagGL_of_isUnipotentHeckeSupported n ψ hψ
    fun k hk ↦ ?_
  have h1 := f.left_equiv k g
  have h2 := f.right_equiv ⟨g⁻¹ * (k : GL (Fin n) F) * g, hk⟩ g
  have hkg : (k : GL (Fin n) F) * g = g * (⟨g⁻¹ * (k : GL (Fin n) F) * g, hk⟩ :
      upperUnitriangularGroup (Fin n) F) := by simp [mul_assoc]
  rw [hkg, h2, mul_comm (unipotentChar n ψ k) (f g)] at h1
  exact (mul_left_cancel₀ hg h1.symm).symm

end Support

/-! ### 2. Gelfand's Anti-Automorphism and Steinberg's Multiplicity-Free Theorem -/

section GelfandAntiAutSteinberg

/-- Matrix transpose on `GL (Fin n) F`. -/
@[expose] def transposeGL {n : ℕ} {F : Type*} [CommRing F] (g : GL (Fin n) F) : GL (Fin n) F where
  val := (g : Matrix (Fin n) (Fin n) F)ᵀ
  inv := ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)ᵀ
  val_inv := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]

@[simp] theorem coe_transposeGL {n : ℕ} {F : Type*} [CommRing F] (g : GL (Fin n) F) :
    (transposeGL g : Matrix (Fin n) (Fin n) F) = (g : Matrix (Fin n) (Fin n) F)ᵀ := rfl

@[simp] theorem transposeGL_one {n : ℕ} {F : Type*} [CommRing F] :
    transposeGL (1 : GL (Fin n) F) = 1 := Units.ext (by simp)

@[simp] theorem transposeGL_mul {n : ℕ} {F : Type*} [CommRing F] (g h : GL (Fin n) F) :
    transposeGL (g * h) = transposeGL h * transposeGL g :=
  Units.ext (by simp [Matrix.transpose_mul])

@[simp] theorem transposeGL_invol {n : ℕ} {F : Type*} [CommRing F] (g : GL (Fin n) F) :
    transposeGL (transposeGL g) = g := Units.ext (by simp)

/-- Gelfand's anti-involution $g \mapsto w_0 g^T w_0$ on `GL (Fin n) F` (reflection across the
anti-diagonal). -/
@[expose] def gelfandTranspose {n : ℕ} {F : Type*} [CommRing F] (g : GL (Fin n) F) :
    GL (Fin n) F :=
  w0GL n F * transposeGL g * w0GL n F

theorem gelfandTranspose_def {n : ℕ} {F : Type*} [CommRing F] (g : GL (Fin n) F) :
    gelfandTranspose g = w0GL n F * transposeGL g * w0GL n F := rfl

@[simp] theorem coe_gelfandTranspose_apply {n : ℕ} {F : Type*} [CommRing F]
    (g : GL (Fin n) F) (i j : Fin n) :
    (gelfandTranspose g : Matrix (Fin n) (Fin n) F) i j =
      (g : Matrix (Fin n) (Fin n) F) (Fin.rev j) (Fin.rev i) := by
  rw [gelfandTranspose_def, show w0GL n F * transposeGL g * w0GL n F =
      (w0GL n F)⁻¹ * transposeGL g * w0GL n F by rw [w0GL_inv],
    w0GL_def, TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply,
    coe_transposeGL, Matrix.transpose_apply, Fin.revPerm_apply, Fin.revPerm_apply]

@[simp] theorem gelfandTranspose_one {n : ℕ} {F : Type*} [CommRing F] :
    gelfandTranspose (1 : GL (Fin n) F) = 1 := by
  rw [gelfandTranspose_def, transposeGL_one, mul_one, w0GL_mul_self]

@[simp] theorem gelfandTranspose_mul {n : ℕ} {F : Type*} [CommRing F] (g h : GL (Fin n) F) :
    gelfandTranspose (g * h) = gelfandTranspose h * gelfandTranspose g := by
  simp only [gelfandTranspose_def, transposeGL_mul]
  calc w0GL n F * (transposeGL h * transposeGL g) * w0GL n F
      = w0GL n F * (transposeGL h * (1 * transposeGL g)) * w0GL n F := by rw [one_mul]
    _ = w0GL n F * (transposeGL h * (w0GL n F * w0GL n F * transposeGL g)) * w0GL n F := by
        rw [w0GL_mul_self]
    _ = (w0GL n F * transposeGL h * w0GL n F) * (w0GL n F * transposeGL g * w0GL n F) := by
        simp only [mul_assoc]

@[simp] theorem gelfandTranspose_invol {n : ℕ} {F : Type*} [CommRing F] (g : GL (Fin n) F) :
    gelfandTranspose (gelfandTranspose g) = g := by
  apply Units.ext; ext i j; simp

theorem gelfandTranspose_mem_upperUnitriangularGroup_iff {n : ℕ} {F : Type*} [CommRing F]
    {u : GL (Fin n) F} :
    gelfandTranspose u ∈ upperUnitriangularGroup (Fin n) F ↔
      u ∈ upperUnitriangularGroup (Fin n) F := by
  simp only [UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun ⟨ht, hd⟩ ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨ht, hd⟩ ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩⟩
  · have hij' : OrderDual.toDual (Fin.rev j) < OrderDual.toDual (Fin.rev i) :=
      OrderDual.toDual_lt_toDual.mpr (Fin.rev_lt_rev.mpr (OrderDual.toDual_lt_toDual.mp hij))
    have h := ht hij'
    change (gelfandTranspose u : Matrix (Fin n) (Fin n) F) (Fin.rev j) (Fin.rev i) = 0 at h
    rw [coe_gelfandTranspose_apply, Fin.rev_rev, Fin.rev_rev] at h; exact h
  · have h := hd (Fin.rev i)
    rw [coe_gelfandTranspose_apply, Fin.rev_rev] at h; exact h
  · change (gelfandTranspose u : Matrix (Fin n) (Fin n) F) i j = 0
    rw [coe_gelfandTranspose_apply]
    exact ht (OrderDual.toDual_lt_toDual.mpr
      (Fin.rev_lt_rev.mpr (OrderDual.toDual_lt_toDual.mp hij)))
  · rw [coe_gelfandTranspose_apply]; exact hd (Fin.rev i)

theorem unipotentChar_gelfandTranspose {n : ℕ} {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (u : upperUnitriangularGroup (Fin n) F) :
    unipotentChar n ψ
      ⟨gelfandTranspose (u : GL (Fin n) F),
        gelfandTranspose_mem_upperUnitriangularGroup_iff.mpr u.2⟩ =
      unipotentChar n ψ u := by
  change ψ (unipotentSuperdiagSum n _) = ψ (unipotentSuperdiagSum n u)
  apply congrArg ψ; simp only [unipotentSuperdiagSum_def, coe_gelfandTranspose_apply]
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin (n - 1))) _ _ fun i ↦ ?_
  simp only [Fin.revPerm_apply]
  have hn : 1 ≤ n := by have := i.isLt; omega
  have hi1 : i.1 + 1 < n := by have := i.isLt; omega
  have hr1 : (Fin.revPerm i).1 < n := by have := (Fin.revPerm i).isLt; omega
  have hr2 : (Fin.revPerm i).1 + 1 < n := by
    have hr := Fin.val_rev i
    have hi := i.isLt
    change (Fin.rev i).1 + 1 < n
    rw [hr]; omega
  have h1 : Fin.rev (⟨i.1 + 1, hi1⟩ : Fin n) = ⟨(Fin.revPerm i).1, hr1⟩ := by
    ext; change n - (i.1 + 1 + 1) = (n - 1) - (i.1 + 1); omega
  have h2 : Fin.rev (⟨i.1, by omega⟩ : Fin n) = ⟨(Fin.revPerm i).1 + 1, hr2⟩ := by
    ext; change n - (i.1 + 1) = (n - 1) - (i.1 + 1) + 1; omega
  exact congrArg₂ (fun x y ↦ ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) x y) h1 h2

private lemma fin_rev_cons_val (b : ℕ) (rest : List ℕ) (x : Fin (b :: rest).sum) :
    (Fin.rev x : ℕ) = b + rest.sum - (x.1 + 1) := by
  rw [Fin.val_rev]; exact congrArg (· - (x.1 + 1)) List.sum_cons

private lemma blockAntiDiagPerm_rev :
    ∀ (blocks : List ℕ) (j : Fin blocks.sum),
      Fin.rev (blockAntiDiagPerm blocks (Fin.rev j)) = (blockAntiDiagPerm blocks)⁻¹ j
  | [], j => Fin.elim0 j
  | b :: rest, j => by
    have hj_lt : j.1 < b + rest.sum := by simpa only [List.sum_cons] using j.isLt
    have hrev_val : (Fin.rev j : ℕ) = b + rest.sum - (j.1 + 1) := fin_rev_cons_val b rest j
    by_cases hj : j.1 < b
    · have hle : rest.sum ≤ (Fin.rev j : ℕ) := by omega
      rw [blockAntiDiagPerm_cons_of_le hle, blockAntiDiagPerm_symm_cons_of_lt hj]
      ext
      have hL : (Fin.rev (Fin.castAdd rest.sum ⟨(Fin.rev j : ℕ) - rest.sum, by omega⟩ :
          Fin (b :: rest).sum) : ℕ) = b + rest.sum - ((Fin.rev j : ℕ) - rest.sum + 1) :=
        fin_rev_cons_val b rest _
      have hR : (finCongr (by simp [Nat.add_comm] : rest.sum + b = (b :: rest).sum)
          (Fin.natAdd rest.sum ⟨j.1, hj⟩)).1 = rest.sum + j.1 := rfl
      change (Fin.rev (Fin.castAdd rest.sum ⟨(Fin.rev j : ℕ) - rest.sum, by omega⟩ :
          Fin (b :: rest).sum) : ℕ) =
        (finCongr (by simp [Nat.add_comm] : rest.sum + b = (b :: rest).sum)
          (Fin.natAdd rest.sum ⟨j.1, hj⟩)).1
      rw [hL, hR, hrev_val]; omega
    · have hj_ge : b ≤ j.1 := le_of_not_gt hj
      have hlt : (Fin.rev j : ℕ) < rest.sum := by omega
      rw [blockAntiDiagPerm_cons_of_lt hlt, blockAntiDiagPerm_symm_cons_of_le hj_ge]
      have hsub_lt : j.1 - b < rest.sum := by omega
      have hrev_j : (⟨(Fin.rev j : ℕ), hlt⟩ : Fin rest.sum) =
          Fin.rev ⟨j.1 - b, hsub_lt⟩ := by
        ext; change (Fin.rev j : ℕ) = (Fin.rev ⟨j.1 - b, hsub_lt⟩ : ℕ)
        rw [hrev_val, Fin.val_rev]; dsimp only; omega
      rw [hrev_j]
      have ih := congrArg Fin.val (blockAntiDiagPerm_rev rest ⟨j.1 - b, hsub_lt⟩)
      have hltp := (blockAntiDiagPerm rest (Fin.rev ⟨j.1 - b, hsub_lt⟩)).isLt
      ext
      have hL : (Fin.rev (Fin.natAdd b (blockAntiDiagPerm rest
          (Fin.rev ⟨j.1 - b, hsub_lt⟩)) : Fin (b :: rest).sum) : ℕ) =
          b + rest.sum - (b + (blockAntiDiagPerm rest (Fin.rev ⟨j.1 - b, hsub_lt⟩)).1 + 1) :=
        fin_rev_cons_val b rest _
      have hR : (finCongr (by simp [Nat.add_comm] : rest.sum + b = (b :: rest).sum)
          (Fin.castAdd b ((blockAntiDiagPerm rest)⁻¹ ⟨j.1 - b, hsub_lt⟩))).1 =
          ((blockAntiDiagPerm rest)⁻¹ ⟨j.1 - b, hsub_lt⟩).1 := rfl
      have hrev_rest : (Fin.rev (blockAntiDiagPerm rest (Fin.rev ⟨j.1 - b, hsub_lt⟩)) : ℕ) =
          rest.sum - ((blockAntiDiagPerm rest (Fin.rev ⟨j.1 - b, hsub_lt⟩)).1 + 1) := by
        rw [Fin.val_rev]
      change (Fin.rev (Fin.natAdd b (blockAntiDiagPerm rest
          (Fin.rev ⟨j.1 - b, hsub_lt⟩)) : Fin (b :: rest).sum) : ℕ) =
        (finCongr (by simp [Nat.add_comm] : rest.sum + b = (b :: rest).sum)
          (Fin.castAdd b ((blockAntiDiagPerm rest)⁻¹ ⟨j.1 - b, hsub_lt⟩))).1
      rw [hL, hR, ← ih, hrev_rest]; omega

private lemma blockAntiDiagScalars_rev {R : Type*} [Semiring R] :
    ∀ (blocks : List ℕ) (c : Fin blocks.length → Rˣ) (i : Fin blocks.sum),
      blockAntiDiagScalars R blocks c (Fin.rev ((blockAntiDiagPerm blocks)⁻¹ i)) =
        blockAntiDiagScalars R blocks c i
  | [], _, i => Fin.elim0 i
  | b :: rest, c, i => by
    have hi_lt : i.1 < b + rest.sum := by simpa only [List.sum_cons] using i.isLt
    by_cases hi : i.1 < b
    · rw [blockAntiDiagPerm_symm_cons_of_lt hi]
      have hrev_val : (Fin.rev (finCongr (by simp [Nat.add_comm] :
          rest.sum + b = (b :: rest).sum) (Fin.natAdd rest.sum ⟨i.1, hi⟩)) : ℕ) =
          b + rest.sum - (rest.sum + i.1 + 1) :=
        fin_rev_cons_val b rest _
      have hrev_lt : (Fin.rev (finCongr (by simp [Nat.add_comm] :
          rest.sum + b = (b :: rest).sum) (Fin.natAdd rest.sum ⟨i.1, hi⟩)) : ℕ) < b := by omega
      have e1 : Fin.rev (finCongr (by simp [Nat.add_comm] : rest.sum + b = (b :: rest).sum)
          (Fin.natAdd rest.sum ⟨i.1, hi⟩)) = Fin.castAdd rest.sum ⟨_, hrev_lt⟩ := Fin.ext rfl
      have e2 : i = Fin.castAdd rest.sum ⟨i.1, hi⟩ := Fin.ext rfl
      refine Eq.trans (congrArg (blockAntiDiagScalars R (b :: rest) c) e1) ?_
      refine Eq.trans ?_ (congrArg (blockAntiDiagScalars R (b :: rest) c) e2.symm)
      change Fin.append (fun _ : Fin b ↦ c 0)
          (blockAntiDiagScalars R rest fun j ↦ c j.succ) (Fin.castAdd rest.sum _) =
        Fin.append (fun _ : Fin b ↦ c 0)
          (blockAntiDiagScalars R rest fun j ↦ c j.succ) (Fin.castAdd rest.sum _)
      simp only [Fin.append_left]
    · have hi_ge : b ≤ i.1 := le_of_not_gt hi
      have hsub_lt : i.1 - b < rest.sum := by omega
      rw [blockAntiDiagPerm_symm_cons_of_le hi_ge]
      have hrev_val : (Fin.rev (finCongr (by simp [Nat.add_comm] :
          rest.sum + b = (b :: rest).sum) (Fin.castAdd b
          ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hsub_lt⟩))) : ℕ) =
          b + rest.sum - (((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hsub_lt⟩).1 + 1) :=
        fin_rev_cons_val b rest _
      have hrev_rest : (Fin.rev ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hsub_lt⟩) : ℕ) =
          rest.sum - (((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hsub_lt⟩).1 + 1) := by
        rw [Fin.val_rev]
      have hlt_rest := ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hsub_lt⟩).isLt
      have e1 : Fin.rev (finCongr (by simp [Nat.add_comm] : rest.sum + b = (b :: rest).sum)
          (Fin.castAdd b ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hsub_lt⟩))) =
          Fin.natAdd b (Fin.rev ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hsub_lt⟩)) := by
        ext
        have hlhs : (Fin.rev (finCongr (by simp [Nat.add_comm] : rest.sum + b = (b :: rest).sum)
            (Fin.castAdd b ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hsub_lt⟩))) : ℕ) =
            b + (Fin.rev ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hsub_lt⟩) : ℕ) := by
          rw [hrev_val, hrev_rest]; omega
        change (Fin.rev (finCongr (by simp [Nat.add_comm] : rest.sum + b = (b :: rest).sum)
            (Fin.castAdd b ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hsub_lt⟩))) : ℕ) =
          (Fin.natAdd b (Fin.rev ((blockAntiDiagPerm rest)⁻¹ ⟨i.1 - b, hsub_lt⟩)) : ℕ)
        exact hlhs.trans (Fin.val_natAdd _ _).symm
      have e2 : i = Fin.natAdd b ⟨i.1 - b, hsub_lt⟩ := by
        ext; change i.1 = b + (i.1 - b); exact (Nat.add_sub_of_le hi_ge).symm
      refine Eq.trans (congrArg (blockAntiDiagScalars R (b :: rest) c) e1) ?_
      refine Eq.trans ?_ (congrArg (blockAntiDiagScalars R (b :: rest) c) e2.symm)
      change Fin.append (fun _ : Fin b ↦ c 0)
          (blockAntiDiagScalars R rest fun j ↦ c j.succ) (Fin.natAdd b _) =
        Fin.append (fun _ : Fin b ↦ c 0)
          (blockAntiDiagScalars R rest fun j ↦ c j.succ) (Fin.natAdd b _)
      simp only [Fin.append_right]
      exact blockAntiDiagScalars_rev rest (fun j ↦ c j.succ) _

theorem gelfandTranspose_blockAntiDiagGL {F : Type*} [CommRing F] (blocks : List ℕ)
    (hb : ∀ b ∈ blocks, 0 < b) (c : Fin blocks.length → Fˣ) :
    gelfandTranspose (blockAntiDiagGL blocks hb c) = blockAntiDiagGL blocks hb c := by
  apply Units.ext; ext i j
  rw [coe_gelfandTranspose_apply]
  simp_rw [blockAntiDiagGL_def, Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul,
    coe_permutationGL_apply]
  have hperm : (Fin.rev i = (blockAntiDiagPerm blocks)⁻¹ (Fin.rev j)) ↔
      j = (blockAntiDiagPerm blocks)⁻¹ i := by
    have h1 : Fin.rev i = (blockAntiDiagPerm blocks)⁻¹ (Fin.rev j) ↔
        blockAntiDiagPerm blocks (Fin.rev i) = Fin.rev j := by
      rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm]
    have h2 : j = (blockAntiDiagPerm blocks)⁻¹ i ↔ blockAntiDiagPerm blocks j = i := by
      rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm]
    rw [h1, h2]
    have hbi : ∀ x : Fin blocks.sum,
        blockAntiDiagPerm blocks (Fin.rev x) = Fin.rev ((blockAntiDiagPerm blocks)⁻¹ x) :=
      fun x ↦ by rw [← blockAntiDiagPerm_rev blocks x, Fin.rev_rev]
    rw [hbi i, Fin.rev_inj]
    have hbi' : ((blockAntiDiagPerm blocks)⁻¹ i = j) ↔ (blockAntiDiagPerm blocks j = i) := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, eq_comm]
    exact hbi'
  rw [if_congr hperm rfl rfl]; split_ifs with h
  · simp only [mul_one, h]
    have hinv : ((blockAntiDiagPerm blocks)⁻¹ i).rev = Fin.rev ((blockAntiDiagPerm blocks)⁻¹ i) :=
      rfl
    rw [hinv]; exact congrArg Units.val (blockAntiDiagScalars_rev blocks c i)
  · simp

theorem gelfandTranspose_reindexGL_blockAntiDiagGL {n : ℕ} {F : Type*} [CommRing F]
    (blocks : List ℕ) (hb : ∀ b ∈ blocks, 0 < b) (hsum : blocks.sum = n)
    (c : Fin blocks.length → Fˣ) :
    gelfandTranspose ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c)) =
      (finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c) := by
  apply Units.ext; ext i j
  have hrev : ∀ x : Fin n, (finCongr hsum).symm (Fin.rev x) = Fin.rev ((finCongr hsum).symm x) :=
    fun x ↦ Fin.ext (by simp [Fin.val_rev, hsum])
  have hl : (gelfandTranspose ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c)) :
      Matrix (Fin n) (Fin n) F) i j =
      (gelfandTranspose (blockAntiDiagGL blocks hb c) :
        Matrix (Fin blocks.sum) (Fin blocks.sum) F)
        ((finCongr hsum).symm i) ((finCongr hsum).symm j) := by
    rw [coe_gelfandTranspose_apply, Equiv.coe_reindexGL, Matrix.submatrix_apply, hrev, hrev,
      ← coe_gelfandTranspose_apply]
  have hr : (((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c) : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) i j =
      ((blockAntiDiagGL blocks hb c : GL (Fin blocks.sum) F) :
        Matrix (Fin blocks.sum) (Fin blocks.sum) F)
        ((finCongr hsum).symm i) ((finCongr hsum).symm j) := by
    rw [Equiv.coe_reindexGL, Matrix.submatrix_apply]
  rw [hl, gelfandTranspose_blockAntiDiagGL, hr]

private noncomputable def gelfandHeckeAntiAutFun (n : ℕ) {F : Type*} [Field F]
    (ψ : AddChar F ℂ) (f : UnipotentHecke n ψ) : UnipotentHecke n ψ :=
  ⟨fun g ↦ f (gelfandTranspose g), fun u₁ u₂ g ↦ by
    dsimp only; rw [gelfandTranspose_mul, gelfandTranspose_mul]
    let v₁ : upperUnitriangularGroup (Fin n) F :=
      ⟨gelfandTranspose (u₂ : GL (Fin n) F),
        gelfandTranspose_mem_upperUnitriangularGroup_iff.mpr u₂.2⟩
    let v₂ : upperUnitriangularGroup (Fin n) F :=
      ⟨gelfandTranspose (u₁ : GL (Fin n) F),
        gelfandTranspose_mem_upperUnitriangularGroup_iff.mpr u₁.2⟩
    have h := f.biEquiv v₁ v₂ (gelfandTranspose g)
    have hcoe : (v₁ : GL (Fin n) F) * gelfandTranspose g * (v₂ : GL (Fin n) F) =
        gelfandTranspose (u₂ : GL (Fin n) F) *
          (gelfandTranspose g * gelfandTranspose (u₁ : GL (Fin n) F)) := by
      simp only [v₁, v₂, mul_assoc]
    rw [hcoe] at h
    rw [h, unipotentChar_gelfandTranspose, unipotentChar_gelfandTranspose]; ring⟩

/-- Gelfand's anti-automorphism $f^\tau(g) = f(g^\tau)$ on `UnipotentHecke n ψ`. -/
noncomputable def gelfandHeckeAntiAut (n : ℕ) {F : Type*} [Field F] [Finite F]
    (ψ : AddChar F ℂ) : UnipotentHecke n ψ →ₐ[ℂ] (UnipotentHecke n ψ)ᵐᵒᵖ where
  toFun f := MulOpposite.op (gelfandHeckeAntiAutFun n ψ f)
  map_one' := by
    apply MulOpposite.unop_injective; ext g
    change (1 : UnipotentHecke n ψ) (gelfandTranspose g) = (1 : UnipotentHecke n ψ) g
    by_cases hg : g ∈ upperUnitriangularGroup (Fin n) F
    · have hgt := gelfandTranspose_mem_upperUnitriangularGroup_iff.mpr hg
      rw [UnipotentHecke.one_apply_of_mem hgt, UnipotentHecke.one_apply_of_mem hg,
        unipotentChar_gelfandTranspose ψ ⟨g, hg⟩]
    · have hgt := mt gelfandTranspose_mem_upperUnitriangularGroup_iff.mp hg
      rw [UnipotentHecke.one_apply_of_notMem hgt, UnipotentHecke.one_apply_of_notMem hg]
  map_mul' f₁ f₂ := by
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    apply MulOpposite.unop_injective; ext g
    change (gelfandHeckeAntiAutFun n ψ (f₁ * f₂)) g =
      (gelfandHeckeAntiAutFun n ψ f₂ * gelfandHeckeAntiAutFun n ψ f₁) g
    change (f₁ * f₂) (gelfandTranspose g) =
      ∑ x : GL (Fin n) F, f₂ (gelfandTranspose x) * f₁ (gelfandTranspose (x⁻¹ * g))
    have hm := UnipotentHecke.mul_apply f₁ f₂ (gelfandTranspose g)
    dsimp only at hm; rw [hm]
    let e : GL (Fin n) F ≃ GL (Fin n) F :=
      { toFun := fun x ↦ g * (gelfandTranspose x)⁻¹
        invFun := fun y ↦ gelfandTranspose (y⁻¹ * g)
        left_inv := fun x ↦ by simp [mul_inv_rev]
        right_inv := fun y ↦ by simp [mul_inv_rev] }
    refine Fintype.sum_equiv e _
      (fun y ↦ f₂ (gelfandTranspose y) * f₁ (gelfandTranspose (y⁻¹ * g))) fun x ↦ ?_
    change f₁ x * f₂ (x⁻¹ * gelfandTranspose g) =
      f₂ (gelfandTranspose (g * (gelfandTranspose x)⁻¹)) *
        f₁ (gelfandTranspose ((g * (gelfandTranspose x)⁻¹)⁻¹ * g))
    have hinv : gelfandTranspose (gelfandTranspose x)⁻¹ = x⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      calc gelfandTranspose (gelfandTranspose x)⁻¹ * x
          = gelfandTranspose (gelfandTranspose x)⁻¹ * gelfandTranspose (gelfandTranspose x) := by
            rw [gelfandTranspose_invol]
        _ = gelfandTranspose (gelfandTranspose x * (gelfandTranspose x)⁻¹) :=
            (gelfandTranspose_mul _ _).symm
        _ = 1 := by rw [mul_inv_cancel, gelfandTranspose_one]
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, gelfandTranspose_invol,
      mul_comm (f₁ x), gelfandTranspose_mul, hinv]
  map_zero' := by apply MulOpposite.unop_injective; ext g; rfl
  map_add' f₁ f₂ := by apply MulOpposite.unop_injective; ext g; rfl
  commutes' r := by
    apply MulOpposite.unop_injective; ext g
    change r * (1 : UnipotentHecke n ψ) (gelfandTranspose g) = r * (1 : UnipotentHecke n ψ) g
    by_cases hg : g ∈ upperUnitriangularGroup (Fin n) F
    · have hgt := gelfandTranspose_mem_upperUnitriangularGroup_iff.mpr hg
      rw [UnipotentHecke.one_apply_of_mem hgt, UnipotentHecke.one_apply_of_mem hg,
        unipotentChar_gelfandTranspose ψ ⟨g, hg⟩]
    · have hgt := mt gelfandTranspose_mem_upperUnitriangularGroup_iff.mp hg
      rw [UnipotentHecke.one_apply_of_notMem hgt, UnipotentHecke.one_apply_of_notMem hg]

@[simp] theorem gelfandHeckeAntiAut_eq_self (n : ℕ) {F : Type*} [Field F] [Finite F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (f : UnipotentHecke n ψ) :
    (gelfandHeckeAntiAut n ψ f).unop = f := by
  ext g; change f (gelfandTranspose g) = f g
  by_cases hg : f g = 0
  · by_cases hgT : f (gelfandTranspose g) = 0
    · rw [hg, hgT]
    · obtain ⟨blocks, hb, hsum, c, hmem⟩ := support_of_mem_unipotentHecke n ψ hψ f hgT
      obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
      have hfix := gelfandTranspose_reindexGL_blockAntiDiagGL blocks hb hsum c
      have hg_eq : g = gelfandTranspose ((u₁ : GL (Fin n) F) *
          (finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c) * (u₂ : GL (Fin n) F)) := by
        rw [← heq, gelfandTranspose_invol]
      rw [heq] at hgT
      let v₁ : upperUnitriangularGroup (Fin n) F := ⟨gelfandTranspose u₂,
        gelfandTranspose_mem_upperUnitriangularGroup_iff.mpr hu₂⟩
      let v₂ : upperUnitriangularGroup (Fin n) F := ⟨gelfandTranspose u₁,
        gelfandTranspose_mem_upperUnitriangularGroup_iff.mpr hu₁⟩
      have hbi := f.biEquiv v₁ v₂ ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c))
      have hg_eq' : g = (v₁ : GL (Fin n) F) *
          (finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c) *
          (v₂ : GL (Fin n) F) := by
        rw [hg_eq, gelfandTranspose_mul, gelfandTranspose_mul, hfix]
        change _ = gelfandTranspose u₂ *
          ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c)) * gelfandTranspose u₁
        simp only [mul_assoc]
      rw [hg_eq'] at hg
      have hbi' : f ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c)) = 0 := by
        have hzero : unipotentChar n ψ v₁ *
            f ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c)) *
            unipotentChar n ψ v₂ = 0 := hbi.symm.trans hg
        exact ((mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right
          (unipotentChar_ne_zero n ψ v₂))).resolve_left (unipotentChar_ne_zero n ψ v₁))
      have h1 := f.biEquiv ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
        ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c))
      rw [hbi', mul_zero, zero_mul] at h1
      exact absurd h1 hgT
  · obtain ⟨blocks, hb, hsum, c, hmem⟩ := support_of_mem_unipotentHecke n ψ hψ f hg
    obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    have hfix := gelfandTranspose_reindexGL_blockAntiDiagGL blocks hb hsum c
    let v₁ : upperUnitriangularGroup (Fin n) F := ⟨gelfandTranspose u₂,
      gelfandTranspose_mem_upperUnitriangularGroup_iff.mpr hu₂⟩
    let v₂ : upperUnitriangularGroup (Fin n) F := ⟨gelfandTranspose u₁,
      gelfandTranspose_mem_upperUnitriangularGroup_iff.mpr hu₁⟩
    rw [heq, gelfandTranspose_mul, gelfandTranspose_mul, hfix, ← mul_assoc]
    have h1 := f.biEquiv ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
      ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c))
    have h2 := f.biEquiv v₁ v₂ ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c))
    have hcoe : (v₁ : GL (Fin n) F) *
        ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c)) * (v₂ : GL (Fin n) F) =
        gelfandTranspose (u₂ : GL (Fin n) F) *
          ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c)) *
          gelfandTranspose (u₁ : GL (Fin n) F) := rfl
    rw [hcoe, unipotentChar_gelfandTranspose ψ ⟨u₂, hu₂⟩,
      unipotentChar_gelfandTranspose ψ ⟨u₁, hu₁⟩] at h2
    rw [h2, h1]; ring

/-- **Commutativity of `UnipotentHecke n ψ`**: when `ψ ≠ 1`,
`UnipotentHecke n ψ` is commutative under convolution. -/
theorem unipotentHecke_mul_comm (n : ℕ) {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ)
    (hψ : ψ ≠ 1) (f₁ f₂ : UnipotentHecke n ψ) : f₁ * f₂ = f₂ * f₁ := by
  have h := congrArg MulOpposite.unop (map_mul (gelfandHeckeAntiAut n ψ) f₁ f₂)
  rw [MulOpposite.unop_mul] at h
  change (gelfandHeckeAntiAut n ψ (f₁ * f₂)).unop =
    (gelfandHeckeAntiAut n ψ f₂).unop * (gelfandHeckeAntiAut n ψ f₁).unop at h
  rw [gelfandHeckeAntiAut_eq_self n ψ hψ, gelfandHeckeAntiAut_eq_self n ψ hψ,
    gelfandHeckeAntiAut_eq_self n ψ hψ] at h
  exact h

theorem heckeCorner_mul_comm (n : ℕ) {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ)
    (hψ : ψ ≠ 1) (a b : HeckeCorner n ψ) : a * b = b * a :=
  MulOpposite.op_injective <| (heckeCornerOpAlgEquivUnipotentHecke n ψ).injective <| by
    rw [MulOpposite.op_mul, MulOpposite.op_mul, map_mul, map_mul,
      unipotentHecke_mul_comm n ψ hψ]

/-- When `ψ ≠ 1`, the corner algebra `HeckeCorner n ψ` is directly `ℂ`-algebra isomorphic to
`UnipotentHecke n ψ` (`a ↦ (g ↦ a.1.coeff g⁻¹)`). -/
noncomputable def heckeCornerAlgEquivUnipotentHecke (n : ℕ) {F : Type*} [Field F] [Finite F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) : HeckeCorner n ψ ≃ₐ[ℂ] UnipotentHecke n ψ :=
  (AlgEquiv.ofLinearEquiv
    { toFun := MulOpposite.op
      invFun := MulOpposite.unop
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } rfl fun a b ↦ by
    change MulOpposite.op (a * b) = MulOpposite.op a * MulOpposite.op b
    rw [← MulOpposite.op_mul, heckeCorner_mul_comm n ψ hψ]).trans
    (heckeCornerOpAlgEquivUnipotentHecke n ψ)

@[simp] theorem heckeCornerAlgEquivUnipotentHecke_apply (n : ℕ) {F : Type*} [Field F] [Finite F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : HeckeCorner n ψ) (g : GL (Fin n) F) :
    heckeCornerAlgEquivUnipotentHecke n ψ hψ a g = a.1.coeff g⁻¹ := by
  change (heckeCornerOpAlgEquivUnipotentHecke n ψ (MulOpposite.op a)) g = _
  rw [heckeCornerOpAlgEquivUnipotentHecke_apply]; rfl

theorem heckeCornerAlgEquivUnipotentHecke_heckeCornerBasisGen_of_supported (n : ℕ)
    {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {g : GL (Fin n) F}
    (hg : IsUnipotentHeckeSupported n ψ g) :
    heckeCornerAlgEquivUnipotentHecke n ψ hψ (heckeCornerBasisGen n ψ g) =
      (Nat.card (upperUnitriangularGroup (Fin n) F) * doubleCosetIndex g : ℂ)⁻¹ •
        doubleCosetIndicator n ψ g⁻¹ ((isUnipotentHeckeSupported_inv_iff n ψ g).mpr hg) := by
  rw [doubleCosetIndicator_def, smul_smul, doubleCosetIndex_inv n g,
    inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos (α :=
      upperUnitriangularGroup (Fin n) F)).ne') (by
        rw [doubleCosetIndex_def]; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne')),
    one_smul]
  ext x; simp only [heckeCornerAlgEquivUnipotentHecke_apply,
    heckeCornerOpAlgEquivUnipotentHecke_apply, MulOpposite.unop_op, inv_inv]

theorem heckeCornerAlgEquivUnipotentHecke_heckeCornerBasisGen_of_not_supported (n : ℕ)
    {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {g : GL (Fin n) F}
    (hg : ¬ IsUnipotentHeckeSupported n ψ g) :
    heckeCornerAlgEquivUnipotentHecke n ψ hψ (heckeCornerBasisGen n ψ g) = 0 := by
  ext x; rw [heckeCornerAlgEquivUnipotentHecke_apply, heckeCornerBasisGen_val,
    ePsi_mul_single_mul_ePsi_eq_zero_of_not_supported n ψ hg, MonoidAlgebra.coeff_zero]; rfl

theorem heckeCornerAlgEquivUnipotentHecke_heckeCornerBasisGen (n : ℕ) {F : Type*} [Field F]
    [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (g : GL (Fin n) F)
    [Decidable (IsUnipotentHeckeSupported n ψ g)] :
    heckeCornerAlgEquivUnipotentHecke n ψ hψ (heckeCornerBasisGen n ψ g) =
      if hg : IsUnipotentHeckeSupported n ψ g then
        (Nat.card (upperUnitriangularGroup (Fin n) F) * doubleCosetIndex g : ℂ)⁻¹ •
          doubleCosetIndicator n ψ g⁻¹ ((isUnipotentHeckeSupported_inv_iff n ψ g).mpr hg)
      else 0 := by
  split_ifs with hg
  · exact heckeCornerAlgEquivUnipotentHecke_heckeCornerBasisGen_of_supported n ψ hψ hg
  · exact heckeCornerAlgEquivUnipotentHecke_heckeCornerBasisGen_of_not_supported n ψ hψ hg

/-- A finite-dimensional representation over an algebraically closed field of characteristic
coprime to `|G|` with commutative categorical endomorphism ring is multiplicity-free. -/
theorem isMultiplicityFree_of_comm_end {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Finite G] [NeZero (Nat.card G : k)] (A : FDRep k G)
    (hcomm : ∀ x y : CategoryTheory.End A, x * y = y * x) :
    FDRep.IsMultiplicityFree A := by
  have hcommI : ∀ S T : Representation.IntertwiningMap A.ρ A.ρ, S.comp T = T.comp S := fun S T ↦
    (FDRep.endIntertwiningAlgEquiv A).symm.injective (by
      have h1 := hcomm ((FDRep.endIntertwiningAlgEquiv A).symm T)
        ((FDRep.endIntertwiningAlgEquiv A).symm S)
      have h2 : (FDRep.endIntertwiningAlgEquiv A).symm (S.comp T) =
          (FDRep.endIntertwiningAlgEquiv A).symm (T.comp S) := by
        change (FDRep.endIntertwiningAlgEquiv A).symm (S * T) =
          (FDRep.endIntertwiningAlgEquiv A).symm (T * S)
        rw [map_mul, map_mul]; exact h1.symm
      exact h2)
  intro V hV_simple
  let eVA : (V ⟶ A) ≃ₗ[k] Representation.IntertwiningMap V.ρ A.ρ :=
    (FDRep.forget₂HomLinearEquiv V A).symm.trans (Rep.homLinearEquiv _ _)
  rw [eVA.finrank_eq, finrank_le_one_iff]
  by_cases hzero : ∀ f : Representation.IntertwiningMap V.ρ A.ρ, f = 0
  · exact ⟨0, fun w ↦ ⟨0, by rw [hzero w, smul_zero]⟩⟩
  push Not at hzero; obtain ⟨f₁, hf₁⟩ := hzero
  have hV_irr := FDRep.isIrreducible_of_simple V
  have hf₁_inj : Function.Injective f₁ := by
    change Function.Injective f₁.toLinearMap; rw [← LinearMap.ker_eq_bot]
    let K : Subrepresentation V.ρ := ⟨LinearMap.ker f₁.toLinearMap, fun g v hv ↦ by
      simp only [LinearMap.mem_ker, Representation.IntertwiningMap.coe_toLinearMap] at hv ⊢
      rw [f₁.isIntertwining, hv, map_zero]⟩
    rcases hV_irr.eq_bot_or_eq_top K with hbot | htop
    · exact congrArg Subrepresentation.toSubmodule hbot
    · exfalso; apply hf₁; ext v
      have hv : v ∈ K.toSubmodule := by rw [htop, Subrepresentation.toSubmodule_top]; trivial
      exact hv
  obtain ⟨p₁, hp₁⟩ := Representation.IntertwiningMap.exists_leftInverse_of_injective f₁ hf₁_inj
  refine ⟨f₁, fun f₂ ↦ ?_⟩
  obtain ⟨c, hc⟩ := hV_irr.exists_forall_apply_eq_smul (p₁.comp f₂).toLinearMap fun g v ↦ by
    change (p₁.comp f₂) (V.ρ g v) = V.ρ g ((p₁.comp f₂) v)
    rw [Representation.IntertwiningMap.isIntertwining]
  refine ⟨c, ?_⟩
  let g := f₂ - c • f₁
  have hpg : p₁.comp g = 0 := by
    ext v; change p₁ (f₂ v - c • f₁ v) = 0; rw [map_sub, map_smul]
    have hp1 : p₁ (f₁ v) = v := congrArg (fun T : Representation.IntertwiningMap V.ρ V.ρ ↦ T v) hp₁
    rw [hp1]; exact sub_eq_zero.mpr (hc v)
  have hcomm_fg : (f₁.comp p₁).comp (g.comp p₁) = (g.comp p₁).comp (f₁.comp p₁) :=
    hcommI (f₁.comp p₁) (g.comp p₁)
  have hg_zero : g = 0 := by
    ext v
    have hval := congrArg (fun T : Representation.IntertwiningMap A.ρ A.ρ ↦ T (f₁ v)) hcomm_fg
    simp only [Representation.IntertwiningMap.comp_apply] at hval
    have hp1 : p₁ (f₁ v) = v := congrArg (fun T : Representation.IntertwiningMap V.ρ V.ρ ↦ T v) hp₁
    have hpg0 : p₁ (g v) = 0 :=
      congrArg (fun T : Representation.IntertwiningMap V.ρ V.ρ ↦ T v) hpg
    rw [hp1, hpg0, map_zero, hp1] at hval; exact hval.symm
  exact (sub_eq_zero.mp hg_zero).symm

/-- **Steinberg's Multiplicity-Free Theorem**: for any nontrivial additive character `ψ ≠ 1` on a
finite field `F`, the Gelfand–Graev representation `gelfandGraevFDRep n ψ` is
multiplicity-free. -/
theorem isMultiplicityFree_gelfandGraevFDRep (n : ℕ) {F : Type*} [Field F] [Finite F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    FDRep.IsMultiplicityFree (gelfandGraevFDRep n ψ) := by
  have : NeZero (Nat.card (GL (Fin n) F) : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  refine isMultiplicityFree_of_comm_end (gelfandGraevFDRep n ψ) fun x y ↦ ?_
  have h := unipotentHecke_mul_comm n ψ hψ
    ((unipotentHeckeAlgEquivEnd n ψ).symm x) ((unipotentHeckeAlgEquivEnd n ψ).symm y)
  simpa only [← map_mul, AlgEquiv.apply_symm_apply] using
    congrArg (unipotentHeckeAlgEquivEnd n ψ) h

end GelfandAntiAutSteinberg

end Papers.arxiv_2209_03389
