module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Göloğlu, Lukas Kölsch, "Counting the
   number of non-isotopic Taniguchi semifields", arXiv:2207.13497,
   https://arxiv.org/abs/2207.13497. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2207_13497.Defs

import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Group-Theoretic Machinery for Autotopism Groups of Taniguchi Pre-Semifields

Formalization of Section 3 (`\label{sec:group}`, Lemmas `\label{lem:conj_groups}`, and
`\label{lem:yoshiara}`) of Faruk Göloğlu and Lukas Kölsch, *Counting the
number of non-isotopic Taniguchi semifields* (`arXiv:2207.13497`):

1. **Conjugation of autotopism groups (`Lemma lem:conj_groups`)**: `conjAutotopism` and
   `autotopism_conj_eq_of_isotopy` show that an isotopism `ι` from `P₁` to `P₂` induces a group
   isomorphism `Aut(P₂) ≃* Aut(P₁)`.
2. **$2 \times 2$ subfunction decomposition and diagonal subgroups (`Lemma lem_first`)**: we
   decompose `ZMod p`-linear maps on `F × F` into four subfunctions `(L₁, L₂, L₃, L₄)`,
   construct the cyclic autotopism subgroup $Z^{(q)} \le \mathrm{Aut}(\mathbb{P})$ of order
   $p^m - 1$, its Sylow $p'$-subgroup $Z_R^{(q)}$ for a Zsigmondy prime $p'$ of $(p, m)$, the
   centralizer $C_{q,\alpha,a,b} = C_{\mathrm{Aut}(\mathbb{P})}(Z_R^{(q)})$, and the diagonal
   subgroups $S, S_R \le \mathrm{GL}(F \times F)$.
3. **Normalizer and centralizer of $S_R$ and $S$ (`Lemma lem:yoshiara`)**: using Dedekind
   linear independence of Frobenius powers on $F^\times$, we expand every `ZMod p`-linear
   endomorphism of $F$ uniquely as a linearized polynomial and characterize
   $N_{\mathrm{GL}}(S_R) = N_{\mathrm{GL}}(S)$ and $C_{\mathrm{GL}}(S_R) = C_{\mathrm{GL}}(S)$.

## Main declarations

- `conjAutotopism`, `autotopism_conj_eq_of_isotopy`: conjugation isomorphism
  `Autotopism R P₂ ≃* Autotopism R P₁` along an isotopism (`Lemma lem:conj_groups`).
- `subfn11`, `subfn12`, `subfn21`, `subfn22`, `blockLinearMap`: $2 \times 2$ block decomposition
  of `ZMod p`-linear maps on `F × F`.
- `gammaAutotopism`, `gammaHom`, `ZSubgroup`, `sylowUnits`, `ZRSubgroup`, `SSubgroup`,
  `SRSubgroup`, `centralizerZR`: the subgroups $Z^{(q)}$, $Z_R^{(q)}$, $S$, $S_R$, and
  $C_{q,\alpha,a,b}$ (`Lemma lem_first` and Section 3 notation).
- `normalizer_SRSubgroup_eq_normalizer_SSubgroup`, `mem_normalizer_SRSubgroup_iff`,
  `centralizer_SRSubgroup_eq_centralizer_SSubgroup`, `mem_centralizer_SRSubgroup_iff`: exact
  normalizer and centralizer of $S_R$ and $S$ (`Lemma lem:yoshiara`).

## Source correspondence

- `taniguchi_sf_final_faruk.tex`:
  - Lemma `\label{lem:conj_groups}`: `conjAutotopism`, `autotopism_conj_eq_of_isotopy`.
  - Section 3 notation & Lemma `\label{lem_first}`: `gammaAutotopism`, `gammaHom`, `ZSubgroup`,
    `sylowUnits`, `ZRSubgroup`, `SSubgroup`, `SRSubgroup`, `centralizerZR`.
  - Lemma `\label{lem:yoshiara}`: `mem_normalizer_SRSubgroup_iff`,
    `normalizer_SRSubgroup_eq_normalizer_SSubgroup`, `mem_centralizer_SRSubgroup_iff`,
    `centralizer_SRSubgroup_eq_centralizer_SSubgroup`.

## Formalization notes

- In Lemma `\label{lem:yoshiara}` (`taniguchi_sf_final_faruk.tex`, lines 267–274), the matrix
  entries $c_1, c_2, c_3, c_4$ are written in $\mathbb{F}_{p^m}^*$ rather than $\mathbb{F}_{p^m}$;
  diagonal elements such as the identity require $c_2 = c_3 = 0 \in \mathbb{F}_{p^m}$, and the
  authors immediately apply the lemma with zero off-diagonal subfunctions in Theorem
  `\label{thm:equivalence}` and Proposition `\label{prop:firststep}`. Formalized with
  $c_1, c_2, c_3, c_4 \in F$.
-/

@[expose] public section

namespace Papers.arxiv_2207_13497

/-! ### 1. Conjugation of Autotopism Groups (`Lemma lem:conj_groups`) -/

section ConjGroups

variable {R P₁ P₂ : Type*} [Semiring R] [AddCommMonoid P₁] [AddCommMonoid P₂]
  [Mul P₁] [Mul P₂] [Module R P₁] [Module R P₂]

/-- Conjugation isomorphism `Autotopism R P₂ ≃* Autotopism R P₁` induced by an Albert isotopy
`ι : NonAssocRing.Isotopy R P₁ P₂`, sending `γ ↦ ι.trans (γ.trans ι.symm)`. -/
def conjAutotopism (ι : NonAssocRing.Isotopy R P₁ P₂) :
    Autotopism R P₂ ≃* Autotopism R P₁ where
  toFun γ := ι.trans (γ.trans ι.symm)
  invFun δ := ι.symm.trans (δ.trans ι)
  left_inv γ := NonAssocRing.Isotopy.ext
    (LinearEquiv.ext fun x ↦ by simp)
    (LinearEquiv.ext fun x ↦ by simp)
    (LinearEquiv.ext fun x ↦ by simp)
  right_inv δ := NonAssocRing.Isotopy.ext
    (LinearEquiv.ext fun x ↦ by simp)
    (LinearEquiv.ext fun x ↦ by simp)
    (LinearEquiv.ext fun x ↦ by simp)
  map_mul' γ₁ γ₂ := NonAssocRing.Isotopy.ext
    (LinearEquiv.ext fun x ↦ by simp)
    (LinearEquiv.ext fun x ↦ by simp)
    (LinearEquiv.ext fun x ↦ by simp)

@[simp, grind =] theorem conjAutotopism_apply_out (ι : NonAssocRing.Isotopy R P₁ P₂)
    (γ : Autotopism R P₂) (x : P₁) :
    (conjAutotopism ι γ).out x = ι.out.symm (γ.out (ι.out x)) := rfl

@[simp, grind =] theorem conjAutotopism_apply_left (ι : NonAssocRing.Isotopy R P₁ P₂)
    (γ : Autotopism R P₂) (x : P₁) :
    (conjAutotopism ι γ).left x = ι.left.symm (γ.left (ι.left x)) := rfl

@[simp, grind =] theorem conjAutotopism_apply_right (ι : NonAssocRing.Isotopy R P₁ P₂)
    (γ : Autotopism R P₂) (x : P₁) :
    (conjAutotopism ι γ).right x = ι.right.symm (γ.right (ι.right x)) := rfl

/-- `Lemma lem:conj_groups`: conjugating the full autotopism group of `P₂` by an Albert isotopy
`ι : NonAssocRing.Isotopy R P₁ P₂` yields the full autotopism group of `P₁`. -/
theorem autotopism_conj_eq_of_isotopy (ι : NonAssocRing.Isotopy R P₁ P₂) :
    Subgroup.map (conjAutotopism ι).toMonoidHom ⊤ = ⊤ :=
  Subgroup.map_top_of_surjective _ (conjAutotopism ι).surjective

end ConjGroups

/-! ### 2. $2 \times 2$ Block Subfunctions and Diagonal Subgroups (`Lemma lem_first`) -/

section SubfunctionsAndDiag

variable {p : ℕ} [Fact (Nat.Prime p)] {F : Type*} [Field F] [Algebra (ZMod p) F]

/-- Top-left subfunction `L₁(x) = (L(x, 0)).1` of a `ZMod p`-linear endomorphism of `F × F`. -/
def subfn11 (L : (F × F) →ₗ[ZMod p] (F × F)) : F →ₗ[ZMod p] F where
  toFun x := (L (x, 0)).1
  map_add' x₁ x₂ := by
    have h : (x₁ + x₂, (0 : F)) = (x₁, 0) + (x₂, 0) := by simp
    rw [h, map_add, Prod.fst_add]
  map_smul' c x := by
    have h : (c • x, (0 : F)) = c • (x, 0) := by simp
    rw [h, map_smul, Prod.smul_fst, RingHom.id_apply]

/-- Top-right subfunction `L₂(y) = (L(0, y)).1` of a `ZMod p`-linear endomorphism of `F × F`. -/
def subfn12 (L : (F × F) →ₗ[ZMod p] (F × F)) : F →ₗ[ZMod p] F where
  toFun y := (L (0, y)).1
  map_add' y₁ y₂ := by
    have h : ((0 : F), y₁ + y₂) = (0, y₁) + (0, y₂) := by simp
    rw [h, map_add, Prod.fst_add]
  map_smul' c y := by
    have h : ((0 : F), c • y) = c • (0, y) := by simp
    rw [h, map_smul, Prod.smul_fst, RingHom.id_apply]

/-- Bottom-left subfunction `L₃(x) = (L(x, 0)).2` of a `ZMod p`-linear endomorphism of `F × F`. -/
def subfn21 (L : (F × F) →ₗ[ZMod p] (F × F)) : F →ₗ[ZMod p] F where
  toFun x := (L (x, 0)).2
  map_add' x₁ x₂ := by
    have h : (x₁ + x₂, (0 : F)) = (x₁, 0) + (x₂, 0) := by simp
    rw [h, map_add, Prod.snd_add]
  map_smul' c x := by
    have h : (c • x, (0 : F)) = c • (x, 0) := by simp
    rw [h, map_smul, Prod.smul_snd, RingHom.id_apply]

/-- Bottom-right subfunction `L₄(y) = (L(0, y)).2` of a `ZMod p`-linear endomorphism of `F × F`. -/
def subfn22 (L : (F × F) →ₗ[ZMod p] (F × F)) : F →ₗ[ZMod p] F where
  toFun y := (L (0, y)).2
  map_add' y₁ y₂ := by
    have h : ((0 : F), y₁ + y₂) = (0, y₁) + (0, y₂) := by simp
    rw [h, map_add, Prod.snd_add]
  map_smul' c y := by
    have h : ((0 : F), c • y) = c • (0, y) := by simp
    rw [h, map_smul, Prod.smul_snd, RingHom.id_apply]

@[simp, grind =] theorem subfn11_apply (L : (F × F) →ₗ[ZMod p] (F × F)) (x : F) :
    subfn11 L x = (L (x, 0)).1 := rfl
@[simp, grind =] theorem subfn12_apply (L : (F × F) →ₗ[ZMod p] (F × F)) (y : F) :
    subfn12 L y = (L (0, y)).1 := rfl
@[simp, grind =] theorem subfn21_apply (L : (F × F) →ₗ[ZMod p] (F × F)) (x : F) :
    subfn21 L x = (L (x, 0)).2 := rfl
@[simp, grind =] theorem subfn22_apply (L : (F × F) →ₗ[ZMod p] (F × F)) (y : F) :
    subfn22 L y = (L (0, y)).2 := rfl

/-- Evaluation of `L : (F × F) →ₗ[ZMod p] (F × F)` in terms of its four subfunctions. -/
theorem linearMap_prod_apply (L : (F × F) →ₗ[ZMod p] (F × F)) (x y : F) :
    L (x, y) = (subfn11 L x + subfn12 L y, subfn21 L x + subfn22 L y) := by
  have h : (x, y) = (x, 0) + (0, y) := by simp
  rw [h, map_add]
  ext <;> simp

/-- Assemble four `ZMod p`-linear subfunctions `(f₁₁, f₁₂, f₂₁, f₂₂)` into a $2 \times 2$ block
`ZMod p`-linear endomorphism of `F × F`. -/
def blockLinearMap (f₁₁ f₁₂ f₂₁ f₂₂ : F →ₗ[ZMod p] F) : (F × F) →ₗ[ZMod p] (F × F) where
  toFun z := (f₁₁ z.1 + f₁₂ z.2, f₂₁ z.1 + f₂₂ z.2)
  map_add' z₁ z₂ := by ext <;> simp [add_add_add_comm]
  map_smul' c z := by ext <;> simp [smul_add]

@[simp, grind =] theorem blockLinearMap_apply (f₁₁ f₁₂ f₂₁ f₂₂ : F →ₗ[ZMod p] F) (x y : F) :
    blockLinearMap f₁₁ f₁₂ f₂₁ f₂₂ (x, y) = (f₁₁ x + f₁₂ y, f₂₁ x + f₂₂ y) := rfl

@[simp, grind =] theorem subfn11_blockLinearMap (f₁₁ f₁₂ f₂₁ f₂₂ : F →ₗ[ZMod p] F) :
    subfn11 (blockLinearMap f₁₁ f₁₂ f₂₁ f₂₂) = f₁₁ := by ext x; simp
@[simp, grind =] theorem subfn12_blockLinearMap (f₁₁ f₁₂ f₂₁ f₂₂ : F →ₗ[ZMod p] F) :
    subfn12 (blockLinearMap f₁₁ f₁₂ f₂₁ f₂₂) = f₁₂ := by ext y; simp
@[simp, grind =] theorem subfn21_blockLinearMap (f₁₁ f₁₂ f₂₁ f₂₂ : F →ₗ[ZMod p] F) :
    subfn21 (blockLinearMap f₁₁ f₁₂ f₂₁ f₂₂) = f₂₁ := by ext x; simp
@[simp, grind =] theorem subfn22_blockLinearMap (f₁₁ f₁₂ f₂₁ f₂₂ : F →ₗ[ZMod p] F) :
    subfn22 (blockLinearMap f₁₁ f₁₂ f₂₁ f₂₂) = f₂₂ := by ext y; simp

/-- Every `ZMod p`-linear endomorphism of `F × F` equals the `blockLinearMap` of its four
subfunctions. -/
theorem blockLinearMap_subfn (L : (F × F) →ₗ[ZMod p] (F × F)) :
    blockLinearMap (subfn11 L) (subfn12 L) (subfn21 L) (subfn22 L) = L :=
  LinearMap.ext fun ⟨x, y⟩ ↦ by
    rw [linearMap_prod_apply L x y]
    simp

end SubfunctionsAndDiag

section DiagonalSubgroups

/-- `ZMod p`-linear multiplication map `m_c(x) = c * x` on `F`. -/
def mulByLinearMap (p : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F]
    (c : F) : F →ₗ[ZMod p] F where
  toFun x := c * x
  map_add' x y := mul_add c x y
  map_smul' r x := by simp only [Algebra.smul_def, RingHom.id_apply]; ring

@[simp, grind =] theorem mulByLinearMap_apply (p : ℕ) (F : Type*) [Field F]
    [Algebra (ZMod p) F] (c x : F) : mulByLinearMap p F c x = c * x := rfl

/-- `ZMod p`-linear equivalence `m_r(x) = r * x` for `r : Fˣ`. -/
def mulByLinearEquiv (p : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F]
    (r : Fˣ) : F ≃ₗ[ZMod p] F :=
  { mulByLinearMap p F (r : F) with
    invFun := fun x ↦ (r⁻¹ : Fˣ) * x
    left_inv := fun x ↦ by simp
    right_inv := fun x ↦ by simp }

@[simp, grind =] theorem mulByLinearEquiv_apply (p : ℕ) (F : Type*) [Field F]
    [Algebra (ZMod p) F] (r : Fˣ) (x : F) : mulByLinearEquiv p F r x = (r : F) * x := rfl

/-- Diagonal `ZMod p`-linear equivalence `diag(m_r, m_s)` on `F × F` for `r, s : Fˣ`. -/
def diagLinearEquiv (p : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F]
    (r s : Fˣ) : (F × F) ≃ₗ[ZMod p] (F × F) where
  toFun z := ((r : F) * z.1, (s : F) * z.2)
  invFun z := ((r⁻¹ : Fˣ) * z.1, (s⁻¹ : Fˣ) * z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' z₁ z₂ := by ext <;> simp [mul_add]
  map_smul' c z := by
    ext
    · change (r : F) * (c • z.1) = c • ((r : F) * z.1)
      simp only [Algebra.smul_def]; ring
    · change (s : F) * (c • z.2) = c • ((s : F) * z.2)
      simp only [Algebra.smul_def]; ring

@[simp, grind =] theorem diagLinearEquiv_apply (p : ℕ) (F : Type*) [Field F]
    [Algebra (ZMod p) F] (r s : Fˣ) (x y : F) :
    diagLinearEquiv p F r s (x, y) = ((r : F) * x, (s : F) * y) := rfl

/-- Group monomorphism embedding `Fˣ` diagonally as `r ↦ diag(m_r, m_r)` in
`(F × F) ≃ₗ[ZMod p] (F × F)`. -/
def diagSameHom (p : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F] :
    Fˣ →* ((F × F) ≃ₗ[ZMod p] (F × F)) where
  toFun r := diagLinearEquiv p F r r
  map_one' := by ext ⟨x, y⟩ <;> simp
  map_mul' r₁ r₂ := by ext ⟨x, y⟩ <;> simp [mul_assoc]

@[simp, grind =] theorem diagSameHom_apply (p : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F]
    (r : Fˣ) : diagSameHom p F r = diagLinearEquiv p F r r := rfl

theorem diagSameHom_injective (p : ℕ) (F : Type*) [Field F]
    [Algebra (ZMod p) F] : Function.Injective (diagSameHom p F) := by
  intro r₁ r₂ h
  have h1 := congrArg (fun g ↦ (g (1, 0)).1) h
  simp only [diagSameHom_apply, diagLinearEquiv_apply, mul_one] at h1
  exact Units.ext h1

/-- Subgroup `S = {diag(m_r, m_r) : r ∈ Fˣ}` of `(F × F) ≃ₗ[ZMod p] (F × F)`. -/
def SSubgroup (p : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F] :
    Subgroup ((F × F) ≃ₗ[ZMod p] (F × F)) :=
  (diagSameHom p F).range

/-- Unique Sylow `p'`-subgroup `R` of `Fˣ` for a prime `p'`. -/
noncomputable def sylowUnits (F : Type*) [Field F] (p' : ℕ) :
    Subgroup Fˣ :=
  (Classical.arbitrary (Sylow p' Fˣ) : Subgroup Fˣ)

/-- Every Sylow `p'`-subgroup of the commutative group `Fˣ` coincides with `sylowUnits F p'`. -/
theorem sylowUnits_eq_of_isSylow (F : Type*) [Field F] [Finite F] (p' : ℕ) [Fact (Nat.Prime p')]
    (Q : Sylow p' Fˣ) : (Q : Subgroup Fˣ) = sylowUnits F p' := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
    (by rw [Sylow.orbit_eq_top Q]; trivial :
      Classical.arbitrary (Sylow p' Fˣ) ∈ MulAction.orbit Fˣ Q)
  have hconj : (g • Q : Sylow p' Fˣ) = Q := by
    ext x
    simp [Sylow.coe_subgroup_smul]
  change (Q : Subgroup Fˣ) = (Classical.arbitrary (Sylow p' Fˣ) : Subgroup Fˣ)
  rw [← hg, hconj]

/-- Subgroup `S_R = {diag(m_r, m_r) : r ∈ R}` of `(F × F) ≃ₗ[ZMod p] (F × F)`. -/
noncomputable def SRSubgroup (p : ℕ) (F : Type*) [Field F]
    [Algebra (ZMod p) F] (p' : ℕ) :
    Subgroup ((F × F) ≃ₗ[ZMod p] (F × F)) :=
  (sylowUnits F p').map (diagSameHom p F)

/-- Diagonal autotopism `γ_r = (diag(m_{r^(q+1)}, m_{r^(q^2+1)}), diag(m_r, m_r), diag(m_r, m_r))`
of `TaniguchiMul F p k α a b` for `r : Fˣ` (`Lemma lem_first`). -/
def gammaAutotopism {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) (r : Fˣ) :
    Autotopism (ZMod p) (TaniguchiMul F p k α a b) :=
  let e := TaniguchiMul.toProdLinearEquiv (F := F) (p := p) (k := k) (α := α) (a := a) (b := b)
    (ZMod p)
  let N := e.trans ((diagLinearEquiv p F (r ^ (p ^ k + 1)) (r ^ (p ^ (2 * k) + 1))).trans e.symm)
  let L := e.trans ((diagLinearEquiv p F r r).trans e.symm)
  { left := L
    right := L
    out := N
    map_mul' := by
      rintro ⟨⟨x, y⟩⟩ ⟨⟨u, v⟩⟩
      ext
      · change ((r : F) ^ (p ^ k + 1)) *
            (x ^ (p ^ k) * u + α ^ (p ^ (2 * k)) * x * u ^ (p ^ k) -
              a * (x * v ^ (p ^ k) - α ^ (p ^ k) * u * y ^ (p ^ k)) -
              b * (y ^ (p ^ k) * v + α * y * v ^ (p ^ k))) =
          ((r : F) * x) ^ (p ^ k) * ((r : F) * u) +
            α ^ (p ^ (2 * k)) * ((r : F) * x) * ((r : F) * u) ^ (p ^ k) -
            a * (((r : F) * x) * ((r : F) * v) ^ (p ^ k) -
              α ^ (p ^ k) * ((r : F) * u) * ((r : F) * y) ^ (p ^ k)) -
            b * (((r : F) * y) ^ (p ^ k) * ((r : F) * v) +
              α * ((r : F) * y) * ((r : F) * v) ^ (p ^ k))
        rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_succ]
        ring
      · change ((r : F) ^ (p ^ (2 * k) + 1)) *
            (x * v ^ (p ^ (2 * k)) + y ^ (p ^ (2 * k)) * u) =
          ((r : F) * x) * ((r : F) * v) ^ (p ^ (2 * k)) +
            ((r : F) * y) ^ (p ^ (2 * k)) * ((r : F) * u)
        rw [mul_pow, mul_pow, pow_succ]
        ring }

@[simp, grind =] theorem gammaAutotopism_apply_left {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) (r : Fˣ) (z : TaniguchiMul F p k α a b) :
    (gammaAutotopism (p := p) (k := k) α a b r).left z =
      ⟨((r : F) * z.toProd.1, (r : F) * z.toProd.2)⟩ := rfl

@[simp, grind =] theorem gammaAutotopism_apply_right {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) (r : Fˣ) (z : TaniguchiMul F p k α a b) :
    (gammaAutotopism (p := p) (k := k) α a b r).right z =
      ⟨((r : F) * z.toProd.1, (r : F) * z.toProd.2)⟩ := rfl

@[simp, grind =] theorem gammaAutotopism_apply_out {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) (r : Fˣ) (z : TaniguchiMul F p k α a b) :
    (gammaAutotopism (p := p) (k := k) α a b r).out z =
      ⟨((r : F) ^ (p ^ k + 1) * z.toProd.1, (r : F) ^ (p ^ (2 * k) + 1) * z.toProd.2)⟩ := rfl

/-- Group monomorphism `r ↦ γ_r` embedding `Fˣ` into `Autotopism (ZMod p) (TaniguchiMul ...)`
(`Lemma lem_first`). -/
def gammaHom {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) :
    Fˣ →* Autotopism (ZMod p) (TaniguchiMul F p k α a b) where
  toFun := gammaAutotopism α a b
  map_one' := NonAssocRing.Isotopy.ext
    (LinearEquiv.ext fun z ↦ by
      rcases z with ⟨⟨x, y⟩⟩
      ext <;> simp)
    (LinearEquiv.ext fun z ↦ by
      rcases z with ⟨⟨x, y⟩⟩
      ext <;> simp)
    (LinearEquiv.ext fun z ↦ by
      rcases z with ⟨⟨x, y⟩⟩
      ext <;> simp)
  map_mul' r₁ r₂ := NonAssocRing.Isotopy.ext
    (LinearEquiv.ext fun z ↦ by
      rcases z with ⟨⟨x, y⟩⟩
      ext <;> simp [mul_assoc])
    (LinearEquiv.ext fun z ↦ by
      rcases z with ⟨⟨x, y⟩⟩
      ext <;> simp [mul_assoc])
    (LinearEquiv.ext fun z ↦ by
      rcases z with ⟨⟨x, y⟩⟩
      ext <;> simp [mul_pow, mul_assoc])

@[simp, grind =] theorem gammaHom_apply {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) (r : Fˣ) :
    gammaHom (p := p) (k := k) α a b r = gammaAutotopism α a b r := rfl

theorem gammaHom_injective {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) : Function.Injective (gammaHom (p := p) (k := k) α a b) := by
  intro r₁ r₂ h
  have h1 := congrArg (fun γ ↦ (γ.left ⟨(1, 0)⟩).toProd.1) h
  simp only [gammaHom_apply, gammaAutotopism_apply_left, mul_one] at h1
  exact Units.ext h1

/-- Cyclic subgroup `Z^{(q)} = {γ_r : r ∈ Fˣ} ≤ Aut(T(q, α, a, b))` (`Lemma lem_first`). -/
def ZSubgroup {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) :
    Subgroup (Autotopism (ZMod p) (TaniguchiMul F p k α a b)) :=
  (gammaHom α a b).range

/-- Subgroup `Z_R^{(q)} = {γ_r : r ∈ R} ≤ Aut(T(q, α, a, b))` for the Sylow `p'`-subgroup `R`
of `Fˣ`. -/
noncomputable def ZRSubgroup {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) (p' : ℕ) :
    Subgroup (Autotopism (ZMod p) (TaniguchiMul F p k α a b)) :=
  (sylowUnits F p').map (gammaHom α a b)

theorem ZRSubgroup_def {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) (p' : ℕ) :
    ZRSubgroup (p := p) (k := k) α a b p' = (sylowUnits F p').map (gammaHom α a b) := rfl

theorem ZRSubgroup_le_ZSubgroup {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) (p' : ℕ) :
    ZRSubgroup (p := p) (k := k) α a b p' ≤ ZSubgroup α a b :=
  Subgroup.map_le_range _ _

/-- Centralizer `C_{q, α, a, b} = C_{Aut(P)}(Z_R^{(q)})` in
`Autotopism (ZMod p) (TaniguchiMul ...)`. -/
noncomputable def centralizerZR {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) (p' : ℕ) :
    Subgroup (Autotopism (ZMod p) (TaniguchiMul F p k α a b)) :=
  Subgroup.centralizer (ZRSubgroup (p := p) (k := k) α a b p' : Set _)

theorem centralizerZR_def {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) (p' : ℕ) :
    centralizerZR (p := p) (k := k) α a b p' =
      Subgroup.centralizer (ZRSubgroup (p := p) (k := k) α a b p' : Set _) := rfl

theorem ZSubgroup_le_centralizerZR {p k : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod p) F] (α a b : F) (p' : ℕ) :
    ZSubgroup (p := p) (k := k) α a b ≤ centralizerZR α a b p' := by
  rintro _ ⟨r, rfl⟩
  rw [centralizerZR, Subgroup.mem_centralizer_iff]
  rintro _ ⟨s, _, rfl⟩
  rw [← map_mul, ← map_mul, mul_comm]

end DiagonalSubgroups

/-! ### 3. Frobenius Monomial Expansion and `Lemma lem:yoshiara` -/

section MonomialExpansionAndYoshiara

/-- `ZMod p`-linear Frobenius power map `x ↦ x ^ (p ^ j)` on `F`. -/
def frobEnd (p : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F] [CharP F p] [Algebra (ZMod p) F]
    (j : ℕ) : F →ₗ[ZMod p] F where
  toFun x := x ^ (p ^ j)
  map_add' x y := add_pow_char_pow x y p j
  map_smul' c x := by
    have hr : (algebraMap (ZMod p) F c) ^ (p ^ j) = algebraMap (ZMod p) F c := by
      have h : ∀ n : ℕ, c ^ (p ^ n) = c := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rw [← map_pow, h j]
    simp only [Algebra.smul_def, mul_pow, RingHom.id_apply, hr]

@[simp, grind =] theorem frobEnd_apply (p : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F]
    [CharP F p] [Algebra (ZMod p) F] (j : ℕ) (x : F) : frobEnd p F j x = x ^ (p ^ j) := rfl

/-- Monomial `ZMod p`-linear map `x ↦ c * x ^ (p ^ j)` on `F`. -/
def monomialLinearMap (p : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F] [CharP F p]
    [Algebra (ZMod p) F] (c : F) (j : ℕ) : F →ₗ[ZMod p] F :=
  (mulByLinearMap p F c).comp (frobEnd p F j)

@[simp, grind =] theorem monomialLinearMap_apply (p : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F]
    [CharP F p] [Algebra (ZMod p) F] (c : F) (j : ℕ) (x : F) :
    monomialLinearMap p F c j x = c * x ^ (p ^ j) := rfl

/-- Dedekind linear independence over `F` of the `m` distinct Frobenius characters
`j ↦ (u ↦ (u : F) ^ (p ^ j.val))` on `Fˣ` when `|F| = p ^ m`. -/
theorem linearIndependent_frobEnd_units {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F]
    [Fintype F] (hcard : Fintype.card F = p ^ m) :
    LinearIndependent F (fun j : Fin m ↦ (fun u : Fˣ ↦ (u : F) ^ (p ^ j.val))) := by
  classical
  let χ : Fin m → (Fˣ →* F) := fun j ↦
    { toFun := fun u ↦ (u : F) ^ (p ^ j.val)
      map_one' := by simp
      map_mul' := fun u v ↦ by simp [mul_pow] }
  have hinj : Function.Injective χ := by
    intro j₁ j₂ h
    have heq : ∀ x : F, x ^ (p ^ j₁.val) = x ^ (p ^ j₂.val) := by
      intro x
      by_cases hx : x = 0
      · rw [hx, zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero),
          zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)]
      · exact DFunLike.congr_fun h (Units.mk0 x hx)
    have hdeg1 : p ^ j₁.val < p ^ m :=
      Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt j₁.isLt
    have hdeg2 : p ^ j₂.val < p ^ m :=
      Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt j₂.isLt
    have hpow_eq : p ^ j₁.val = p ^ j₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let P : Polynomial F := Polynomial.X ^ (p ^ j₂.val) - Polynomial.X ^ (p ^ j₁.val)
        have hP_ne : P ≠ 0 := by
          intro hP0
          have hcoeff := congrArg (fun Q : Polynomial F ↦ Q.coeff (p ^ j₂.val)) hP0
          simp [P, hlt.ne'] at hcoeff
        have hdegP : P.natDegree ≤ p ^ j₂.val :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le (Polynomial.natDegree_X_pow_le _)
              ((Polynomial.natDegree_X_pow_le _).trans hlt.le))
        have hroots : ∀ x : F, x ∈ P.roots := fun x ↦
          Polynomial.mem_roots hP_ne |>.mpr (by simp [P, heq x])
        have hcard_le : Fintype.card F ≤ P.natDegree := by
          calc
            Fintype.card F = (Finset.univ : Finset F).card := rfl
            _ ≤ P.roots.toFinset.card :=
              Finset.card_le_card fun x _ ↦ Multiset.mem_toFinset.mpr (hroots x)
            _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
            _ ≤ P.natDegree := Polynomial.card_roots' P
        omega
      · let P : Polynomial F := Polynomial.X ^ (p ^ j₁.val) - Polynomial.X ^ (p ^ j₂.val)
        have hP_ne : P ≠ 0 := by
          intro hP0
          have hcoeff := congrArg (fun Q : Polynomial F ↦ Q.coeff (p ^ j₁.val)) hP0
          simp [P, hgt.ne'] at hcoeff
        have hdegP : P.natDegree ≤ p ^ j₁.val :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le (Polynomial.natDegree_X_pow_le _)
              ((Polynomial.natDegree_X_pow_le _).trans hgt.le))
        have hroots : ∀ x : F, x ∈ P.roots := fun x ↦
          Polynomial.mem_roots hP_ne |>.mpr (by simp [P, heq x])
        have hcard_le : Fintype.card F ≤ P.natDegree := by
          calc
            Fintype.card F = (Finset.univ : Finset F).card := rfl
            _ ≤ P.roots.toFinset.card :=
              Finset.card_le_card fun x _ ↦ Multiset.mem_toFinset.mpr (hroots x)
            _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
            _ ≤ P.natDegree := Polynomial.card_roots' P
        omega
    have hval : j₁.val = j₂.val :=
      Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt hpow_eq
    exact Fin.ext hval
  exact (linearIndependent_monoidHom Fˣ F).comp χ hinj

/-- If `∑ j : Fin m, c j * x ^ (p ^ j.val) = 0` for all `x : F`, then `c = 0`. -/
theorem frob_coeff_eq_zero_of_forall_eval_eq_zero {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*)
    [Field F] [Fintype F] (hcard : Fintype.card F = p ^ m)
    (c : Fin m → F) (h : ∀ x : F, ∑ j : Fin m, c j * x ^ (p ^ j.val) = 0) :
    c = 0 := by
  have hli := linearIndependent_frobEnd_units F hcard
  rw [Fintype.linearIndependent_iff] at hli
  refine funext fun j ↦ hli c ?_ j
  ext u
  simpa [smul_eq_mul] using h (u : F)

/-- Every `ZMod p`-linear endomorphism `f : F →ₗ[ZMod p] F` expands uniquely as
`f x = ∑ j : Fin m, c j * x ^ (p ^ j.val)`. -/
theorem exists_unique_frob_expansion {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F]
    [Fintype F] [CharP F p] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ m)
    (f : F →ₗ[ZMod p] F) :
    ∃! c : Fin m → F, ∀ x : F, f x = ∑ j : Fin m, c j * x ^ (p ^ j.val) := by
  let Φ : (Fin m → F) →ₗ[ZMod p] (F →ₗ[ZMod p] F) :=
    { toFun := fun c ↦ ∑ j : Fin m, (mulByLinearMap p F (c j)).comp (frobEnd p F j.val)
      map_add' := fun c₁ c₂ ↦ by
        ext x; simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun r c ↦ by
        ext x; simp [Finset.mul_sum, Algebra.smul_def]; ring_nf }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    exact frob_coeff_eq_zero_of_forall_eval_eq_zero F hcard c fun x ↦ by
      have hx := DFunLike.congr_fun hc x
      simpa [Φ] using hx
  have hfin_dom : Module.finrank (ZMod p) (Fin m → F) =
      Module.finrank (ZMod p) (F →ₗ[ZMod p] F) := by
    have hfr_F : Module.finrank (ZMod p) F = m := by
      have hc : (Fintype.card (ZMod p)) ^ Module.finrank (ZMod p) F = p ^ m := by
        rw [← Module.card_eq_pow_finrank (K := ZMod p) (V := F), hcard]
      rw [ZMod.card] at hc
      exact Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt hc
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hfr_F, Module.finrank_linearMap, hfr_F]
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dom).mp hΦ_inj
  obtain ⟨c, rfl⟩ := hΦ_surj f
  refine ⟨c, fun x ↦ by simp [Φ], fun c' hc' ↦ ?_⟩
  have hdiff : ∀ x : F, ∑ j : Fin m, (c' j - c j) * x ^ (p ^ j.val) = 0 := fun x ↦ by
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    rw [← hc' x]
    simp [Φ]
  have h0 := frob_coeff_eq_zero_of_forall_eval_eq_zero F hcard (fun j ↦ c' j - c j) hdiff
  exact funext fun j ↦ sub_eq_zero.mp (congrFun h0 j)

/-- `Lemma lem:yoshiara` (part (a)): an invertible `ZMod p`-linear map
`g : (F × F) ≃ₗ[ZMod p] (F × F)` normalizes `S_R` (equivalently `S`) if and only if there exist
`c₁, c₂, c₃, c₄ : F` and `j : Fin m` such that
`g (x, y) = (c₁ * x ^ (p ^ j.val) + c₂ * y ^ (p ^ j.val),`
`c₃ * x ^ (p ^ j.val) + c₄ * y ^ (p ^ j.val))`. -/
theorem mem_normalizer_SRSubgroup_iff {p m p' : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime p')]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (hm : 0 < m)
    (hzsig : Nat.IsZsigmondyPrime p m p') (g : (F × F) ≃ₗ[ZMod p] (F × F)) :
    g ∈ Subgroup.normalizer (SRSubgroup p F p') ↔
      ∃ (c₁ c₂ c₃ c₄ : F) (j : Fin m),
        (g : (F × F) →ₗ[ZMod p] (F × F)) =
          blockLinearMap (monomialLinearMap p F c₁ j.val) (monomialLinearMap p F c₂ j.val)
            (monomialLinearMap p F c₃ j.val) (monomialLinearMap p F c₄ j.val) := by
  classical
  constructor
  · intro hnorm
    obtain ⟨c₁, hc₁, -⟩ := exists_unique_frob_expansion F hcard (subfn11 g.toLinearMap)
    obtain ⟨c₂, hc₂, -⟩ := exists_unique_frob_expansion F hcard (subfn12 g.toLinearMap)
    obtain ⟨c₃, hc₃, -⟩ := exists_unique_frob_expansion F hcard (subfn21 g.toLinearMap)
    obtain ⟨c₄, hc₄, -⟩ := exists_unique_frob_expansion F hcard (subfn22 g.toLinearMap)
    have hp'_dvd_units : p' ∣ Fintype.card Fˣ := by
      rw [Fintype.card_units, hcard]
      exact hzsig.dvd
    let R : Sylow p' Fˣ := Classical.arbitrary (Sylow p' Fˣ)
    have hp'_dvd_R : p' ∣ Fintype.card R := by
      have hnot : ¬ p' ∣ (R : Subgroup Fˣ).index := Sylow.not_dvd_index R
      have hmul := Subgroup.card_mul_index (R : Subgroup Fˣ)
      rw [← Nat.card_eq_fintype_card, ← hmul, Nat.card_eq_fintype_card] at hp'_dvd_units
      exact ((Fact.out : Nat.Prime p').dvd_mul.mp hp'_dvd_units).resolve_right hnot
    obtain ⟨r₀, hr₀_ord⟩ := exists_prime_orderOf_dvd_card p' hp'_dvd_R
    have hconj : ∀ (r : Fˣ), r ∈ sylowUnits F p' →
        ∃ s ∈ sylowUnits F p', ∀ z : F × F,
          g ((r : F) * z.1, (r : F) * z.2) = ((s : F) * (g z).1, (s : F) * (g z).2) := by
      intro r hr
      have hmem : diagSameHom p F r ∈ SRSubgroup p F p' := ⟨r, hr, rfl⟩
      have hconj_mem : g * diagSameHom p F r * g⁻¹ ∈ SRSubgroup p F p' :=
        (Subgroup.mem_normalizer_iff.mp hnorm _).mp hmem
      rcases hconj_mem with ⟨s, hs, hs_eq⟩
      refine ⟨s, hs, fun z ↦ ?_⟩
      have hz := DFunLike.congr_fun hs_eq (g z)
      have hinv : g⁻¹ (g z) = z := g.symm_apply_apply z
      simp only [mul_apply_eq_comp, hinv, diagSameHom, MonoidHom.coe_mk, OneHom.coe_mk] at hz
      exact hz.symm
    have hcoeff_rel : ∀ (r s : Fˣ) (t : Fin m),
        (∀ z : F × F, g ((r : F) * z.1, (r : F) * z.2) =
          ((s : F) * (g z).1, (s : F) * (g z).2)) →
        (c₁ t ≠ 0 ∨ c₂ t ≠ 0 ∨ c₃ t ≠ 0 ∨ c₄ t ≠ 0) →
        (r : F) ^ (p ^ t.val) = (s : F) := by
      intro r s t hrs hne
      have h11 : ∀ x : F, ∑ j : Fin m,
          (c₁ j * ((r : F) ^ (p ^ j.val) - (s : F))) * x ^ (p ^ j.val) = 0 := by
        intro x
        have h := congrArg Prod.fst (hrs (x, 0))
        simp only [mul_zero] at h
        have hL : (g ((r : F) * x, 0)).1 =
            ∑ j : Fin m, c₁ j * ((r : F) * x) ^ (p ^ j.val) := hc₁ ((r : F) * x)
        have hR : (g (x, 0)).1 = ∑ j : Fin m, c₁ j * x ^ (p ^ j.val) := hc₁ x
        rw [hL, hR, Finset.mul_sum] at h
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
        convert h using 2 with j
        rw [mul_pow]; ring
      have h12 : ∀ y : F, ∑ j : Fin m,
          (c₂ j * ((r : F) ^ (p ^ j.val) - (s : F))) * y ^ (p ^ j.val) = 0 := by
        intro y
        have h := congrArg Prod.fst (hrs (0, y))
        simp only [mul_zero] at h
        have hL : (g (0, (r : F) * y)).1 =
            ∑ j : Fin m, c₂ j * ((r : F) * y) ^ (p ^ j.val) := hc₂ ((r : F) * y)
        have hR : (g (0, y)).1 = ∑ j : Fin m, c₂ j * y ^ (p ^ j.val) := hc₂ y
        rw [hL, hR, Finset.mul_sum] at h
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
        convert h using 2 with j
        rw [mul_pow]; ring
      have h21 : ∀ x : F, ∑ j : Fin m,
          (c₃ j * ((r : F) ^ (p ^ j.val) - (s : F))) * x ^ (p ^ j.val) = 0 := by
        intro x
        have h := congrArg Prod.snd (hrs (x, 0))
        simp only [mul_zero] at h
        have hL : (g ((r : F) * x, 0)).2 =
            ∑ j : Fin m, c₃ j * ((r : F) * x) ^ (p ^ j.val) := hc₃ ((r : F) * x)
        have hR : (g (x, 0)).2 = ∑ j : Fin m, c₃ j * x ^ (p ^ j.val) := hc₃ x
        rw [hL, hR, Finset.mul_sum] at h
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
        convert h using 2 with j
        rw [mul_pow]; ring
      have h22 : ∀ y : F, ∑ j : Fin m,
          (c₄ j * ((r : F) ^ (p ^ j.val) - (s : F))) * y ^ (p ^ j.val) = 0 := by
        intro y
        have h := congrArg Prod.snd (hrs (0, y))
        simp only [mul_zero] at h
        have hL : (g (0, (r : F) * y)).2 =
            ∑ j : Fin m, c₄ j * ((r : F) * y) ^ (p ^ j.val) := hc₄ ((r : F) * y)
        have hR : (g (0, y)).2 = ∑ j : Fin m, c₄ j * y ^ (p ^ j.val) := hc₄ y
        rw [hL, hR, Finset.mul_sum] at h
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
        convert h using 2 with j
        rw [mul_pow]; ring
      have hc1_0 := congrFun (frob_coeff_eq_zero_of_forall_eval_eq_zero F hcard _ h11) t
      have hc2_0 := congrFun (frob_coeff_eq_zero_of_forall_eval_eq_zero F hcard _ h12) t
      have hc3_0 := congrFun (frob_coeff_eq_zero_of_forall_eval_eq_zero F hcard _ h21) t
      have hc4_0 := congrFun (frob_coeff_eq_zero_of_forall_eval_eq_zero F hcard _ h22) t
      simp only [Pi.zero_apply, mul_eq_zero, sub_eq_zero] at hc1_0 hc2_0 hc3_0 hc4_0
      rcases hne with h | h | h | h
      · exact hc1_0.resolve_left h
      · exact hc2_0.resolve_left h
      · exact hc3_0.resolve_left h
      · exact hc4_0.resolve_left h
    have hexists_j₀ : ∃ j₀ : Fin m, c₁ j₀ ≠ 0 ∨ c₂ j₀ ≠ 0 ∨ c₃ j₀ ≠ 0 ∨ c₄ j₀ ≠ 0 := by
      by_contra! hall
      have hg_zero : g (1, 0) = (0, 0) := by
        ext
        · simpa [hall] using hc₁ 1
        · simpa [hall] using hc₃ 1
      have h10 := g.injective (hg_zero.trans (map_zero g).symm)
      exact one_ne_zero (congrArg Prod.fst h10)
    obtain ⟨j₀, hj₀⟩ := hexists_j₀
    obtain ⟨s₀, -, hrs₀⟩ := hconj (r₀ : Fˣ) r₀.2
    have hs₀_eq := hcoeff_rel (r₀ : Fˣ) s₀ j₀ hrs₀ hj₀
    have hunique_j : ∀ j : Fin m,
        (c₁ j ≠ 0 ∨ c₂ j ≠ 0 ∨ c₃ j ≠ 0 ∨ c₄ j ≠ 0) → j = j₀ := by
      intro j hj
      have hj_eq : ((r₀ : Fˣ) : F) ^ (p ^ j.val) = ((r₀ : Fˣ) : F) ^ (p ^ j₀.val) :=
        (hcoeff_rel (r₀ : Fˣ) s₀ j hrs₀ hj).trans hs₀_eq.symm
      have hu_eq : (r₀ : Fˣ) ^ (p ^ j.val) = (r₀ : Fˣ) ^ (p ^ j₀.val) :=
        Units.ext (by simpa using hj_eq)
      have hord_dvd : orderOf (r₀ : Fˣ) ∣ p ^ j.val - p ^ j₀.val ∧
          orderOf (r₀ : Fˣ) ∣ p ^ j₀.val - p ^ j.val := by
        rcases le_or_gt (p ^ j₀.val) (p ^ j.val) with hle | hgt
        · have h1 : (r₀ : Fˣ) ^ (p ^ j.val - p ^ j₀.val) = 1 := by
            apply mul_right_cancel (b := (r₀ : Fˣ) ^ (p ^ j₀.val))
            rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hu_eq]
          have hd := orderOf_dvd_of_pow_eq_one h1
          exact ⟨hd, by rw [Nat.sub_eq_zero_of_le hle]; exact dvd_zero _⟩
        · have h1 : (r₀ : Fˣ) ^ (p ^ j₀.val - p ^ j.val) = 1 := by
            apply mul_right_cancel (b := (r₀ : Fˣ) ^ (p ^ j.val))
            rw [← pow_add, Nat.sub_add_cancel hgt.le, one_mul, hu_eq]
          have hd := orderOf_dvd_of_pow_eq_one h1
          exact ⟨by rw [Nat.sub_eq_zero_of_le hgt.le]; exact dvd_zero _, hd⟩
      rw [Subgroup.orderOf_coe, hr₀_ord] at hord_dvd
      have hval_eq : j.val = j₀.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd := hord_dvd.2
          have hfac : p ^ j₀.val - p ^ j.val = p ^ j.val * (p ^ (j₀.val - j.val) - 1) := by
            rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
          rw [hfac] at hd
          have hcop : Nat.Coprime p' (p ^ j.val) := by
            refine Nat.Coprime.pow_right _ ?_
            exact (Fact.out : Nat.Prime p').coprime_iff_not_dvd.mpr fun hp'_p ↦
              hzsig.not_dvd_base (by simpa using hp'_p)
          have hd2 := hcop.dvd_of_dvd_mul_left hd
          have hlt_m : j₀.val - j.val < m := by omega
          exact hzsig.not_dvd_of_lt (by omega) hlt_m hd2
        · have hd := hord_dvd.1
          have hfac : p ^ j.val - p ^ j₀.val = p ^ j₀.val * (p ^ (j.val - j₀.val) - 1) := by
            rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' hgt.le]
          rw [hfac] at hd
          have hcop : Nat.Coprime p' (p ^ j₀.val) := by
            refine Nat.Coprime.pow_right _ ?_
            exact (Fact.out : Nat.Prime p').coprime_iff_not_dvd.mpr fun hp'_p ↦
              hzsig.not_dvd_base (by simpa using hp'_p)
          have hd2 := hcop.dvd_of_dvd_mul_left hd
          have hlt_m : j.val - j₀.val < m := by omega
          exact hzsig.not_dvd_of_lt (by omega) hlt_m hd2
      exact Fin.ext hval_eq
    refine ⟨c₁ j₀, c₂ j₀, c₃ j₀, c₄ j₀, j₀, LinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩
    ext
    · simp only [linearMap_prod_apply, subfn11_blockLinearMap, subfn12_blockLinearMap,
        monomialLinearMap_apply]
      rw [hc₁ x, hc₂ y, Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
      · intro j _ hne
        have h0 : c₂ j = 0 := by by_contra h; exact hne (hunique_j j (Or.inr (Or.inl h)))
        simp [h0]
      · exact absurd (Finset.mem_univ j₀)
      · intro j _ hne
        have h0 : c₁ j = 0 := by by_contra h; exact hne (hunique_j j (Or.inl h))
        simp [h0]
      · exact absurd (Finset.mem_univ j₀)
    · simp only [linearMap_prod_apply, subfn21_blockLinearMap, subfn22_blockLinearMap,
        monomialLinearMap_apply]
      rw [hc₃ x, hc₄ y, Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
      · intro j _ hne
        have h0 : c₄ j = 0 := by
          by_contra h; exact hne (hunique_j j (Or.inr (Or.inr (Or.inr h))))
        simp [h0]
      · exact absurd (Finset.mem_univ j₀)
      · intro j _ hne
        have h0 : c₃ j = 0 := by
          by_contra h; exact hne (hunique_j j (Or.inr (Or.inr (Or.inl h))))
        simp [h0]
      · exact absurd (Finset.mem_univ j₀)
  · rintro ⟨c₁, c₂, c₃, c₄, j, hg⟩
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · rintro ⟨r, hr, rfl⟩
      let s : Fˣ := r ^ (p ^ j.val)
      have hs : s ∈ sylowUnits F p' := Submonoid.pow_mem _ hr _
      refine ⟨s, hs, (mul_inv_eq_of_eq_mul ?_).symm⟩
      ext ⟨x, y⟩
      · have h1 := DFunLike.congr_fun hg ((r : F) * x, (r : F) * y)
        have h2 := DFunLike.congr_fun hg (x, y)
        simp only [mul_apply_eq_comp, diagSameHom, MonoidHom.coe_mk, OneHom.coe_mk,
          diagLinearEquiv_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
        rw [h1, h2]
        simp only [diagLinearEquiv_apply, blockLinearMap_apply, monomialLinearMap_apply, s,
          Units.val_pow_eq_pow_val, mul_pow]
        ring
      · have h1 := DFunLike.congr_fun hg ((r : F) * x, (r : F) * y)
        have h2 := DFunLike.congr_fun hg (x, y)
        simp only [mul_apply_eq_comp, diagSameHom, MonoidHom.coe_mk, OneHom.coe_mk,
          diagLinearEquiv_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
        rw [h1, h2]
        simp only [diagLinearEquiv_apply, blockLinearMap_apply, monomialLinearMap_apply, s,
          Units.val_pow_eq_pow_val, mul_pow]
        ring
    · rintro ⟨s, hs, hs_eq⟩
      let e := frobeniusPowLinearEquiv F hcard hm j.val
      let r : Fˣ :=
        { val := e.symm (s : F)
          inv := e.symm ((s⁻¹ : Fˣ) : F)
          val_inv := e.injective (by
            have hm1 : e (e.symm (s : F) * e.symm ((s⁻¹ : Fˣ) : F)) =
                e (e.symm (s : F)) * e (e.symm ((s⁻¹ : Fˣ) : F)) := by
              change (e.symm (s : F) * e.symm ((s⁻¹ : Fˣ) : F)) ^ (p ^ j.val) =
                (e.symm (s : F)) ^ (p ^ j.val) * (e.symm ((s⁻¹ : Fˣ) : F)) ^ (p ^ j.val)
              exact mul_pow _ _ _
            rw [hm1, e.apply_symm_apply, e.apply_symm_apply, Units.mul_inv]
            dsimp [e]; simp)
          inv_val := e.injective (by
            have hm1 : e (e.symm ((s⁻¹ : Fˣ) : F) * e.symm (s : F)) =
                e (e.symm ((s⁻¹ : Fˣ) : F)) * e (e.symm (s : F)) := by
              change (e.symm ((s⁻¹ : Fˣ) : F) * e.symm (s : F)) ^ (p ^ j.val) =
                (e.symm ((s⁻¹ : Fˣ) : F)) ^ (p ^ j.val) * (e.symm (s : F)) ^ (p ^ j.val)
              exact mul_pow _ _ _
            rw [hm1, e.apply_symm_apply, e.apply_symm_apply, Units.inv_mul]
            dsimp [e]; simp) }
      have hr_pow : r ^ (p ^ j.val) = s := by
        ext
        simp only [Units.val_pow_eq_pow_val, r]
        exact e.apply_symm_apply (s : F)
      have hr : r ∈ sylowUnits F p' := by
        have hpow_m : r ^ (p ^ m) = r := by
          ext; simp [Units.val_pow_eq_pow_val, ← hcard, FiniteField.pow_card]
        have hpow_j : (r ^ (p ^ j.val)) ^ (p ^ (m - j.val % m)) = r := by
          have hmod : r ^ (p ^ j.val) = r ^ (p ^ (j.val % m)) := by
            conv_lhs => rw [← Nat.div_add_mod j.val m]
            rw [pow_add, mul_comm (p ^ (m * (j.val / m))), pow_mul]
            have hmul_m : ∀ c : ℕ, r ^ (p ^ (m * c)) = r := by
              intro c; induction c with
              | zero => simp
              | succ c ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpow_m]
            rw [← pow_mul, mul_comm (p ^ (j.val % m)), pow_mul, hmul_m]
          rw [hmod, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (Nat.mod_lt _ hm).le, hpow_m]
        rw [← hpow_j, hr_pow]
        exact Submonoid.pow_mem _ hs _
      refine ⟨r, hr, LinearEquiv.ext fun ⟨x, y⟩ ↦ g.injective ?_⟩
      have h1 := DFunLike.congr_fun hg ((r : F) * x, (r : F) * y)
      have h2 := DFunLike.congr_fun hg (x, y)
      have hs1 := DFunLike.congr_fun hs_eq (g (x, y))
      have hinv : g⁻¹ (g (x, y)) = (x, y) := g.symm_apply_apply (x, y)
      simp only [mul_apply_eq_comp, hinv, diagSameHom, MonoidHom.coe_mk, OneHom.coe_mk,
        diagLinearEquiv_apply, LinearEquiv.coe_coe] at h1 h2 hs1 ⊢
      rw [← hs1, h1, h2]
      ext <;>
        · simp only [diagLinearEquiv_apply, blockLinearMap_apply, monomialLinearMap_apply,
            ← hr_pow, Units.val_pow_eq_pow_val, mul_pow]
          ring

private lemma orderOf_conj_eq {G : Type*} [Group G] (g x : G) :
    orderOf (g * x * g⁻¹) = orderOf x := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
  · rw [orderOf_dvd_iff_pow_eq_one]
    have h1 : g * x ^ orderOf (g * x * g⁻¹) * g⁻¹ = 1 := by
      rw [← conj_pow, pow_orderOf_eq_one]
    have h2 := congrArg (fun z ↦ g⁻¹ * z * g) h1
    simpa [mul_assoc] using h2

/-- `Lemma lem:yoshiara` (part (a), equality of normalizers): `N_GL(S_R) = N_GL(S)`. -/
theorem normalizer_SRSubgroup_eq_normalizer_SSubgroup {p m p' : ℕ} [Fact (Nat.Prime p)]
    [Fact (Nat.Prime p')] {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (hm : 0 < m) (hzsig : Nat.IsZsigmondyPrime p m p') :
    Subgroup.normalizer (SRSubgroup p F p' : Set ((F × F) ≃ₗ[ZMod p] (F × F))) =
      Subgroup.normalizer (SSubgroup p F : Set ((F × F) ≃ₗ[ZMod p] (F × F))) := by
  ext g
  constructor
  · intro hg
    obtain ⟨c₁, c₂, c₃, c₄, j, hblock⟩ :=
      (mem_normalizer_SRSubgroup_iff hcard hm hzsig g).mp hg
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨r ^ (p ^ j.val), (mul_inv_eq_of_eq_mul ?_).symm⟩
      ext ⟨x, y⟩
      · have h1 := DFunLike.congr_fun hblock ((r : F) * x, (r : F) * y)
        have h2 := DFunLike.congr_fun hblock (x, y)
        simp only [mul_apply_eq_comp, diagSameHom, MonoidHom.coe_mk, OneHom.coe_mk,
          diagLinearEquiv_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
        rw [h1, h2]
        simp only [diagLinearEquiv_apply, blockLinearMap_apply, monomialLinearMap_apply,
          Units.val_pow_eq_pow_val, mul_pow]
        ring
      · have h1 := DFunLike.congr_fun hblock ((r : F) * x, (r : F) * y)
        have h2 := DFunLike.congr_fun hblock (x, y)
        simp only [mul_apply_eq_comp, diagSameHom, MonoidHom.coe_mk, OneHom.coe_mk,
          diagLinearEquiv_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
        rw [h1, h2]
        simp only [diagLinearEquiv_apply, blockLinearMap_apply, monomialLinearMap_apply,
          Units.val_pow_eq_pow_val, mul_pow]
        ring
    · rintro ⟨s, hs_eq⟩
      let e := frobeniusPowLinearEquiv F hcard hm j.val
      let r : Fˣ :=
        { val := e.symm (s : F)
          inv := e.symm ((s⁻¹ : Fˣ) : F)
          val_inv := e.injective (by
            have hm1 : e (e.symm (s : F) * e.symm ((s⁻¹ : Fˣ) : F)) =
                e (e.symm (s : F)) * e (e.symm ((s⁻¹ : Fˣ) : F)) := by
              change (e.symm (s : F) * e.symm ((s⁻¹ : Fˣ) : F)) ^ (p ^ j.val) =
                (e.symm (s : F)) ^ (p ^ j.val) * (e.symm ((s⁻¹ : Fˣ) : F)) ^ (p ^ j.val)
              exact mul_pow _ _ _
            rw [hm1, e.apply_symm_apply, e.apply_symm_apply, Units.mul_inv]
            dsimp [e]; simp)
          inv_val := e.injective (by
            have hm1 : e (e.symm ((s⁻¹ : Fˣ) : F) * e.symm (s : F)) =
                e (e.symm ((s⁻¹ : Fˣ) : F)) * e (e.symm (s : F)) := by
              change (e.symm ((s⁻¹ : Fˣ) : F) * e.symm (s : F)) ^ (p ^ j.val) =
                (e.symm ((s⁻¹ : Fˣ) : F)) ^ (p ^ j.val) * (e.symm (s : F)) ^ (p ^ j.val)
              exact mul_pow _ _ _
            rw [hm1, e.apply_symm_apply, e.apply_symm_apply, Units.inv_mul]
            dsimp [e]; simp) }
      have hr_pow : r ^ (p ^ j.val) = s := by
        ext; simp only [Units.val_pow_eq_pow_val, r]; exact e.apply_symm_apply (s : F)
      refine ⟨r, LinearEquiv.ext fun ⟨x, y⟩ ↦ g.injective ?_⟩
      have h1 := DFunLike.congr_fun hblock ((r : F) * x, (r : F) * y)
      have h2 := DFunLike.congr_fun hblock (x, y)
      have hs1 := DFunLike.congr_fun hs_eq (g (x, y))
      have hinv : g⁻¹ (g (x, y)) = (x, y) := g.symm_apply_apply (x, y)
      simp only [mul_apply_eq_comp, hinv, diagSameHom, MonoidHom.coe_mk, OneHom.coe_mk,
        diagLinearEquiv_apply, LinearEquiv.coe_coe] at h1 h2 hs1 ⊢
      rw [← hs1, h1, h2]
      ext <;>
        · simp only [diagLinearEquiv_apply, blockLinearMap_apply, monomialLinearMap_apply,
            ← hr_pow, Units.val_pow_eq_pow_val, mul_pow]
          ring
  · intro hg
    rw [Subgroup.mem_normalizer_iff] at hg ⊢
    have hmem_sylow : ∀ u : Fˣ, IsPGroup p' (Subgroup.zpowers u) → u ∈ sylowUnits F p' := by
      intro u hu
      obtain ⟨Q, hQ⟩ := hu.exists_le_sylow
      rw [sylowUnits_eq_of_isSylow F p' Q] at hQ
      exact hQ (Subgroup.mem_zpowers u)
    intro h
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hS : g * diagSameHom p F r * g⁻¹ ∈ SSubgroup p F :=
        (hg (diagSameHom p F r)).mp ⟨r, rfl⟩
      rcases hS with ⟨s, hs_eq⟩
      refine ⟨s, hmem_sylow s ?_, hs_eq⟩
      have hord_eq : orderOf s = orderOf r := by
        have h1 : orderOf (diagSameHom p F s) = orderOf (g * diagSameHom p F r * g⁻¹) := by
          rw [hs_eq]
        rw [orderOf_injective (diagSameHom p F) (diagSameHom_injective p F),
          orderOf_conj_eq, orderOf_injective (diagSameHom p F) (diagSameHom_injective p F)] at h1
        exact h1
      rw [IsPGroup.iff_orderOf]
      intro x
      rcases Subgroup.mem_zpowers_iff.mp x.2 with ⟨n, hn⟩
      rw [← Subgroup.orderOf_coe, ← hn]
      obtain ⟨k, hk⟩ :=
        (IsPGroup.iff_orderOf.mp (Classical.arbitrary (Sylow p' Fˣ)).isPGroup) ⟨r, hr⟩
      have hk' : orderOf r = p' ^ k :=
        (Subgroup.orderOf_coe (⟨r, hr⟩ : Classical.arbitrary (Sylow p' Fˣ))).trans hk
      have hdvd : orderOf (s ^ n) ∣ p' ^ k := by
        rw [← hk', ← hord_eq, orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, ← zpow_mul, mul_comm,
          zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
      rcases (Nat.dvd_prime_pow (Fact.out : Nat.Prime p')).mp hdvd with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    · intro hconj
      have hS : g * h * g⁻¹ ∈ SSubgroup p F := Subgroup.map_le_range _ _ hconj
      have hhS : h ∈ SSubgroup p F := (hg h).mpr hS
      rcases hhS with ⟨r, rfl⟩
      rcases hconj with ⟨s, hs, hs_eq⟩
      refine ⟨r, hmem_sylow r ?_, rfl⟩
      have hord_eq : orderOf r = orderOf s := by
        have h1 : orderOf (diagSameHom p F s) = orderOf (g * diagSameHom p F r * g⁻¹) := by
          rw [hs_eq]
        rw [orderOf_injective (diagSameHom p F) (diagSameHom_injective p F),
          orderOf_conj_eq, orderOf_injective (diagSameHom p F) (diagSameHom_injective p F)] at h1
        exact h1.symm
      rw [IsPGroup.iff_orderOf]
      intro x
      rcases Subgroup.mem_zpowers_iff.mp x.2 with ⟨n, hn⟩
      rw [← Subgroup.orderOf_coe, ← hn]
      obtain ⟨k, hk⟩ :=
        (IsPGroup.iff_orderOf.mp (Classical.arbitrary (Sylow p' Fˣ)).isPGroup) ⟨s, hs⟩
      have hk' : orderOf s = p' ^ k :=
        (Subgroup.orderOf_coe (⟨s, hs⟩ : Classical.arbitrary (Sylow p' Fˣ))).trans hk
      have hdvd : orderOf (r ^ n) ∣ p' ^ k := by
        rw [← hk', ← hord_eq, orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, ← zpow_mul, mul_comm,
          zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
      rcases (Nat.dvd_prime_pow (Fact.out : Nat.Prime p')).mp hdvd with ⟨a, _, ha⟩
      exact ⟨a, ha⟩

/-- `Lemma lem:yoshiara` (part (b)): an invertible `ZMod p`-linear map
`g : (F × F) ≃ₗ[ZMod p] (F × F)` centralizes `S_R` (equivalently `S`) if and only if there exist
`c₁, c₂, c₃, c₄ : F` such that `g (x, y) = (c₁ * x + c₂ * y, c₃ * x + c₄ * y)`. -/
theorem mem_centralizer_SRSubgroup_iff {p m p' : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime p')]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (hm : 0 < m)
    (hzsig : Nat.IsZsigmondyPrime p m p') (g : (F × F) ≃ₗ[ZMod p] (F × F)) :
    g ∈ Subgroup.centralizer (SRSubgroup p F p' : Set _) ↔
      ∃ c₁ c₂ c₃ c₄ : F,
        (g : (F × F) →ₗ[ZMod p] (F × F)) =
          blockLinearMap (mulByLinearMap p F c₁) (mulByLinearMap p F c₂)
            (mulByLinearMap p F c₃) (mulByLinearMap p F c₄) := by
  classical
  constructor
  · intro hcent
    have hnorm : g ∈ Subgroup.normalizer (SRSubgroup p F p') :=
      Subgroup.centralizer_le_normalizer _ hcent
    obtain ⟨c₁, c₂, c₃, c₄, j, hg⟩ :=
      (mem_normalizer_SRSubgroup_iff hcard hm hzsig g).mp hnorm
    have hp'_dvd_units : p' ∣ Fintype.card Fˣ := by
      rw [Fintype.card_units, hcard]; exact hzsig.dvd
    let R : Sylow p' Fˣ := Classical.arbitrary (Sylow p' Fˣ)
    have hp'_dvd_R : p' ∣ Fintype.card R := by
      have hnot : ¬ p' ∣ (R : Subgroup Fˣ).index := Sylow.not_dvd_index R
      have hmul := Subgroup.card_mul_index (R : Subgroup Fˣ)
      rw [← Nat.card_eq_fintype_card, ← hmul, Nat.card_eq_fintype_card] at hp'_dvd_units
      exact ((Fact.out : Nat.Prime p').dvd_mul.mp hp'_dvd_units).resolve_right hnot
    obtain ⟨r₀, hr₀_ord⟩ := exists_prime_orderOf_dvd_card p' hp'_dvd_R
    have hcomm := DFunLike.congr_fun
      (Subgroup.mem_centralizer_iff.mp hcent _ ⟨(r₀ : Fˣ), r₀.2, rfl⟩) (1, 0)
    have hcomm2 := DFunLike.congr_fun
      (Subgroup.mem_centralizer_iff.mp hcent _ ⟨(r₀ : Fˣ), r₀.2, rfl⟩) (0, 1)
    have hexists : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 ∨ c₄ ≠ 0 := by
      by_contra! hall
      rcases hall with ⟨rfl, rfl, rfl, rfl⟩
      have h10 : g (1, 0) = (0, 0) := by
        have := DFunLike.congr_fun hg (1, 0)
        simp only [LinearEquiv.coe_coe, blockLinearMap_apply, monomialLinearMap_apply,
          zero_mul, add_zero] at this
        exact this
      exact one_ne_zero (congrArg Prod.fst (g.injective (h10.trans (map_zero g).symm)))
    have hr_pow : ((r₀ : Fˣ) : F) ^ (p ^ j.val) = ((r₀ : Fˣ) : F) := by
      have h1 := congrArg Prod.fst hcomm
      have h2 := congrArg Prod.snd hcomm
      have h3 := congrArg Prod.fst hcomm2
      have h4 := congrArg Prod.snd hcomm2
      have hg1 := DFunLike.congr_fun hg (((r₀ : Fˣ) : F), 0)
      have hg2 := DFunLike.congr_fun hg (1, 0)
      have hg3 := DFunLike.congr_fun hg (0, ((r₀ : Fˣ) : F))
      have hg4 := DFunLike.congr_fun hg (0, 1)
      simp only [mul_apply_eq_comp, diagSameHom, MonoidHom.coe_mk, OneHom.coe_mk,
        diagLinearEquiv_apply, mul_one, mul_zero, LinearEquiv.coe_coe, blockLinearMap_apply,
        monomialLinearMap_apply, zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero),
        one_pow] at h1 h2 h3 h4 hg1 hg2 hg3 hg4
      rw [hg1, hg2] at h1 h2
      rw [hg3, hg4] at h3 h4
      simp only [diagLinearEquiv_apply, add_zero, zero_add] at h1 h2 h3 h4
      rcases hexists with h | h | h | h
      · exact mul_left_cancel₀ h (h1.symm.trans (mul_comm _ _))
      · exact mul_left_cancel₀ h (h3.symm.trans (mul_comm _ _))
      · exact mul_left_cancel₀ h (h2.symm.trans (mul_comm _ _))
      · exact mul_left_cancel₀ h (h4.symm.trans (mul_comm _ _))
    have hu_eq : (r₀ : Fˣ) ^ (p ^ j.val) = (r₀ : Fˣ) ^ 1 := by
      rw [pow_one]; exact Units.ext (by simpa using hr_pow)
    have hord_dvd : orderOf (r₀ : Fˣ) ∣ p ^ j.val - 1 := by
      have h1 : (r₀ : Fˣ) ^ (p ^ j.val - 1) = 1 := by
        apply mul_right_cancel (b := (r₀ : Fˣ))
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : Nat.Prime p).pos),
          one_mul]
        simpa using hu_eq
      exact orderOf_dvd_of_pow_eq_one h1
    rw [Subgroup.orderOf_coe, hr₀_ord] at hord_dvd
    have hval0 : j.val = 0 := by
      by_contra hne
      exact hzsig.not_dvd_of_lt (by omega) j.isLt hord_dvd
    refine ⟨c₁, c₂, c₃, c₄, LinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩
    have h := DFunLike.congr_fun hg (x, y)
    simpa [hval0] using h
  · rintro ⟨c₁, c₂, c₃, c₄, hg⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨r, _, rfl⟩
    ext ⟨x, y⟩ <;>
      · have h1 := DFunLike.congr_fun hg ((r : F) * x, (r : F) * y)
        have h2 := DFunLike.congr_fun hg (x, y)
        simp only [mul_apply_eq_comp, diagSameHom, MonoidHom.coe_mk, OneHom.coe_mk,
          diagLinearEquiv_apply, LinearEquiv.coe_coe, blockLinearMap_apply,
          mulByLinearMap_apply] at h1 h2 ⊢
        rw [h1, h2]
        simp only [diagLinearEquiv_apply]
        ring

/-- `Lemma lem:yoshiara` (part (b), equality of centralizers): `C_GL(S_R) = C_GL(S)`. -/
theorem centralizer_SRSubgroup_eq_centralizer_SSubgroup {p m p' : ℕ} [Fact (Nat.Prime p)]
    [Fact (Nat.Prime p')] {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (hm : 0 < m) (hzsig : Nat.IsZsigmondyPrime p m p') :
    Subgroup.centralizer (SRSubgroup p F p' : Set ((F × F) ≃ₗ[ZMod p] (F × F))) =
      Subgroup.centralizer (SSubgroup p F : Set ((F × F) ≃ₗ[ZMod p] (F × F))) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨c₁, c₂, c₃, c₄, hblock⟩ :=
      (mem_centralizer_SRSubgroup_iff hcard hm hzsig g).mp hg
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨r, rfl⟩
    ext ⟨x, y⟩ <;>
      · have h1 := DFunLike.congr_fun hblock ((r : F) * x, (r : F) * y)
        have h2 := DFunLike.congr_fun hblock (x, y)
        simp only [mul_apply_eq_comp, diagSameHom, MonoidHom.coe_mk, OneHom.coe_mk,
          diagLinearEquiv_apply, LinearEquiv.coe_coe, blockLinearMap_apply,
          mulByLinearMap_apply] at h1 h2 ⊢
        rw [h1, h2]
        simp only [diagLinearEquiv_apply]
        ring
  · exact Subgroup.centralizer_le (Subgroup.map_le_range _ _)

end MonomialExpansionAndYoshiara

end Papers.arxiv_2207_13497
