module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammu E. Antony, Sathasivam K, Viji Z.
   Thomas, "Invariance of Schur multiplier, Bogomolov multiplier and the minimal number of
   generators under a variant of isoclinism", arXiv:2207.06005,
   https://arxiv.org/abs/2207.06005. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06005.Defs
public import PaperLib.GroupTheory.ExteriorPower.NonabelianTensor

/-!
# Preliminary Defining Relations and Structural Identities for $G \otimes^q G$

This module formalizes Section 2 (`Preliminary Results`) of Antony, Sathasivam, and Thomas
(`arXiv:2207.06005`, `AKTQBogo9.tex`):

1. **Defining relations and the $q = 0$ bridge** (Eqs. (1)–(6), `AKTQBogo9.tex:89–106`):
   explicit restatement of the six defining relations in `NonabelianTensorSquareMod q G`
   (including the $\prod_{i=1}^{q-1}$ product over `List.range' 1 (q - 1)`), reduction of
   `IsTensorModHom q f d` for $q > 0$ and for $q = 0$, the canonical isomorphism
   `tensorSquareModZeroMulEquiv` identifying $G \otimes^0 G$ with the Brown–Loday non-abelian
   tensor square `Group.NonabelianTensorProduct (MulAut.conj) (MulAut.conj)`, and the natural
   homomorphisms `naturalTensorHom` and `naturalTensorHomOfTensorProduct`.
2. **Structural identities** (Lemma 2.2, `AKTQBogo9.tex:113–143`, parts `(i)`–`(xiii)`): centrality
   and commutativity of $\nabla^q(G)$ and $\Delta^q(G)$ with the image of $G \otimes G$, exponent
   divisibility $\exp(\nabla^q(G)) \mid q$ for $q > 0$, trivial $G$-action on $\nabla^q(G)$ and
   $\Delta^q(G)$, commutator identity on pure tensors, inversion of symmetric products, expansion
   of $(gg_1) \otimes^q (gg_1)$ and $\Delta^q(G) \le \nabla^q(G)$, commuting integer-power laws,
   Peiffer identity, odd-$q$ commuting multiplicativity of `diagMod`, symmetric-product power law,
   vanishing on `[G, G]`, diagonal inversion identities, and `diagMod q 1 = 1`.
3. **Non-triviality witnesses**: explicit separation witnesses on `Equiv.Perm (Fin 3)`,
   `Equiv.Perm (Fin 4)`, `DihedralGroup 4`, `Multiplicative (ZMod 2)`, and
   `Multiplicative (ZMod 3)`.

## Main declarations

- `Papers.«arxiv-2207.06005».tensorMod_defining_relations`, `diagMod_mul_expansion`,
  `Papers.«arxiv-2207.06005».tensorSquareModZeroMulEquiv`,
  `Papers.«arxiv-2207.06005».naturalTensorHom`,
  `Papers.«arxiv-2207.06005».naturalTensorHomOfTensorProduct`,
  `Papers.«arxiv-2207.06005».naturalTensorHom_tensorMod`,
  `Papers.«arxiv-2207.06005».naturalTensorHom_diagMod`
- `Papers.«arxiv-2207.06005».nablaMod_commute_naturalTensorHom_range`,
  `Papers.«arxiv-2207.06005».deltaMod_commute_naturalTensorHom_range`,
  `Papers.«arxiv-2207.06005».nablaMod_commute_naturalTensorHomOfTensorProduct_range`,
  `Papers.«arxiv-2207.06005».deltaMod_commute_naturalTensorHomOfTensorProduct_range`,
  `Papers.«arxiv-2207.06005».commute_tensorMod_diag_and_symm`,
  `Papers.«arxiv-2207.06005».exponent_nablaMod_dvd_pos`,
  `Papers.«arxiv-2207.06005».smul_mem_nablaMod_eq`,
  `Papers.«arxiv-2207.06005».commutator_tensorMod_eq`,
  `Papers.«arxiv-2207.06005».inv_symmProd_inv_left`,
  `Papers.«arxiv-2207.06005».tensorMod_mul_diag`,
  `Papers.«arxiv-2207.06005».tensorMod_zpow_of_commute`,
  `Papers.«arxiv-2207.06005».conj_tensorMod_eq_commutator_smul`,
  `Papers.«arxiv-2207.06005».diagMod_mul_of_odd_of_commute_eq`,
  `Papers.«arxiv-2207.06005».symmProd_zpow_right`,
  `Papers.«arxiv-2207.06005».tensorMod_mem_commutator_eq_one`,
  `Papers.«arxiv-2207.06005».tensorMod_inv_diag_laws`,
  `Papers.«arxiv-2207.06005».diagMod_one_eq_one`

## Source correspondence

- `AKTQBogo9.tex`, Section 2 (Definition 2.1, Eqs. (1)–(6) at `AKTQBogo9.tex:87–107`, and
  Lemma 2.2 parts `(i)`–`(xiii)` at `AKTQBogo9.tex:113–143`).
-/

public section

namespace Papers.arxiv_2207_06005

open Subgroup Group.NonabelianTensorMod
open scoped commutatorElement

/-! ## 1. Defining Relations and the $q = 0$ Natural Homomorphism -/

section DefiningRelations

private lemma diagMod_mul_prod_range'_eq_range (q : ℕ) {G Q : Type*} [Group G] [Group Q]
    (f : G → G → Q) (g g₁ : G) :
    ((List.range' 1 (q - 1)).map fun i : ℕ ↦
      f g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + (i : ℤ)) * g₁ *
        (g ^ ((1 : ℤ) - (q : ℤ) + (i : ℤ)))⁻¹) ^ i)).prod =
    ((List.range (q - 1)).map fun j : ℕ ↦
      f g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
        (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod := by
  rw [List.range'_eq_map_range, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_comm 1 j]

section
variable {q : ℕ} {G : Type*} [Group G]

/-- Left crossed-derivation relation for pure tensors in $G \otimes^q G$. -/
theorem tensorMod_left_derivation (g g₁ h : G) :
    tensorMod q (g * g₁) h =
      tensorMod q (g * g₁ * g⁻¹) (g * h * g⁻¹) * tensorMod q g h :=
  tensorMod_mul_left g g₁ h

/-- Right crossed-derivation relation for pure tensors in $G \otimes^q G$. -/
theorem tensorMod_right_derivation (g h h₁ : G) :
    tensorMod q g (h * h₁) =
      tensorMod q g h * tensorMod q (h * g * h⁻¹) (h * h₁ * h⁻¹) :=
  tensorMod_mul_right g h h₁

/-- Conjugation relation of a power-diagonal generator on a pure tensor in $G \otimes^q G$. -/
theorem diagMod_conj_tensorMod_eq (g g₁ h₁ : G) :
    diagMod q g * tensorMod q g₁ h₁ * (diagMod q g)⁻¹ =
      tensorMod q (g ^ q * g₁ * (g ^ q)⁻¹) (g ^ q * h₁ * (g ^ q)⁻¹) :=
  diagMod_conj_tensorMod g g₁ h₁

/-- Multiplicative expansion of `diagMod q (g * g₁)` over `i ∈ [1, q)`. -/
theorem diagMod_mul_expansion (g g₁ : G) :
    diagMod q (g * g₁) = diagMod q g * ((List.range' 1 (q - 1)).map fun i : ℕ ↦
      tensorMod q g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + (i : ℤ)) * g₁ *
        (g ^ ((1 : ℤ) - (q : ℤ) + (i : ℤ)))⁻¹) ^ i)).prod * diagMod q g₁ := by
  rw [diagMod_mul, diagMod_mul_prod_range'_eq_range]

/-- Commutator relation between two power-diagonal generators in $G \otimes^q G$. -/
theorem commutator_diagMod_eq (g g₁ : G) :
    ⁅diagMod q g, diagMod q g₁⁆ = tensorMod q (g ^ q) (g₁ ^ q) :=
  commutatorElement_diagMod g g₁

/-- Power-diagonal generator evaluated on a commutator equals a $q$-th tensor power. -/
theorem diagMod_commutator_eq (g h : G) :
    diagMod q ⁅g, h⁆ = (tensorMod q g h) ^ q :=
  diagMod_commutator g h

/-- Combined statement of all six defining relations of `NonabelianTensorSquareMod q G`. -/
theorem tensorMod_defining_relations :
    (∀ g g₁ h : G, tensorMod q (g * g₁) h =
      tensorMod q (g * g₁ * g⁻¹) (g * h * g⁻¹) * tensorMod q g h) ∧
    (∀ g h h₁ : G, tensorMod q g (h * h₁) =
      tensorMod q g h * tensorMod q (h * g * h⁻¹) (h * h₁ * h⁻¹)) ∧
    (∀ g g₁ h₁ : G, diagMod q g * tensorMod q g₁ h₁ * (diagMod q g)⁻¹ =
      tensorMod q (g ^ q * g₁ * (g ^ q)⁻¹) (g ^ q * h₁ * (g ^ q)⁻¹)) ∧
    (∀ g g₁ : G, diagMod q (g * g₁) = diagMod q g * ((List.range' 1 (q - 1)).map fun i : ℕ ↦
      tensorMod q g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + (i : ℤ)) * g₁ *
        (g ^ ((1 : ℤ) - (q : ℤ) + (i : ℤ)))⁻¹) ^ i)).prod * diagMod q g₁) ∧
    (∀ g g₁ : G, ⁅diagMod q g, diagMod q g₁⁆ = tensorMod q (g ^ q) (g₁ ^ q)) ∧
    (∀ g h : G, diagMod q ⁅g, h⁆ = (tensorMod q g h) ^ q) :=
  ⟨tensorMod_left_derivation, tensorMod_right_derivation, diagMod_conj_tensorMod_eq,
    diagMod_mul_expansion, commutator_diagMod_eq, diagMod_commutator_eq⟩

end

/-- For positive modulus `q > 0`, `IsTensorModHom q f d` is equivalent to the six defining
relations indexed via `List.range' 1 (q - 1)`. -/
theorem isTensorModHom_iff_of_pos {q : ℕ} (hq : 0 < q) {G Q : Type*} [Group G] [Group Q]
    (f : G → G → Q) (d : G → Q) :
    IsTensorModHom q f d ↔
      (∀ g g₁ h : G, f (g * g₁) h = f (g * g₁ * g⁻¹) (g * h * g⁻¹) * f g h) ∧
      (∀ g h h₁ : G, f g (h * h₁) = f g h * f (h * g * h⁻¹) (h * h₁ * h⁻¹)) ∧
      (∀ g g₁ h₁ : G, d g * f g₁ h₁ * (d g)⁻¹ =
        f (g ^ q * g₁ * (g ^ q)⁻¹) (g ^ q * h₁ * (g ^ q)⁻¹)) ∧
      (∀ g g₁ : G, d (g * g₁) = d g * ((List.range' 1 (q - 1)).map fun i : ℕ ↦
        f g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + (i : ℤ)) * g₁ *
          (g ^ ((1 : ℤ) - (q : ℤ) + (i : ℤ)))⁻¹) ^ i)).prod * d g₁) ∧
      (∀ g g₁ : G, ⁅d g, d g₁⁆ = f (g ^ q) (g₁ ^ q)) ∧
      (∀ g h : G, d ⁅g, h⁆ = (f g h) ^ q) := by
  rw [isTensorModHom_iff]
  have hne : q ≠ 0 := Nat.ne_of_gt hq
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, _⟩ ↦ ⟨h1, h2, h3, fun g g₁ ↦ ?_, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, fun g g₁ ↦ ?_, h5, h6, fun h0 ↦ absurd h0 hne⟩⟩
  · rw [diagMod_mul_prod_range'_eq_range, h4]
  · rw [← diagMod_mul_prod_range'_eq_range, h4]

/-- At `q = 0`, every power-diagonal generator `diagMod 0 g` is trivial. -/
theorem diagMod_zero (G : Type*) [Group G] (g : G) : diagMod 0 g = 1 :=
  diagMod_zero_eq_one g

/-- At `q = 0`, `IsTensorModHom 0 f (fun _ ↦ 1)` reduces strictly to the two Brown–Loday
crossed-pairing identities. -/
theorem isTensorModHom_zero_const_one_iff {G Q : Type*} [Group G] [Group Q] (f : G → G → Q) :
    IsTensorModHom 0 f (fun _ ↦ (1 : Q)) ↔
      (∀ g g₁ h : G, f (g * g₁) h = f (g * g₁ * g⁻¹) (g * h * g⁻¹) * f g h) ∧
      (∀ g h h₁ : G, f g (h * h₁) = f g h * f (h * g * h⁻¹) (h * h₁ * h⁻¹)) := by
  rw [isTensorModHom_iff]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun g g₁ h₁ ↦ ?_,
    fun g g₁ ↦ ?_, fun g g₁ ↦ ?_, fun g h ↦ ?_, fun _ _ ↦ rfl⟩⟩
  · simp only [pow_zero, one_mul, inv_one, mul_one]
  · simp only [Nat.zero_sub, List.range_zero, List.map_nil, List.prod_nil, mul_one]
  · simp only [pow_zero, commutatorElement_self]
    have hmul := h1 1 1 1
    simp only [mul_one, inv_one] at hmul
    exact (left_eq_mul.mp hmul).symm
  · simp only [pow_zero]

/-- Two homomorphisms out of `NonabelianTensorSquareMod 0 G` agree iff they agree on all
pure tensors `tensorMod 0 g h`. -/
theorem tensorMod_zero_hom_ext {G Q : Type*} [Group G] [Group Q]
    {Φ Ψ : NonabelianTensorSquareMod 0 G →* Q}
    (ht : ∀ g h : G, Φ (tensorMod 0 g h) = Ψ (tensorMod 0 g h)) : Φ = Ψ :=
  tensorMod_hom_ext ht fun g ↦ by rw [diagMod_zero, map_one, map_one]

/-- Any subgroup of `NonabelianTensorSquareMod 0 G` containing all pure tensors `tensorMod 0 g h`
equals `⊤`. -/
theorem tensorSquareMod_zero_subgroup_eq_top {G : Type*} [Group G]
    {S : Subgroup (NonabelianTensorSquareMod 0 G)} (ht : ∀ g h : G, tensorMod 0 g h ∈ S) :
    S = ⊤ :=
  tensorSquareMod_subgroup_eq_top ht fun g ↦ by rw [diagMod_zero]; exact S.one_mem

/-- The pure-tensor map `(g, h) ↦ tensorMod q g h` with trivial diagonal component satisfies
`IsTensorModHom 0`. -/
theorem isTensorModHom_zero_tensorMod (q : ℕ) (G : Type*) [Group G] :
    IsTensorModHom 0 (tensorMod (G := G) q) (fun _ ↦ (1 : NonabelianTensorSquareMod q G)) :=
  (isTensorModHom_zero_const_one_iff (tensorMod (G := G) q)).mpr
    ⟨tensorMod_mul_left, tensorMod_mul_right⟩

/-- Canonical natural homomorphism $G \otimes^0 G \to_* G \otimes^q G$ induced by sending
$g \otimes^0 h \mapsto g \otimes^q h$ and $\{g\}_0 \mapsto 1$. -/
def naturalTensorHom (q : ℕ) (G : Type*) [Group G] :
    NonabelianTensorSquareMod 0 G →* NonabelianTensorSquareMod q G :=
  liftTensorMod 0 (tensorMod q) (fun _ ↦ 1) (isTensorModHom_zero_tensorMod q G)

/-- Definitional unfolding equality for `naturalTensorHom`. -/
lemma naturalTensorHom_def (q : ℕ) (G : Type*) [Group G] :
    naturalTensorHom q G =
      liftTensorMod 0 (tensorMod q) (fun _ ↦ 1) (isTensorModHom_zero_tensorMod q G) := by rfl

section
variable {q : ℕ} {G : Type*} [Group G]

/-- `naturalTensorHom q G` maps each pure tensor `tensorMod 0 g h` to `tensorMod q g h`. -/
@[simp, grind =]
theorem naturalTensorHom_tensorMod (g h : G) :
    naturalTensorHom q G (tensorMod 0 g h) = tensorMod q g h :=
  liftTensorMod_tensorMod _ _ _ g h

/-- `naturalTensorHom q G` maps every $0$-diagonal generator `diagMod 0 g` to `1`. -/
theorem naturalTensorHom_diagMod (g : G) :
    naturalTensorHom q G (diagMod 0 g) = 1 :=
  liftTensorMod_diagMod _ _ _ g

/-- Equivariance of `naturalTensorHom q G` under the conjugation $G$-action. -/
theorem naturalTensorHom_smul (x : G) (t : NonabelianTensorSquareMod 0 G) :
    naturalTensorHom q G (x • t) = x • naturalTensorHom q G t := by
  have hcomp : (naturalTensorHom q G).comp (conjAutTensorMod 0 x).toMonoidHom =
      (conjAutTensorMod q x).toMonoidHom.comp (naturalTensorHom q G) :=
    tensorMod_zero_hom_ext fun g h ↦ by
      change naturalTensorHom q G (x • tensorMod 0 g h) =
        x • naturalTensorHom q G (tensorMod 0 g h)
      simp
  exact DFunLike.congr_fun hcomp t

/-- Every pure tensor `tensorMod q a b` lies in `(naturalTensorHom q G).range`. -/
theorem tensorMod_mem_naturalTensorHom_range (a b : G) :
    tensorMod q a b ∈ (naturalTensorHom q G).range :=
  ⟨tensorMod 0 a b, naturalTensorHom_tensorMod a b⟩

end

/-- At `q = 0`, `naturalTensorHom 0 G` is the identity homomorphism. -/
@[simp]
theorem naturalTensorHom_zero_eq_id (G : Type*) [Group G] :
    naturalTensorHom 0 G = MonoidHom.id (NonabelianTensorSquareMod 0 G) :=
  tensorMod_zero_hom_ext fun g h ↦ by simp

/-- Compatibility of `naturalTensorHom` with the boundary homomorphisms `etaPre`. -/
theorem etaPre_comp_naturalTensorHom (q : ℕ) (G : Type*) [Group G] :
    (etaPre q G).comp (naturalTensorHom q G) = etaPre 0 G :=
  tensorMod_zero_hom_ext fun g h ↦ by simp

/-- The image of `naturalTensorHom q G` is the subgroup generated by pure tensors
`tensorMod q a b`. -/
theorem range_naturalTensorHom_eq_closure (q : ℕ) (G : Type*) [Group G] :
    (naturalTensorHom q G).range = Subgroup.closure {t | ∃ a b : G, t = tensorMod q a b} := by
  apply le_antisymm
  · rw [MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap]
    refine le_of_eq (tensorSquareMod_zero_subgroup_eq_top (G := G) fun a b ↦ ?_).symm
    rw [Subgroup.mem_comap, naturalTensorHom_tensorMod]
    exact Subgroup.subset_closure ⟨a, b, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    exact tensorMod_mem_naturalTensorHom_range a b

private lemma isTensorModHom_zero_tprod_conj (G : Type*) [Group G] :
    IsTensorModHom 0
      (Group.NonabelianTensorProduct.tprod (MulAut.conj (G := G)) (MulAut.conj (G := G)))
      (fun _ ↦ (1 : Group.NonabelianTensorProduct (MulAut.conj (G := G))
        (MulAut.conj (G := G)))) := by
  rw [isTensorModHom_zero_const_one_iff]
  refine ⟨fun g g₁ h ↦ ?_, fun g h h₁ ↦ ?_⟩
  · simpa only [MulAut.conj_apply] using
      Group.NonabelianTensorProduct.tprod_mul_left
        (φ := MulAut.conj (G := G)) (ψ := MulAut.conj (G := G)) g g₁ h
  · simpa only [MulAut.conj_apply] using
      Group.NonabelianTensorProduct.tprod_mul_right
        (φ := MulAut.conj (G := G)) (ψ := MulAut.conj (G := G)) g h h₁

private lemma isNonabelianTensorMap_conj_tensorMod (G : Type*) [Group G] :
    Group.IsNonabelianTensorMap (MulAut.conj (G := G)) (MulAut.conj (G := G))
      (tensorMod (G := G) 0) := by
  rw [Group.isNonabelianTensorMap_iff]
  refine ⟨fun g g₁ h ↦ ?_, fun g h h₁ ↦ ?_⟩
  · simpa only [MulAut.conj_apply] using tensorMod_mul_left (q := 0) g g₁ h
  · simpa only [MulAut.conj_apply] using tensorMod_mul_right (q := 0) g h h₁

/-- Canonical isomorphism identifying `NonabelianTensorSquareMod 0 G` with the Brown–Loday
non-abelian tensor square `Group.NonabelianTensorProduct (MulAut.conj) (MulAut.conj)`. -/
def tensorSquareModZeroMulEquiv (G : Type*) [Group G] :
    NonabelianTensorSquareMod 0 G ≃*
      Group.NonabelianTensorProduct (MulAut.conj (G := G)) (MulAut.conj (G := G)) where
  toFun := liftTensorMod 0
    (Group.NonabelianTensorProduct.tprod (MulAut.conj (G := G)) (MulAut.conj (G := G)))
    (fun _ ↦ 1) (isTensorModHom_zero_tprod_conj G)
  invFun := Group.NonabelianTensorProduct.lift (tensorMod (G := G) 0)
    (isNonabelianTensorMap_conj_tensorMod G)
  left_inv x := by
    have hL : (Group.NonabelianTensorProduct.lift (tensorMod (G := G) 0)
          (isNonabelianTensorMap_conj_tensorMod G)).comp
          (liftTensorMod 0
            (Group.NonabelianTensorProduct.tprod (MulAut.conj (G := G)) (MulAut.conj (G := G)))
            (fun _ ↦ 1) (isTensorModHom_zero_tprod_conj G)) = MonoidHom.id _ :=
      tensorMod_zero_hom_ext fun g h ↦ by simp
    exact DFunLike.congr_fun hL x
  right_inv y := by
    have hR : (liftTensorMod 0
          (Group.NonabelianTensorProduct.tprod (MulAut.conj (G := G)) (MulAut.conj (G := G)))
          (fun _ ↦ 1) (isTensorModHom_zero_tprod_conj G)).comp
          (Group.NonabelianTensorProduct.lift (tensorMod (G := G) 0)
            (isNonabelianTensorMap_conj_tensorMod G)) = MonoidHom.id _ :=
      Group.NonabelianTensorProduct.hom_ext fun g h ↦ by simp
    exact DFunLike.congr_fun hR y
  map_mul' := map_mul _

@[simp, grind =]
theorem tensorSquareModZeroMulEquiv_tensorMod {G : Type*} [Group G] (g h : G) :
    tensorSquareModZeroMulEquiv G (tensorMod 0 g h) =
      Group.NonabelianTensorProduct.tprod (MulAut.conj (G := G)) (MulAut.conj (G := G)) g h := by
  simp [tensorSquareModZeroMulEquiv]

/-- At `q = 0`, `tensorSquareModZeroMulEquiv G` maps `diagMod 0 g` to `1`. -/
theorem tensorSquareModZeroMulEquiv_diagMod {G : Type*} [Group G] (g : G) :
    tensorSquareModZeroMulEquiv G (diagMod 0 g) = 1 := by
  simp [tensorSquareModZeroMulEquiv]

@[simp, grind =]
theorem tensorSquareModZeroMulEquiv_symm_tprod {G : Type*} [Group G] (g h : G) :
    (tensorSquareModZeroMulEquiv G).symm
        (Group.NonabelianTensorProduct.tprod (MulAut.conj (G := G)) (MulAut.conj (G := G)) g h) =
      tensorMod 0 g h := by
  simp [tensorSquareModZeroMulEquiv]

/-- Canonical natural homomorphism from the Brown–Loday non-abelian tensor square
`Group.NonabelianTensorProduct (MulAut.conj) (MulAut.conj)` into `NonabelianTensorSquareMod q G`.
-/
def naturalTensorHomOfTensorProduct (q : ℕ) (G : Type*) [Group G] :
    Group.NonabelianTensorProduct (MulAut.conj (G := G)) (MulAut.conj (G := G)) →*
      NonabelianTensorSquareMod q G :=
  (naturalTensorHom q G).comp (tensorSquareModZeroMulEquiv G).symm.toMonoidHom

/-- Definitional unfolding equality for `naturalTensorHomOfTensorProduct`. -/
lemma naturalTensorHomOfTensorProduct_def (q : ℕ) (G : Type*) [Group G] :
    naturalTensorHomOfTensorProduct q G =
      (naturalTensorHom q G).comp (tensorSquareModZeroMulEquiv G).symm.toMonoidHom := by
  rfl

@[simp, grind =]
theorem naturalTensorHomOfTensorProduct_tprod {q : ℕ} {G : Type*} [Group G] (g h : G) :
    naturalTensorHomOfTensorProduct q G
        (Group.NonabelianTensorProduct.tprod (MulAut.conj (G := G)) (MulAut.conj (G := G)) g h) =
      tensorMod q g h := by
  simp [naturalTensorHomOfTensorProduct]

/-- Factorization of `naturalTensorHomOfTensorProduct q G` through `tensorSquareModZeroMulEquiv G`.
-/
theorem naturalTensorHomOfTensorProduct_comp_tensorSquareModZeroMulEquiv (q : ℕ) (G : Type*)
    [Group G] :
    (naturalTensorHomOfTensorProduct q G).comp (tensorSquareModZeroMulEquiv G).toMonoidHom =
      naturalTensorHom q G :=
  tensorMod_zero_hom_ext fun g h ↦ by simp

/-- The image of `naturalTensorHomOfTensorProduct q G` equals `(naturalTensorHom q G).range`. -/
theorem range_naturalTensorHomOfTensorProduct_eq (q : ℕ) (G : Type*) [Group G] :
    (naturalTensorHomOfTensorProduct q G).range = (naturalTensorHom q G).range := by
  have htop : (tensorSquareModZeroMulEquiv G).symm.toMonoidHom.range = ⊤ :=
    MonoidHom.range_eq_top.mpr (MulEquiv.surjective _)
  rw [naturalTensorHomOfTensorProduct_def, MonoidHom.range_comp, htop, ← MonoidHom.range_eq_map]

/-- Compatibility of `naturalTensorHomOfTensorProduct` with the boundary homomorphisms
`etaPre` and `Group.NonabelianTensorProduct.boundaryLeft`. -/
theorem etaPre_comp_naturalTensorHomOfTensorProduct (q : ℕ) (G : Type*) [Group G] :
    (etaPre q G).comp (naturalTensorHomOfTensorProduct q G) =
      Group.NonabelianTensorProduct.boundaryLeft (MulAut.conj (G := G)) (MulAut.conj (G := G)) :=
  Group.NonabelianTensorProduct.hom_ext fun g h ↦ by
    simp only [MonoidHom.comp_apply, naturalTensorHomOfTensorProduct_tprod, etaPre_tensorMod,
      Group.NonabelianTensorProduct.boundaryLeft_tprod, MulAut.conj_apply]
    group

end DefiningRelations

/-! ## 2. Structural Identities in $G \otimes^q G$ -/

section StructuralIdentities

/-- Every element of $\nabla^q(G)$ commutes with the image of `naturalTensorHom q G`. -/
theorem nablaMod_commute_naturalTensorHom_range {q : ℕ} {G : Type*} [Group G]
    {x y : NonabelianTensorSquareMod q G} (hx : x ∈ nablaMod q G)
    (hy : y ∈ (naturalTensorHom q G).range) : Commute x y := by
  obtain ⟨t, rfl⟩ := hy
  exact (Subgroup.mem_center_iff.mp (nablaMod_le_center hx) (naturalTensorHom q G t)).symm

/-- Every element of $\Delta^q(G)$ commutes with the image of `naturalTensorHom q G`. -/
theorem deltaMod_commute_naturalTensorHom_range {q : ℕ} {G : Type*} [Group G]
    {x y : NonabelianTensorSquareMod q G} (hx : x ∈ deltaMod q G)
    (hy : y ∈ (naturalTensorHom q G).range) : Commute x y := by
  obtain ⟨t, rfl⟩ := hy
  exact (Subgroup.mem_center_iff.mp (deltaMod_le_center hx) (naturalTensorHom q G t)).symm

/-- Every element of $\nabla^q(G)$ commutes with the image of the Brown–Loday tensor square
$G \otimes G$ under `naturalTensorHomOfTensorProduct q G`. -/
theorem nablaMod_commute_naturalTensorHomOfTensorProduct_range {q : ℕ} {G : Type*} [Group G]
    {x y : NonabelianTensorSquareMod q G} (hx : x ∈ nablaMod q G)
    (hy : y ∈ (naturalTensorHomOfTensorProduct q G).range) : Commute x y :=
  nablaMod_commute_naturalTensorHom_range hx
    ((range_naturalTensorHomOfTensorProduct_eq q G) ▸ hy)

/-- Every element of $\Delta^q(G)$ commutes with the image of the Brown–Loday tensor square
$G \otimes G$ under `naturalTensorHomOfTensorProduct q G`. -/
theorem deltaMod_commute_naturalTensorHomOfTensorProduct_range {q : ℕ} {G : Type*} [Group G]
    {x y : NonabelianTensorSquareMod q G} (hx : x ∈ deltaMod q G)
    (hy : y ∈ (naturalTensorHomOfTensorProduct q G).range) : Commute x y :=
  deltaMod_commute_naturalTensorHom_range hx
    ((range_naturalTensorHomOfTensorProduct_eq q G) ▸ hy)

/-- Both diagonal tensors $g \otimes^q g$ and symmetric products
$(g \otimes^q h)(h \otimes^q g)$ commute with all pure tensors $a \otimes^q b$. -/
theorem commute_tensorMod_diag_and_symm (q : ℕ) (G : Type*) [Group G] :
    (∀ g a b : G, ⁅tensorMod q g g, tensorMod q a b⁆ = 1) ∧
    (∀ g h a b : G, ⁅tensorMod q g h * tensorMod q h g, tensorMod q a b⁆ = 1) := by
  refine ⟨fun g a b ↦ ?_, fun g h a b ↦ ?_⟩
  · rw [commutatorElement_eq_one_iff_mul_comm]
    exact (nablaMod_commute_naturalTensorHom_range
      (Subgroup.subset_normalClosure ⟨g, rfl⟩) (tensorMod_mem_naturalTensorHom_range a b)).eq
  · rw [commutatorElement_eq_one_iff_mul_comm]
    exact (deltaMod_commute_naturalTensorHom_range
      (Subgroup.subset_normalClosure ⟨g, h, rfl⟩) (tensorMod_mem_naturalTensorHom_range a b)).eq

/-- $\nabla^q(G)$ is abelian. -/
theorem isMulCommutative_nablaMod (q : ℕ) (G : Type*) [Group G] :
    IsMulCommutative ↥(nablaMod q G) :=
  instIsMulCommutative_nablaMod

/-- $\Delta^q(G)$ is abelian. -/
theorem isMulCommutative_deltaMod (q : ℕ) (G : Type*) [Group G] :
    IsMulCommutative ↥(deltaMod q G) :=
  instIsMulCommutative_deltaMod

/-- For `q > 0`, the exponent of $\nabla^q(G)$ divides `q`. -/
theorem exponent_nablaMod_dvd_pos {q : ℕ} (G : Type*) [Group G] (hq : 0 < q) :
    Monoid.exponent ↥(nablaMod q G) ∣ q := by
  cases q with
  | zero => exact absurd hq (Nat.lt_irrefl 0)
  | succ q => exact exponent_nablaMod_dvd (q + 1) G

/-- Containment $\Delta^q(G) \le \nabla^q(G)$. -/
theorem deltaMod_le_nablaMod_sec2 (q : ℕ) (G : Type*) [Group G] :
    deltaMod q G ≤ nablaMod q G :=
  deltaMod_le_nablaMod

/-- The power-diagonal generator at the identity is trivial: `diagMod q 1 = 1`. -/
theorem diagMod_one_eq_one (q : ℕ) (G : Type*) [Group G] : diagMod q (1 : G) = 1 :=
  diagMod_one

section
variable {G : Type*} [Group G]

/-- $G$ acts trivially by conjugation on $\nabla^q(G)$. -/
theorem smul_mem_nablaMod_eq {q : ℕ} {x : NonabelianTensorSquareMod q G} (hx : x ∈ nablaMod q G)
    (g : G) : g • x = x :=
  smul_eq_self_of_mem_nablaMod hx g

/-- $G$ acts trivially by conjugation on $\Delta^q(G)$. -/
theorem smul_mem_deltaMod_eq {q : ℕ} {x : NonabelianTensorSquareMod q G} (hx : x ∈ deltaMod q G)
    (g : G) : g • x = x :=
  smul_eq_self_of_mem_deltaMod hx g

/-- Commutator identity $[g \otimes^q h, g_1 \otimes^q h_1] = [g, h] \otimes^q [g_1, h_1]$. -/
theorem commutator_tensorMod_eq (q : ℕ) (g h g₁ h₁ : G) :
    ⁅tensorMod q g h, tensorMod q g₁ h₁⁆ = tensorMod q ⁅g, h⁆ ⁅g₁, h₁⁆ :=
  commutatorElement_tensorMod g h g₁ h₁

/-- Inversion law for symmetric products with an inverted left argument:
$((g^{-1} \otimes^q g_1)(g_1 \otimes^q g^{-1}))^{-1} = (g_1 \otimes^q g)(g \otimes^q g_1)$. -/
theorem inv_symmProd_inv_left (q : ℕ) (g g₁ : G) :
    (tensorMod q g⁻¹ g₁ * tensorMod q g₁ g⁻¹)⁻¹ = tensorMod q g₁ g * tensorMod q g g₁ := by
  have hmap : symmProdHom q G g⁻¹ = (symmProdHom q G g)⁻¹ := (symmProdHom q G).map_inv g
  have happ : symmProdHom q G g⁻¹ g₁ = (symmProdHom q G g g₁)⁻¹ := by
    rw [hmap]; rfl
  have hval := congrArg (fun u : ↥(nablaMod q G) ↦ (u⁻¹ : ↥(nablaMod q G)).1) happ
  simp only [inv_inv, Subgroup.coe_inv, coe_symmProdHom_apply] at hval
  rw [hval, (commute_tensorMod_swap g g₁).eq]

/-- Expansion of the diagonal pure tensor $(g g_1) \otimes^q (g g_1)$. -/
theorem tensorMod_mul_diag (q : ℕ) (g g₁ : G) :
    tensorMod q (g * g₁) (g * g₁) =
      tensorMod q g g * tensorMod q g₁ g * tensorMod q g g₁ * tensorMod q g₁ g₁ :=
  tensorMod_mul_self g g₁

/-- Integer-power homogeneity on commuting pairs: if $[g, h] = 1$, then
$g \otimes^q h^n = (g \otimes^q h)^n = g^n \otimes^q h$. -/
theorem tensorMod_zpow_of_commute (q : ℕ) {g h : G} (hgh : ⁅g, h⁆ = 1) (n : ℤ) :
    tensorMod q g (h ^ n) = (tensorMod q g h) ^ n ∧
    tensorMod q (g ^ n) h = (tensorMod q g h) ^ n := by
  have hc : Commute g h := commutatorElement_eq_one_iff_mul_comm.mp hgh
  exact ⟨tensorMod_zpow_right_of_commute hc n, tensorMod_zpow_left_of_commute hc n⟩

/-- Peiffer identity for conjugation of pure tensors:
$(g \otimes^q h)(g_1 \otimes^q h_1)(g \otimes^q h)^{-1} = {}^{[g, h]}(g_1 \otimes^q h_1)$. -/
theorem conj_tensorMod_eq_commutator_smul (q : ℕ) (g h g₁ h₁ : G) :
    tensorMod q g h * tensorMod q g₁ h₁ * (tensorMod q g h)⁻¹ =
      ⁅g, h⁆ • tensorMod q g₁ h₁ :=
  tensorMod_peiffer g h g₁ h₁

/-- Multiplicativity of `diagMod q` on commuting pairs when `q` is odd. -/
theorem diagMod_mul_of_odd_of_commute_eq {q : ℕ} (hq : Odd q) {g h : G} (hgh : ⁅g, h⁆ = 1) :
    diagMod q (g * h) = diagMod q g * diagMod q h :=
  diagMod_mul_of_odd_of_commute hq (commutatorElement_eq_one_iff_mul_comm.mp hgh)

/-- Power law for symmetric products:
$(g \otimes^q h^n)(h^n \otimes^q g) = ((g \otimes^q h)(h \otimes^q g))^n =
(g \otimes^q h)^n (h \otimes^q g)^n$. -/
theorem symmProd_zpow_right (q : ℕ) (g h : G) (n : ℤ) :
    tensorMod q g (h ^ n) * tensorMod q (h ^ n) g = (tensorMod q g h * tensorMod q h g) ^ n ∧
    (tensorMod q g h * tensorMod q h g) ^ n = (tensorMod q g h) ^ n * (tensorMod q h g) ^ n :=
  ⟨tensorMod_mul_swap_zpow_right g h n, mul_zpow_tensorMod_swap g h n⟩

/-- Vanishing on the commutator subgroup: for $x \in [G, G]$, $x \otimes^q x = 1$ and
$(x \otimes^q g)(g \otimes^q x) = 1$ for all $g \in G$. -/
theorem tensorMod_mem_commutator_eq_one (q : ℕ) {x : G} (hx : x ∈ commutator G) :
    tensorMod q x x = 1 ∧ ∀ g : G, tensorMod q x g * tensorMod q g x = 1 :=
  tensorMod_commutator_mem_eq_one hx

/-- Diagonal inversion laws: $g^{-1} \otimes^q g = (g \otimes^q g)^{-1} = g \otimes^q g^{-1}$
and $g^{-1} \otimes^q g^{-1} = g \otimes^q g$. -/
theorem tensorMod_inv_diag_laws (q : ℕ) (g : G) :
    tensorMod q g⁻¹ g = (tensorMod q g g)⁻¹ ∧
    (tensorMod q g g)⁻¹ = tensorMod q g g⁻¹ ∧
    tensorMod q g⁻¹ g⁻¹ = tensorMod q g g :=
  ⟨tensorMod_inv_self_left g, (tensorMod_inv_self_right g).symm, tensorMod_inv_inv g⟩

end

end StructuralIdentities

/-! ## 3. Concrete Non-Triviality Witnesses -/

section Witnesses

/-- In `NonabelianTensorSquareMod q (Equiv.Perm (Fin 3))`, pure tensors on non-commuting
transpositions are nontrivial for every `q : ℕ`. -/
theorem tensorMod_swap_fin3_ne_one (q : ℕ) :
    tensorMod q (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2) ≠ 1 := by
  intro h
  have hc : ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆ = 1 := by
    simpa only [etaPre_tensorMod, map_one] using
      congrArg (etaPre q (Equiv.Perm (Fin 3))) h
  revert hc
  decide

/-- In `NonabelianTensorSquareMod q (DihedralGroup 4)`, the pure tensor of a rotation and a
reflection is nontrivial for every `q : ℕ`. -/
theorem tensorMod_dihedral4_ne_one (q : ℕ) :
    tensorMod q (DihedralGroup.r (1 : ZMod 4)) (DihedralGroup.sr (0 : ZMod 4)) ≠ 1 := by
  intro h
  have hc : ⁅DihedralGroup.r (1 : ZMod 4), DihedralGroup.sr (0 : ZMod 4)⁆ = 1 := by
    simpa only [etaPre_tensorMod, map_one] using congrArg (etaPre q (DihedralGroup 4)) h
  revert hc
  decide

/-- At `q = 2` on `DihedralGroup 4`, `diagMod 2 (DihedralGroup.r 1) ≠ 1`. -/
theorem diagMod_two_dihedral4_ne_one :
    diagMod 2 (DihedralGroup.r (1 : ZMod 4)) ≠ 1 := by
  intro h
  have hp : (DihedralGroup.r (1 : ZMod 4)) ^ 2 = 1 := by
    simpa only [etaPre_diagMod, map_one] using congrArg (etaPre 2 (DihedralGroup 4)) h
  revert hp
  decide

/-- On `Equiv.Perm (Fin 4)`, commutators of pure tensors are genuinely nontrivial for all `q`. -/
theorem commutator_tensorMod_fin4_ne_one (q : ℕ) :
    ⁅tensorMod q (Equiv.swap (0 : Fin 4) 1) (Equiv.swap (1 : Fin 4) 2),
      tensorMod q (Equiv.swap (1 : Fin 4) 2) (Equiv.swap (2 : Fin 4) 3)⁆ ≠ 1 := by
  intro h
  rw [commutator_tensorMod_eq] at h
  have hc : ⁅⁅Equiv.swap (0 : Fin 4) 1, Equiv.swap (1 : Fin 4) 2⁆,
      ⁅Equiv.swap (1 : Fin 4) 2, Equiv.swap (2 : Fin 4) 3⁆⁆ = 1 := by
    simpa only [etaPre_tensorMod, map_one] using
      congrArg (etaPre q (Equiv.Perm (Fin 4))) h
  revert hc
  decide

private lemma isTensorModHom_two_zmod2_zmod4 :
    IsTensorModHom 2
      (fun a b : Multiplicative (ZMod 2) ↦
        Multiplicative.ofAdd ((2 : ZMod 4) * (a.toAdd.val * b.toAdd.val : ℕ)))
      (fun a : Multiplicative (ZMod 2) ↦ Multiplicative.ofAdd (a.toAdd.val : ZMod 4)) := by
  refine ⟨fun g g₁ h ↦ ?_, fun g h h₁ ↦ ?_, fun g g₁ h₁ ↦ ?_, fun g g₁ ↦ ?_,
    fun g g₁ ↦ ?_, fun g h ↦ ?_, fun h0 _ ↦ absurd h0 (by decide)⟩
  · revert g g₁ h; decide
  · revert g h h₁; decide
  · revert g g₁ h₁; decide
  · revert g g₁; decide
  · revert g g₁; decide
  · revert g h; decide

/-- At `q = 2` on `Multiplicative (ZMod 2)`, `tensorMod 2 (ofAdd 1) (ofAdd 1) ≠ 1`, witnessing
nontriviality of `nablaMod 2 (Multiplicative (ZMod 2))`. -/
theorem tensorMod_self_two_zmod2_ne_one :
    tensorMod 2 (Multiplicative.ofAdd (1 : ZMod 2))
      (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
  intro h
  have h1 := congrArg (liftTensorMod 2 _ _ isTensorModHom_two_zmod2_zmod4) h
  rw [liftTensorMod_tensorMod, MonoidHom.map_one] at h1
  revert h1
  decide

private lemma isTensorModHom_three_zmod3_zmod3 :
    IsTensorModHom 3
      (fun a b : Multiplicative (ZMod 3) ↦
        Multiplicative.ofAdd ((a.toAdd * b.toAdd : ZMod 3)))
      (fun _ : Multiplicative (ZMod 3) ↦ (1 : Multiplicative (ZMod 3))) := by
  refine ⟨fun g g₁ h ↦ ?_, fun g h h₁ ↦ ?_, fun g g₁ h₁ ↦ ?_, fun g g₁ ↦ ?_,
    fun g g₁ ↦ ?_, fun g h ↦ ?_, fun h0 _ ↦ absurd h0 (by decide)⟩
  · revert g g₁ h; decide
  · revert g h h₁; decide
  · revert g g₁ h₁; decide
  · revert g g₁; decide
  · revert g g₁; decide
  · revert g h; decide

/-- At `q = 3` on `Multiplicative (ZMod 3)`, `tensorMod 3 (ofAdd 1) (ofAdd 1) ≠ 1`, witnessing
nontriviality of both `nablaMod 3` and `deltaMod 3`. -/
theorem tensorMod_self_three_zmod3_ne_one :
    tensorMod 3 (Multiplicative.ofAdd (1 : ZMod 3))
      (Multiplicative.ofAdd (1 : ZMod 3)) ≠ 1 := by
  intro h
  have h1 := congrArg (liftTensorMod 3 _ _ isTensorModHom_three_zmod3_zmod3) h
  rw [liftTensorMod_tensorMod, MonoidHom.map_one] at h1
  revert h1
  decide

end Witnesses

end Papers.arxiv_2207_06005
