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

/-!
# Structural Splitting Results for the $q$-Nonabelian Tensor Square

This module formalizes Section 5 (`Some Structural Results on q-Nonabelian Tensor Square of a
Group`) of Antony, Sathasivam, and Thomas (`arXiv:2207.06005`,
`AKTQBogo9.tex`):

1. **Abelian tensor squares** (Lemma 5.1, `AKTQBogo9.tex:356–362`): for any abelian group $A$ and
   $q \in \mathbb{N}$, $A \otimes^q A$ is abelian (`isMulCommutative_tensorSquareMod_of_commGroup`,
   `isMulCommutative_tensorSquareMod`), and if $A$ is finitely generated then $A \otimes^q A$ is
   finitely generated (`fg_tensorSquareMod_of_commGroup_of_fg`, `fg_tensorSquareMod_of_fg`).
2. **Unifying splitting engine and odd-power splitting** (Theorem 5.2, `AKTQBogo9.tex:376–378`):
   whenever an odd integer $k$ annihilates every diagonal pure tensor $(g \otimes^q g)^k = 1$, the
   short exact sequence $1 \to \nabla^q(G) \to G \otimes^q G \to G \wedge^q G \to 1$ admits a
   central left splitting, yielding $G \otimes^q G \simeq_* \nabla^q(G) \times (G \wedge^q G)$
   (`tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_odd_pow`).
3. **Odd modulus corollary** (Corollary 5.3, `AKTQBogo9.tex:414–416`): for any odd $q$,
   $G \otimes^q G \simeq_* \nabla^q(G) \times (G \wedge^q G)$
   (`tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_odd`).
4. **Unique even-root splitting** (Proposition 5.4, `AKTQBogo9.tex:421–423`): whenever
   $\nabla^q(G)$ has unique $n$-th roots for some even integer $n$,
   $G \otimes^q G \simeq_* \nabla^q(G) \times (G \wedge^q G)$
   (`tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_even_unique_root`).
5. **Non-vacuity and sharpness witnesses**: nontrivial abelian/FG witness on
   `Multiplicative (ZMod 4)`, odd-modulus splitting on `Equiv.Perm (Fin 3)`, unique-root
   splitting with nontrivial $\nabla^3$ on `Multiplicative (ZMod 3)`, and non-splitting sharpness
   at $q = 2$ on `Multiplicative (ZMod 2)`.

## Main declarations (`Papers.«arxiv-2207.06005»`)

- `isMulCommutative_tensorSquareMod_of_commGroup`, `isMulCommutative_tensorSquareMod`,
  `fg_tensorSquareMod_of_commGroup_of_fg`, `fg_tensorSquareMod_of_fg`
- `forall_zpow_eq_one_of_forall_tensorMod_self_zpow_eq_one`
- `tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_odd_pow`
- `tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_odd`
- `tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_even_unique_root`,
  `tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_even_unique_zpow_root`
- `sharpness_no_splitting_two_zmod2`

## Source correspondence

- `AKTQBogo9.tex`, Section 5 (Lemma 5.1 at `AKTQBogo9.tex:356–362`, Theorem 5.2 at
  `AKTQBogo9.tex:376–378`, Corollary 5.3 at `AKTQBogo9.tex:414–416`, and Proposition 5.4 at
  `AKTQBogo9.tex:421–423`).
-/

public section

namespace Papers.arxiv_2207_06005

open Subgroup Group.NonabelianTensorMod
open scoped commutatorElement

/-! ## 1. Abelian and Finitely Generated Tensor Squares -/

section AbelianTensorSquare

/-- If $A$ is a commutative group, then `NonabelianTensorSquareMod q A` is commutative. -/
theorem isMulCommutative_tensorSquareMod_of_commGroup (q : ℕ) (A : Type*) [CommGroup A] :
    IsMulCommutative (NonabelianTensorSquareMod q A) :=
  instIsMulCommutative_tensorSquareMod_of_commGroup

/-- If $A$ is an abelian group (`[Group A] [IsMulCommutative A]`), then
`NonabelianTensorSquareMod q A` is commutative. -/
theorem isMulCommutative_tensorSquareMod (q : ℕ) (A : Type*) [Group A] [IsMulCommutative A] :
    IsMulCommutative (NonabelianTensorSquareMod q A) :=
  @instIsMulCommutative_tensorSquareMod_of_commGroup q A
    { (inferInstance : Group A) with mul_comm := IsMulCommutative.is_comm.comm }

/-- Explicit commutativity law in `NonabelianTensorSquareMod q A` for an abelian group `A`. -/
theorem mul_comm_tensorSquareMod {q : ℕ} {A : Type*} [Group A] [IsMulCommutative A]
    (x y : NonabelianTensorSquareMod q A) : x * y = y * x :=
  (@instCommGroupTensorSquareModOfCommGroup q A
    { (inferInstance : Group A) with mul_comm := IsMulCommutative.is_comm.comm }).mul_comm x y

/-- If $A$ is a finitely generated commutative group, then `NonabelianTensorSquareMod q A` is
finitely generated for every $q \in \mathbb{N}$. -/
theorem fg_tensorSquareMod_of_commGroup_of_fg (q : ℕ) (A : Type*) [CommGroup A] [Group.FG A] :
    Group.FG (NonabelianTensorSquareMod q A) :=
  instFG_tensorSquareMod_of_commGroup_of_fg

/-- If $A$ is a finitely generated abelian group (`[Group A] [IsMulCommutative A] [Group.FG A]`),
then `NonabelianTensorSquareMod q A` is finitely generated for every $q \in \mathbb{N}$. -/
theorem fg_tensorSquareMod_of_fg (q : ℕ) (A : Type*) [Group A] [IsMulCommutative A]
    [Group.FG A] : Group.FG (NonabelianTensorSquareMod q A) :=
  @instFG_tensorSquareMod_of_commGroup_of_fg q A
    { (inferInstance : Group A) with mul_comm := IsMulCommutative.is_comm.comm } ‹Group.FG A›

end AbelianTensorSquare

/-! ## 2. Unifying Splitting Engine via Square-Halving Endomorphisms of $\nabla^q(G)$ -/

section SplittingEngine

/-- If every diagonal pure tensor `tensorMod q g g` is annihilated by `k : ℤ`, then every
element of $\nabla^q(G)$ is annihilated by `k`. -/
theorem forall_zpow_eq_one_of_forall_tensorMod_self_zpow_eq_one {q : ℕ} {G : Type*} [Group G]
    {k : ℤ} (hpow : ∀ g : G, (tensorMod q g g) ^ k = 1) (y : ↥(nablaMod q G)) :
    y ^ k = 1 := by
  let S : Subgroup (NonabelianTensorSquareMod q G) :=
    { carrier := {x | x ∈ Subgroup.center (NonabelianTensorSquareMod q G) ∧ x ^ k = 1}
      mul_mem' := fun {x₁ x₂} ⟨hx₁, hp₁⟩ ⟨hx₂, hp₂⟩ ↦
        ⟨Subgroup.mul_mem _ hx₁ hx₂, by
          have hc : Commute x₁ x₂ := (Subgroup.mem_center_iff.mp hx₁ x₂).symm
          rw [hc.mul_zpow, hp₁, hp₂, mul_one]⟩
      one_mem' := ⟨Subgroup.one_mem _, one_zpow k⟩
      inv_mem' := fun {x} ⟨hx, hp⟩ ↦
        ⟨Subgroup.inv_mem _ hx, by rw [inv_zpow, hp, inv_one]⟩ }
  have hS : S.Normal := ⟨fun x hx z ↦ by
    have hzx : z * x * z⁻¹ = x := mul_inv_eq_of_eq_mul (Subgroup.mem_center_iff.mp hx.1 z)
    rwa [hzx]⟩
  have hle : nablaMod q G ≤ S := Subgroup.normalClosure_le_normal (by
    rintro _ ⟨g, rfl⟩
    exact ⟨tensorMod_self_mem_center g, hpow g⟩)
  exact Subtype.ext (by simpa only [Subgroup.coe_zpow, OneMemClass.coe_one] using (hle y.2).2)

private def selfTensorNabla (q : ℕ) {G : Type*} [Group G] (g : G) : ↥(nablaMod q G) :=
  ⟨tensorMod q g g, Subgroup.subset_normalClosure ⟨g, rfl⟩⟩

private lemma coe_selfTensorNabla (q : ℕ) {G : Type*} [Group G] (g : G) :
    (selfTensorNabla q g : NonabelianTensorSquareMod q G) = tensorMod q g g := rfl

private lemma selfTensorNabla_mul (q : ℕ) {G : Type*} [Group G] (g g₁ : G) :
    selfTensorNabla q (g * g₁) =
      selfTensorNabla q g * symmProdHom q G g g₁ * selfTensorNabla q g₁ := by
  ext
  simp only [Subgroup.coe_mul, coe_selfTensorNabla, coe_symmProdHom_apply]
  rw [tensorMod_mul_self g g₁, (commute_tensorMod_swap g g₁).eq]
  group

private lemma sum_range_pred_add_one (q : ℕ) :
    ((List.range (q - 1)).map (· + 1)).sum = q.choose 2 := by
  cases q with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right,
        Nat.add_comm]

private lemma list_prod_inv_pow_succ {M : Type*} [Group M] (x : M) :
    ∀ m : ℕ, ((List.range m).map fun j : ℕ ↦ (x⁻¹) ^ (j + 1)).prod =
      (x⁻¹) ^ (((List.range m).map (· + 1)).sum)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, list_prod_inv_pow_succ x m, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    exact (pow_add (x⁻¹) _ (m + 1)).symm

private lemma list_prod_inv_pow_succ_eq_zpow {M : Type*} [Group M] (x : M) (q : ℕ) :
    ((List.range (q - 1)).map fun j : ℕ ↦ (x⁻¹) ^ (j + 1)).prod =
      x ^ (-(q.choose 2 : ℤ)) := by
  rw [list_prod_inv_pow_succ, sum_range_pred_add_one, inv_pow, ← zpow_natCast, ← zpow_neg]

private lemma symmProdHom_conj_right {q : ℕ} {G : Type*} [Group G] (x g h : G) :
    symmProdHom q G g (x * h * x⁻¹) = symmProdHom q G g h := by
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

private lemma symmProdHom_conj_both {q : ℕ} {G : Type*} [Group G] (x g h : G) :
    symmProdHom q G (x * g * x⁻¹) (x * h * x⁻¹) = symmProdHom q G g h := by
  have h1 : symmProdHom q G (x * g * x⁻¹) = symmProdHom q G g := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  rw [h1, symmProdHom_conj_right]

private lemma isTensorModHom_of_halfEndo {q : ℕ} {G : Type*} [Group G]
    (ψ : ↥(nablaMod q G) →* ↥(nablaMod q G)) :
    IsTensorModHom q (fun g h : G ↦ ψ (symmProdHom q G g h))
      (fun g : G ↦ (ψ (selfTensorNabla q g)) ^ (-(q.choose 2 : ℤ))) := by
  refine ⟨fun g g₁ h ↦ ?_, fun g h h₁ ↦ ?_, fun g g₁ h₁ ↦ ?_, fun g g₁ ↦ ?_,
    fun g g₁ ↦ ?_, fun g h ↦ ?_, fun hq g ↦ ?_⟩ <;> dsimp only
  · rw [symmProdHom_conj_both, map_mul, MonoidHom.mul_apply, map_mul,
      mul_comm (ψ (symmProdHom q G g₁ h))]
  · rw [symmProdHom_conj_both, map_mul, map_mul]
  · rw [symmProdHom_conj_both, mul_comm _ (ψ (symmProdHom q G g₁ h₁)), mul_inv_cancel_right]
  · have hlist : ((List.range (q - 1)).map fun j : ℕ ↦
        ψ (symmProdHom q G g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
          (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1)))).prod =
        (ψ (symmProdHom q G g g₁)) ^ (-(q.choose 2 : ℤ)) := by
      have hcongr : List.map (fun j : ℕ ↦
          ψ (symmProdHom q G g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
            (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))))
          (List.range (q - 1)) =
          List.map (fun j : ℕ ↦ ((ψ (symmProdHom q G g g₁))⁻¹) ^ (j + 1))
            (List.range (q - 1)) := by
        refine List.map_congr_left fun j _ ↦ ?_
        rw [map_pow, map_pow, map_inv (symmProdHom q G) g, MonoidHom.inv_apply,
          symmProdHom_conj_right, map_inv]
      rw [hcongr, list_prod_inv_pow_succ_eq_zpow]
    rw [hlist, selfTensorNabla_mul, map_mul, map_mul, mul_zpow, mul_zpow]
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
    have hp : (symmProdHom q G (g ^ q) (g₁ ^ q)) = 1 := by
      rw [map_pow, map_pow, MonoidHom.pow_apply]
      have hq : (symmProdHom q G g g₁) ^ q = 1 :=
        Subtype.ext (by simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using
          pow_eq_one_of_mem_nablaMod (symmProdHom q G g g₁).2)
      rw [hq, one_pow]
    rw [hp, map_one]
  · have hcomm : selfTensorNabla q ⁅g, h⁆ = 1 :=
      Subtype.ext (tensorMod_self_eq_one_of_mem_commutator
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)))
    have hq : (ψ (symmProdHom q G g h)) ^ q = 1 :=
      Subtype.ext (by simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using
        pow_eq_one_of_mem_nablaMod (ψ (symmProdHom q G g h)).2)
    rw [hcomm, map_one, one_zpow, hq]
  · subst hq
    simp

private noncomputable def mulEquivOfHalfEndo {q : ℕ} {G : Type*} [Group G]
    (ψ : ↥(nablaMod q G) →* ↥(nablaMod q G))
    (hψ : ∀ y : ↥(nablaMod q G), ψ (y ^ 2) = y) :
    NonabelianTensorSquareMod q G ≃* ↥(nablaMod q G) × NonabelianExteriorSquareMod q G := by
  let α' : NonabelianTensorSquareMod q G →* ↥(nablaMod q G) :=
    liftTensorMod q _ _ (isTensorModHom_of_halfEndo ψ)
  have hα'_retract : ∀ y : ↥(nablaMod q G), α' (y : NonabelianTensorSquareMod q G) = y := by
    let S : Subgroup (NonabelianTensorSquareMod q G) :=
      nablaMod q G ⊓ MonoidHom.eqLocus ((nablaMod q G).subtype.comp α')
        (MonoidHom.id (NonabelianTensorSquareMod q G))
    have hS_le_center : S ≤ Subgroup.center (NonabelianTensorSquareMod q G) :=
      inf_le_left.trans nablaMod_le_center
    have hS_normal : S.Normal := Subgroup.normal_of_le_center hS_le_center
    have hle : nablaMod q G ≤ S := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨g, rfl⟩
      refine ⟨Subgroup.subset_normalClosure ⟨g, rfl⟩, ?_⟩
      change (α' (tensorMod q g g) : NonabelianTensorSquareMod q G) = tensorMod q g g
      have hself : α' (tensorMod q g g) = selfTensorNabla q g := by
        dsimp only [α']
        rw [liftTensorMod_tensorMod]
        have hsq : symmProdHom q G g g = (selfTensorNabla q g) ^ 2 := by
          ext; simp [pow_two, coe_selfTensorNabla]
        rw [hsq, hψ]
      rw [hself, coe_selfTensorNabla]
    intro y
    exact Subtype.ext ((hle y.2).2)
  let Φ : NonabelianTensorSquareMod q G →*
      ↥(nablaMod q G) × NonabelianExteriorSquareMod q G :=
    α'.prod (mkExteriorModHom q G)
  have hbij : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_one Φ).mpr fun x hx ↦ ?_, fun ⟨y, z⟩ ↦ ?_⟩
    · have hαx : α' x = 1 := congrArg Prod.fst hx
      have hqx : mkExteriorModHom q G x = 1 := congrArg Prod.snd hx
      have hx_mem : x ∈ nablaMod q G := (QuotientGroup.eq_one_iff x).mp hqx
      have hret := congrArg Subtype.val (hα'_retract ⟨x, hx_mem⟩)
      simpa only [hαx, OneMemClass.coe_one] using hret.symm
    · obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (nablaMod q G) z
      refine ⟨(y : NonabelianTensorSquareMod q G) *
        ((α' w : NonabelianTensorSquareMod q G)⁻¹ * w), Prod.ext ?_ ?_⟩
      · change α' ((y : NonabelianTensorSquareMod q G) *
          ((α' w : NonabelianTensorSquareMod q G)⁻¹ * w)) = y
        rw [map_mul, map_mul, map_inv, hα'_retract y, hα'_retract (α' w), inv_mul_cancel, mul_one]
      · change mkExteriorModHom q G ((y : NonabelianTensorSquareMod q G) *
          ((α' w : NonabelianTensorSquareMod q G)⁻¹ * w)) = mkExteriorModHom q G w
        have hy1 : mkExteriorModHom q G (y : NonabelianTensorSquareMod q G) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr y.2
        have haw1 : mkExteriorModHom q G (α' w : NonabelianTensorSquareMod q G) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (α' w).2
        rw [map_mul, map_mul, map_inv, hy1, haw1, inv_one, one_mul, one_mul]
  exact MulEquiv.ofBijective Φ hbij

end SplittingEngine

/-! ## 3. Direct-Product Splitting Theorems -/

section MainSplitting

/-- If $k \in \mathbb{Z}$ is odd and $(g \otimes^q g)^k = 1$ for all $g \in G$, then
$G \otimes^q G \simeq_* \nabla^q(G) \times (G \wedge^q G)$. -/
theorem tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_odd_pow {q : ℕ} {G : Type*}
    [Group G] {k : ℤ} (hk : Odd k) (hpow : ∀ g : G, (tensorMod q g g) ^ k = 1) :
    Nonempty (NonabelianTensorSquareMod q G ≃*
      ↥(nablaMod q G) × NonabelianExteriorSquareMod q G) := by
  obtain ⟨n, hn⟩ := hk
  let ψ : ↥(nablaMod q G) →* ↥(nablaMod q G) :=
    { toFun := fun y ↦ y ^ (-n)
      map_one' := one_zpow (-n)
      map_mul' := fun y₁ y₂ ↦ mul_zpow y₁ y₂ (-n) }
  refine ⟨mulEquivOfHalfEndo ψ fun y ↦ ?_⟩
  have hyk : y ^ k = 1 := forall_zpow_eq_one_of_forall_tensorMod_self_zpow_eq_one hpow y
  calc ψ (y ^ 2) = (y ^ (2 : ℤ)) ^ (-n) := by simp [ψ]
    _ = y ^ (-(2 * n)) := by rw [← zpow_mul]; ring_nf
    _ = y ^ (-(2 * n)) * y ^ k := by rw [hyk, mul_one]
    _ = y ^ (-(2 * n) + k) := (zpow_add y _ _).symm
    _ = y := by rw [hn, show -(2 * n) + (2 * n + 1) = 1 by omega, zpow_one]

/-- If $q \in \mathbb{N}$ is odd, then
$G \otimes^q G \simeq_* \nabla^q(G) \times (G \wedge^q G)$. -/
theorem tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_odd {q : ℕ} {G : Type*}
    [Group G] (hq : Odd q) :
    Nonempty (NonabelianTensorSquareMod q G ≃*
      ↥(nablaMod q G) × NonabelianExteriorSquareMod q G) :=
  tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_odd_pow hq.natCast fun g ↦ by
    simpa only [zpow_natCast] using tensorMod_self_pow (q := q) g

/-- If $\nabla^q(G)$ has unique $n$-th roots for some even $n \in \mathbb{N}$, then
$G \otimes^q G \simeq_* \nabla^q(G) \times (G \wedge^q G)$. -/
theorem tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_even_unique_root {q : ℕ}
    {G : Type*} [Group G] {n : ℕ} (hn : Even n)
    (hroot : ∀ x : ↥(nablaMod q G), ∃! y : ↥(nablaMod q G), y ^ n = x) :
    Nonempty (NonabelianTensorSquareMod q G ≃*
      ↥(nablaMod q G) × NonabelianExteriorSquareMod q G) := by
  classical
  obtain ⟨k, hk⟩ := hn
  let rootFun : ↥(nablaMod q G) → ↥(nablaMod q G) := fun x ↦ Classical.choose (hroot x)
  have hrootFun : ∀ x : ↥(nablaMod q G), (rootFun x) ^ n = x := fun x ↦
    (Classical.choose_spec (hroot x)).1
  have hroot_unique : ∀ x y : ↥(nablaMod q G), y ^ n = x → y = rootFun x := fun x y hy ↦
    (Classical.choose_spec (hroot x)).2 y hy
  let root : ↥(nablaMod q G) →* ↥(nablaMod q G) :=
    { toFun := rootFun
      map_one' := (hroot_unique 1 1 (one_pow n)).symm
      map_mul' := fun x₁ x₂ ↦
        (hroot_unique (x₁ * x₂) (rootFun x₁ * rootFun x₂) (by
          rw [mul_pow, hrootFun x₁, hrootFun x₂])).symm }
  let ψ : ↥(nablaMod q G) →* ↥(nablaMod q G) :=
    { toFun := fun x ↦ (root x) ^ k
      map_one' := by rw [map_one, one_pow]
      map_mul' := fun x₁ x₂ ↦ by rw [map_mul, mul_pow] }
  refine ⟨mulEquivOfHalfEndo ψ fun y ↦ ?_⟩
  change (root (y ^ 2)) ^ k = y
  rw [map_pow, ← pow_mul, show 2 * k = n by omega]
  exact hrootFun y

/-- Integer-exponent variant of unique even-root splitting: if $\nabla^q(G)$ has unique
$n$-th roots for an even integer $n \in \mathbb{Z}$, then
$G \otimes^q G \simeq_* \nabla^q(G) \times (G \wedge^q G)$. -/
theorem tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_even_unique_zpow_root {q : ℕ}
    {G : Type*} [Group G] {n : ℤ} (hn : Even n)
    (hroot : ∀ x : ↥(nablaMod q G), ∃! y : ↥(nablaMod q G), y ^ n = x) :
    Nonempty (NonabelianTensorSquareMod q G ≃*
      ↥(nablaMod q G) × NonabelianExteriorSquareMod q G) := by
  have hn_nat : Even n.natAbs := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k.natAbs, by omega⟩
  refine tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_even_unique_root hn_nat
    fun x ↦ ?_
  obtain ⟨y, hy, hy_uniq⟩ := hroot x
  rcases Int.natAbs_eq n with hpos | hneg
  · refine ⟨y, ?_, fun z hz ↦ hy_uniq z ?_⟩
    · dsimp only; rwa [← zpow_natCast, ← hpos]
    · dsimp only at hz; dsimp only; rw [hpos, zpow_natCast]; exact hz
  · refine ⟨y⁻¹, ?_, fun z hz ↦ ?_⟩
    · dsimp only; rw [← zpow_natCast, inv_zpow, ← zpow_neg, ← hneg, hy]
    · dsimp only at hz
      have hz' : (z⁻¹) ^ n = x := by
        rw [hneg, zpow_neg, inv_zpow, inv_inv, zpow_natCast]
        exact hz
      exact inv_eq_iff_eq_inv.mp (hy_uniq z⁻¹ hz')

end MainSplitting

/-! ## 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nontriviality, commutativity, and finite generation witness on `Multiplicative (ZMod 4)`. -/
theorem witness_abelian_fg_zmod4 :
    IsMulCommutative (NonabelianTensorSquareMod 2 (Multiplicative (ZMod 4))) ∧
    Group.FG (NonabelianTensorSquareMod 2 (Multiplicative (ZMod 4))) ∧
    diagMod 2 (Multiplicative.ofAdd (1 : ZMod 4)) ≠ 1 := by
  refine ⟨isMulCommutative_tensorSquareMod 2 _, fg_tensorSquareMod_of_fg 2 _, fun h ↦ ?_⟩
  have h1 : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = 1 := by
    simpa only [etaPre_diagMod, map_one] using
      congrArg (etaPre 2 (Multiplicative (ZMod 4))) h
  revert h1
  decide

/-- Non-vacuity witness for odd-modulus splitting at `q = 3` on `Equiv.Perm (Fin 3)` with
nontrivial exterior factor. -/
theorem witness_splitting_odd_permFin3 :
    Nonempty (NonabelianTensorSquareMod 3 (Equiv.Perm (Fin 3)) ≃*
      ↥(nablaMod 3 (Equiv.Perm (Fin 3))) ×
        NonabelianExteriorSquareMod 3 (Equiv.Perm (Fin 3))) ∧
    Nontrivial (NonabelianExteriorSquareMod 3 (Equiv.Perm (Fin 3))) :=
  ⟨tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_odd (by decide), inferInstance⟩

private lemma isTensorModHom_three_zmod3_zmod3_split :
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

/-- Non-vacuity witness for even-root splitting (`n = 2`, `q = 3`) on `Multiplicative (ZMod 3)`
where $\nabla^3(C_3)$ is nontrivial and admits unique square roots. -/
theorem witness_unique_sqrt_zmod3 :
    (∀ x : ↥(nablaMod 3 (Multiplicative (ZMod 3))),
      ∃! y : ↥(nablaMod 3 (Multiplicative (ZMod 3))), y ^ 2 = x) ∧
    Nonempty (NonabelianTensorSquareMod 3 (Multiplicative (ZMod 3)) ≃*
      ↥(nablaMod 3 (Multiplicative (ZMod 3))) ×
        NonabelianExteriorSquareMod 3 (Multiplicative (ZMod 3))) ∧
    Nontrivial ↥(nablaMod 3 (Multiplicative (ZMod 3))) := by
  have hroot : ∀ x : ↥(nablaMod 3 (Multiplicative (ZMod 3))),
      ∃! y : ↥(nablaMod 3 (Multiplicative (ZMod 3))), y ^ 2 = x := by
    intro x
    have hx3 : x ^ 3 = 1 :=
      Subtype.ext (by simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using
        pow_eq_one_of_mem_nablaMod x.2)
    refine ⟨x ^ 2, ?_, fun y hy ↦ ?_⟩
    · calc (x ^ 2) ^ 2 = x ^ 4 := by group
        _ = x ^ 3 * x := by group
        _ = x := by rw [hx3, one_mul]
    · have hy3 : y ^ 3 = 1 :=
        Subtype.ext (by simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using
          pow_eq_one_of_mem_nablaMod y.2)
      calc y = y * 1 := (mul_one y).symm
        _ = y * y ^ 3 := by rw [hy3]
        _ = (y ^ 2) ^ 2 := by group
        _ = x ^ 2 := by rw [hy]
  have hne : tensorMod 3 (Multiplicative.ofAdd (1 : ZMod 3))
      (Multiplicative.ofAdd (1 : ZMod 3)) ≠ 1 := by
    intro h
    have h1 := congrArg (liftTensorMod 3 _ _ isTensorModHom_three_zmod3_zmod3_split) h
    rw [liftTensorMod_tensorMod, MonoidHom.map_one] at h1
    revert h1
    decide
  refine ⟨hroot,
    tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_even_unique_root
      (by decide) hroot,
    ⟨⟨⟨tensorMod 3 (Multiplicative.ofAdd (1 : ZMod 3))
        (Multiplicative.ofAdd (1 : ZMod 3)), Subgroup.subset_normalClosure ⟨_, rfl⟩⟩,
      1, fun h ↦ hne (congrArg Subtype.val h)⟩⟩⟩

private lemma isTensorModHom_two_zmod2_zmod4_sharp :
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

/-- Sharpness witness at `q = 2`: although $\exp(\nabla^2(C_2)) \mid 2$,
`NonabelianTensorSquareMod 2 (Multiplicative (ZMod 2))` is not isomorphic to
`↥(nablaMod 2 (Multiplicative (ZMod 2))) ×
NonabelianExteriorSquareMod 2 (Multiplicative (ZMod 2))`. -/
theorem sharpness_no_splitting_two_zmod2 :
    IsEmpty (NonabelianTensorSquareMod 2 (Multiplicative (ZMod 2)) ≃*
      ↥(nablaMod 2 (Multiplicative (ZMod 2))) ×
        NonabelianExteriorSquareMod 2 (Multiplicative (ZMod 2))) := by
  refine ⟨fun e ↦ ?_⟩
  let x₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have h2 : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = x₀ := by decide
  have hcomm_ext : ∀ a b : NonabelianExteriorSquareMod 2 (Multiplicative (ZMod 2)),
      a * b = b * a :=
    @Std.Commutative.comm _ _
      (@IsMulCommutative.is_comm _ _
        ((QuotientGroup.mk'_surjective (nablaMod 2 (Multiplicative (ZMod 2)))).isMulCommutative))
  have hwedge_one : ∀ a b : Multiplicative (ZMod 2), wedgeMod 2 a b = 1 := by
    intro a b
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp
  have hdiag_sq : ∀ a : Multiplicative (ZMod 2), (diagWedgeMod 2 a) ^ 2 = 1 := by
    intro a
    rcases h2 a with rfl | rfl
    · rw [diagWedgeMod_one, one_pow]
    · have hm := diagWedgeMod_mul (q := 2) x₀ x₀
      have hx₀sq : x₀ * x₀ = 1 := by decide
      have hlist : ((List.range (2 - 1)).map fun j : ℕ ↦
          wedgeMod 2 x₀⁻¹ ((x₀ ^ ((1 : ℤ) - ((2 : ℕ) : ℤ) + ((j : ℤ) + 1)) * x₀ *
            (x₀ ^ ((1 : ℤ) - ((2 : ℕ) : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod = 1 :=
        List.prod_eq_one fun z hz ↦ by
          rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
          exact hwedge_one _ _
      rw [hx₀sq, diagWedgeMod_one, hlist, mul_one, ← pow_two] at hm
      exact hm.symm
  have hext_sq : ∀ v : NonabelianExteriorSquareMod 2 (Multiplicative (ZMod 2)), v ^ 2 = 1 := by
    let T : Subgroup (NonabelianExteriorSquareMod 2 (Multiplicative (ZMod 2))) :=
      { carrier := {v | v ^ 2 = 1}
        mul_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
          change (v₁ * v₂) ^ 2 = 1
          rw [(Commute.mul_pow (hcomm_ext v₁ v₂) 2), hv₁, hv₂, mul_one]
        one_mem' := one_pow 2
        inv_mem' := fun {v} hv ↦ by
          change (v⁻¹) ^ 2 = 1
          rw [inv_pow, hv, inv_one] }
    have hT : T = ⊤ := exteriorSquareMod_subgroup_eq_top
      (fun a b ↦ by change wedgeMod 2 a b ^ 2 = 1; rw [hwedge_one, one_pow])
      (fun a ↦ hdiag_sq a)
    intro v
    have hv : v ∈ T := by rw [hT]; exact Subgroup.mem_top v
    exact hv
  have hprod_sq : ∀ p : ↥(nablaMod 2 (Multiplicative (ZMod 2))) ×
      NonabelianExteriorSquareMod 2 (Multiplicative (ZMod 2)), p ^ 2 = 1 := fun ⟨u, v⟩ ↦ by
    rw [pow_two]
    refine Prod.ext (Subtype.ext ?_) (by rw [← pow_two]; exact hext_sq v)
    change (u * u).1 = 1
    rw [← pow_two, Subgroup.coe_pow, pow_eq_one_of_mem_nablaMod u.2]
  have hdiag_ne : (diagMod 2 x₀) ^ 2 ≠ 1 := by
    intro h
    have h1 := congrArg (liftTensorMod 2 _ _ isTensorModHom_two_zmod2_zmod4_sharp) h
    rw [map_pow, liftTensorMod_diagMod, MonoidHom.map_one] at h1
    revert h1
    decide
  exact hdiag_ne (e.injective (by rw [map_pow, hprod_sq, map_one]))

end Witnesses

end Papers.arxiv_2207_06005
