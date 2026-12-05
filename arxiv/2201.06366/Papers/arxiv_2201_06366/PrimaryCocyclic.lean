module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Altunbulak Aksu, İpek Tuvay, "A
   characterization of abelian group codes in terms of their parameters", arXiv:2201.06366,
   https://arxiv.org/abs/2201.06366, DOI: https://doi.org/10.55730/1300-0098.3296. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Torsion
public import Papers.arxiv_2201_06366.Defs

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import PaperLib.GroupTheory.Torsion.PiCoprimeDecomposition
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2201_06366.KaplanskyExtension
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Group.Primary.Decomposition


/-!
# Primary Decomposition and Cocyclic Classification

Primary subgroup decomposition for finite abelian groups, primary splitting of cocyclicity,
isomorphism, and $G$-isomorphism, the finite abelian version of Proposition 1.1 of `[AT]`,
and the order-$16$ non-abelian counterexample $C_4 \rtimes C_4$.

## Main declarations

- `primarySubgroup`, `primarySubgroup_def`, `mem_primarySubgroup_iff`, `primarySubgroup_isPGroup`,
  `natCard_primarySubgroup`, `isHomocyclic_primarySubgroup_iff_sylow`,
  `primaryDecompositionMulEquiv`, `primaryDecompositionMulEquiv_apply`,
  `primaryDecompositionMulEquiv_single`, `primaryDecompositionMulEquiv_symm_coe`.
- `primaryPart`, `primaryPart_def`, `mem_primaryPart_iff`, `primaryPart_eq_top_of_notMem`,
  `mem_iff_forall_mem_primaryPart`, `natCard_primaryPart_eq`, `subgroupMulEquivPiPrimaryPart`,
  `quotientMulEquivPiQuotientPrimaryPart`, `quotientComapMulEquiv`.
- `isCocyclic_iff_forall_primaryPart`, `nonempty_mulEquiv_iff_forall_primaryPart`,
  `isGIsomorphic_iff_forall_primaryPart`, `isGIsomorphic_iff_nonempty_mulEquiv`,
  `exists_not_isGIsomorphic_of_nonempty_mulEquiv_nonabelian`.

## Source correspondence

- Formalizes primary decomposition of cocyclic subgroups (Section 2, lines 212–216) and
  Proposition 1.1 of `[AT]` (`prop11`, lines 268–271) in
  `main.tex` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2201_06366

section PrimaryCocyclic

private def mulEquivMultiplicativeAdditive (G : Type*) [Group G] :
    G ≃* Multiplicative (Additive G) where
  toFun x := Multiplicative.ofAdd (Additive.ofMul x)
  invFun y := Additive.toMul (Multiplicative.toAdd y)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

/-! ### 1. Primary Subgroups and Canonical Decomposition -/

/-- The $p$-primary subgroup $G_p = \{g \in G \mid \exists k \in \mathbb{N},\; g^{p^k} = 1\}$ of a
commutative group $G$. -/
def primarySubgroup (G : Type*) [CommGroup G] (p : ℕ) : Subgroup G :=
  Subgroup.toAddSubgroup'.symm (AddCommGroup.primaryComponent (Additive G) p)

/-- Definitional unfolding of `primarySubgroup`. -/
theorem primarySubgroup_def (G : Type*) [CommGroup G] (p : ℕ) :
    primarySubgroup G p =
      Subgroup.toAddSubgroup'.symm (AddCommGroup.primaryComponent (Additive G) p) := (rfl)

/-- Membership characterization for `primarySubgroup`. -/
@[simp, grind =]
theorem mem_primarySubgroup_iff {G : Type*} [CommGroup G] (p : ℕ) (g : G) :
    g ∈ primarySubgroup G p ↔ ∃ k : ℕ, g ^ (p ^ k) = 1 := Iff.rfl

/-- Every `primarySubgroup G p` is a $p$-group. -/
theorem primarySubgroup_isPGroup (G : Type*) [CommGroup G] (p : ℕ) :
    IsPGroup p (primarySubgroup G p) := by
  intro x; obtain ⟨k, hk⟩ := (mem_primarySubgroup_iff p x.1).mp x.2; exact ⟨k, Subtype.ext hk⟩

/-- Cardinality of `primarySubgroup G p` for a finite abelian group $G$ and prime $p$. -/
theorem natCard_primarySubgroup (G : Type*) [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    Nat.card (primarySubgroup G p) = p ^ (Nat.card G).factorization p := by
  rw [Nat.card_congr (⟨fun x ↦ ⟨Additive.ofMul x.1, x.2⟩,
    fun y ↦ ⟨Additive.toMul y.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      primarySubgroup G p ≃ AddCommGroup.primaryComponent (Additive G) p)]
  exact TauCeti.AddCommGroup.natCard_primaryComponent (Additive G) hp

/-- In a commutative group $G$, `primarySubgroup G p` is homocyclic iff `(default : Sylow p G)`
is. -/
theorem isHomocyclic_primarySubgroup_iff_sylow {G : Type*} [CommGroup G] (p : ℕ) :
    IsHomocyclic (primarySubgroup G p) ↔ IsHomocyclic (default : Sylow p G) := by
  have heq : ((default : Sylow p G) : Subgroup G) = primarySubgroup G p := by
    refine le_antisymm (fun x hx ↦ ?_) ((primarySubgroup_isPGroup G p).le_sylow_of_normal _)
    obtain ⟨k, hk⟩ := (default : Sylow p G).isPGroup ⟨x, hx⟩
    exact (mem_primarySubgroup_iff p x).mpr ⟨k, congrArg Subtype.val hk⟩
  exact ⟨fun h ↦ h.congr (MulEquiv.subgroupCongr heq.symm),
    fun h ↦ h.congr (MulEquiv.subgroupCongr heq)⟩

/-- Canonical primary decomposition $(\prod_{p \mid |G|} G_p) \simeq^* G$ for finite abelian
$G$. -/
noncomputable def primaryDecompositionMulEquiv (G : Type*) [CommGroup G] [Finite G] :
    (∀ p : (Nat.card G).primeFactors, primarySubgroup G p.1) ≃* G :=
  let e1 : (∀ p : (Nat.card G).primeFactors, primarySubgroup G p.1) ≃*
      Multiplicative (∀ p : (Nat.card G).primeFactors,
        AddCommGroup.primaryComponent (Additive G) p.1) :=
    { toFun := fun f ↦ Multiplicative.ofAdd fun p ↦ ⟨Additive.ofMul (f p).1, (f p).2⟩
      invFun := fun g p ↦ ⟨Additive.toMul (g.toAdd p).1, (g.toAdd p).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  e1.trans ((TauCeti.AddCommGroup.primaryDecomposition (Additive G)).toMultiplicative.trans
    (mulEquivMultiplicativeAdditive G).symm)

/-- Evaluation of `primaryDecompositionMulEquiv G` as the product of its components in $G$. -/
@[simp]
theorem primaryDecompositionMulEquiv_apply (G : Type*) [CommGroup G] [Finite G]
    (x : ∀ p : (Nat.card G).primeFactors, primarySubgroup G p.1) :
    primaryDecompositionMulEquiv G x = ∏ p, (x p : G) := by
  change Additive.toMul (TauCeti.AddCommGroup.primaryDecomposition (Additive G)
    (fun p ↦ ⟨Additive.ofMul (x p).1, (x p).2⟩)) = ∏ p, (x p : G)
  rw [TauCeti.AddCommGroup.primaryDecomposition_apply, toMul_sum]; rfl

/-- Evaluating `primaryDecompositionMulEquiv G` at `Pi.mulSingle p x` yields `(x : G)`. -/
theorem primaryDecompositionMulEquiv_single {G : Type*} [CommGroup G] [Finite G]
    (p : (Nat.card G).primeFactors) (x : primarySubgroup G p.1) :
    primaryDecompositionMulEquiv G (Pi.mulSingle p x) = x.1 := by
  classical
  rw [primaryDecompositionMulEquiv_apply, Finset.prod_eq_single p]
  · simp
  · intro q _ hqp; simp [Pi.mulSingle_eq_of_ne hqp]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- Inverse evaluation of `primaryDecompositionMulEquiv G` on a primary element. -/
@[simp]
theorem primaryDecompositionMulEquiv_symm_coe {G : Type*} [CommGroup G] [Finite G]
    (p : (Nat.card G).primeFactors) (x : primarySubgroup G p.1) :
    (primaryDecompositionMulEquiv G).symm (x : G) = Pi.mulSingle p x :=
  (primaryDecompositionMulEquiv G).symm_apply_eq.mpr
    (primaryDecompositionMulEquiv_single p x).symm

/-! ### 2. Primary Parts of Subgroups and Product/Quotient Equivalences -/

/-- The $p$-primary part $H_p = H \cap G_p$ of $H \le G$, viewed as a subgroup of
`primarySubgroup G p`. -/
def primaryPart {G : Type*} [CommGroup G] (H : Subgroup G) (p : ℕ) :
    Subgroup (primarySubgroup G p) :=
  H.subgroupOf (primarySubgroup G p)

/-- Definitional unfolding of `primaryPart`. -/
theorem primaryPart_def {G : Type*} [CommGroup G] (H : Subgroup G) (p : ℕ) :
    primaryPart H p = H.subgroupOf (primarySubgroup G p) := (rfl)

/-- Membership characterization for `primaryPart`. -/
@[simp, grind =]
theorem mem_primaryPart_iff {G : Type*} [CommGroup G] (H : Subgroup G) (p : ℕ)
    (x : primarySubgroup G p) :
    x ∈ primaryPart H p ↔ (x : G) ∈ H := Iff.rfl

/-- For a prime $p \nmid |G|$, the $p$-primary part of any subgroup $H \le G$ equals $\top$. -/
theorem primaryPart_eq_top_of_notMem {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) {p : ℕ} (hp : p.Prime) (hnot : p ∉ (Nat.card G).primeFactors) :
    primaryPart H p = ⊤ := by
  have hndvd : ¬ p ∣ Nat.card G := fun hdvd ↦
    hnot (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩)
  have hbot : primarySubgroup G p = ⊥ := by
    rw [Subgroup.eq_bot_iff_card, natCard_primarySubgroup G hp,
      Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
  ext x; have hx1 : (x : G) = 1 := Subgroup.mem_bot.mp (hbot ▸ x.2)
  rw [mem_primaryPart_iff, hx1]; exact iff_of_true H.one_mem (Subgroup.mem_top x)

/-- Membership in $H \le G$ under `primaryDecompositionMulEquiv G` holds iff each component lies
in `primaryPart H p`. -/
theorem mem_iff_forall_mem_primaryPart {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (x : ∀ p : (Nat.card G).primeFactors, primarySubgroup G p.1) :
    primaryDecompositionMulEquiv G x ∈ H ↔
      ∀ p : (Nat.card G).primeFactors, x p ∈ primaryPart H p.1 := by
  have hcop : Pairwise fun p q : (Nat.card G).primeFactors ↦
      Nat.Coprime (Nat.card (primarySubgroup G p.1)) (Nat.card (primarySubgroup G q.1)) := by
    intro p q hpq
    have hp := Nat.prime_of_mem_primeFactors p.2; have hq := Nat.prime_of_mem_primeFactors q.2
    rw [natCard_primarySubgroup G hp, natCard_primarySubgroup G hq]
    exact ((Nat.coprime_primes hp hq).mpr (Subtype.coe_ne_coe.mpr hpq)).pow _ _
  have hpair := arePairwiseCoprimeMulTorsion_of_pairwise_natCoprime_card hcop
  let L : Subgroup (∀ p : (Nat.card G).primeFactors, primarySubgroup G p.1) :=
    H.comap (primaryDecompositionMulEquiv G).toMonoidHom
  have hL : L = Subgroup.pi Set.univ fun p ↦ L.map (Pi.evalMonoidHom _ p) := hpair.eq_pi_map L
  have hmap (p : (Nat.card G).primeFactors) :
      L.map (Pi.evalMonoidHom _ p) = primaryPart H p.1 := by
    ext z; simp only [Subgroup.mem_map, Pi.evalMonoidHom_apply, mem_primaryPart_iff]
    refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun hz ↦ ⟨Pi.mulSingle p z, ?_, by simp⟩⟩
    · have hpi :
          Pi.mulSingle p z ∈ Subgroup.pi Set.univ fun q ↦ L.map (Pi.evalMonoidHom _ q) := by
        intro q _; by_cases hqp : q = p
        · subst hqp; exact ⟨y, hy, by simp [hyz]⟩
        · simp [hqp]
      have hsingle : Pi.mulSingle p z ∈ L := hL ▸ hpi
      rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, primaryDecompositionMulEquiv_single]
        at hsingle
      exact hsingle
    · rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, primaryDecompositionMulEquiv_single]
      exact hz
  change x ∈ L ↔ ∀ p, x p ∈ primaryPart H p.1; conv_lhs => rw [hL]
  simp [Subgroup.mem_pi, hmap]

/-- Canonical product decomposition $H \simeq^* \prod_{p \mid |G|} H_p$ for a subgroup $H \le G$
of a finite abelian group $G$. -/
noncomputable def subgroupMulEquivPiPrimaryPart {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) : H ≃* (∀ p : (Nat.card G).primeFactors, primaryPart H p.1) where
  toFun x p := ⟨(primaryDecompositionMulEquiv G).symm x.1 p,
    (mem_iff_forall_mem_primaryPart H _).mp (by simp) p⟩
  invFun y := ⟨primaryDecompositionMulEquiv G (fun p ↦ (y p).1),
    (mem_iff_forall_mem_primaryPart H _).mpr fun p ↦ (y p).2⟩
  left_inv x := Subtype.ext ((primaryDecompositionMulEquiv G).apply_symm_apply x.1)
  right_inv y := funext fun p ↦ Subtype.ext (congrFun
    ((primaryDecompositionMulEquiv G).symm_apply_apply (fun q ↦ (y q).1)) p)
  map_mul' x₁ x₂ := funext fun p ↦ Subtype.ext (congrFun
    ((primaryDecompositionMulEquiv G).symm.map_mul x₁.1 x₂.1) p)

/-- Component evaluation of `subgroupMulEquivPiPrimaryPart`. -/
@[simp]
theorem subgroupMulEquivPiPrimaryPart_apply {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (x : H) (p : (Nat.card G).primeFactors) :
    ((subgroupMulEquivPiPrimaryPart H x p : primarySubgroup G p.1)) =
      (primaryDecompositionMulEquiv G).symm x.1 p := (rfl)

/-- Evaluation of `(subgroupMulEquivPiPrimaryPart H).symm` coerced to $G$. -/
@[simp]
theorem subgroupMulEquivPiPrimaryPart_symm_apply {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (y : ∀ p : (Nat.card G).primeFactors, primaryPart H p.1) :
    (((subgroupMulEquivPiPrimaryPart H).symm y : H) : G) =
      ∏ p : (Nat.card G).primeFactors, ((y p : primarySubgroup G p.1) : G) := by
  change primaryDecompositionMulEquiv G (fun p ↦ (y p).1) = _
  rw [primaryDecompositionMulEquiv_apply]

/-- Inverse of `subgroupMulEquivPiPrimaryPart` expressed via `primaryDecompositionMulEquiv`. -/
theorem subgroupMulEquivPiPrimaryPart_symm_coe {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (y : ∀ p : (Nat.card G).primeFactors, primaryPart H p.1) :
    (((subgroupMulEquivPiPrimaryPart H).symm y : H) : G) =
      primaryDecompositionMulEquiv G (fun p ↦ (y p).1) := (rfl)

/-- For any finite abelian group $G$, subgroup $L \le G$, and prime $p$, the cardinality of the
$p$-primary part $L_p$ is $p^{v_p(|L|)}$. -/
theorem natCard_primaryPart_eq {G : Type*} [CommGroup G] [Finite G]
    (L : Subgroup G) {p : ℕ} (hp : p.Prime) :
    Nat.card (primaryPart L p) = p ^ (Nat.card L).factorization p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_cases hdvd : p ∣ Nat.card G
  · have hp_mem : p ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩
    have hprod :
        Nat.card L = ∏ q : (Nat.card G).primeFactors, Nat.card (primaryPart L q.1) := by
      rw [Nat.card_congr (subgroupMulEquivPiPrimaryPart L).toEquiv, Nat.card_pi]
    have hsingle :
        (Nat.card L).factorization p = (Nat.card (primaryPart L p)).factorization p := by
      rw [hprod, Nat.factorization_prod (fun q _ ↦ Nat.card_pos.ne')]
      change (∑ q : (Nat.card G).primeFactors, (Nat.card (primaryPart L q.1)).factorization) p = _
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single ⟨p, hp_mem⟩]
      · intro q _ hqp
        have hq_prime := Nat.prime_of_mem_primeFactors q.2
        have : Fact q.1.Prime := ⟨hq_prime⟩
        obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := q.1) (G := primaryPart L q.1)).mp
          ((primarySubgroup_isPGroup G q.1).to_subgroup _)
        rw [hm, hq_prime.factorization_pow,
          Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hqp.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := p) (G := primaryPart L p)).mp
      ((primarySubgroup_isPGroup G p).to_subgroup _)
    rw [hsingle, hm, hp.factorization_pow, Finsupp.single_eq_same]
  · have hnot : p ∉ (Nat.card G).primeFactors := fun h ↦ hdvd (Nat.dvd_of_mem_primeFactors h)
    rw [primaryPart_eq_top_of_notMem L hp hnot, Subgroup.card_top, natCard_primarySubgroup G hp,
      Nat.factorization_eq_zero_of_not_dvd hdvd,
      Nat.factorization_eq_zero_of_not_dvd fun h ↦
        hdvd (h.trans (Subgroup.card_subgroup_dvd_card L))]

/-- Canonical quotient decomposition $G / H \simeq^* \prod_{p \mid |G|} (G_p / H_p)$ for a
subgroup $H \le G$ of a finite abelian group $G$. -/
noncomputable def quotientMulEquivPiQuotientPrimaryPart {G : Type*} [CommGroup G]
    [Finite G] (H : Subgroup G) :
    (G ⧸ H) ≃* (∀ p : (Nat.card G).primeFactors, primarySubgroup G p.1 ⧸ primaryPart H p.1) :=
  let φ : G →* (∀ p : (Nat.card G).primeFactors, primarySubgroup G p.1 ⧸ primaryPart H p.1) :=
    MonoidHom.pi fun p ↦ (QuotientGroup.mk' (primaryPart H p.1)).comp
      ((Pi.evalMonoidHom _ p).comp (primaryDecompositionMulEquiv G).symm.toMonoidHom)
  have hφ : H ≤ φ.ker := fun x hx ↦ MonoidHom.mem_ker.mpr <| funext fun p ↦ by
    change QuotientGroup.mk ((primaryDecompositionMulEquiv G).symm x p) = 1
    rw [QuotientGroup.eq_one_iff]
    exact (mem_iff_forall_mem_primaryPart H _).mp
      (((primaryDecompositionMulEquiv G).apply_symm_apply x).symm ▸ hx) p
  let f := QuotientGroup.lift H φ hφ
  { toFun := f
    invFun := fun q ↦
      QuotientGroup.mk (primaryDecompositionMulEquiv G (fun p ↦ Quotient.out (q p)))
    left_inv := Quotient.ind fun g ↦ QuotientGroup.eq.mpr <| by
      change ((primaryDecompositionMulEquiv G (fun p ↦ Quotient.out (φ g p)))⁻¹ * g) ∈ H
      rw [← (primaryDecompositionMulEquiv G).apply_symm_apply
        ((primaryDecompositionMulEquiv G (fun p ↦ Quotient.out (φ g p)))⁻¹ * g),
        map_mul, map_inv, (primaryDecompositionMulEquiv G).symm_apply_apply,
        mem_iff_forall_mem_primaryPart]
      intro p
      change ((Quotient.out (QuotientGroup.mk ((primaryDecompositionMulEquiv G).symm g p)))⁻¹ *
        (primaryDecompositionMulEquiv G).symm g p) ∈ primaryPart H p.1
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    right_inv := fun q ↦ funext fun p ↦ by
      change QuotientGroup.mk ((primaryDecompositionMulEquiv G).symm
        (primaryDecompositionMulEquiv G (fun r ↦ Quotient.out (q r))) p) = q p
      rw [(primaryDecompositionMulEquiv G).symm_apply_apply, QuotientGroup.out_eq']
    map_mul' := f.map_mul }

/-- Evaluation of `quotientMulEquivPiQuotientPrimaryPart H` on a coset representative. -/
@[simp]
theorem quotientMulEquivPiQuotientPrimaryPart_apply {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (g : G) (p : (Nat.card G).primeFactors) :
    quotientMulEquivPiQuotientPrimaryPart H (QuotientGroup.mk g) p =
      QuotientGroup.mk ((primaryDecompositionMulEquiv G).symm g p) := (rfl)

/-- Quotient isomorphism $(G / \pi^{-1}(L)) \simeq^* (P / L)$ induced by a surjective
homomorphism $\pi : G \to^* P$ between commutative groups. -/
noncomputable def quotientComapMulEquiv {G P : Type*} [CommGroup G] [CommGroup P]
    (π : G →* P) (hπ : Function.Surjective π) (L : Subgroup P) : (G ⧸ L.comap π) ≃* (P ⧸ L) :=
  have hker : L.comap π = ((QuotientGroup.mk' L).comp π).ker := by ext x; simp
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective ((QuotientGroup.mk' L).comp π)
      ((QuotientGroup.mk'_surjective L).comp hπ))

/-- Evaluation of `quotientComapMulEquiv` on a coset representative. -/
@[simp]
theorem quotientComapMulEquiv_apply {G P : Type*} [CommGroup G] [CommGroup P]
    (π : G →* P) (hπ : Function.Surjective π) (L : Subgroup P) (g : G) :
    quotientComapMulEquiv π hπ L (QuotientGroup.mk g) = QuotientGroup.mk (π g) := (rfl)

/-! ### 3. Primary Splitting and Proposition 1.1 of `[AT]` -/

private lemma isCyclic_pi_of_coprime {ι : Type*} [Finite ι] (Q : ι → Type*)
    [∀ i, CommGroup (Q i)] [∀ i, Finite (Q i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (Q i)) (Nat.card (Q j)))
    (hcyc : ∀ i, IsCyclic (Q i)) : IsCyclic (∀ i, Q i) := by
  classical
  let _ := Fintype.ofFinite ι
  choose g hg using fun i ↦ (isCyclic_iff_exists_orderOf_eq_natCard (α := Q i)).mp (hcyc i)
  refine isCyclic_of_orderOf_eq_card g (Nat.dvd_antisymm ?_ ?_)
  · rw [Nat.card_pi]; refine orderOf_dvd_of_pow_eq_one (funext fun i ↦ ?_)
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ Nat.card (Q j)) (Finset.mem_univ i)
    rw [Pi.pow_apply, hk, pow_mul, ← hg i, pow_orderOf_eq_one, one_pow, Pi.one_apply]
  · rw [Nat.card_pi, ← Int.natCast_dvd_natCast, Nat.cast_prod]
    exact Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ (hcop hij).isCoprime) fun i _ ↦ by
      rw [Int.natCast_dvd_natCast, ← hg i]
      exact orderOf_dvd_of_pow_eq_one (congrFun (pow_orderOf_eq_one g) i)

/-- In a finite abelian group $G$, $H \le G$ is cocyclic iff for every prime $p$,
`primaryPart H p` is cocyclic or $\top$, and for at least one prime $p$, `primaryPart H p` is
cocyclic. -/
theorem isCocyclic_iff_forall_primaryPart {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) :
    IsCocyclic H ↔
      (∀ p : ℕ, p.Prime → IsCocyclic (primaryPart H p) ∨ primaryPart H p = ⊤) ∧
        ∃ p : ℕ, p.Prime ∧ IsCocyclic (primaryPart H p) := by
  let Q : (Nat.card G).primeFactors → Type _ :=
    fun q ↦ primarySubgroup G q.1 ⧸ primaryPart H q.1
  have eQ : (G ⧸ H) ≃* (∀ q, Q q) := quotientMulEquivPiQuotientPrimaryPart H
  rw [isCocyclic_iff_of_comm]
  constructor
  · rintro ⟨hne, hcyc⟩
    have : IsCyclic (G ⧸ H) := hcyc
    have hall : ∀ p : ℕ, p.Prime → IsCocyclic (primaryPart H p) ∨ primaryPart H p = ⊤ := by
      intro p hp
      by_cases hmem : p ∈ (Nat.card G).primeFactors
      · let evalP : (∀ q, Q q) →* Q ⟨p, hmem⟩ := Pi.evalMonoidHom Q ⟨p, hmem⟩
        have hsurj : Function.Surjective (evalP.comp eQ.toMonoidHom) := fun y ↦ by
          obtain ⟨x, hx⟩ := eQ.surjective (Function.update 1 ⟨p, hmem⟩ y)
          exact ⟨x, by simp [evalP, hx]⟩
        have hcyc_p : IsCyclic (Q ⟨p, hmem⟩) := isCyclic_of_surjective _ hsurj
        by_cases htop : primaryPart H p = ⊤
        · exact Or.inr htop
        · exact Or.inl (isCocyclic_iff_of_comm.mpr ⟨htop, hcyc_p⟩)
      · exact Or.inr (primaryPart_eq_top_of_notMem H hp hmem)
    refine ⟨hall, ?_⟩
    by_contra hex; push Not at hex
    have hH_top : H = ⊤ := eq_top_iff.mpr fun g _ ↦ by
      rw [← (primaryDecompositionMulEquiv G).apply_symm_apply g, mem_iff_forall_mem_primaryPart]
      intro p
      rw [(hall p.1 (Nat.prime_of_mem_primeFactors p.2)).resolve_left
        (hex p.1 (Nat.prime_of_mem_primeFactors p.2))]
      exact Subgroup.mem_top _
    exact hne hH_top
  · rintro ⟨hall, p₀, hp₀, hcc₀⟩
    have : IsCyclic (∀ q, Q q) := by
      refine isCyclic_pi_of_coprime Q (fun p q hpq ↦ ?_) fun p ↦ ?_
      · have hdiv (r : (Nat.card G).primeFactors) :
            Nat.card (Q r) ∣ r.1 ^ (Nat.card G).factorization r.1 := by
          rw [← natCard_primarySubgroup G (Nat.prime_of_mem_primeFactors r.2)]
          exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (primaryPart H r.1)).symm ▸
            dvd_mul_right _ _
        have hcop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
          (Nat.prime_of_mem_primeFactors q.2)).mpr (Subtype.coe_ne_coe.mpr hpq)
        exact (hcop.pow _ _).coprime_dvd_left (hdiv p) |>.coprime_dvd_right (hdiv q)
      · rcases hall p.1 (Nat.prime_of_mem_primeFactors p.2) with hcc | htop
        · exact hcc.isCyclic_quotient
        · have hsub : Subsingleton (Q p) := by
            change Subsingleton (primarySubgroup G p.1 ⧸ primaryPart H p.1)
            rw [htop]
            exact QuotientGroup.subsingleton_quotient_top
          exact isCyclic_of_subsingleton
    have hH_ne : H ≠ ⊤ := fun htop ↦ hcc₀.ne_top <| (Subgroup.eq_top_iff' _).mpr fun x ↦
      (mem_primaryPart_iff H p₀ x).mpr (htop ▸ Subgroup.mem_top _)
    exact ⟨hH_ne, isCyclic_of_surjective eQ.symm eQ.symm.surjective⟩

/-- Two subgroups $H, K \le G$ of a finite abelian group $G$ are isomorphic iff
`primaryPart H p ≃* primaryPart K p` is nonempty for every prime $p$. -/
theorem nonempty_mulEquiv_iff_forall_primaryPart {G : Type*} [CommGroup G] [Finite G]
    (H K : Subgroup G) :
    Nonempty (H ≃* K) ↔ ∀ p : ℕ, p.Prime → Nonempty (primaryPart H p ≃* primaryPart K p) := by
  have heq (L : Subgroup G) (p : ℕ) :
      primaryPart L p ≃* Multiplicative (AddCommGroup.primaryComponent (Additive L) p) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ⟨⟨Additive.ofMul x.1.1, x.2⟩, by
        obtain ⟨k, hk⟩ := (mem_primarySubgroup_iff p x.1.1).mp x.1.2
        exact AddCommGroup.mem_primaryComponent.mpr
          ⟨k, Subtype.ext (Additive.toMul.injective hk)⟩⟩
      invFun := fun y ↦ ⟨⟨Additive.toMul y.toAdd.1.1, by
        obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp y.toAdd.2
        exact (mem_primarySubgroup_iff p _).mpr ⟨k, congrArg Subtype.val hk⟩⟩, y.toAdd.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hadd : Nonempty (H ≃* K) ↔ Nonempty (Additive H ≃+ Additive K) :=
    ⟨fun ⟨e⟩ ↦ ⟨e.toAdditive⟩, fun ⟨e⟩ ↦ ⟨e.toMultiplicative⟩⟩
  rw [hadd, AddCommGroup.nonempty_addEquiv_iff_forall_prime_primaryComponent]
  exact forall₂_congr fun p _ ↦
    ⟨fun ⟨ep⟩ ↦ ⟨(heq H p).trans (ep.toMultiplicative.trans (heq K p).symm)⟩,
     fun ⟨ep⟩ ↦ ⟨((heq H p).symm.trans (ep.trans (heq K p))).toAdditive⟩⟩

/-- Two subgroups $H, K \le G$ of a finite abelian group $G$ are $G$-isomorphic iff
`primaryPart H p` and `primaryPart K p` are `primarySubgroup G p`-isomorphic for every prime
$p$. -/
theorem isGIsomorphic_iff_forall_primaryPart {G : Type*} [CommGroup G] [Finite G]
    (H K : Subgroup G) :
    IsGIsomorphic H K ↔ ∀ p : ℕ, p.Prime → IsGIsomorphic (primaryPart H p) (primaryPart K p) := by
  rw [isGIsomorphic_iff]; simp_rw [isGIsomorphic_iff]
  constructor
  · rintro ⟨θ, rfl⟩ p _
    let θp : MulAut (primarySubgroup G p) :=
      { toFun := fun x ↦ ⟨θ x.1, by
          obtain ⟨k, hk⟩ := (mem_primarySubgroup_iff p x.1).mp x.2
          exact (mem_primarySubgroup_iff p (θ x.1)).mpr ⟨k, by rw [← map_pow, hk, map_one]⟩⟩
        invFun := fun y ↦ ⟨θ.symm y.1, by
          obtain ⟨k, hk⟩ := (mem_primarySubgroup_iff p y.1).mp y.2
          exact (mem_primarySubgroup_iff p (θ.symm y.1)).mpr ⟨k, by rw [← map_pow, hk, map_one]⟩⟩
        left_inv := fun x ↦ Subtype.ext (θ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (θ.apply_symm_apply y.1)
        map_mul' := fun x₁ x₂ ↦ Subtype.ext (θ.map_mul x₁.1 x₂.1) }
    refine ⟨θp, ?_⟩
    ext y; simp only [Subgroup.mem_map, mem_primaryPart_iff]
    refine ⟨by rintro ⟨x, hx, rfl⟩; exact Subgroup.mem_map_of_mem _ hx, fun hy ↦ ?_⟩
    rcases Subgroup.mem_map.mp hy with ⟨z, hz, hzy⟩
    have hz_prim : z ∈ primarySubgroup G p := by
      have hy_prim := y.2; rw [← hzy] at hy_prim
      obtain ⟨k, hk⟩ := (mem_primarySubgroup_iff p (θ z)).mp hy_prim
      exact (mem_primarySubgroup_iff p z).mpr ⟨k, θ.injective (by rw [map_pow, hk, map_one])⟩
    exact ⟨⟨z, hz_prim⟩, hz, Subtype.ext hzy⟩
  · intro h
    choose θp hθp using fun p : (Nat.card G).primeFactors ↦
      h p.1 (Nat.prime_of_mem_primeFactors p.2)
    let E := primaryDecompositionMulEquiv G
    let θprod : MulAut (∀ p : (Nat.card G).primeFactors, primarySubgroup G p.1) :=
      MulEquiv.piCongrRight θp
    refine ⟨E.symm.trans (θprod.trans E), ?_⟩
    ext g; rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change E (θprod (E.symm x)) ∈ K
      rw [mem_iff_forall_mem_primaryPart]; intro p; rw [← hθp p]
      exact Subgroup.mem_map_of_mem _
        ((mem_iff_forall_mem_primaryPart H _).mp (by simp [E, hx]) p)
    · intro hgK
      have hg' : ∀ p, E.symm g p ∈ primaryPart K p.1 :=
        (mem_iff_forall_mem_primaryPart K _).mp (by simp [E, hgK])
      refine ⟨E (θprod.symm (E.symm g)), ?_, ?_⟩
      · rw [mem_iff_forall_mem_primaryPart]; intro p
        rcases Subgroup.mem_map.mp ((hθp p).symm ▸ hg' p) with ⟨z, hz, hzg⟩
        simpa [θprod, (θp p).symm_apply_eq.mpr hzg.symm] using hz
      · change E (θprod (E.symm (E (θprod.symm (E.symm g))))) = g
        rw [E.symm_apply_apply, θprod.apply_symm_apply, E.apply_symm_apply]

/-- **Proposition 1.1 of `[AT]` (repaired abelian statement)**: in any finite abelian group $G$,
two cocyclic subgroups $H, K \le G$ are $G$-isomorphic iff they are isomorphic. -/
theorem isGIsomorphic_iff_nonempty_mulEquiv {G : Type*} [CommGroup G] [Finite G]
    {H K : Subgroup G} (hH : IsCocyclic H) (hK : IsCocyclic K) :
    IsGIsomorphic H K ↔ Nonempty (H ≃* K) := by
  refine ⟨IsGIsomorphic.nonempty_mulEquiv, fun hiso ↦ ?_⟩
  rw [isGIsomorphic_iff_forall_primaryPart]
  have hiso_p := (nonempty_mulEquiv_iff_forall_primaryPart H K).mp hiso
  have hccH := (isCocyclic_iff_forall_primaryPart H).mp hH
  have hccK := (isCocyclic_iff_forall_primaryPart K).mp hK
  intro p hp; obtain ⟨ep⟩ := hiso_p p hp
  have hcard := Nat.card_congr ep.toEquiv
  rcases hccH.1 p hp with hHp | hHtop
  · have hK_ne : primaryPart K p ≠ ⊤ := fun hKtop ↦ by
      rw [hKtop, Subgroup.card_top] at hcard
      exact hHp.ne_top (Subgroup.eq_top_of_card_eq _ hcard)
    exact (isGIsomorphic_iff_nonempty_mulEquiv_of_isPGroup hp
      (primarySubgroup_isPGroup G p) hHp ((hccK.1 p hp).resolve_right hK_ne)).mpr ⟨ep⟩
  · have hKtop : primaryPart K p = ⊤ := by
      rw [hHtop, Subgroup.card_top] at hcard; exact Subgroup.eq_top_of_card_eq _ hcard.symm
    rw [hHtop, hKtop]

/-! ### 4. Non-Abelian Order-16 Counterexample to Unamended `[AT]` Prop. 1.1 -/

private def semidirectInvAction :
    Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 4)) where
  toFun g :=
    { toFun := fun x ↦
        if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) g.toAdd = 0 then x else x⁻¹
      invFun := fun x ↦
        if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) g.toAdd = 0 then x else x⁻¹
      left_inv := fun x ↦ by revert g x; decide, right_inv := fun x ↦ by revert g x; decide
      map_mul' := fun x y ↦ by revert g x y; decide }
  map_one' := by ext x; revert x; decide
  map_mul' := fun g₁ g₂ ↦ by ext x; revert g₁ g₂ x; decide

/-- **Non-abelian counterexample to unamended Proposition 1.1 of `[AT]`**: in $C_4 \rtimes C_4$ of
order $16$, there exist isomorphic cocyclic subgroups $H, K \trianglelefteq G$ that are not
$G$-isomorphic. -/
theorem exists_not_isGIsomorphic_of_nonempty_mulEquiv_nonabelian :
    ∃ (φ : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 4)))
      (H K : Subgroup (SemidirectProduct (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) φ)),
      Nat.card (SemidirectProduct (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) φ) = 16 ∧
      IsCocyclic H ∧ IsCocyclic K ∧ Nonempty (H ≃* K) ∧ ¬ IsGIsomorphic H K := by
  let G := SemidirectProduct (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4))
    semidirectInvAction
  have hcardG : Nat.card G = 16 := by
    rw [Nat.card_congr (⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ :
        G ≃ Multiplicative (ZMod 4) × Multiplicative (ZMod 4)),
      Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let π₁ : G →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦
        Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.left.toAdd)
      map_one' := rfl, map_mul' := fun ⟨a, b⟩ ⟨c, d⟩ ↦ by revert a b c d; decide }
  let π₂ : G →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦
        Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.right.toAdd)
      map_one' := rfl, map_mul' := fun ⟨a, b⟩ ⟨c, d⟩ ↦ by revert a b c d; decide }
  have hπ₁_surj : Function.Surjective π₁ := fun y ↦ by
    rcases (by revert y; decide : ∃ a : Multiplicative (ZMod 4),
      Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a.toAdd) = y) with ⟨a, ha⟩
    exact ⟨⟨a, 1⟩, ha⟩
  have hπ₂_surj : Function.Surjective π₂ := fun y ↦ by
    rcases (by revert y; decide : ∃ b : Multiplicative (ZMod 4),
      Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b.toAdd) = y) with ⟨b, hb⟩
    exact ⟨⟨1, b⟩, hb⟩
  let H : Subgroup G := π₁.ker; let K : Subgroup G := π₂.ker
  have hH_cc : IsCocyclic H := by
    let eQ := QuotientGroup.quotientKerEquivOfSurjective π₁ hπ₁_surj; have := π₁.normal_ker
    refine isCocyclic_iff_of_normal.mpr ⟨fun htop ↦ ?_,
      isCyclic_of_surjective eQ.symm eQ.symm.surjective⟩
    exact (by decide : π₁ ⟨Multiplicative.ofAdd 1, 1⟩ ≠ 1)
      (show (⟨Multiplicative.ofAdd 1, 1⟩ : G) ∈ H from htop ▸ Subgroup.mem_top _)
  have hK_cc : IsCocyclic K := by
    let eQ := QuotientGroup.quotientKerEquivOfSurjective π₂ hπ₂_surj; have := π₂.normal_ker
    refine isCocyclic_iff_of_normal.mpr ⟨fun htop ↦ ?_,
      isCyclic_of_surjective eQ.symm eQ.symm.surjective⟩
    exact (by decide : π₂ ⟨1, Multiplicative.ofAdd 1⟩ ≠ 1)
      (show (⟨1, Multiplicative.ofAdd 1⟩ : G) ∈ K from htop ▸ Subgroup.mem_top _)
  have hmul_swap : ∀ x y : G, π₁ x = 1 → π₁ y = 1 →
      (⟨(x * y).right, (x * y).left⟩ : G) = ⟨x.right, x.left⟩ * ⟨y.right, y.left⟩ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2; revert a b c d h1 h2; decide
  let eHK : H ≃* K :=
    { toFun := fun x ↦ ⟨⟨x.1.right, x.1.left⟩, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1.right, y.1.left⟩, y.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_mul' := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (hmul_swap x y hx hy) }
  have hcomm_inv :
      ∀ g h : G, (g * h * g⁻¹ * h⁻¹).right = 1 ∧ (g * h * g⁻¹ * h⁻¹).left ^ 2 = 1 := by
    rintro ⟨a, b⟩ ⟨c, d⟩; revert a b c d; decide
  have hH_sq : ∀ z ∈ H, (z ^ 2).left = 1 := fun ⟨a, b⟩ hz ↦ by
    have hz' : π₁ ⟨a, b⟩ = 1 := hz; revert a b hz'; decide
  refine ⟨semidirectInvAction, H, K, hcardG, hH_cc, hK_cc, ⟨eHK⟩, fun hiso ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := isGIsomorphic_iff.mp hiso
  let a : G := ⟨1, Multiplicative.ofAdd 1⟩; let b : G := ⟨Multiplicative.ofAdd 1, 1⟩
  have hθbH : θ.symm b ∈ H := by
    rcases Subgroup.mem_map.mp (hθ.symm ▸ (by decide : b ∈ K)) with ⟨w, hw, hwb⟩
    simpa [θ.symm_apply_eq.mpr hwb.symm] using hw
  have hcomm_eq : (θ.symm b) ^ 2 = θ.symm a * θ.symm b * (θ.symm a)⁻¹ * (θ.symm b)⁻¹ := by
    rw [← map_pow, (by decide : b ^ 2 = a * b * a⁻¹ * b⁻¹),
      map_mul, map_mul, map_mul, map_inv, map_inv]
  have hcomm_prop := hcomm_inv (θ.symm a) (θ.symm b); rw [← hcomm_eq] at hcomm_prop
  have h1 : (θ.symm b) ^ 2 = 1 := SemidirectProduct.ext (hH_sq (θ.symm b) hθbH) hcomm_prop.1
  exact (by decide : b ^ 2 ≠ 1) (θ.symm.injective (by rw [map_pow, h1, map_one]))

end PrimaryCocyclic

end Papers.arxiv_2201_06366
