module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Loukaki and Alexander Moretó,
   "On the number of constituents of products of characters", arXiv:2201.08274,
   https://arxiv.org/abs/2201.08274. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.CharacterTable.Constituents
public import Mathlib.GroupTheory.RegularWreathProduct

import PaperLib.GroupTheory.PGroup.NormalAbelian

/-!
# Regular Wreath Product Structure for $C_p \wr C_p$ and Base Linear Characters

Structural group-theoretic and representation-theoretic foundations for the regular wreath product
$C_p \wr C_p = \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z}) \wr_r
\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ in the Loukaki–Moretó counterexample
(`arXiv:2201.08274`).

## Main declarations

- General `RegularWreathProduct D Q` infrastructure: `RegularWreathProduct.baseSubgroup`,
  `RegularWreathProduct.baseSubgroup_def`, `RegularWreathProduct.mem_baseSubgroup_iff`,
  `RegularWreathProduct.instNormalBaseSubgroup`, `RegularWreathProduct.baseMulEquiv`,
  `RegularWreathProduct.quotientBaseMulEquiv`, `RegularWreathProduct.index_baseSubgroup`,
  `RegularWreathProduct.natCard_baseSubgroup`, `RegularWreathProduct.isMulCommutative_baseSubgroup`,
  `RegularWreathProduct.isPGroup_of_isPGroup`, `RegularWreathProduct.instFintype`,
  `RegularWreathProduct.diagHom`, `RegularWreathProduct.singleHom`.
- Structure of $C_p \wr C_p$: `RegularWreathProduct.isPGroup_cyclicWreath`,
  `RegularWreathProduct.natCard_cyclicWreath`,
  `RegularWreathProduct.natCard_baseSubgroup_cyclicWreath`,
  `RegularWreathProduct.index_baseSubgroup_cyclicWreath`,
  `RegularWreathProduct.pow_prime_eq_one_baseSubgroup`,
  `RegularWreathProduct.center_cyclicWreath_eq_range_diagHom`,
  `RegularWreathProduct.natCard_center_cyclicWreath`,
  `RegularWreathProduct.center_cyclicWreath_eq_zpowers`,
  `RegularWreathProduct.center_le_of_normal_ne_bot_cyclicWreath`.
- Base linear characters and induction for $C_p \wr C_p$:
  `RegularWreathProduct.baseLinearChar`, `RegularWreathProduct.baseLinearChar_apply`,
  `RegularWreathProduct.baseLinearChar_singleHom`, `RegularWreathProduct.baseLinearChar_diagHom`,
  `RegularWreathProduct.baseLinearChar_add`, `RegularWreathProduct.baseLinearChar_zero`,
  `RegularWreathProduct.baseLinearChar_neg`, `RegularWreathProduct.baseLinearChar_sub`,
  `RegularWreathProduct.baseLinearCharEquiv`, `RegularWreathProduct.conjLinearChar_baseLinearChar`,
  `RegularWreathProduct.conjLinearChar_baseLinearChar_eq_iff`,
  `RegularWreathProduct.indFDRep_baseLinearChar_mem_irreducibleCharacters_iff`,
  `RegularWreathProduct.character_indFDRep_baseLinearChar_diagHom`.
-/

@[expose] public section

namespace Papers.arxiv_2201_08274

open _root_.RegularWreathProduct

/-! ### Section 1: General `RegularWreathProduct D Q` Infrastructure -/

section General

variable (D Q : Type*) [Group D] [Group Q]

/-- The normal base subgroup of `D ≀ᵣ Q`, defined as the kernel of
`RegularWreathProduct.rightHom`. -/
def baseSubgroup : Subgroup (D ≀ᵣ Q) :=
  (rightHom : D ≀ᵣ Q →* Q).ker

/-- Unfolding equation for `RegularWreathProduct.baseSubgroup`. -/
theorem baseSubgroup_def : baseSubgroup D Q = (rightHom : D ≀ᵣ Q →* Q).ker := rfl

variable {D Q} in
/-- Membership characterization for `RegularWreathProduct.baseSubgroup`. -/
@[simp, grind =]
theorem mem_baseSubgroup_iff (w : D ≀ᵣ Q) : w ∈ baseSubgroup D Q ↔ w.right = 1 := Iff.rfl

/-- The base subgroup `RegularWreathProduct.baseSubgroup D Q` is normal in `D ≀ᵣ Q`. -/
instance instNormalBaseSubgroup : (baseSubgroup D Q).Normal :=
  (rightHom : D ≀ᵣ Q →* Q).normal_ker

/-- Canonical group isomorphism identifying `RegularWreathProduct.baseSubgroup D Q` with the
function group `Q → D`. -/
def baseMulEquiv : baseSubgroup D Q ≃* (Q → D) where
  toFun w := w.1.left
  invFun f := ⟨⟨f, 1⟩, rfl⟩
  left_inv w := Subtype.ext (RegularWreathProduct.ext rfl ((mem_baseSubgroup_iff w.1).mp w.2).symm)
  right_inv _ := rfl
  map_mul' a b := by
    ext x
    simp [(mem_baseSubgroup_iff a.1).mp a.2]

variable {D Q} in
/-- Evaluation of `RegularWreathProduct.baseMulEquiv`. -/
@[simp, grind =]
theorem baseMulEquiv_apply (w : baseSubgroup D Q) : baseMulEquiv D Q w = w.1.left := rfl

variable {D Q} in
/-- Evaluation of `(RegularWreathProduct.baseMulEquiv D Q).symm`. -/
@[simp, grind =]
theorem baseMulEquiv_symm_apply (f : Q → D) :
    (baseMulEquiv D Q).symm f = ⟨⟨f, 1⟩, rfl⟩ := rfl

/-- Canonical isomorphism identifying `(D ≀ᵣ Q) ⧸ baseSubgroup D Q` with `Q`. -/
def quotientBaseMulEquiv : (D ≀ᵣ Q ⧸ baseSubgroup D Q) ≃* Q :=
  QuotientGroup.quotientKerEquivOfRightInverse (rightHom : D ≀ᵣ Q →* Q) inl fun_id

variable {D Q} in
/-- Evaluation of `RegularWreathProduct.quotientBaseMulEquiv` on a coset representative. -/
@[simp, grind =]
theorem quotientBaseMulEquiv_mk (w : D ≀ᵣ Q) :
    quotientBaseMulEquiv D Q (QuotientGroup.mk w) = w.right := rfl

/-- The diagonal embedding `D →* D ≀ᵣ Q` sending `d` to `⟨fun _ ↦ d, 1⟩`. -/
def diagHom : D →* D ≀ᵣ Q where
  toFun d := ⟨fun _ ↦ d, 1⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

variable {D Q} in
/-- Base coordinate of `RegularWreathProduct.diagHom D Q d`. -/
@[simp, grind =]
theorem diagHom_left (d : D) : (diagHom D Q d).left = fun _ ↦ d := rfl

variable {D Q} in
/-- Top coordinate of `RegularWreathProduct.diagHom D Q d`. -/
@[simp, grind =]
theorem diagHom_right (d : D) : (diagHom D Q d).right = 1 := rfl

variable {D Q} in
/-- Every image of `RegularWreathProduct.diagHom` lies in `RegularWreathProduct.baseSubgroup`. -/
theorem diagHom_mem_baseSubgroup (d : D) : diagHom D Q d ∈ baseSubgroup D Q := rfl

/-- The single-coordinate embedding `D →* D ≀ᵣ Q` supported at `x : Q`. -/
def singleHom [DecidableEq Q] (x : Q) : D →* D ≀ᵣ Q where
  toFun d := ⟨Pi.mulSingle x d, 1⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext y <;> simp [Pi.mulSingle_mul]

variable {D Q} in
/-- Value of `RegularWreathProduct.singleHom D Q x d` at its supported coordinate `x`. -/
@[simp, grind =]
theorem singleHom_left_self [DecidableEq Q] (x : Q) (d : D) :
    (singleHom D Q x d).left x = d := by
  dsimp [singleHom]
  rw [Pi.mulSingle_eq_same]

variable {D Q} in
/-- Value of `RegularWreathProduct.singleHom D Q x d` away from `x`. -/
@[simp, grind =]
theorem singleHom_left_of_ne [DecidableEq Q] {x y : Q} (h : y ≠ x) (d : D) :
    (singleHom D Q x d).left y = 1 := by
  dsimp [singleHom]
  rw [Pi.mulSingle_eq_of_ne h]

variable {D Q} in
/-- Top coordinate of `RegularWreathProduct.singleHom D Q x d`. -/
@[simp, grind =]
theorem singleHom_right [DecidableEq Q] (x : Q) (d : D) :
    (singleHom D Q x d).right = 1 := rfl

variable {D Q} in
/-- Every image of `RegularWreathProduct.singleHom` lies in `RegularWreathProduct.baseSubgroup`. -/
theorem singleHom_mem_baseSubgroup [DecidableEq Q] (x : Q) (d : D) :
    singleHom D Q x d ∈ baseSubgroup D Q := rfl

end General

section GeneralLemmas

variable {D Q : Type*} [Group D] [Group Q]

/-- The index of `RegularWreathProduct.baseSubgroup D Q` in `D ≀ᵣ Q` equals `Nat.card Q`. -/
theorem index_baseSubgroup : (baseSubgroup D Q).index = Nat.card Q := by
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientBaseMulEquiv D Q).toEquiv]

/-- For finite `Q`, the cardinality of `RegularWreathProduct.baseSubgroup D Q` is
`Nat.card D ^ Nat.card Q`. -/
theorem natCard_baseSubgroup [Finite Q] :
    Nat.card (baseSubgroup D Q) = Nat.card D ^ Nat.card Q := by
  rw [Nat.card_congr (baseMulEquiv D Q).toEquiv, Nat.card_fun]

/-- When `D` is commutative, `RegularWreathProduct.baseSubgroup D Q` is commutative. -/
instance isMulCommutative_baseSubgroup [IsMulCommutative D] :
    IsMulCommutative (baseSubgroup D Q) where
  is_comm := ⟨fun a b ↦ (baseMulEquiv D Q).injective <| by
    rw [map_mul, map_mul]
    ext x
    exact mul_comm' _ _⟩

/-- The regular wreath product of two finite $p$-groups is a $p$-group. -/
theorem isPGroup_of_isPGroup {p : ℕ} [Fact p.Prime] [Finite D] [Finite Q]
    (hD : IsPGroup p D) (hQ : IsPGroup p Q) : IsPGroup p (D ≀ᵣ Q) := by
  obtain ⟨m, hm⟩ := hD.exists_card_eq
  obtain ⟨n, hn⟩ := hQ.exists_card_eq
  refine IsPGroup.of_card (n := m * p ^ n + n) ?_
  rw [RegularWreathProduct.card, hm, hn, ← pow_mul, ← pow_add]

/-- When `Q` is nonempty, `RegularWreathProduct.diagHom` is injective. -/
theorem diagHom_injective [Nonempty Q] : Function.Injective (diagHom D Q) :=
  fun _ _ h ↦ ‹Nonempty Q›.elim fun x ↦ congrArg (fun w : D ≀ᵣ Q ↦ w.left x) h

/-- When `D` is commutative, every diagonal element `RegularWreathProduct.diagHom D Q d` is
central in `D ≀ᵣ Q`. -/
theorem diagHom_mem_center [IsMulCommutative D] (d : D) :
    diagHom D Q d ∈ Subgroup.center (D ≀ᵣ Q) :=
  Subgroup.mem_center_iff.mpr fun w ↦ by ext x <;> simp [mul_comm']

/-- Every single-coordinate embedding `RegularWreathProduct.singleHom D Q x` is injective. -/
theorem singleHom_injective [DecidableEq Q] (x : Q) :
    Function.Injective (singleHom D Q x) := fun _ _ h ↦ by
  simpa using congrArg (fun w : D ≀ᵣ Q ↦ w.left x) h

end GeneralLemmas

section Fintype

/-- Computable `Fintype` structure on `RegularWreathProduct D Q` induced along
`RegularWreathProduct.equivProd`. -/
instance instFintype {D Q : Type*} [Fintype D] [Fintype Q] [DecidableEq Q] :
    Fintype (D ≀ᵣ Q) :=
  Fintype.ofEquiv ((Q → D) × Q) (equivProd D Q).symm

end Fintype

/-! ### Section 2: Structure of $C_p \wr C_p$ -/

section CyclicWreath

/-- For prime $p$, $C_p \wr C_p$ is a $p$-group. -/
theorem isPGroup_cyclicWreath (p : ℕ) [Fact p.Prime] :
    IsPGroup p (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) :=
  isPGroup_of_isPGroup (ZModModule.isPGroup_multiplicative p (ZMod p))
    (ZModModule.isPGroup_multiplicative p (ZMod p))

/-- For nonzero $p$, $|C_p \wr C_p| = p^{p + 1}$. -/
theorem natCard_cyclicWreath (p : ℕ) [NeZero p] :
    Nat.card (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) = p ^ (p + 1) := by
  rw [RegularWreathProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_succ]

/-- For nonzero $p$, the base subgroup of $C_p \wr C_p$ has cardinality $p^p$. -/
theorem natCard_baseSubgroup_cyclicWreath (p : ℕ) [NeZero p] :
    Nat.card (baseSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod p))) = p ^ p := by
  rw [natCard_baseSubgroup, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The base subgroup of $C_p \wr C_p$ has index $p$. -/
theorem index_baseSubgroup_cyclicWreath (p : ℕ) :
    (baseSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod p))).index = p := by
  rw [index_baseSubgroup, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Every element of the base subgroup of $C_p \wr C_p$ has $p$-th power equal to $1$. -/
theorem pow_prime_eq_one_baseSubgroup (p : ℕ)
    (x : baseSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod p))) : x ^ p = 1 := by
  apply (baseMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod p))).injective
  ext y
  rw [map_pow, map_one, Pi.pow_apply, Pi.one_apply]
  change (baseMulEquiv _ _ x y) ^ p = 1
  rw [← ofAdd_toAdd (baseMulEquiv _ _ x y), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self,
    zero_mul, ofAdd_zero]

/-- For prime $p$, the center of $C_p \wr C_p$ is the image of `diagHom`. -/
theorem center_cyclicWreath_eq_range_diagHom (p : ℕ) [Fact p.Prime] :
    Subgroup.center (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) =
      (diagHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p))).range := by
  classical
  refine le_antisymm (fun w hw ↦ ?_) ?_
  · rw [Subgroup.mem_center_iff] at hw
    have hright : w.right = 1 := by
      by_contra hr
      let d : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
      let s : Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p) :=
        singleHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) 1 d
      have hcomm := congrArg (fun z : Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p) ↦
        z.left w.right) (hw s)
      simp only [mul_left, Pi.mul_apply, s, singleHom_right, inv_one, one_mul, inv_mul_cancel,
        singleHom_left_self, singleHom_left_of_ne hr] at hcomm
      have hd1 : d = 1 := (mul_left_cancel ((mul_one (w.left w.right)).trans hcomm)).symm
      have h10 : (1 : ZMod p) = 0 := congrArg Multiplicative.toAdd hd1
      exact one_ne_zero h10
    have hleft : ∀ x : Multiplicative (ZMod p), w.left x = w.left 1 := by
      intro x
      have hcomm := congrArg (fun z : Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p) ↦
        z.left 1) (hw (inl x⁻¹))
      simpa [mul_left, hright] using hcomm
    exact ⟨w.left 1, RegularWreathProduct.ext (funext fun x ↦ (hleft x).symm) hright.symm⟩
  · rintro _ ⟨d, rfl⟩
    exact diagHom_mem_center d

/-- For prime $p$, the center of $C_p \wr C_p$ has order $p$. -/
theorem natCard_center_cyclicWreath (p : ℕ) [Fact p.Prime] :
    Nat.card (Subgroup.center (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p))) = p := by
  rw [center_cyclicWreath_eq_range_diagHom]
  have hinj := diagHom_injective (D := Multiplicative (ZMod p)) (Q := Multiplicative (ZMod p))
  let f := diagHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
  let e : Multiplicative (ZMod p) ≃ f.range :=
    Equiv.ofBijective f.rangeRestrict ⟨f.rangeRestrict_injective_iff.mpr hinj,
      f.rangeRestrict_surjective⟩
  rw [Nat.card_congr e.symm, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- For prime $p$, the center of $C_p \wr C_p$ is generated by
`diagHom _ _ (Multiplicative.ofAdd 1)`. -/
theorem center_cyclicWreath_eq_zpowers (p : ℕ) [Fact p.Prime] :
    Subgroup.center (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) =
      Subgroup.zpowers
        (diagHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1)) := by
  rw [center_cyclicWreath_eq_range_diagHom]
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ⟨Multiplicative.ofAdd 1, rfl⟩)
  rintro _ ⟨d, rfl⟩
  let k : ZMod p := Multiplicative.toAdd d
  refine ⟨(k.val : ℤ), ?_⟩
  dsimp only
  rw [zpow_natCast, ← map_pow]
  congr 1
  rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
  exact ofAdd_toAdd d

/-- Every nontrivial normal subgroup of $C_p \wr C_p$ contains the center $Z(C_p \wr C_p)$. -/
theorem center_le_of_normal_ne_bot_cyclicWreath (p : ℕ) [Fact p.Prime]
    {N : Subgroup (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p))} [N.Normal]
    (hN : N ≠ ⊥) :
    Subgroup.center (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) ≤ N := by
  obtain ⟨Z₀, hZ₀_le, -, hZ₀_card⟩ :=
    (isPGroup_cyclicWreath p).exists_le_inf_center_card_eq_prime hN
  have hZ₀_eq : Z₀ = Subgroup.center (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) :=
    Subgroup.eq_of_le_of_card_ge (hZ₀_le.trans inf_le_right)
      (by rw [hZ₀_card, natCard_center_cyclicWreath])
  exact hZ₀_eq ▸ hZ₀_le.trans inf_le_left

end CyclicWreath

/-! ### Section 3: Base Linear Characters of $C_p \wr C_p$ and Their Induction -/

section BaseLinearChar

private lemma pow_mod_eq_pow {p : ℕ} {ε : ℂˣ} (hε : ε ^ p = 1) (n : ℕ) :
    ε ^ (n % p) = ε ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hε, one_pow, one_mul]

private lemma pow_val_add {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1) (a b : ZMod p) :
    ε ^ (a + b).val = ε ^ a.val * ε ^ b.val := by
  rw [ZMod.val_add, pow_mod_eq_pow hε, pow_add]

private lemma pow_val_neg {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1) (a : ZMod p) :
    ε ^ (-a).val = (ε ^ a.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_val_add hε, neg_add_cancel, ZMod.val_zero, pow_zero]

private lemma pow_val_sum {ι : Type*} {p : ℕ} [NeZero p] (s : Finset ι) (f : ι → ZMod p)
    {ε : ℂˣ} (hε : ε ^ p = 1) :
    ε ^ (∑ x ∈ s, f x).val = ∏ x ∈ s, ε ^ (f x).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs, pow_val_add hε, ih]

/-- The linear character of `baseSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod p))`
associated to a coefficient tuple `i : ZMod p → ZMod p` and `p`-th root of unity `ε`. -/
def baseLinearChar {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1) (i : ZMod p → ZMod p) :
    baseSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) →* ℂˣ where
  toFun w := ∏ x : ZMod p,
    ε ^ (i x * Multiplicative.toAdd (w.1.left (Multiplicative.ofAdd x))).val
  map_one' := by simp
  map_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have ha : a.1.right = 1 := (mem_baseSubgroup_iff a.1).mp a.2
    have hmul : (a * b).1.left (Multiplicative.ofAdd x) =
        a.1.left (Multiplicative.ofAdd x) * b.1.left (Multiplicative.ofAdd x) := by
      change (a.1 * b.1).left (Multiplicative.ofAdd x) = _
      simp [mul_left, ha]
    rw [hmul, toAdd_mul, mul_add, pow_val_add hε]

/-- Evaluation formula for `RegularWreathProduct.baseLinearChar`. -/
@[simp]
theorem baseLinearChar_apply {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1)
    (i : ZMod p → ZMod p)
    (w : baseSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod p))) :
    baseLinearChar hε i w =
      ∏ x : ZMod p, ε ^ (i x * Multiplicative.toAdd (w.1.left (Multiplicative.ofAdd x))).val :=
  rfl

/-- Evaluation of `RegularWreathProduct.baseLinearChar` on a single-coordinate generator
`singleHom _ _ x d`. -/
theorem baseLinearChar_singleHom {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1)
    (i : ZMod p → ZMod p) (x d : Multiplicative (ZMod p)) :
    baseLinearChar hε i
        ⟨singleHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) x d,
          singleHom_mem_baseSubgroup x d⟩ =
      ε ^ (i (Multiplicative.toAdd x) * Multiplicative.toAdd d).val := by
  rw [baseLinearChar_apply, Finset.prod_eq_single (Multiplicative.toAdd x)]
  · simp
  · intro y _ hy
    have hne : Multiplicative.ofAdd y ≠ x := fun h ↦ hy (by rw [← h, toAdd_ofAdd])
    simp [singleHom_left_of_ne hne]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Evaluation of `RegularWreathProduct.baseLinearChar` on a diagonal element `diagHom _ _ d`. -/
theorem baseLinearChar_diagHom {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1)
    (i : ZMod p → ZMod p) (d : Multiplicative (ZMod p)) :
    baseLinearChar hε i
        ⟨diagHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) d,
          diagHom_mem_baseSubgroup d⟩ =
      ε ^ (Multiplicative.toAdd d * ∑ x : ZMod p, i x).val := by
  rw [baseLinearChar_apply]
  simp_rw [diagHom_left, mul_comm (i _) (Multiplicative.toAdd d)]
  rw [← pow_val_sum Finset.univ (fun x ↦ Multiplicative.toAdd d * i x) hε, Finset.mul_sum]

/-- `RegularWreathProduct.baseLinearChar` sends pointwise sums of tuples to pointwise products
of linear characters. -/
@[simp]
theorem baseLinearChar_add {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1)
    (i j : ZMod p → ZMod p) :
    baseLinearChar hε (i + j) = baseLinearChar hε i * baseLinearChar hε j := by
  refine MonoidHom.ext fun w ↦ ?_
  simp only [MonoidHom.mul_apply, baseLinearChar_apply, Pi.add_apply, add_mul]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ ↦ pow_val_add hε _ _

/-- `RegularWreathProduct.baseLinearChar` sends the zero tuple to the trivial linear character. -/
@[simp]
theorem baseLinearChar_zero {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1) :
    baseLinearChar hε (0 : ZMod p → ZMod p) = 1 := by
  refine MonoidHom.ext fun w ↦ ?_
  simp

/-- `RegularWreathProduct.baseLinearChar` sends negation of tuples to inversion of linear
characters. -/
@[simp]
theorem baseLinearChar_neg {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1)
    (i : ZMod p → ZMod p) :
    baseLinearChar hε (-i) = (baseLinearChar hε i)⁻¹ := by
  refine MonoidHom.ext fun w ↦ ?_
  simp only [MonoidHom.inv_apply, baseLinearChar_apply, Pi.neg_apply, neg_mul]
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun x _ ↦ pow_val_neg hε _

/-- `RegularWreathProduct.baseLinearChar` sends pointwise differences of tuples to `lam * mu⁻¹`. -/
@[simp]
theorem baseLinearChar_sub {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1)
    (i j : ZMod p → ZMod p) :
    baseLinearChar hε (i - j) = baseLinearChar hε i * (baseLinearChar hε j)⁻¹ := by
  rw [sub_eq_add_neg, baseLinearChar_add, baseLinearChar_neg]

/-- When `ε` is a primitive `p`-th root of unity in `ℂˣ`, `baseLinearChar hε.pow_eq_one` defines a
bijection between `ZMod p → ZMod p` and the linear characters of the base subgroup of
`C_p ≀ C_p`. -/
noncomputable def baseLinearCharEquiv {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : IsPrimitiveRoot ε p) :
    (ZMod p → ZMod p) ≃
      (baseSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) →* ℂˣ) := by
  refine Equiv.ofBijective (baseLinearChar hε.pow_eq_one) ⟨?_, ?_⟩
  · intro i j hij
    ext x
    have hval := congrArg (fun f : baseSubgroup _ _ →* ℂˣ ↦
      f ⟨singleHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
        (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1), singleHom_mem_baseSubgroup _ _⟩) hij
    simp only [baseLinearChar_singleHom, toAdd_ofAdd, mul_one] at hval
    exact ZMod.val_injective p (hε.pow_inj (i x).val_lt (j x).val_lt hval)
  · intro lam
    have hex : ∀ x : ZMod p, ∃ k : ZMod p,
        ε ^ k.val = lam ⟨singleHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
          (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1), singleHom_mem_baseSubgroup _ _⟩ := by
      intro x
      let g : baseSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) :=
        ⟨singleHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
          (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1), singleHom_mem_baseSubgroup _ _⟩
      have hpow : lam g ^ p = 1 := by
        rw [← map_pow, pow_prime_eq_one_baseSubgroup, map_one]
      obtain ⟨k, hk_lt, hk_eq⟩ :=
        hε.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity p (lam g)).mpr hpow)
      refine ⟨(k : ZMod p), ?_⟩
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
    choose i hi using hex
    refine ⟨i, MonoidHom.ext fun w ↦ ?_⟩
    have hgen : ∀ (x : ZMod p) (d : Multiplicative (ZMod p)),
        (⟨singleHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
          (Multiplicative.ofAdd x) d, singleHom_mem_baseSubgroup _ _⟩ :
          baseSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod p))) =
        (⟨singleHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
          (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1),
          singleHom_mem_baseSubgroup _ _⟩) ^ (Multiplicative.toAdd d).val := by
      intro x d
      refine Subtype.ext ?_
      change singleHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
          (Multiplicative.ofAdd x) d =
        singleHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
          (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd d).val
      rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    let lam' : (Multiplicative (ZMod p) → Multiplicative (ZMod p)) →* ℂˣ :=
      lam.comp (baseMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod p))).symm.toMonoidHom
    calc
      baseLinearChar hε.pow_eq_one i w
          = ∏ x : ZMod p,
              ε ^ (i x * Multiplicative.toAdd (w.1.left (Multiplicative.ofAdd x))).val := rfl
      _ = ∏ x : ZMod p,
            (ε ^ (i x).val) ^
              (Multiplicative.toAdd (w.1.left (Multiplicative.ofAdd x))).val :=
            Finset.prod_congr rfl fun x _ ↦ by
              rw [ZMod.val_mul, ← pow_mul]
              conv_rhs =>
                rw [← Nat.div_add_mod
                  ((i x).val *
                    (Multiplicative.toAdd (w.1.left (Multiplicative.ofAdd x))).val) p,
                  pow_add, pow_mul, hε.pow_eq_one, one_pow, one_mul]
      _ = ∏ x : ZMod p, lam ((⟨singleHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
            (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1),
            singleHom_mem_baseSubgroup _ _⟩) ^
            (Multiplicative.toAdd (w.1.left (Multiplicative.ofAdd x))).val) := by
            refine Finset.prod_congr rfl fun x _ ↦ ?_
            rw [hi x, map_pow]
      _ = ∏ x : ZMod p, lam' (Pi.mulSingle (Multiplicative.ofAdd x)
            (w.1.left (Multiplicative.ofAdd x))) :=
            Finset.prod_congr rfl fun x _ ↦ by rw [← hgen x]; rfl
      _ = lam' (∏ x : ZMod p, Pi.mulSingle (Multiplicative.ofAdd x)
            (w.1.left (Multiplicative.ofAdd x))) := (map_prod lam' _ _).symm
      _ = lam w := by
            have hw : baseMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) w =
                ∏ x : ZMod p,
                  Pi.mulSingle (Multiplicative.ofAdd x)
                    (w.1.left (Multiplicative.ofAdd x)) := by
              ext q
              rw [baseMulEquiv_apply, Finset.prod_apply,
                Finset.prod_eq_single (Multiplicative.toAdd q)]
              · simp
              · intro y _ hy
                have hne : q ≠ Multiplicative.ofAdd y := fun h ↦ hy (by rw [h, toAdd_ofAdd])
                exact Pi.mulSingle_eq_of_ne hne _
              · exact fun h ↦ (h (Finset.mem_univ _)).elim
            rw [← hw]
            exact congrArg lam ((baseMulEquiv (Multiplicative (ZMod p))
              (Multiplicative (ZMod p))).symm_apply_apply w)

/-- Evaluation of `RegularWreathProduct.baseLinearCharEquiv`. -/
@[simp]
theorem baseLinearCharEquiv_apply {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : IsPrimitiveRoot ε p)
    (i : ZMod p → ZMod p) :
    baseLinearCharEquiv hε i = baseLinearChar hε.pow_eq_one i := rfl

/-- Conjugating `baseLinearChar hε i` by `g : C_p ≀ C_p` shifts the indexing tuple by
`Multiplicative.toAdd g.right`. -/
theorem conjLinearChar_baseLinearChar {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1)
    (g : Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) (i : ZMod p → ZMod p) :
    TauCeti.conjLinearChar g (baseLinearChar hε i) =
      baseLinearChar hε (fun y ↦ i (y - Multiplicative.toAdd g.right)) := by
  refine MonoidHom.ext fun n ↦ ?_
  rw [TauCeti.conjLinearChar_apply, baseLinearChar_apply, baseLinearChar_apply]
  have hn : n.1.right = 1 := (mem_baseSubgroup_iff n.1).mp n.2
  have hcoord : ∀ x : ZMod p,
      ((MulAut.conjNormal g⁻¹ n).1.left (Multiplicative.ofAdd x)) =
        n.1.left (g.right * Multiplicative.ofAdd x) := by
    intro x
    rw [MulAut.conjNormal_apply, inv_inv]
    simp only [mul_left, mul_right, inv_left, inv_right, inv_inv, hn, mul_one,
      Pi.mul_apply, Pi.inv_apply]
    rw [mul_comm (g.left (g.right * Multiplicative.ofAdd x))⁻¹, mul_assoc,
      inv_mul_cancel, mul_one]
  let r : ZMod p := Multiplicative.toAdd g.right
  have hr : g.right = Multiplicative.ofAdd r := (ofAdd_toAdd g.right).symm
  simp_rw [hcoord, hr, ← ofAdd_add, toAdd_ofAdd]
  refine Fintype.prod_equiv (Equiv.addLeft r)
    (fun x : ZMod p ↦
      ε ^ (i x * Multiplicative.toAdd (n.1.left (Multiplicative.ofAdd (r + x)))).val)
    (fun y : ZMod p ↦
      ε ^ (i (y - r) * Multiplicative.toAdd (n.1.left (Multiplicative.ofAdd y))).val)
    fun x ↦ ?_
  change ε ^ (i x * Multiplicative.toAdd (n.1.left (Multiplicative.ofAdd (r + x)))).val =
    ε ^ (i ((r + x) - r) * Multiplicative.toAdd (n.1.left (Multiplicative.ofAdd (r + x)))).val
  rw [add_sub_cancel_left]

/-- Two linear characters `g • baseLinearChar hε.pow_eq_one i` and `baseLinearChar hε.pow_eq_one j`
coincide if and only if the shifted tuple matches `j` pointwise. -/
theorem conjLinearChar_baseLinearChar_eq_iff {p : ℕ} [NeZero p] {ε : ℂˣ}
    (hε : IsPrimitiveRoot ε p)
    (g : Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) (i j : ZMod p → ZMod p) :
    TauCeti.conjLinearChar g (baseLinearChar hε.pow_eq_one i) =
        baseLinearChar hε.pow_eq_one j ↔
      ∀ y : ZMod p, i (y - Multiplicative.toAdd g.right) = j y := by
  rw [conjLinearChar_baseLinearChar, ← baseLinearCharEquiv_apply hε,
    ← baseLinearCharEquiv_apply hε, (baseLinearCharEquiv hε).injective.eq_iff, funext_iff]

/-- For a prime `p` and primitive `p`-th root of unity `ε`, the character of `C_p ≀ C_p` induced
from `baseLinearChar hε.pow_eq_one i` is irreducible if and only if `i` is not constant. -/
theorem indFDRep_baseLinearChar_mem_irreducibleCharacters_iff {p : ℕ} [Fact p.Prime] {ε : ℂˣ}
    (hε : IsPrimitiveRoot ε p) (i : ZMod p → ZMod p) :
    (TauCeti.indFDRep
        (FDRep.ofLinearCharacter (baseLinearChar hε.pow_eq_one i))).character ∈
        TauCeti.irreducibleCharacters ℂ
          (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) ↔
      ∃ x y : ZMod p, i x ≠ i y := by
  rw [TauCeti.indFDRep_ofLinearCharacter_mem_irreducibleCharacters_iff]
  simp_rw [conjLinearChar_baseLinearChar_eq_iff hε, mem_baseSubgroup_iff]
  constructor
  · intro hstab
    by_contra hcon
    push Not at hcon
    have hr : (inl (Multiplicative.ofAdd (1 : ZMod p)) :
        Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)).right = 1 :=
      hstab _ fun z ↦ hcon (z - _) z
    have h10 : (1 : ZMod p) = 0 := congrArg Multiplicative.toAdd hr
    exact one_ne_zero h10
  · rintro ⟨x, y, hxy⟩ g hshift
    by_contra hr
    have hd : Multiplicative.toAdd g.right ≠ 0 := fun h ↦ hr (by
      rw [← ofAdd_toAdd g.right, h, ofAdd_zero])
    have hsucc : ∀ z : ZMod p, i (z + Multiplicative.toAdd g.right) = i z := fun z ↦ by
      simpa using (hshift (z + Multiplicative.toAdd g.right)).symm
    have hstep : ∀ k : ℕ, i (x + k • Multiplicative.toAdd g.right) = i x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, ← add_assoc, hsucc, ih]
    let k : ℕ := ((y - x) * (Multiplicative.toAdd g.right)⁻¹).val
    have hpos : 0 < (Multiplicative.toAdd g.right).val :=
      Nat.pos_of_ne_zero fun h ↦
        hd (by rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g.right), h, Nat.cast_zero])
    have hcop : Nat.Coprime (Multiplicative.toAdd g.right).val p :=
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hpos (Multiplicative.toAdd g.right).val_lt)).symm
    have hinv : (Multiplicative.toAdd g.right)⁻¹ * Multiplicative.toAdd g.right = 1 := by
      rw [mul_comm, ZMod.mul_inv_eq_gcd, hcop.gcd_eq_one, Nat.cast_one]
    have hk : x + k • Multiplicative.toAdd g.right = y := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, hinv, mul_one, add_sub_cancel]
    exact hxy ((hstep k).symm.trans (by rw [hk]))

/-- Value at the central generator `diagHom _ _ (Multiplicative.ofAdd 1)` of the character of
`C_p ≀ C_p` induced from `baseLinearChar hε i`. -/
theorem character_indFDRep_baseLinearChar_diagHom {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1)
    (i : ZMod p → ZMod p) :
    (TauCeti.indFDRep (FDRep.ofLinearCharacter (baseLinearChar hε i))).character
        (diagHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1)) =
      (p : ℂ) * (ε : ℂ) ^ (∑ x : ZMod p, i x).val := by
  classical
  let P := Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)
  let N := baseSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
  let instFintype : Fintype (P ⧸ N) := N.fintypeQuotientOfFiniteIndex
  let d : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
  let n : N := ⟨diagHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) d,
    diagHom_mem_baseSubgroup d⟩
  change (TauCeti.indFDRep (FDRep.ofLinearCharacter (baseLinearChar hε i))).character n = _
  rw [TauCeti.character_indFDRep_ofLinearCharacter_apply_mem]
  have hterm : ∀ t : P ⧸ N,
      (TauCeti.conjLinearChar t.out (baseLinearChar hε i) n : ℂ) =
        (ε : ℂ) ^ (∑ x : ZMod p, i x).val := by
    intro t
    have hconj : MulAut.conjNormal t.out⁻¹ n = n := Subtype.ext <| by
      rw [MulAut.conjNormal_apply]
      have hcent := Subgroup.mem_center_iff.mp (diagHom_mem_center (Q := Multiplicative (ZMod p)) d)
        t.out
      change t.out⁻¹ * diagHom _ _ d * (t.out⁻¹)⁻¹ = diagHom _ _ d
      rw [inv_inv, mul_assoc, ← hcent, inv_mul_cancel_left]
    rw [TauCeti.conjLinearChar_apply, hconj, baseLinearChar_diagHom, toAdd_ofAdd, one_mul,
      Units.val_pow_eq_pow_val]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, index_baseSubgroup_cyclicWreath]

end BaseLinearChar

end Papers.arxiv_2201_08274

end
