module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri, "Some
   results on pseudo MV-algebras with square roots", arXiv:2210.09350v1,
   https://arxiv.org/abs/2210.09350v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09350.Preliminaries
public import Papers.arxiv_2210_09350.SquareRootProps
public import Papers.arxiv_2210_09350.SquareRootBounds
public import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Prime.Infinite
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection

/-!
# Divisibility, Symmetric Examples, and Square Root Examples for `arxiv-2210.09350`

Formalizes Section 3.2 (`main.tex:656–718`) of Dvurečenskij and Zahiri, *"Some results on pseudo
MV-algebras with square roots"* (`arXiv:2210.09350v1`), under standard Lean axioms (Example 3.6
`(1)–(2)` and Example 3.7 `(i)–(vii)` via `ex_3_4_i`–`ex_3_4_vii_of_nontrivial` (and
`ex_3_4_vi_witness`), including the `PUnit` counterexample and `[Nontrivial G]` repair, plus
divisibility helpers `isTwoDivisible_iff`, `hasUniqueRoots_of_representable_or_chain`,
`isRepresentableLatticeGroup_nsmul_right_injective`, and
`isRepresentableLatticeGroup_le_of_nsmul_le`).
-/

namespace Papers.arxiv_2210_09350

open PseudoMVAlgebra

attribute [local instance] UnitalLGroupCat.addGroup UnitalLGroupCat.lattice
public section

section DivisibilityAndUniqueRoots

/-- `M` is two-divisible iff every `x : M` has a partial half `y + y = x`. -/
theorem isTwoDivisible_iff {M : Type*} [PseudoMVAlgebra M] :
    IsNDivisible 2 M ↔ ∀ x : M, ∃ y : M, IsPartialAddDefined y y ∧ y + y = x := by
  rw [PseudoMVAlgebra.isNDivisible_iff]; simp only [isPartialNSMulDefined_two, two_nsmul]

/-- In an $n$-divisible (`n ≥ 1`) pseudo MV-algebra with unique roots, $n$-th roots are unique. -/
theorem existsUnique_nsmul_eq_of_isNDivisible {M : Type*} [PseudoMVAlgebra M] {n : ℕ} (hn : 1 ≤ n)
    (hdiv : IsNDivisible n M) (huniq : HasUniqueRoots M) (x : M) :
    ∃! y : M, IsPartialNSMulDefined n y ∧ n • y = x :=
  let ⟨y, hy⟩ := (PseudoMVAlgebra.isNDivisible_iff n).mp hdiv x
  ⟨y, hy, fun _ hz ↦ huniq hn hz.1 hy.1 (hz.2.trans hy.2.symm)⟩

/-- In a two-divisible pseudo MV-algebra with unique roots, partial halves are unique. -/
theorem existsUnique_two_nsmul_eq_of_isNDivisible_two {M : Type*} [PseudoMVAlgebra M]
    (hdiv : IsNDivisible 2 M) (huniq : HasUniqueRoots M) (x : M) :
    ∃! y : M, IsPartialAddDefined y y ∧ y + y = x :=
  let ⟨y, hy⟩ := isTwoDivisible_iff.mp hdiv x
  ⟨y, hy, fun z hz ↦ huniq (by decide) ((isPartialNSMulDefined_two z).mpr hz.1)
    ((isPartialNSMulDefined_two y).mpr hy.1) (by rw [two_nsmul, two_nsmul, hz.2, hy.2])⟩

/-- Every representable pseudo MV-algebra and PMV-chain enjoys unique extraction of roots. -/
theorem hasUniqueRoots_of_representable_or_chain {M : Type*} [PseudoMVAlgebra M] :
    (IsRepresentablePseudoMV M → HasUniqueRoots M) ∧ (IsPseudoMVChain M → HasUniqueRoots M) :=
  ⟨fun h ↦ @IsRepresentablePseudoMV.hasUniqueRoots M _ h, fun h ↦ h.hasUniqueRoots⟩

section LGroupDivisibility

open IsRepresentableLatticeGroup (nsmul_le_nsmul_iff)

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]

/-- If every `g : G` has an $n$-th root (`n ≥ 1`), `UnitIntervalPseudoMV G u` is $n$-divisible. -/
theorem unitInterval_isNDivisible_of_forall_exists_nsmul {u : G} [Fact (0 ≤ u)] {n : ℕ}
    (hn : 1 ≤ n) (hdiv : ∀ g : G, ∃ h : G, n • h = g) :
    IsNDivisible n (UnitIntervalPseudoMV G u) :=
  (UnitIntervalPseudoMV.isNDivisible_iff_forall_icc hn).mpr fun x _ _ ↦ hdiv x

/-- If `G` is two-divisible, then `UnitIntervalPseudoMV G u` is two-divisible. -/
theorem unitInterval_isNDivisible_two_of_twoDivisible {u : G} [Fact (0 ≤ u)]
    (hdiv : ∀ g : G, ∃ h : G, h + h = g) : IsNDivisible 2 (UnitIntervalPseudoMV G u) :=
  unitInterval_isNDivisible_of_forall_exists_nsmul (by decide) fun g ↦
    let ⟨h, hh⟩ := hdiv g; ⟨h, (two_nsmul h).trans hh⟩

/-- If `G` is divisible, then `UnitIntervalPseudoMV G u` is divisible. -/
theorem unitInterval_isDivisible_of_divisible {u : G} [Fact (0 ≤ u)]
    (hdiv : ∀ n : ℕ, 1 ≤ n → ∀ g : G, ∃ h : G, n • h = g) :
    IsDivisible (UnitIntervalPseudoMV G u) :=
  fun n hn ↦ unitInterval_isNDivisible_of_forall_exists_nsmul hn (hdiv n hn)

/-- Every representable $\ell$-group enjoys unique extraction of roots. -/
theorem isRepresentableLatticeGroup_nsmul_right_injective [IsRepresentableLatticeGroup G] :
    ∀ ⦃n : ℕ⦄, 1 ≤ n → Function.Injective fun g : G ↦ n • g :=
  fun _ hn _ _ h ↦ (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff hn).mp h

/-- In a representable $\ell$-group, `n • x ≤ n • y` (`1 ≤ n`) implies `x ≤ y`. -/
theorem isRepresentableLatticeGroup_le_of_nsmul_le [IsRepresentableLatticeGroup G] {n : ℕ}
    (hn : 1 ≤ n) {x y : G} (h : n • x ≤ n • y) : x ≤ y := (nsmul_le_nsmul_iff hn).mp h

/-- Monotonicity of $n$-division in a representable (or linearly ordered) $\ell$-group. -/
theorem divN_mono [IsRepresentableLatticeGroup G] {n : ℕ} (hn : 1 ≤ n) (divN : G → G)
    (hdiv : ∀ g : G, n • divN g = g) {x y : G} (hxy : x ≤ y) : divN x ≤ divN y :=
  isRepresentableLatticeGroup_le_of_nsmul_le hn (by rwa [hdiv, hdiv])

/-- Preservation of binary joins by $n$-division in a representable $\ell$-group. -/
theorem divN_sup [IsRepresentableLatticeGroup G] {n : ℕ} (hn : 1 ≤ n) (divN : G → G)
    (hdiv : ∀ g : G, n • divN g = g) (x y : G) : divN (x ⊔ y) = divN x ⊔ divN y :=
  le_antisymm (isRepresentableLatticeGroup_le_of_nsmul_le hn <| (hdiv (x ⊔ y)).trans_le <|
    sup_le ((hdiv x).symm.trans_le ((nsmul_le_nsmul_iff hn).mpr le_sup_left))
      ((hdiv y).symm.trans_le ((nsmul_le_nsmul_iff hn).mpr le_sup_right)))
    (sup_le (divN_mono hn divN hdiv le_sup_left) (divN_mono hn divN hdiv le_sup_right))

/-- Preservation of binary meets by $n$-division in a representable $\ell$-group. -/
theorem divN_inf [IsRepresentableLatticeGroup G] {n : ℕ} (hn : 1 ≤ n) (divN : G → G)
    (hdiv : ∀ g : G, n • divN g = g) (x y : G) : divN (x ⊓ y) = divN x ⊓ divN y :=
  le_antisymm (le_inf (divN_mono hn divN hdiv inf_le_left) (divN_mono hn divN hdiv inf_le_right))
    (isRepresentableLatticeGroup_le_of_nsmul_le hn <| (le_inf
      (((nsmul_le_nsmul_iff hn).mpr inf_le_left).trans_eq (hdiv x))
      (((nsmul_le_nsmul_iff hn).mpr inf_le_right).trans_eq (hdiv y))).trans_eq
      (hdiv (x ⊓ y)).symm)

/-- Monotonicity of halving in a representable (or linearly ordered) $\ell$-group. -/
theorem half_mono [IsRepresentableLatticeGroup G] (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    {x y : G} (hxy : x ≤ y) : half x ≤ half y := divN_mono (by decide) half hhalf hxy

/-- Preservation of binary joins by halving in a representable $\ell$-group. -/
theorem half_sup [IsRepresentableLatticeGroup G] (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    (x y : G) : half (x ⊔ y) = half x ⊔ half y := divN_sup (by decide) half hhalf x y

/-- Preservation of binary meets by halving in a representable $\ell$-group. -/
theorem half_inf [IsRepresentableLatticeGroup G] (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    (x y : G) : half (x ⊓ y) = half x ⊓ half y := divN_inf (by decide) half hhalf x y

end LGroupDivisibility

end DivisibilityAndUniqueRoots

section PowInvAndExampleSym

/-- Additive subgroup $H(p) = \{ i / p^n \mid i \in \mathbb{Z},\, n \ge 1 \} \le \mathbb{Q}$. -/
@[expose] def powInvSubgroup (p : ℕ) [NeZero p] : AddSubgroup ℚ where
  carrier := {r : ℚ | ∃ (i : ℤ) (n : ℕ), 1 ≤ n ∧ r = (i : ℚ) / (p : ℚ) ^ n}
  zero_mem' := ⟨0, 1, le_rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨ia, na, _, rfl⟩ ⟨ib, nb, _, rfl⟩
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    exact ⟨ia * (p : ℤ) ^ nb + ib * (p : ℤ) ^ na, na + nb, by omega,
      by push_cast; rw [pow_add]; field_simp⟩
  neg_mem' := fun ⟨ia, na, hna, ha⟩ ↦ ⟨-ia, na, hna, by rw [ha]; push_cast; ring⟩

/-- Membership characterization for `powInvSubgroup p`. -/
@[simp] lemma mem_powInvSubgroup (p : ℕ) [NeZero p] {r : ℚ} :
    r ∈ powInvSubgroup p ↔ ∃ (i : ℤ) (n : ℕ), 1 ≤ n ∧ r = (i : ℚ) / (p : ℚ) ^ n := Iff.rfl

/-- Carrier set equality for `powInvSubgroup p`. -/
lemma powInvSubgroup_def (p : ℕ) [NeZero p] : (powInvSubgroup p : Set ℚ) =
    {r : ℚ | ∃ (i : ℤ) (n : ℕ), 1 ≤ n ∧ r = (i : ℚ) / (p : ℚ) ^ n} := rfl

/-- `1` belongs to `powInvSubgroup p` for every `p ≠ 0`. -/
theorem one_mem_powInvSubgroup (p : ℕ) [NeZero p] : (1 : ℚ) ∈ powInvSubgroup p :=
  (mem_powInvSubgroup p).mpr ⟨(p : ℤ), 1, le_rfl, by simp [Nat.cast_ne_zero.mpr (NeZero.ne p)]⟩

/-- Distinguished order unit `1` in `powInvSubgroup p`. -/
@[expose] def powInvUnit (p : ℕ) [NeZero p] : powInvSubgroup p := ⟨1, one_mem_powInvSubgroup p⟩

/-- Underlying rational value of `powInvUnit p` is `1`. -/
@[simp] lemma coe_powInvUnit (p : ℕ) [NeZero p] :
    ((powInvUnit p : powInvSubgroup p) : ℚ) = 1 := rfl

/-- Definitional equality for `powInvUnit p`. -/
lemma powInvUnit_def (p : ℕ) [NeZero p] : powInvUnit p = ⟨1, one_mem_powInvSubgroup p⟩ := rfl

/-- Nonnegativity fact `0 ≤ powInvUnit p`. -/
instance instFactZeroLePowInvUnit (p : ℕ) [NeZero p] :
    Fact ((0 : powInvSubgroup p) ≤ powInvUnit p) := ⟨Subtype.mk_le_mk.mpr zero_le_one⟩

private lemma isStrongOrderUnit_addSubgroup_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] (H : AddSubgroup K) (h1 : (1 : K) ∈ H) :
    Order.IsStrongOrderUnit (⟨1, h1⟩ : H) :=
  isStrongOrderUnit_iff_pos_nsmul.mpr ⟨Subtype.mk_le_mk.mpr zero_le_one, fun g ↦
    let ⟨n, hn⟩ := exists_nat_gt (g : K)
    ⟨n + 1, Nat.succ_pos n, Subtype.coe_le_coe.mp (by simp [nsmul_eq_mul]; linarith)⟩⟩

/-- `powInvUnit p` is a strong order unit in `powInvSubgroup p`. -/
theorem isStrongOrderUnit_powInvUnit (p : ℕ) [NeZero p] :
    Order.IsStrongOrderUnit (powInvUnit p) :=
  isStrongOrderUnit_addSubgroup_one (powInvSubgroup p) (one_mem_powInvSubgroup p)

/-- Pseudo MV-algebra isomorphism `Γ(powInvSubgroup 2, 1) ≃ dyadicUnitInterval`. -/
@[expose] def dyadicUnitIntervalEquiv :
    PseudoMVEquiv
      (UnitIntervalPseudoMV (powInvSubgroup 2) (powInvUnit 2)) dyadicUnitInterval where
  toFun x := ⟨⟨x.val.1, x.val_nonneg, x.val_le_unit⟩,
    let ⟨i, n, _, hx⟩ := (mem_powInvSubgroup 2).mp x.val.2; mem_dyadicUnitInterval.mpr ⟨n, i, hx⟩⟩
  invFun y := ⟨⟨y.1.val, let ⟨m, k, hy⟩ := mem_dyadicUnitInterval.mp y.2
    (mem_powInvSubgroup 2).mpr ((Nat.eq_zero_or_pos m).elim
      (fun hm ↦ ⟨2 * k, 1, le_rfl, by rw [hm, pow_zero, div_one] at hy; rw [hy]; push_cast; ring⟩)
      (fun hm ↦ ⟨k, m, hm, hy⟩))⟩, y.1.val_nonneg, y.1.val_le_unit⟩
  left_inv _ := UnitIntervalPseudoMV.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (UnitIntervalPseudoMV.ext rfl)
  map_add' _ _ := Subtype.ext (UnitIntervalPseudoMV.ext rfl)
  map_pNegL' _ := Subtype.ext (UnitIntervalPseudoMV.ext rfl)
  map_pNegR' _ := Subtype.ext (UnitIntervalPseudoMV.ext rfl)

/-- Forward evaluation of `dyadicUnitIntervalEquiv`. -/
@[simp] lemma dyadicUnitIntervalEquiv_apply
    (x : UnitIntervalPseudoMV (powInvSubgroup 2) (powInvUnit 2)) :
    (dyadicUnitIntervalEquiv x).1.val = x.val.1 := rfl

/-- Inverse evaluation of `dyadicUnitIntervalEquiv`. -/
@[simp] lemma dyadicUnitIntervalEquiv_symm_apply (y : dyadicUnitInterval) :
    (dyadicUnitIntervalEquiv.symm y).val.1 = y.1.val := rfl

/-- Definitional formula for `dyadicUnitIntervalEquiv`. -/
lemma dyadicUnitIntervalEquiv_def (x : UnitIntervalPseudoMV (powInvSubgroup 2) (powInvUnit 2)) :
    (dyadicUnitIntervalEquiv x).1 = ⟨x.val.1, x.val_nonneg, x.val_le_unit⟩ := rfl

private lemma powInvSubgroup_le_of_dvd {a b : ℕ} [NeZero a] [NeZero b] (hd : a ∣ b) :
    powInvSubgroup a ≤ powInvSubgroup b := by
  rintro x ⟨i, n, hn, rfl⟩; obtain ⟨q, hq⟩ := hd
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ NeZero.ne b (by simp [hq, h])
  exact (mem_powInvSubgroup b).mpr ⟨i * (q : ℤ) ^ n, n, hn,
    by rw [show (b : ℚ) = a * q by exact_mod_cast hq, mul_pow]; push_cast; field_simp⟩

/-- When `p ≠ 0` is even, `powInvSubgroup p` is two-divisible. -/
theorem powInvSubgroup_twoDivisible_of_even {p : ℕ} [NeZero p] (hp : Even p) :
    ∀ x : powInvSubgroup p, ∃ y : powInvSubgroup p, y + y = x := by
  rintro ⟨x, i, n, _, rfl⟩; rcases hp with ⟨q, _⟩
  have hqc : (p : ℚ) = 2 * (q : ℚ) := by exact_mod_cast (by omega : p = 2 * q)
  have hq0 : (q : ℚ) ≠ 0 := fun h ↦ Nat.cast_ne_zero.mpr (NeZero.ne p) (by rw [hqc, h, mul_zero])
  refine ⟨⟨(i * (q : ℤ) : ℚ) / (p : ℚ) ^ (n + 1), (mem_powInvSubgroup p).mpr
    ⟨i * (q : ℤ), n + 1, by omega, by push_cast; rfl⟩⟩, Subtype.ext ?_⟩
  dsimp only [AddSubgroup.coe_add]; rw [pow_succ, hqc]; push_cast; field_simp; ring

/-- For even `p ≠ 0`, `Γ(powInvSubgroup p, 1)` is two-divisible. -/
theorem isNDivisible_two_unitInterval_powInvSubgroup_of_even {p : ℕ} [NeZero p] (hp : Even p) :
    IsNDivisible 2 (UnitIntervalPseudoMV (powInvSubgroup p) (powInvUnit p)) :=
  unitInterval_isNDivisible_two_of_twoDivisible (powInvSubgroup_twoDivisible_of_even hp)

private lemma two_pow_mod_three_ne_zero : ∀ n : ℕ, (2 : ℤ) ^ n % 3 ≠ 0
  | 0 => by decide
  | n + 1 => by have := two_pow_mod_three_ne_zero n; rw [pow_succ]; omega

/-- `Γ(H(2), 1)` is `2`-divisible, not `3`-divisible, and not divisible. -/
theorem powInvSubgroup_two_divisibility :
    IsNDivisible 2 (UnitIntervalPseudoMV (powInvSubgroup 2) (powInvUnit 2)) ∧
      ¬ IsNDivisible 3 (UnitIntervalPseudoMV (powInvSubgroup 2) (powInvUnit 2)) ∧
      ¬ IsDivisible (UnitIntervalPseudoMV (powInvSubgroup 2) (powInvUnit 2)) :=
  have h3 :
      ¬ IsNDivisible 3 (UnitIntervalPseudoMV (powInvSubgroup 2) (powInvUnit 2)) := fun h ↦ by
    obtain ⟨y, hy⟩ := (UnitIntervalPseudoMV.isNDivisible_iff_forall_icc (by decide)).mp h
      (powInvUnit 2) (Subtype.mk_le_mk.mpr zero_le_one) le_rfl
    obtain ⟨i, n, _, hyval⟩ := (mem_powInvSubgroup 2).mp y.2
    have hq : 3 * ((i : ℚ) / (2 : ℚ) ^ n) = 1 := by
      simpa [nsmul_eq_mul, hyval] using congr_arg Subtype.val hy
    have hz : (3 * i : ℤ) = 2 ^ n := Int.cast_injective (α := ℚ) <| by
      have : (2 : ℚ) ^ n ≠ 0 := by positivity
      push_cast; field_simp at hq; linarith
    exact two_pow_mod_three_ne_zero n (by omega)
  ⟨isNDivisible_two_unitInterval_powInvSubgroup_of_even even_two, h3,
    fun h ↦ h3 (h 3 (by decide))⟩

/-- `SquareRootBounds.dyadicUnitInterval` is `2`-divisible, not `3`-divisible, not divisible. -/
theorem dyadicUnitInterval_divisibility :
    IsNDivisible 2 dyadicUnitInterval ∧ ¬ IsNDivisible 3 dyadicUnitInterval ∧
      ¬ IsDivisible dyadicUnitInterval :=
  ⟨(dyadicUnitIntervalEquiv.isNDivisible_iff 2).mp powInvSubgroup_two_divisibility.1,
   fun h ↦
     powInvSubgroup_two_divisibility.2.1 ((dyadicUnitIntervalEquiv.isNDivisible_iff 3).mpr h),
   fun h ↦ powInvSubgroup_two_divisibility.2.2 (dyadicUnitIntervalEquiv.isDivisible_iff.mpr h)⟩

/-- Whenever `p ≠ 0` is even, `powInvSubgroup 2 ≤ powInvSubgroup p`. -/
theorem powInvSubgroup_two_le_of_even {p : ℕ} [NeZero p] (hp : Even p) :
    powInvSubgroup 2 ≤ powInvSubgroup p := powInvSubgroup_le_of_dvd (even_iff_two_dvd.mp hp)

/-- `H(2^n) = H(2)` for every `n ≥ 1`. -/
theorem powInvSubgroup_two_eq_pow_two {n : ℕ} (hn : 1 ≤ n) :
    powInvSubgroup (2 ^ n) = powInvSubgroup 2 :=
  le_antisymm (fun _ ⟨i, m, hm, hx⟩ ↦ (mem_powInvSubgroup 2).mpr
    ⟨i, n * m, Nat.mul_pos hn hm, by rw [hx]; push_cast; rw [← pow_mul]⟩)
    (powInvSubgroup_le_of_dvd (dvd_pow_self 2 (by omega)))

/-- Real image $H_{\mathbb{R}}(p)$ of `powInvSubgroup p` inside `ℝ`. -/
@[expose] noncomputable def powInvRealSubgroup (p : ℕ) [NeZero p] : AddSubgroup ℝ :=
  (powInvSubgroup p).map (Rat.castHom ℝ).toAddMonoidHom

/-- Membership characterization for `powInvRealSubgroup p`. -/
lemma mem_powInvRealSubgroup (p : ℕ) [NeZero p] {x : ℝ} :
    x ∈ powInvRealSubgroup p ↔ ∃ r ∈ powInvSubgroup p, (r : ℝ) = x := AddSubgroup.mem_map

/-- Definitional equality for `powInvRealSubgroup p`. -/
lemma powInvRealSubgroup_def (p : ℕ) [NeZero p] :
    powInvRealSubgroup p = (powInvSubgroup p).map (Rat.castHom ℝ).toAddMonoidHom := rfl

/-- `1` belongs to `powInvRealSubgroup p`. -/
theorem one_mem_powInvRealSubgroup (p : ℕ) [NeZero p] : (1 : ℝ) ∈ powInvRealSubgroup p :=
  (mem_powInvRealSubgroup p).mpr ⟨1, one_mem_powInvSubgroup p, by simp⟩

/-- When `p ≠ 0` is even, `powInvRealSubgroup p` is two-divisible. -/
theorem powInvRealSubgroup_twoDivisible_of_even {p : ℕ} [NeZero p] (hp : Even p) :
    ∀ x ∈ powInvRealSubgroup p, ∃ y ∈ powInvRealSubgroup p, y + y = x := by
  rintro x hx; obtain ⟨r, hr, rfl⟩ := (mem_powInvRealSubgroup p).mp hx
  obtain ⟨y, hy⟩ := powInvSubgroup_twoDivisible_of_even hp ⟨r, hr⟩
  exact ⟨(y.1 : ℝ), (mem_powInvRealSubgroup p).mpr ⟨y.1, y.2, rfl⟩,
    by simpa [AddSubgroup.coe_add] using congrArg (fun z : powInvSubgroup p ↦ ((z : ℚ) : ℝ)) hy⟩

/-- Minimality of dyadic rationals in `ℝ`: `powInvRealSubgroup 2 ≤ H` for two-divisible
`H ≤ ℝ` with `1 ∈ H`. -/
theorem powInvRealSubgroup_two_le_of_twoDivisible {H : AddSubgroup ℝ} (h1 : (1 : ℝ) ∈ H)
    (h2 : ∀ x ∈ H, ∃ y ∈ H, y + y = x) : powInvRealSubgroup 2 ≤ H := by
  have hpow : ∀ n : ℕ, (1 : ℝ) / (2 : ℝ) ^ n ∈ H := Nat.rec (by simpa using h1) fun n ih ↦ by
    obtain ⟨y, hyH, hyy⟩ := h2 _ ih; have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    rwa [show y = (1 : ℝ) / (2 : ℝ) ^ (n + 1) by rw [pow_succ]; field_simp at hyy ⊢; linarith]
      at hyH
  intro x hx; obtain ⟨r, hr, rfl⟩ := (mem_powInvRealSubgroup 2).mp hx
  obtain ⟨i, n, _, rfl⟩ := (mem_powInvSubgroup 2).mp hr
  push_cast; rw [← mul_one_div, ← zsmul_eq_mul]; exact zsmul_mem (hpow n) i

/-- Prime product $P_n = \prod_{i=0}^n p_i$ of the first `n + 1` primes (`P_0 = 2`). -/
@[expose] noncomputable def primeProd (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (n + 1), Nat.nth Nat.Prime i

/-- Definitional equality for `primeProd n`. -/
lemma primeProd_def (n : ℕ) :
    primeProd n = ∏ i ∈ Finset.range (n + 1), Nat.nth Nat.Prime i := rfl

/-- Every `primeProd n` is nonzero. -/
instance instNeZeroPrimeProd (n : ℕ) : NeZero (primeProd n) := ⟨Finset.prod_ne_zero_iff.mpr
  fun i _ ↦ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).ne_zero⟩

/-- Every `primeProd n` is even (since `p_0 = 2`). -/
theorem even_primeProd (n : ℕ) : Even (primeProd n) := even_iff_two_dvd.mpr <| by
  rw [primeProd_def, ← Nat.nth_prime_zero_eq_two]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ n))

/-- Inclusion `powInvSubgroup (primeProd n) ≤ powInvSubgroup (primeProd (n + 1))`. -/
theorem powInvSubgroup_primeProd_le_succ (n : ℕ) :
    powInvSubgroup (primeProd n) ≤ powInvSubgroup (primeProd (n + 1)) :=
  powInvSubgroup_le_of_dvd ⟨Nat.nth Nat.Prime (n + 1),
    by simp [primeProd_def, Finset.prod_range_succ]⟩

/-- `1 / p_n` belongs to `powInvSubgroup (primeProd n)`. -/
theorem inv_nthPrime_mem_powInvSubgroup_primeProd (n : ℕ) :
    (1 : ℚ) / (Nat.nth Nat.Prime n : ℚ) ∈ powInvSubgroup (primeProd n) :=
  have _ : NeZero (Nat.nth Nat.Prime n) :=
    ⟨(Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).ne_zero⟩
  powInvSubgroup_le_of_dvd (a := Nat.nth Nat.Prime n) (b := primeProd n)
    (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    ((mem_powInvSubgroup _).mpr ⟨1, 1, le_rfl, by simp⟩)

private lemma prime_dvd_prod_range {p : ℕ} (hp : p.Prime) {f : ℕ → ℕ} :
    ∀ k : ℕ, p ∣ ∏ i ∈ Finset.range k, f i → ∃ i < k, p ∣ f i
  | 0, h => absurd (by simpa using h) hp.ne_one
  | k + 1, h => (hp.dvd_mul.mp (Finset.prod_range_succ f k ▸ h)).elim
    (fun h1 ↦ let ⟨i, hi, hpi⟩ := prime_dvd_prod_range hp k h1; ⟨i, by omega, hpi⟩)
    (fun h2 ↦ ⟨k, Nat.lt_succ_self k, h2⟩)

/-- `1 / p_{n+1}` does NOT belong to `powInvSubgroup (primeProd n)`. -/
theorem inv_nthPrime_succ_notMem_powInvSubgroup_primeProd (n : ℕ) :
    (1 : ℚ) / (Nat.nth Nat.Prime (n + 1) : ℚ) ∉ powInvSubgroup (primeProd n) := by
  rintro ⟨i, k, _, h⟩; have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + 1)
  have hz : (Nat.nth Nat.Prime (n + 1) : ℤ) * i = (primeProd n : ℤ) ^ k :=
    Int.cast_injective (α := ℚ) <| by
      have hprod0 : (primeProd n : ℚ) ^ k ≠ 0 := by exact_mod_cast pow_ne_zero k (NeZero.ne _)
      have hp0 : (Nat.nth Nat.Prime (n + 1) : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      push_cast; field_simp at h; linarith
  have hdvd : Nat.nth Nat.Prime (n + 1) ∣ primeProd n := hp.dvd_of_dvd_pow
    ⟨i.natAbs, by simpa [Int.natAbs_mul, Int.natAbs_pow] using (congr_arg Int.natAbs hz).symm⟩
  obtain ⟨m, hm, hpm⟩ := prime_dvd_prod_range hp (n + 1) (primeProd_def n ▸ hdvd)
  exact absurd ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective <|
    (Nat.prime_dvd_prime_iff_eq hp
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m)).mp hpm) (by omega)

/-- Strictly ascending chain `{H(P_n)}` of two-divisible unital subgroups of `(ℚ, 1)`. -/
theorem strictMono_powInvSubgroup_primeProd :
    StrictMono fun n : ℕ ↦ powInvSubgroup (primeProd n) :=
  strictMono_nat_of_lt_succ fun n ↦ lt_of_le_of_ne (powInvSubgroup_primeProd_le_succ n) fun h ↦
    inv_nthPrime_succ_notMem_powInvSubgroup_primeProd n
      (h ▸ inv_nthPrime_mem_powInvSubgroup_primeProd (n + 1))

/-- Strictly ascending chain `{H_{\mathbb{R}}(P_n)}` of two-divisible unital subgroups of
`(ℝ, 1)`. -/
theorem strictMono_powInvRealSubgroup_primeProd :
    StrictMono fun n : ℕ ↦ powInvRealSubgroup (primeProd n) :=
  strictMono_nat_of_lt_succ fun n ↦ lt_of_le_of_ne
    (AddSubgroup.map_mono (powInvSubgroup_primeProd_le_succ n)) fun h ↦ by
      have hm : ((1 / (Nat.nth Nat.Prime (n + 1) : ℚ) : ℚ) : ℝ) ∈
          powInvRealSubgroup (primeProd (n + 1)) :=
        (mem_powInvRealSubgroup _).mpr ⟨_, inv_nthPrime_mem_powInvSubgroup_primeProd (n + 1), rfl⟩
      obtain ⟨r, hr, hreq⟩ := (mem_powInvRealSubgroup _).mp (h ▸ hm)
      exact inv_nthPrime_succ_notMem_powInvSubgroup_primeProd n ((Rat.cast_inj.mp hreq) ▸ hr)

private lemma prodLex_unitInterval_props {H G : Type*} [AddGroup H] [LinearOrder H]
    [AddLeftMono H] [AddRightMono H] [AddGroup G] [LinearOrder G] [AddLeftMono G]
    [AddRightMono G] (uH : H) (huH : 0 < uH) (hsuH : Order.IsStrongOrderUnit uH)
    (hH2 : ∀ h : H, ∃ k : H, k + k = h) (hG2 : ∀ g : G, ∃ k : G, k + k = g) (g₀ : G) :
    let u : H ×ₗ G := toLex (uH, g₀)
    let _ : Fact ((0 : H ×ₗ G) ≤ u) := ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inl huH)⟩
    let M := UnitIntervalPseudoMV (H ×ₗ G) u
    (0 < u ∧ Order.IsStrongOrderUnit u) ∧ IsPseudoMVChain M ∧ IsNDivisible 2 M ∧
      HasUniqueRoots M := by
  intro u _ M; have hpos : (0 : H ×ₗ G) < u := Prod.Lex.toLex_lt_toLex.mpr (Or.inl huH)
  have hsu : Order.IsStrongOrderUnit u := isStrongOrderUnit_iff_pos_nsmul.mpr ⟨hpos.le, fun p ↦
    let ⟨n, hn⟩ := (isStrongOrderUnit_iff_pos_nsmul.mp hsuH).2 ((ofLex p).1 + uH)
    ⟨n, hn.1, Prod.Lex.toLex_le_toLex.mpr
      (Or.inl (lt_of_lt_of_le (lt_add_of_pos_right _ huH) hn.2))⟩⟩
  have _ : Nontrivial (H ×ₗ G) := ⟨⟨u, 0, hpos.ne'⟩⟩
  have hc := (UnitIntervalPseudoMV.total_iff_isPseudoMVChain hsu).mp ⟨fun a b ↦ le_total a b⟩
  exact ⟨⟨hpos, hsu⟩, hc, unitInterval_isNDivisible_two_of_twoDivisible fun p ↦
    let ⟨yh, hyh⟩ := hH2 (ofLex p).1; let ⟨yg, hyg⟩ := hG2 (ofLex p).2
    ⟨toLex (yh, yg), ofLex.injective (Prod.ext hyh hyg)⟩, hc.hasUniqueRoots⟩

/-- Example 3.6 `(1)`: For two-divisible unital `H ≤ ℝ` and non-abelian two-divisible linearly
ordered `G`, `M = Γ(H ×ₗ G, (1, 0))` is a symmetric two-divisible chain with unique roots, not an
MV-algebra, and `(1/2, 0) ∈ center (H ×ₗ G)`. -/
theorem ex_sym_1 (H : AddSubgroup ℝ) (h1 : (1 : ℝ) ∈ H)
    (hH2 : ∀ x ∈ H, ∃ y ∈ H, y + y = x) {G : Type*} [AddGroup G] [LinearOrder G] [AddLeftMono G]
    [AddRightMono G] (hG2 : ∀ g : G, ∃ h : G, h + h = g) (hnc : ∃ a b : G, a + b ≠ b + a) :
    let u : H ×ₗ G := toLex (⟨1, h1⟩, 0)
    let _ : Fact ((0 : H ×ₗ G) ≤ u) :=
      ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inl (Subtype.mk_lt_mk.mpr zero_lt_one))⟩
    let M := UnitIntervalPseudoMV (H ×ₗ G) u
    IsSymmetricPseudoMV M ∧ IsPseudoMVChain M ∧ IsNDivisible 2 M ∧ HasUniqueRoots M ∧
      (¬ ∀ x y : M, x + y = y + x) ∧ ∃ h₂ : H, h₂ + h₂ = ⟨1, h1⟩ ∧ (h₂ : ℝ) = 1 / 2 ∧
        toLex (h₂, (0 : G)) ∈ AddSubgroup.center (H ×ₗ G) := by
  intro u _ M
  obtain ⟨⟨_, hsu⟩, hc, hd, hu⟩ := prodLex_unitInterval_props (⟨1, h1⟩ : H)
    (Subtype.mk_lt_mk.mpr zero_lt_one) (isStrongOrderUnit_addSubgroup_one H h1)
    (fun h ↦ let ⟨y, hy, hyy⟩ := hH2 h.1 h.2; ⟨⟨y, hy⟩, Subtype.ext hyy⟩) hG2 (0 : G)
  have hcent0 (x : H) : toLex (x, (0 : G)) ∈ AddSubgroup.center (H ×ₗ G) :=
    AddSubgroup.mem_center_iff.mpr fun p ↦ ofLex.injective (Prod.ext (add_comm _ _) (by simp))
  obtain ⟨yh, hyh, hyheq⟩ := hH2 1 h1
  exact ⟨(UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV hsu).mp (hcent0 ⟨1, h1⟩),
    hc, hd, hu, fun h ↦ by
      rw [← UnitIntervalPseudoMV.add_comm_iff hsu] at h; obtain ⟨a, b, hab⟩ := hnc
      exact hab (congrArg (fun p : H ×ₗ G ↦ (ofLex p).2) (h (toLex (0, a)) (toLex (0, b)))),
    ⟨yh, hyh⟩, Subtype.ext hyheq, by linarith, hcent0 ⟨yh, hyh⟩⟩

/-- Concrete witness for Example 3.6 `(1)` using `powInvRealSubgroup 2` and `HeisenbergLex4Q`. -/
theorem ex_sym_1_heisenbergLex4Q :
    let H := powInvRealSubgroup 2; let h1 : (1 : ℝ) ∈ H := one_mem_powInvRealSubgroup 2
    let u : H ×ₗ HeisenbergLex4Q := toLex (⟨1, h1⟩, 0)
    let _ : Fact ((0 : H ×ₗ HeisenbergLex4Q) ≤ u) :=
      ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inl (Subtype.mk_lt_mk.mpr zero_lt_one))⟩
    let M := UnitIntervalPseudoMV (H ×ₗ HeisenbergLex4Q) u
    IsSymmetricPseudoMV M ∧ IsPseudoMVChain M ∧ IsNDivisible 2 M ∧ HasUniqueRoots M ∧
      ¬ ∀ x y : M, x + y = y + x :=
  let h := ex_sym_1 (powInvRealSubgroup 2) (one_mem_powInvRealSubgroup 2)
    (powInvRealSubgroup_twoDivisible_of_even even_two)
    (fun g ↦ ⟨HeisenbergLex4Q.half g,
      (two_nsmul _).symm.trans (HeisenbergLex4Q.two_nsmul_half g)⟩)
    ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun h ↦ by
      have hd := congrArg HeisenbergLex4Q.d h; norm_num at hd⟩
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Example 3.6 `(2)`: For `g₀ ∉ center G`, `Γ(H ×ₗ G, (1, g₀))` is linearly ordered,
two-divisible, has unique roots, and is NOT symmetric. -/
theorem ex_sym_2 (H : AddSubgroup ℝ) (h1 : (1 : ℝ) ∈ H)
    (hH2 : ∀ x ∈ H, ∃ y ∈ H, y + y = x) {G : Type*} [AddGroup G] [LinearOrder G] [AddLeftMono G]
    [AddRightMono G] (hG2 : ∀ g : G, ∃ h : G, h + h = g) {g₀ : G}
    (hg₀ : g₀ ∉ AddSubgroup.center G) :
    let u' : H ×ₗ G := toLex (⟨1, h1⟩, g₀)
    let _ : Fact ((0 : H ×ₗ G) ≤ u') :=
      ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inl (Subtype.mk_lt_mk.mpr zero_lt_one))⟩
    let M' := UnitIntervalPseudoMV (H ×ₗ G) u'
    (0 < u' ∧ Order.IsStrongOrderUnit u') ∧ IsPseudoMVChain M' ∧ IsNDivisible 2 M' ∧
      HasUniqueRoots M' ∧ ¬ IsSymmetricPseudoMV M' := by
  intro u' _ M'
  obtain ⟨⟨hp, hsu⟩, hc, hd, hu⟩ := prodLex_unitInterval_props (⟨1, h1⟩ : H)
    (Subtype.mk_lt_mk.mpr zero_lt_one) (isStrongOrderUnit_addSubgroup_one H h1)
    (fun h ↦ let ⟨y, hy, hyy⟩ := hH2 h.1 h.2; ⟨⟨y, hy⟩, Subtype.ext hyy⟩) hG2 g₀
  exact ⟨⟨hp, hsu⟩, hc, hd, hu, fun hs ↦ hg₀ (AddSubgroup.mem_center_iff.mpr fun g ↦
    congrArg (fun p : H ×ₗ G ↦ (ofLex p).2) ((AddSubgroup.mem_center_iff.mp
      ((unitInterval_isSymmetric_iff_mem_center hsu).mp hs)) (toLex (0, g))))⟩

/-- Concrete witness for Example 3.6 `(2)` on `ℚ ×ₗ HeisenbergLex4Q`. -/
theorem ex_sym_2_heisenbergLex4Q :
    let g₀ : HeisenbergLex4Q := ⟨0, 1, 0, 0⟩; let u' : ℚ ×ₗ HeisenbergLex4Q := toLex (1, g₀)
    let _ : Fact ((0 : ℚ ×ₗ HeisenbergLex4Q) ≤ u') :=
      ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inl zero_lt_one)⟩
    let M' := UnitIntervalPseudoMV (ℚ ×ₗ HeisenbergLex4Q) u'
    (0 < u' ∧ Order.IsStrongOrderUnit u') ∧ IsPseudoMVChain M' ∧ IsNDivisible 2 M' ∧
      HasUniqueRoots M' ∧ ¬ IsSymmetricPseudoMV M' := by
  intro g₀ u' _ M'
  obtain ⟨⟨hp, hsu⟩, hc, hd, hu⟩ := prodLex_unitInterval_props (1 : ℚ) zero_lt_one
    (isStrongOrderUnit_iff_pos_nsmul.mpr ⟨zero_le_one, fun q ↦ let ⟨n, hn⟩ := exists_nat_gt q
      ⟨n + 1, Nat.succ_pos n, by simp [nsmul_eq_mul]; linarith⟩⟩) (fun q ↦ ⟨q / 2, by ring⟩)
    (fun g ↦ ⟨HeisenbergLex4Q.half g,
      (two_nsmul _).symm.trans (HeisenbergLex4Q.two_nsmul_half g)⟩) g₀
  exact ⟨⟨hp, hsu⟩, hc, hd, hu, fun hs ↦ by
    have h1 := congrArg (fun p : ℚ ×ₗ HeisenbergLex4Q ↦ HeisenbergLex4Q.d (ofLex p).2)
      (AddSubgroup.mem_center_iff.mp ((unitInterval_isSymmetric_iff_mem_center hsu).mp hs)
        (toLex (0, ⟨0, 0, 1, 0⟩)))
    norm_num at h1⟩

end PowInvAndExampleSym

section Example34

/-- Example 3.7 `(i)`: On any Boolean algebra `B`, `id` is the unique weak/strong square root. -/
theorem ex_3_4_i (B : Type*) [BooleanAlgebra B] :
    let _ : PseudoMVAlgebra B := BooleanAlgebra.toPseudoMVAlgebra B
    IsSquareRoot (id : B → B) ∧ ∀ r : B → B, IsWeakSquareRoot r → r = id :=
  let _ : PseudoMVAlgebra B := BooleanAlgebra.toPseudoMVAlgebra B
  ⟨BooleanAlgebra.isSquareRoot_id,
    fun _ hr ↦ hr.eq_of_isWeakSquareRoot BooleanAlgebra.isSquareRoot_id.isWeakSquareRoot⟩

/-- Example 3.7 `(ii)`: When `⊕` commutes, `M` is an `MVAlgebra` and square roots coincide. -/
theorem ex_3_4_ii {M : Type*} [PseudoMVAlgebra M] (hcomm : ∀ x y : M, x + y = y + x) :
    let _ : MVAlgebra M := toMVAlgebraOfAddComm M hcomm
    Nonempty (MVAlgebra M) ∧ ∀ r : M → M, (IsWeakSquareRoot r ↔ IsSquareRoot r) ∧
      (IsSquareRoot r ↔ (∀ x : M, MVAlgebra.mvMul (r x) (r x) = x) ∧
        ∀ ⦃x y : M⦄, MVAlgebra.mvLe (MVAlgebra.mvMul y y) x → MVAlgebra.mvLe y (r x)) := by
  let _ : MVAlgebra M := toMVAlgebraOfAddComm M hcomm
  have hmul (x y : M) : MVAlgebra.mvMul x y = pMul x y := by
    change pNegL (pNegL x + pNegL y) = pMul x y
    rw [pMul_def, ← isSymmetricPseudoMV_of_add_comm hcomm (pNegL y + pNegL x), hcomm (pNegL x)]
  have hle (x y : M) : MVAlgebra.mvLe x y ↔ x ≤ y := by
    rw [MVAlgebra.mvLe_def, le_iff_pNegL_add_eq_one]; exact pNegL_zero (M := M) ▸ Iff.rfl
  exact ⟨⟨inferInstance⟩, fun r ↦ let h := isWeakSquareRoot_iff_isSquareRoot_of_add_comm hcomm r
    ⟨h, h.symm.trans <| by rw [isWeakSquareRoot_iff]; simp only [hmul, hle]⟩⟩

section LGroupExamples

open UnitIntervalPseudoMV (val_pMul val_pNegL val_zero val_halfSquareRoot halfSquareRoot
  isStrictSquareRoot_halfSquareRoot isRepresentablePseudoMV_of_isRepresentableLatticeGroup)

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]

/-- Example 3.7 `(iii)` (general form): `s x = half (x + u) = half x + half u` is the unique
strict, standard square root on `Γ(G, u)` when `2 • a ≤ 2 • b → a ≤ b` and `half u ∈ center G`. -/
theorem ex_3_4_iii_general {u : G} [Fact (0 ≤ u)] (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b) (hcent : half u ∈ AddSubgroup.center G) :
    let s := halfSquareRoot (u := u) half hhalf hmono
    IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) ∧ (∀ x : G, half (x + u) = half x + half u) ∧
      (∀ x : UnitIntervalPseudoMV G u, (s x).val = half (x.val + u) ∧
        (s x).val = half x.val + half u) ∧
      IsStrictSquareRoot s ∧ IsSquareRoot s ∧ IsStandardSquareRoot s ∧
      (∀ x : UnitIntervalPseudoMV G u,
        (pMul (s x) (s 0)).val = half x.val ∧ (pMul (s 0) (s x)).val = half x.val) ∧
      ∀ r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u, IsWeakSquareRoot r → r = s := by
  intro s; have hc := AddSubgroup.mem_center_iff.mp hcent
  have hu : half u + half u = u := (two_nsmul _).symm.trans (hhalf u)
  have hadd (x : G) : half (x + u) = half x + half u :=
    have h2 : 2 • (half x + half u) = x + u := by
      rw [two_nsmul, add_assoc, ← add_assoc (half u), ← hc (half x), add_assoc, ← add_assoc,
        ← two_nsmul, hhalf, hu]
    le_antisymm (hmono (by rw [hhalf, h2])) (hmono (by rw [hhalf, h2]))
  have hs := isStrictSquareRoot_halfSquareRoot half hhalf hmono hcent
  have hsub : half u - u = -half u := by
    nth_rw 2 [← hu]; rw [sub_eq_add_neg, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
  have hpMul (x : UnitIntervalPseudoMV G u) :
      (pMul (s x) (s 0)).val = half x.val ∧ (pMul (s 0) (s x)).val = half x.val := by
    have hx0 : 0 ≤ half x.val := hmono (by simp [hhalf])
    rw [val_pMul, val_pMul, val_halfSquareRoot, val_halfSquareRoot, val_zero, zero_add, hadd]
    exact ⟨by rw [sub_eq_add_neg, add_assoc (half x.val), ← sub_eq_add_neg (half u) u, hsub,
        add_assoc, neg_add_cancel, add_zero, sup_eq_left.mpr hx0],
      by rw [hsub, hc (half x.val), ← add_assoc, neg_add_cancel, zero_add, sup_eq_left.mpr hx0]⟩
  exact ⟨hs.isSquareRoot.isSymmetricPseudoMV, hadd, fun x ↦ ⟨rfl, hadd x.val⟩, hs,
    hs.isSquareRoot, (isStandardSquareRoot_iff s).mpr fun x ↦
      UnitIntervalPseudoMV.ext ((hpMul x).1.trans (hpMul x).2.symm),
    hpMul, fun _ hr ↦ hr.eq_of_isWeakSquareRoot hs.isWeakSquareRoot⟩

/-- Example 3.7 `(iii)` for representable two-divisible unital $\ell$-groups. -/
theorem ex_3_4_iii_representable [IsRepresentableLatticeGroup G] {u : G} [Fact (0 ≤ u)]
    (half : G → G) (hhalf : ∀ g : G, 2 • half g = g) (hcent : half u ∈ AddSubgroup.center G) :
    let hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b := fun _ _ h ↦
      isRepresentableLatticeGroup_le_of_nsmul_le (by decide) h
    let s := halfSquareRoot (u := u) half hhalf hmono
    IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) ∧
      IsRepresentablePseudoMV (UnitIntervalPseudoMV G u) ∧ IsStrictSquareRoot s ∧
      IsSquareRoot s ∧ IsStandardSquareRoot s ∧
      (∀ x : UnitIntervalPseudoMV G u, (s x).val = half x.val + half u) ∧
      ∀ r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u, IsWeakSquareRoot r → r = s :=
  let h := ex_3_4_iii_general half hhalf _ hcent
  ⟨h.1, isRepresentablePseudoMV_of_isRepresentableLatticeGroup inferInstance, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, fun x ↦ (h.2.2.1 x).2, h.2.2.2.2.2.2.2⟩

/-- Weak square root candidate `x ↦ half (x - u) + u` on `Γ(G, u)` (`eq:form2`). -/
@[expose] def halfWeakSquareRoot {u : G} [Fact (0 ≤ u)] (half : G → G)
    (hhalf : ∀ g : G, 2 • half g = g) (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b)
    (x : UnitIntervalPseudoMV G u) : UnitIntervalPseudoMV G u where
  val := half (x.val - u) + u
  val_nonneg := (neg_add_cancel u).symm.trans_le <| add_le_add_left (hmono <| by
    rw [hhalf, two_nsmul]; exact (add_le_of_nonpos_left (neg_nonpos.mpr Fact.out)).trans
      ((zero_sub u).symm.trans_le (sub_le_sub_right x.val_nonneg u))) u
  val_le_unit := (add_le_add_left (hmono <| by
    rw [hhalf, nsmul_zero]; exact sub_nonpos.mpr x.val_le_unit) u).trans_eq (zero_add u)

/-- Underlying group value of `halfWeakSquareRoot`. -/
@[simp, grind =] lemma val_halfWeakSquareRoot {u : G} [Fact (0 ≤ u)] (half : G → G)
    (hhalf : ∀ g : G, 2 • half g = g) (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b)
    (x : UnitIntervalPseudoMV G u) :
    (halfWeakSquareRoot half hhalf hmono x).val = half (x.val - u) + u := rfl

/-- Definitional equality for `halfWeakSquareRoot`. -/
lemma halfWeakSquareRoot_def {u : G} [Fact (0 ≤ u)] (half : G → G)
    (hhalf : ∀ g : G, 2 • half g = g) (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b)
    (x : UnitIntervalPseudoMV G u) :
    halfWeakSquareRoot half hhalf hmono x = ⟨half (x.val - u) + u,
      (halfWeakSquareRoot half hhalf hmono x).val_nonneg,
      (halfWeakSquareRoot half hhalf hmono x).val_le_unit⟩ := rfl

/-- Example 3.7 `(v)` (general form): `halfWeakSquareRoot` is a strict weak square root. -/
theorem ex_3_4_v_general {u : G} [Fact (0 ≤ u)] (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b) :
    let r := halfWeakSquareRoot (u := u) half hhalf hmono
    IsStrictWeakSquareRoot r ∧ (r 0).val = half u ∧ r 0 = pNegL (r 0) ∧ r 0 = pNegR (r 0) := by
  intro r
  have hneg : half (-u) = -half u := le_antisymm
    (hmono (by rw [hhalf, two_nsmul, ← neg_add_rev, ← two_nsmul, hhalf]))
    (hmono (by rw [hhalf, two_nsmul, ← neg_add_rev, ← two_nsmul, hhalf]))
  have hr0 : (r 0).val = half u := by
    rw [val_halfWeakSquareRoot, val_zero, zero_sub, hneg]
    nth_rw 2 [← hhalf u]; rw [two_nsmul]; exact neg_add_cancel_left _ _
  have hw : IsWeakSquareRoot r := (isWeakSquareRoot_iff r).mpr
    ⟨fun x ↦ UnitIntervalPseudoMV.ext <| by
      rw [val_pMul, val_halfWeakSquareRoot, add_sub_cancel_right, ← add_assoc, ← two_nsmul,
        hhalf, sub_add_cancel, sup_eq_left.mpr x.val_nonneg],
     fun {x y} hxy ↦ (sub_add_cancel y.val u).symm.trans_le <| add_le_add_left (hmono <| by
       rw [two_nsmul, hhalf]; exact le_sub_iff_add_le.mpr (by
         rw [add_assoc, sub_add_cancel]
         exact le_sup_left.trans ((val_pMul y y).symm.trans_le
           (UnitIntervalPseudoMV.le_def.mp hxy)))) u⟩
  have hrL : r 0 = pNegL (r 0) := UnitIntervalPseudoMV.ext <| by
    rw [val_pNegL, hr0]; exact eq_sub_of_add_eq (by rw [← two_nsmul, hhalf])
  exact ⟨(isStrictWeakSquareRoot_iff r).mpr ⟨hw, hrL⟩, hr0, hrL,
    hrL.trans hw.pNegL_apply_zero_eq_pNegR⟩

/-- Example 3.7 `(v)` for representable two-divisible unital $\ell$-groups. -/
theorem ex_3_4_v_representable [IsRepresentableLatticeGroup G] {u : G} [Fact (0 ≤ u)]
    (half : G → G) (hhalf : ∀ g : G, 2 • half g = g) :
    let hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b := fun _ _ h ↦
      isRepresentableLatticeGroup_le_of_nsmul_le (by decide) h
    let r := halfWeakSquareRoot (u := u) half hhalf hmono
    IsStrictWeakSquareRoot r ∧ (r 0).val = half u ∧ r 0 = pNegL (r 0) ∧ r 0 = pNegR (r 0) :=
  ex_3_4_v_general half hhalf _

/-- Equivalence between `∀ g, half g + half u = half (g + u)` and centrality of `half u`. -/
theorem ex_3_4_v_half_center_equiv (u : G) (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b) :
    (∀ g : G, half g + half u = half (g + u)) ↔ half u ∈ AddSubgroup.center G := by
  have hinj {a b : G} (h : 2 • a = 2 • b) : a = b := le_antisymm (hmono h.le) (hmono h.ge)
  rw [AddSubgroup.mem_center_iff]; refine ⟨fun hadd g ↦ ?_, fun hcent g ↦ hinj ?_⟩
  · have hsum := congrArg (2 • ·) (hadd (2 • g))
    rw [hhalf, hinj (hhalf (2 • g)), two_nsmul] at hsum
    have h1 : g + (half u + g) + half u = 2 • g + u := by simpa only [add_assoc] using hsum
    have h2 : g + (g + half u) + half u = 2 • g + u := by
      rw [add_assoc g, add_assoc, ← two_nsmul, hhalf, ← add_assoc, ← two_nsmul]
    exact (add_left_cancel (add_right_cancel (h1.trans h2.symm))).symm
  · rw [hhalf, two_nsmul, add_assoc, ← add_assoc (half u), ← hcent (half g), add_assoc,
      ← add_assoc, ← two_nsmul, hhalf, ← two_nsmul, hhalf]

/-- Under `∀ g, half g + half u = half (g + u)`, `halfWeakSquareRoot = halfSquareRoot` is a
strict square root. -/
theorem ex_3_4_v_squareRoot_of_half_add {u : G} [Fact (0 ≤ u)] (half : G → G)
    (hhalf : ∀ g : G, 2 • half g = g) (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b)
    (hadd : ∀ g : G, half g + half u = half (g + u)) :
    halfWeakSquareRoot (u := u) half hhalf hmono = halfSquareRoot half hhalf hmono ∧
      IsStrictSquareRoot (halfWeakSquareRoot (u := u) half hhalf hmono) ∧
      IsSquareRoot (halfWeakSquareRoot (u := u) half hhalf hmono) := by
  have heq : halfWeakSquareRoot (u := u) half hhalf hmono = halfSquareRoot half hhalf hmono := by
    ext x; rw [val_halfWeakSquareRoot, val_halfSquareRoot]
    conv_lhs => rhs; rw [← hhalf u, two_nsmul]
    rw [← add_assoc, hadd, sub_add_cancel, hadd]
  have hs := heq ▸ isStrictSquareRoot_halfSquareRoot half hhalf hmono
    ((ex_3_4_v_half_center_equiv u half hhalf hmono).mp hadd)
  exact ⟨heq, hs, hs.isSquareRoot⟩

end LGroupExamples

/-- Example 3.7 `(iv)`: Direct product of symmetric pseudo MV-algebras with square roots. -/
theorem ex_3_4_iv {ι : Type*} {M : ι → Type*} [∀ i : ι, PseudoMVAlgebra (M i)]
    {s : ∀ i : ι, M i → M i} (hs : ∀ i : ι, IsSquareRoot (s i)) :
    let sPi : (∀ i : ι, M i) → (∀ i : ι, M i) := fun f i ↦ s i (f i)
    IsSquareRoot sPi ∧ IsSymmetricPseudoMV (∀ i : ι, M i) ∧
      (∀ r : (∀ i : ι, M i) → (∀ i : ι, M i), IsWeakSquareRoot r → r = sPi) ∧
      ((∀ i : ι, IsNDivisible 2 (M i)) →
        IsNDivisible 2 (∀ i : ι, M i) ∧ IsStrictSquareRoot sPi) :=
  let sPi : (∀ i : ι, M i) → (∀ i : ι, M i) := fun f i ↦ s i (f i)
  have hsq : IsSquareRoot sPi := Pi.isSquareRoot_pi_iff.mpr hs
  ⟨hsq, Pi.isSymmetricPseudoMV_pi_iff.mpr fun i ↦ (hs i).isSymmetricPseudoMV,
    fun _ hr ↦ hr.eq_of_isWeakSquareRoot hsq.isWeakSquareRoot, fun hdiv2 ↦
      ⟨IsNDivisible.pi hdiv2, Pi.isStrictSquareRoot_pi_iff.mpr fun i ↦
        (hs i).isStrictSquareRoot_iff_isNDivisible_two.mpr (hdiv2 i)⟩⟩

/-- Example 3.7 `(vi)`: Forward witness via `PosAff2`. -/
theorem ex_3_4_vi_witness :
    IsWeakSquareRoot PosAff2.weakRoot ∧ ¬ IsSquareRoot PosAff2.weakRoot ∧
      ¬ IsSymmetricPseudoMV (UnitIntervalPseudoMV PosAff2 PosAff2.unit) ∧
      ¬ HasSquareRoot (UnitIntervalPseudoMV PosAff2 PosAff2.unit) :=
  ⟨PosAff2.isWeakSquareRoot_weakRoot, PosAff2.not_isSquareRoot_weakRoot,
    PosAff2.not_isSymmetricPseudoMV_unitInterval, PosAff2.not_hasSquareRoot_unitInterval⟩

private lemma lexLatticeProd_fst_zero_or_one {G : Type*} [AddGroup G] [Lattice G] {g₀ : G}
    {y : LexLatticeProd ℤ G} (h0 : 0 ≤ y) (h1 : y ≤ ⟨1, g₀⟩) : y.fst = 0 ∨ y.fst = 1 :=
  have h0' : (0 : ℤ) ≤ y.fst := (LexLatticeProd.le_iff.mp h0).elim le_of_lt (fun h ↦ h.1.le)
  have h1' : y.fst ≤ 1 := (LexLatticeProd.le_iff.mp h1).elim le_of_lt (fun h ↦ h.1.le)
  by omega

private lemma lexLatticeProd_punit_zero_or_one
    (x : UnitIntervalPseudoMV (LexLatticeProd ℤ PUnit.{1}) ⟨1, PUnit.unit⟩) :
    let _ : AddLeftMono PUnit.{1} := ⟨fun _ _ _ _ ↦ le_rfl⟩
    let _ : AddRightMono PUnit.{1} := ⟨fun _ _ _ _ ↦ le_rfl⟩
    let _ : Fact ((0 : LexLatticeProd ℤ PUnit.{1}) ≤ ⟨1, PUnit.unit⟩) :=
      ⟨LexLatticeProd.le_iff.mpr (Or.inl zero_lt_one)⟩
    x = 0 ∨ x = 1 := by
  intro _ _ _
  exact (lexLatticeProd_fst_zero_or_one x.val_nonneg x.val_le_unit).imp
    (fun h ↦ UnitIntervalPseudoMV.ext (LexLatticeProd.ext h rfl))
    (fun h ↦ UnitIntervalPseudoMV.ext (LexLatticeProd.ext h rfl))

/-- Pseudo MV-algebra isomorphism `Γ(LexLatticeProd ℤ PUnit, (1, ())) ≃ Bool`. -/
@[expose] def intLexPUnitEquivBool :
    let _ : PseudoMVAlgebra Bool := BooleanAlgebra.toPseudoMVAlgebra Bool
    let _ : AddLeftMono PUnit.{1} := ⟨fun _ _ _ _ ↦ le_rfl⟩
    let _ : AddRightMono PUnit.{1} := ⟨fun _ _ _ _ ↦ le_rfl⟩
    let _ : Fact ((0 : LexLatticeProd ℤ PUnit.{1}) ≤ ⟨1, PUnit.unit⟩) :=
      ⟨LexLatticeProd.le_iff.mpr (Or.inl zero_lt_one)⟩
    PseudoMVEquiv (UnitIntervalPseudoMV (LexLatticeProd ℤ PUnit.{1}) ⟨1, PUnit.unit⟩) Bool := by
  intro _ _ _ _; let h0 : (false : Bool) = 0 := PseudoMVAlgebra.bot_eq_zero
  let h1 : (true : Bool) = 1 := PseudoMVAlgebra.top_eq_one
  exact
    { toFun := fun x ↦ decide (x.val.fst = 1), invFun := fun b ↦ if b then 1 else 0
      left_inv x := by rcases lexLatticeProd_punit_zero_or_one x with rfl | rfl <;>
        exact UnitIntervalPseudoMV.ext (LexLatticeProd.ext (by decide) rfl)
      right_inv b := by cases b <;> rfl
      map_add' x y := by rcases lexLatticeProd_punit_zero_or_one x with rfl | rfl <;>
        rcases lexLatticeProd_punit_zero_or_one y with rfl | rfl <;> simp [h0, h1]
      map_pNegL' x := by rcases lexLatticeProd_punit_zero_or_one x with rfl | rfl <;>
        simp [h0, h1, pNegL_zero]
      map_pNegR' x := by rcases lexLatticeProd_punit_zero_or_one x with rfl | rfl <;>
        simp [h0, h1, pNegR_zero] }

/-- Forward evaluation of `intLexPUnitEquivBool`. -/
lemma intLexPUnitEquivBool_apply
    (x : UnitIntervalPseudoMV (LexLatticeProd ℤ PUnit.{1}) ⟨1, PUnit.unit⟩) :
    intLexPUnitEquivBool x = decide (x.val.fst = 1) := rfl

/-- Inverse evaluation of `intLexPUnitEquivBool`. -/
lemma intLexPUnitEquivBool_symm_apply (b : Bool) :
    let _ : PseudoMVAlgebra Bool := BooleanAlgebra.toPseudoMVAlgebra Bool
    let _ : AddLeftMono PUnit.{1} := ⟨fun _ _ _ _ ↦ le_rfl⟩
    let _ : AddRightMono PUnit.{1} := ⟨fun _ _ _ _ ↦ le_rfl⟩
    let _ : Fact ((0 : LexLatticeProd ℤ PUnit.{1}) ≤ ⟨1, PUnit.unit⟩) :=
      ⟨LexLatticeProd.le_iff.mpr (Or.inl zero_lt_one)⟩
    intLexPUnitEquivBool.symm b = if b then 1 else 0 := rfl

/-- Definitional formula for `intLexPUnitEquivBool`. -/
lemma intLexPUnitEquivBool_def : ⇑intLexPUnitEquivBool = fun x ↦ decide (x.val.fst = 1) := rfl

/-- On `G = PUnit`, `UnitIntervalPseudoMV (LexLatticeProd ℤ PUnit) ⟨1, ()⟩ ≃ Bool`, so `id`
is a square root (and weak square root). -/
theorem ex_3_4_vii_punit_hasSquareRoot :
    let _ : AddLeftMono PUnit.{1} := ⟨fun _ _ _ _ ↦ le_rfl⟩
    let _ : AddRightMono PUnit.{1} := ⟨fun _ _ _ _ ↦ le_rfl⟩
    let _ : Fact ((0 : LexLatticeProd ℤ PUnit.{1}) ≤ ⟨1, PUnit.unit⟩) :=
      ⟨LexLatticeProd.le_iff.mpr (Or.inl zero_lt_one)⟩
    IsSquareRoot (id : UnitIntervalPseudoMV (LexLatticeProd ℤ PUnit.{1}) ⟨1, PUnit.unit⟩ → _) ∧
      HasSquareRoot (UnitIntervalPseudoMV (LexLatticeProd ℤ PUnit.{1}) ⟨1, PUnit.unit⟩) ∧
      HasWeakSquareRoot (UnitIntervalPseudoMV (LexLatticeProd ℤ PUnit.{1}) ⟨1, PUnit.unit⟩) := by
  intro _ _ _
  have hid : IsSquareRoot
      (id : UnitIntervalPseudoMV (LexLatticeProd ℤ PUnit.{1}) ⟨1, PUnit.unit⟩ → _) :=
    isSquareRoot_id_iff_forall_isBooleanElement.mpr fun x ↦
      (lexLatticeProd_punit_zero_or_one x).elim (· ▸ isBooleanElement_zero)
        (· ▸ isBooleanElement_one)
  exact ⟨hid, ⟨id, hid⟩, ⟨id, hid.isWeakSquareRoot⟩⟩

/-- Disproof of the literal unrestricted claim of Example 3.7 `(vii)` via `G = PUnit`. -/
theorem ex_3_4_vii_trivial_counterexample :
    ¬ ∀ (G : Type) [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G],
      let u : LexLatticeProd ℤ G := ⟨1, 0⟩
      let _ : Fact ((0 : LexLatticeProd ℤ G) ≤ u) :=
        ⟨LexLatticeProd.le_iff.mpr (Or.inl zero_lt_one)⟩
      ¬ HasWeakSquareRoot (UnitIntervalPseudoMV (LexLatticeProd ℤ G) u) := fun h ↦
  let _ : AddLeftMono PUnit.{1} := ⟨fun _ _ _ _ ↦ le_rfl⟩
  let _ : AddRightMono PUnit.{1} := ⟨fun _ _ _ _ ↦ le_rfl⟩
  h PUnit.{1} ex_3_4_vii_punit_hasSquareRoot.2.2

/-- Case-1 sharp repair of Example 3.7 `(vii)`: for any nontrivial $\ell$-group `G`,
`UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩` admits no weak square roots. -/
theorem ex_3_4_vii_of_nontrivial {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [Nontrivial G] :
    let u : LexLatticeProd ℤ G := ⟨1, 0⟩
    let _ : Fact ((0 : LexLatticeProd ℤ G) ≤ u) :=
      ⟨LexLatticeProd.le_iff.mpr (Or.inl zero_lt_one)⟩
    ¬ HasWeakSquareRoot (UnitIntervalPseudoMV (LexLatticeProd ℤ G) u) := by
  intro u _ ⟨r, hr⟩; obtain ⟨a, ha⟩ := exists_ne (0 : G)
  obtain ⟨g, hg⟩ : ∃ g : G, 0 < g := by_cases (fun hp : a⁺ = 0 ↦ ⟨a⁻, lt_of_le_of_ne
    (negPart_nonneg a) fun h0 ↦
      ha (by rw [← neg_negPart_add_posPart a, ← h0, hp, neg_zero, add_zero])⟩)
    fun hp ↦ ⟨a⁺, lt_of_le_of_ne (posPart_nonneg a) (Ne.symm hp)⟩
  let x : UnitIntervalPseudoMV (LexLatticeProd ℤ G) u := ⟨⟨0, g⟩, LexLatticeProd.le_iff.mpr
    (Or.inr ⟨rfl, hg.le⟩), LexLatticeProd.le_iff.mpr (Or.inl zero_lt_one)⟩
  have hsq : ((r x).val - u + (r x).val) ⊔ 0 = x.val :=
    by simpa only [UnitIntervalPseudoMV.val_pMul] using congrArg (·.val) (hr.pMul_self x)
  rcases lexLatticeProd_fst_zero_or_one (r x).val_nonneg (r x).val_le_unit with h0 | h1
  · rw [sup_eq_right.mpr (LexLatticeProd.lt_iff.mpr
      (Or.inl (by change (r x).val.fst - 1 + (r x).val.fst < 0; omega))).le] at hsq
    exact hg.ne (congrArg LexLatticeProd.snd hsq)
  · rw [sup_eq_left.mpr (LexLatticeProd.lt_iff.mpr
      (Or.inl (by change (0 : ℤ) < (r x).val.fst - 1 + (r x).val.fst; omega))).le] at hsq
    have hfst : (r x).val.fst - 1 + (r x).val.fst = 0 := congrArg LexLatticeProd.fst hsq; omega

end Example34

end

end Papers.arxiv_2210_09350
