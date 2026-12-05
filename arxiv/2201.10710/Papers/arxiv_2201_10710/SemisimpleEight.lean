module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihua Wang, Gongxiang Liu, Libin Li,
   "Invariants from the Sweedler power maps on integrals", arXiv:2201.10710v1,
   https://arxiv.org/abs/2201.10710, DOI: https://doi.org/10.1016/j.jalgebra.2022.05.022.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2201_10710.ChevalleyAndHopfOrder
public import Papers.arxiv_2201_10710.GaugeInvariants
public import Papers.arxiv_2201_10710.KacEightAlgebra

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.HopfAlgebra.Integral.MonoidAlgebra

/-!
# Eight-Dimensional Semisimple Hopf Algebras $k Q_8$, $k D_4$, and $K_8$

Section 4 application (`arXiv:2201.10710v1`, `main.tex` lines 441–480, 532) for $k Q_8$, $k D_4$,
and $K_8$ over any field $k$ with $\mathrm{char}(k) \neq 2$: idempotent integrals, Sweedler powers,
Table 2 identities, pairwise non-gauge-equivalence via Proposition 4.3, and exact Hopf orders
($4, 4, 8$ generically; $2$ on $k Q_8$ when $(3 : k) = 0$).

## Formalization notes

- **Section 4, line 532 (`arXiv:2201.10710v1`)**: Under $\mathrm{char}(k) \neq 2$ (`main.tex`
  line 441), $P_2(\Lambda) = \frac{1}{4}\mathbbm{1} + \frac{3}{4}(-\mathbbm{1})$ on $k Q_8$
  collapses to $\mathbbm{1} = P_0(\Lambda)$ when $\mathrm{char}(k) = 3$, giving Hopf order $2$
  rather than $4$ (`hopfOrder_quatEight_zmodThree_counterexample`); on $k Q_8$, `hopfOrder = 4 ↔
  (3 : k) ≠ 0` (`hopfOrder_quatEight_eq_four_iff`).
-/

@[expose] public section

open scoped BigOperators TensorProduct
namespace Papers.arxiv_2201_10710
open Bialgebra Coalgebra HopfAlgebra

universe u v

/-! ### 1. General Finite Group-Algebra Idempotent Integral Helpers -/

section GroupAlgebraIntegral

/-- Normalized integral $|G|^{-1} \sum_{g \in G} g$ in `MonoidAlgebra k G`. -/
noncomputable def groupIdempotentIntegral (k : Type u) (G : Type v) [Field k] [Group G]
    [Fintype G] : MonoidAlgebra k G :=
  (Fintype.card G : k)⁻¹ • ∑ g : G, MonoidAlgebra.single g 1
theorem groupIdempotentIntegral_def (k : Type u) (G : Type v) [Field k] [Group G] [Fintype G] :
    groupIdempotentIntegral k G =
      (Fintype.card G : k)⁻¹ • ∑ g : G, MonoidAlgebra.single g 1 := rfl
theorem groupIdempotentIntegral_mem_leftIntegral (k : Type u) (G : Type v) [Field k] [Group G]
    [Fintype G] : groupIdempotentIntegral k G ∈ TauCeti.leftIntegral k (MonoidAlgebra k G) :=
  Submodule.smul_mem _ _ (MonoidAlgebra.sum_single_one_mem_leftIntegral k G)

theorem counit_groupIdempotentIntegral {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0) :
    Coalgebra.counit (R := k) (groupIdempotentIntegral k G) = 1 := by
  rw [groupIdempotentIntegral_def, map_smul, map_sum]
  simp_rw [(MonoidAlgebra.isGroupLikeElem_single_one (R := k) _).counit_eq_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul,
    inv_mul_cancel₀ hcard]

theorem isIdempotentLeftIntegral_groupIdempotentIntegral {k : Type u} {G : Type v} [Field k]
    [Group G] [Fintype G] (hcard : (Fintype.card G : k) ≠ 0) :
    IsIdempotentLeftIntegral k (MonoidAlgebra k G) (groupIdempotentIntegral k G) :=
  isIdempotentLeftIntegral_iff_counit_eq_one.mpr
    ⟨groupIdempotentIntegral_mem_leftIntegral k G, counit_groupIdempotentIntegral hcard⟩

theorem isSemisimpleRing_monoidAlgebra_of_card_ne_zero {k : Type u} {G : Type v} [Field k]
    [Group G] [Fintype G] (hcard : (Fintype.card G : k) ≠ 0) :
    IsSemisimpleRing (MonoidAlgebra k G) :=
  (HopfAlgebra.isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one k).mpr
    ⟨groupIdempotentIntegral k G, groupIdempotentIntegral_mem_leftIntegral k G,
      counit_groupIdempotentIntegral hcard⟩

theorem sweedlerPower_groupIdempotentIntegral (k : Type u) (G : Type v) [Field k] [Group G]
    [Fintype G] (n : ℤ) :
    sweedlerPower k (MonoidAlgebra k G) n (groupIdempotentIntegral k G) =
      (Fintype.card G : k)⁻¹ • ∑ g : G, MonoidAlgebra.single (g ^ n) 1 := by
  rw [groupIdempotentIntegral_def, map_smul, map_sum]; simp_rw [sweedlerPower_monoidAlgebra_single]

private lemma four_ne_zero (k : Type u) [Field k] [NeZero (2 : k)] : (4 : k) ≠ 0 := by
  rw [show (4 : k) = (2 : k) ^ 2 by norm_num]; exact pow_ne_zero 2 (NeZero.ne (2 : k))
private lemma eight_ne_zero (k : Type u) [Field k] [NeZero (2 : k)] : (8 : k) ≠ 0 := by
  rw [show (8 : k) = (2 : k) ^ 3 by norm_num]; exact pow_ne_zero 3 (NeZero.ne (2 : k))
private lemma sweedlerPower_zero_of_isIdempotent {k : Type u} {A : Type v} [Field k] [Ring A]
    [HopfAlgebra k A] {Λ : A} (hΛ : IsIdempotentLeftIntegral k A Λ) :
    sweedlerPower k A 0 Λ = 1 := by
  rw [sweedlerPower_zero, (isIdempotentLeftIntegral_iff_counit_eq_one.mp hΛ).2, one_smul]

private lemma group8_sweedlerPowers {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    (hcard : (Fintype.card G : k) = 8) (h8 : (8 : k) ≠ 0) (hg4 : ∀ g : G, g ^ 4 = 1)
    (e : Fin 4 ⊕ Fin 4 ≃ G) (u : G) (a b c₁ c₂ : k) (hc₁ : (8 : k)⁻¹ * a = c₁)
    (hc₂ : (8 : k)⁻¹ * b = c₂)
    (hsum : (∑ i : Fin 4, MonoidAlgebra.single (e (.inl i) ^ (2 : ℤ)) (1 : k)) +
        (∑ i : Fin 4, MonoidAlgebra.single (e (.inr i) ^ (2 : ℤ)) (1 : k)) =
      a • MonoidAlgebra.single (1 : G) 1 + b • MonoidAlgebra.single u 1) :
    sweedlerPower k (MonoidAlgebra k G) 2 (groupIdempotentIntegral k G) =
      c₁ • MonoidAlgebra.single 1 1 + c₂ • MonoidAlgebra.single u 1 ∧
    sweedlerPower k (MonoidAlgebra k G) 3 (groupIdempotentIntegral k G) =
      sweedlerPower k (MonoidAlgebra k G) 1 (groupIdempotentIntegral k G) ∧
    sweedlerPower k (MonoidAlgebra k G) 4 (groupIdempotentIntegral k G) =
      sweedlerPower k (MonoidAlgebra k G) 0 (groupIdempotentIntegral k G) := by
  have hc0 : (Fintype.card G : k) ≠ 0 := hcard ▸ h8
  refine ⟨?_, ?_, ?_⟩
  · rw [sweedlerPower_groupIdempotentIntegral, hcard, ← e.sum_comp, Fintype.sum_sum_type, hsum,
      smul_add, smul_smul, smul_smul, hc₁, hc₂]
  · rw [sweedlerPower_groupIdempotentIntegral, sweedlerPower_one, groupIdempotentIntegral_def]
    refine congrArg _ ?_
    simp_rw [show ∀ g : G, g ^ (3 : ℤ) = g⁻¹ from fun g ↦
      mul_left_cancel (a := g) (by rw [mul_inv_cancel, zpow_ofNat, ← pow_succ', hg4 g])]
    exact Equiv.sum_comp (Equiv.inv G) (fun g ↦ MonoidAlgebra.single g (1 : k))
  · rw [sweedlerPower_groupIdempotentIntegral, sweedlerPower_zero,
      counit_groupIdempotentIntegral hc0, one_smul]
    simp_rw [show ∀ g : G, g ^ (4 : ℤ) = 1 from fun g ↦ by rw [zpow_ofNat, hg4 g],
      ← MonoidAlgebra.one_def, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, inv_mul_cancel₀ hc0, one_smul]

private lemma two_smul_involution_combo_sq {k : Type u} {G : Type v} [Field k] [Group G]
    {u : G} (hu : u * u = 1) (a b : k) :
    (2 : k) • (a • MonoidAlgebra.single (1 : G) (1 : k) + b • MonoidAlgebra.single u 1) ^ 2 -
      (a • MonoidAlgebra.single 1 1 + b • MonoidAlgebra.single u 1) - 1 =
      (2 * (a ^ 2 + b ^ 2) - a - 1) • MonoidAlgebra.single (1 : G) (1 : k) +
        (4 * a * b - b) • MonoidAlgebra.single u (1 : k) := by
  have hus : MonoidAlgebra.single u (1 : k) * MonoidAlgebra.single u 1 = 1 := by
    rw [MonoidAlgebra.single_mul_single, mul_one, hu, MonoidAlgebra.one_def]
  have h1 : (a • (1 : MonoidAlgebra k G) + b • MonoidAlgebra.single u 1) ^ 2 =
      (a ^ 2 + b ^ 2) • 1 + (2 * a * b) • MonoidAlgebra.single u 1 := by
    rw [sq, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, one_mul, one_mul, mul_one, hus, ← sq, ← sq,
      mul_comm b a, show (2 : k) * a * b = a * b + a * b by ring]; simp only [add_smul]; abel
  rw [← MonoidAlgebra.one_def, h1, smul_add, smul_smul, smul_smul,
    show (2 : k) * (2 * a * b) = 4 * a * b by ring, sub_smul, sub_smul, sub_smul, one_smul]; abel

private lemma monoidAlgebra_sum_coeff_ne_one {k : Type u} {G : Type v} [Field k] [Group G]
    [Fintype G] {c : k} (hc : c ≠ 0) {g : G} (hg : (1 : G) ≠ g) :
    c • ∑ x : G, MonoidAlgebra.single x (1 : k) ≠ (1 : MonoidAlgebra k G) := by
  classical
  intro heq; exact hc <| by
    simpa [MonoidAlgebra.one_def, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum, hg] using
      congrArg (fun u : MonoidAlgebra k G ↦ u.coeff g) heq

private lemma monoidAlgebra_combo_sub_one_ne_zero {k : Type u} {G : Type v} [Field k] [One G]
    {a b : k} (hb : b ≠ 0) {u : G} (hu : (1 : G) ≠ u) :
    a • MonoidAlgebra.single (1 : G) (1 : k) + b • MonoidAlgebra.single u 1 -
      MonoidAlgebra.single (1 : G) 1 ≠ 0 := by
  classical
  intro heq; exact hb <| by
    simpa [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero, hu] using
      congrArg (fun x : MonoidAlgebra k G ↦ x.coeff u) heq

private lemma group8_hopfOrder_four {k : Type u} {G : Type v} [Field k] [Group G]
    {Λ : MonoidAlgebra k G} (h0 : sweedlerPower k (MonoidAlgebra k G) 0 Λ = 1)
    (h1 : sweedlerPower k (MonoidAlgebra k G) 1 Λ = Λ)
    (h3 : sweedlerPower k (MonoidAlgebra k G) 3 Λ = sweedlerPower k (MonoidAlgebra k G) 1 Λ)
    (h4 : sweedlerPower k (MonoidAlgebra k G) 4 Λ = sweedlerPower k (MonoidAlgebra k G) 0 Λ)
    (hne1 : Λ ≠ 1) (hne2 : sweedlerPower k (MonoidAlgebra k G) 2 Λ ≠ 1) :
    hopfOrder k (MonoidAlgebra k G) Λ = 4 := by
  refine (hopfOrder_eq_natCast_iff (m := 4)).mpr ⟨by omega, h4, fun d hd1 hd4 ↦ ?_⟩
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
  · rw [Nat.cast_one, h1, h0]; exact hne1
  · rw [Nat.cast_ofNat, h0]; exact hne2
  · rw [Nat.cast_ofNat, h3, h1, h0]; exact hne1

end GroupAlgebraIntegral

/-! ### 2. Quaternion Group Algebra $k Q_8$ (`MonoidAlgebra k (QuaternionGroup 2)`) -/

section QuaternionEight

/-- Normalized integral $\Lambda = \frac{1}{8} \sum_{g \in Q_8} g$ in $k Q_8$. -/
noncomputable def quatEightIntegral (k : Type u) [Field k] :
    MonoidAlgebra k (QuaternionGroup 2) :=
  (8 : k)⁻¹ • ∑ g : QuaternionGroup 2, MonoidAlgebra.single g 1
theorem quatEightIntegral_def (k : Type u) [Field k] :
    quatEightIntegral k = (8 : k)⁻¹ • ∑ g : QuaternionGroup 2, MonoidAlgebra.single g 1 := rfl
theorem quatEightIntegral_eq_groupIdempotentIntegral (k : Type u) [Field k] :
    quatEightIntegral k = groupIdempotentIntegral k (QuaternionGroup 2) := by
  rw [quatEightIntegral_def, groupIdempotentIntegral_def, QuaternionGroup.card]; norm_num
private def quatEightEquivSum : Fin 4 ⊕ Fin 4 ≃ QuaternionGroup 2 where
  toFun | .inl i => .a (i : ZMod 4) | .inr i => .xa (i : ZMod 4)
  invFun | .a i => .inl (Fin.cast rfl i) | .xa i => .inr (Fin.cast rfl i)
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro (i | i) <;> rfl
theorem quatEight_sweedlerPower_one (k : Type u) [Field k] :
    sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 1 (quatEightIntegral k) =
      quatEightIntegral k := sweedlerPower_one _

variable (k : Type u) [Field k] [NeZero (2 : k)]

private lemma quatEight_powers :
    sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 2 (quatEightIntegral k) =
      (4 : k)⁻¹ • MonoidAlgebra.single 1 1 +
        (3 / 4 : k) • MonoidAlgebra.single (QuaternionGroup.a 2) 1 ∧
    sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 3 (quatEightIntegral k) =
      sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 1 (quatEightIntegral k) ∧
    sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 4 (quatEightIntegral k) =
      sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 0 (quatEightIntegral k) := by
  have h2 := NeZero.ne (2 : k); have h4 := four_ne_zero k; have h8 := eight_ne_zero k
  rw [quatEightIntegral_eq_groupIdempotentIntegral]
  refine group8_sweedlerPowers (by rw [QuaternionGroup.card]; norm_num) h8
    (fun g ↦ by rcases g with i | i <;> fin_cases i <;> rfl) quatEightEquivSum
    (QuaternionGroup.a 2) 2 6 (4 : k)⁻¹ (3 / 4 : k) (by field_simp; norm_num)
    (by field_simp; norm_num) ?_
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have hr (i : Fin 4) : quatEightEquivSum (.inr i) ^ (2 : ℤ) = .a 2 := by
    rw [zpow_two, ← sq]; exact QuaternionGroup.xa_sq (n := 2) (i : ZMod 4)
  simp only [hr, show quatEightEquivSum (.inl 0) ^ (2 : ℤ) = 1 from rfl,
    show quatEightEquivSum (.inl 1) ^ (2 : ℤ) = .a 2 from rfl,
    show quatEightEquivSum (.inl 2) ^ (2 : ℤ) = 1 from rfl,
    show quatEightEquivSum (.inl 3) ^ (2 : ℤ) = .a 2 from rfl,
    show (2 : k) = 1 + 1 by norm_num, show (6 : k) = 1 + 1 + 1 + 1 + 1 + 1 by norm_num,
    add_smul, one_smul]; abel

private lemma card_quatEight_ne_zero : (Fintype.card (QuaternionGroup 2) : k) ≠ 0 := by
  rw [QuaternionGroup.card, show (4 * 2 : ℕ) = 8 from rfl, Nat.cast_ofNat]; exact eight_ne_zero k
theorem isIdempotentLeftIntegral_quatEightIntegral :
    IsIdempotentLeftIntegral k (MonoidAlgebra k (QuaternionGroup 2)) (quatEightIntegral k) :=
  (quatEightIntegral_eq_groupIdempotentIntegral k).symm ▸
    isIdempotentLeftIntegral_groupIdempotentIntegral (card_quatEight_ne_zero k)
theorem isSemisimpleRing_quatEight : IsSemisimpleRing (MonoidAlgebra k (QuaternionGroup 2)) :=
  isSemisimpleRing_monoidAlgebra_of_card_ne_zero (card_quatEight_ne_zero k)
theorem quatEight_sweedlerPower_zero :
    sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 0 (quatEightIntegral k) = 1 :=
  sweedlerPower_zero_of_isIdempotent (isIdempotentLeftIntegral_quatEightIntegral k)
/-- Second Sweedler power $P_2(\Lambda) = \frac{1}{4}\mathbbm{1} + \frac{3}{4}(-\mathbbm{1})$ on
$k Q_8$. -/
theorem quatEight_sweedlerPower_two :
    sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 2 (quatEightIntegral k) =
      (4 : k)⁻¹ • MonoidAlgebra.single 1 1 +
        (3 / 4 : k) • MonoidAlgebra.single (QuaternionGroup.a 2) 1 := (quatEight_powers k).1
theorem quatEight_sweedlerPower_three :
    sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 3 (quatEightIntegral k) =
      sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 1 (quatEightIntegral k) :=
  (quatEight_powers k).2.1
theorem quatEight_sweedlerPower_four :
    sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 4 (quatEightIntegral k) =
      sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 0 (quatEightIntegral k) :=
  (quatEight_powers k).2.2
theorem quatEight_table2_poly1 :
    sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 4 (quatEightIntegral k) -
      sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 0 (quatEightIntegral k) = 0 := by
  rw [quatEight_sweedlerPower_four, sub_self]
theorem quatEight_table2_poly2 :
    (2 : k) • sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 2 (quatEightIntegral k) ^ 2 -
      sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 2 (quatEightIntegral k) -
      sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 0 (quatEightIntegral k) = 0 := by
  have h2 := NeZero.ne (2 : k); have h4 := four_ne_zero k
  rw [quatEight_sweedlerPower_two, quatEight_sweedlerPower_zero,
    two_smul_involution_combo_sq (show (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2) *
      .a 2 = 1 from rfl) (4 : k)⁻¹ (3 / 4 : k),
    show 2 * ((4 : k)⁻¹ ^ 2 + (3 / 4 : k) ^ 2) - (4 : k)⁻¹ - 1 = 0 by field_simp; ring,
    show 4 * (4 : k)⁻¹ * (3 / 4 : k) - (3 / 4 : k) = 0 by field_simp; ring,
    zero_smul, zero_smul, add_zero]

end QuaternionEight

/-! ### 3. Dihedral Group Algebra $k D_4$ (`MonoidAlgebra k (DihedralGroup 4)`) -/

section DihedralFour

/-- Normalized integral $\Lambda = \frac{1}{8} \sum_{g \in D_4} g$ in $k D_4$. -/
noncomputable def dihedralFourIntegral (k : Type u) [Field k] :
    MonoidAlgebra k (DihedralGroup 4) :=
  (8 : k)⁻¹ • ∑ g : DihedralGroup 4, MonoidAlgebra.single g 1
theorem dihedralFourIntegral_def (k : Type u) [Field k] :
    dihedralFourIntegral k = (8 : k)⁻¹ • ∑ g : DihedralGroup 4, MonoidAlgebra.single g 1 := rfl
theorem dihedralFourIntegral_eq_groupIdempotentIntegral (k : Type u) [Field k] :
    dihedralFourIntegral k = groupIdempotentIntegral k (DihedralGroup 4) := by
  rw [dihedralFourIntegral_def, groupIdempotentIntegral_def, DihedralGroup.card]; norm_num
private def dihedralFourEquivSum : Fin 4 ⊕ Fin 4 ≃ DihedralGroup 4 where
  toFun | .inl i => .r (i : ZMod 4) | .inr i => .sr (i : ZMod 4)
  invFun | .r i => .inl (Fin.cast rfl i) | .sr i => .inr (Fin.cast rfl i)
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro (i | i) <;> rfl
theorem dihedralFour_sweedlerPower_one (k : Type u) [Field k] :
    sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 1 (dihedralFourIntegral k) =
      dihedralFourIntegral k := sweedlerPower_one _

variable (k : Type u) [Field k] [NeZero (2 : k)]

private lemma dihedralFour_powers :
    sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 2 (dihedralFourIntegral k) =
      (3 / 4 : k) • MonoidAlgebra.single 1 1 +
        (4 : k)⁻¹ • MonoidAlgebra.single (DihedralGroup.r 2) 1 ∧
    sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 3 (dihedralFourIntegral k) =
      sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 1 (dihedralFourIntegral k) ∧
    sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 4 (dihedralFourIntegral k) =
      sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 0 (dihedralFourIntegral k) := by
  have h2 := NeZero.ne (2 : k); have h4 := four_ne_zero k; have h8 := eight_ne_zero k
  rw [dihedralFourIntegral_eq_groupIdempotentIntegral]
  refine group8_sweedlerPowers (by rw [DihedralGroup.card]; norm_num) h8
    (fun g ↦ by rcases g with i | i <;> fin_cases i <;> rfl) dihedralFourEquivSum
    (DihedralGroup.r 2) 6 2 (3 / 4 : k) (4 : k)⁻¹ (by field_simp; norm_num)
    (by field_simp; norm_num) ?_
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have hr (i : Fin 4) : dihedralFourEquivSum (.inr i) ^ (2 : ℤ) = 1 := by
    rw [zpow_two]; exact DihedralGroup.sr_mul_self (n := 4) (i : ZMod 4)
  simp only [hr, show dihedralFourEquivSum (.inl 0) ^ (2 : ℤ) = 1 from rfl,
    show dihedralFourEquivSum (.inl 1) ^ (2 : ℤ) = .r 2 from rfl,
    show dihedralFourEquivSum (.inl 2) ^ (2 : ℤ) = 1 from rfl,
    show dihedralFourEquivSum (.inl 3) ^ (2 : ℤ) = .r 2 from rfl,
    show (2 : k) = 1 + 1 by norm_num, show (6 : k) = 1 + 1 + 1 + 1 + 1 + 1 by norm_num,
    add_smul, one_smul]; abel

private lemma card_dihedralFour_ne_zero : (Fintype.card (DihedralGroup 4) : k) ≠ 0 := by
  rw [DihedralGroup.card, show (2 * 4 : ℕ) = 8 from rfl, Nat.cast_ofNat]; exact eight_ne_zero k
theorem isIdempotentLeftIntegral_dihedralFourIntegral :
    IsIdempotentLeftIntegral k (MonoidAlgebra k (DihedralGroup 4)) (dihedralFourIntegral k) :=
  (dihedralFourIntegral_eq_groupIdempotentIntegral k).symm ▸
    isIdempotentLeftIntegral_groupIdempotentIntegral (card_dihedralFour_ne_zero k)
theorem isSemisimpleRing_dihedralFour : IsSemisimpleRing (MonoidAlgebra k (DihedralGroup 4)) :=
  isSemisimpleRing_monoidAlgebra_of_card_ne_zero (card_dihedralFour_ne_zero k)
theorem dihedralFour_sweedlerPower_zero :
    sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 0 (dihedralFourIntegral k) = 1 :=
  sweedlerPower_zero_of_isIdempotent (isIdempotentLeftIntegral_dihedralFourIntegral k)
/-- Second Sweedler power $P_2(\Lambda) = \frac{3}{4} + \frac{1}{4} r_2$ on $k D_4$. -/
theorem dihedralFour_sweedlerPower_two :
    sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 2 (dihedralFourIntegral k) =
      (3 / 4 : k) • MonoidAlgebra.single 1 1 +
        (4 : k)⁻¹ • MonoidAlgebra.single (DihedralGroup.r 2) 1 := (dihedralFour_powers k).1
theorem dihedralFour_sweedlerPower_three :
    sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 3 (dihedralFourIntegral k) =
      sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 1 (dihedralFourIntegral k) :=
  (dihedralFour_powers k).2.1
theorem dihedralFour_sweedlerPower_four :
    sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 4 (dihedralFourIntegral k) =
      sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 0 (dihedralFourIntegral k) :=
  (dihedralFour_powers k).2.2
theorem dihedralFour_table2_poly1 :
    sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 4 (dihedralFourIntegral k) -
      sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 0 (dihedralFourIntegral k) = 0 := by
  rw [dihedralFour_sweedlerPower_four, sub_self]
theorem dihedralFour_table2_poly2_eq :
    (2 : k) • sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 2 (dihedralFourIntegral k) ^ 2 -
      sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 2 (dihedralFourIntegral k) -
      sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 0 (dihedralFourIntegral k) =
        (2 : k)⁻¹ • MonoidAlgebra.single (DihedralGroup.r 2) 1 - (2 : k)⁻¹ • 1 := by
  have h2 := NeZero.ne (2 : k); have h4 := four_ne_zero k
  rw [dihedralFour_sweedlerPower_two, dihedralFour_sweedlerPower_zero,
    two_smul_involution_combo_sq (show (DihedralGroup.r 2 : DihedralGroup 4) * .r 2 = 1 from rfl)
      (3 / 4 : k) (4 : k)⁻¹,
    show 2 * ((3 / 4 : k) ^ 2 + (4 : k)⁻¹ ^ 2) - (3 / 4 : k) - 1 = -(2 : k)⁻¹ by field_simp; ring,
    show 4 * (3 / 4 : k) * (4 : k)⁻¹ - (4 : k)⁻¹ = (2 : k)⁻¹ by field_simp; ring,
    MonoidAlgebra.one_def, neg_smul, add_comm, ← sub_eq_add_neg]
private lemma dihedralFour_one_ne_r (m : ZMod 4) (hm : (0 : ℕ) ≠ m.val) :
    (1 : DihedralGroup 4) ≠ DihedralGroup.r m := by
  rw [DihedralGroup.one_def, ne_eq, DihedralGroup.r.injEq]; exact fun h ↦ hm (congrArg ZMod.val h)
theorem dihedralFour_table2_poly2_ne_zero :
    (2 : k) • sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 2 (dihedralFourIntegral k) ^ 2 -
      sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 2 (dihedralFourIntegral k) -
      sweedlerPower k (MonoidAlgebra k (DihedralGroup 4)) 0 (dihedralFourIntegral k) ≠ 0 := by
  rw [dihedralFour_table2_poly2_eq, MonoidAlgebra.one_def,
    show (2 : k)⁻¹ • MonoidAlgebra.single (DihedralGroup.r 2) (1 : k) -
        (2 : k)⁻¹ • MonoidAlgebra.single (1 : DihedralGroup 4) 1 =
      (1 - (2 : k)⁻¹) • MonoidAlgebra.single 1 1 + (2 : k)⁻¹ • MonoidAlgebra.single (.r 2) 1 -
        MonoidAlgebra.single 1 1 by rw [sub_smul, one_smul]; abel]
  exact monoidAlgebra_combo_sub_one_ne_zero (inv_ne_zero (NeZero.ne (2 : k)))
    (dihedralFour_one_ne_r 2 (by decide))

end DihedralFour

/-! ### 4. Masuoka–Kac Eight-Dimensional Algebra $K_8$ (`KacEight k`) -/

section KacEightSweedler

private lemma kacEight_xy_sq (k : Type u) [Field k] :
    ((KacEight.x : KacEight k) * KacEight.y) ^ 2 = 1 := by ext <;> simp [sq]
private lemma kacEight_yz_eq (k : Type u) [Field k] :
    (KacEight.y : KacEight k) * KacEight.z =
      (KacEight.x * KacEight.y) * (KacEight.x * KacEight.z) := by ext <;> simp
private lemma kacEight_pow_three {A : Type v} [Monoid A] {a : A} (h : a ^ 2 = 1) :
    a ^ 3 = a := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, h, one_mul]
private lemma kacEight_pow_four {A : Type v} [Monoid A] {a : A} (h : a ^ 2 = 1) :
    a ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h, one_pow]

variable (k : Type u) [Field k] [NeZero (2 : k)]

private lemma kacEight_comul_xy :
    Coalgebra.comul (R := k) ((KacEight.x : KacEight k) * KacEight.y) =
      (KacEight.x * KacEight.y) ⊗ₜ[k] (KacEight.x * KacEight.y) := by
  rw [Bialgebra.comul_mul, KacEight.comul_x, KacEight.comul_y, Algebra.TensorProduct.tmul_mul_tmul]
private lemma kacEight_counit_xy :
    Coalgebra.counit (R := k) ((KacEight.x : KacEight k) * KacEight.y) = 1 := by
  rw [Bialgebra.counit_mul, KacEight.counit_x, KacEight.counit_y, mul_one]

/-- `KacEight.idempotentIntegral` satisfies `IsIdempotentLeftIntegral` in `KacEight k`. -/
theorem isIdempotentLeftIntegral_kacEight :
    IsIdempotentLeftIntegral k (KacEight k) KacEight.idempotentIntegral :=
  isIdempotentLeftIntegral_iff_counit_eq_one.mpr
    ⟨KacEight.idempotentIntegral_mem_leftIntegral, KacEight.counit_idempotentIntegral⟩

private lemma kacEight_sweedlerPower_groupLike {g : KacEight k}
    (hg : Coalgebra.comul (R := k) g = g ⊗ₜ[k] g) (hε : Coalgebra.counit (R := k) g = 1) :
    ∀ m : ℕ, sweedlerPower k (KacEight k) m g = g ^ m
  | 0 => by simp [hε]
  | m + 1 => by
      let rg : Coalgebra.Repr k g Unit := ⟨{()}, fun _ ↦ g, fun _ ↦ g, hg.symm⟩
      rw [Nat.cast_add, Nat.cast_one, sweedlerPower_add_one_sum m rg]
      change ∑ _ ∈ ({()} : Finset Unit), sweedlerPower k (KacEight k) m g * g = g ^ (m + 1)
      rw [Finset.sum_singleton, kacEight_sweedlerPower_groupLike hg hε m, pow_succ]

private lemma kacEight_sweedlerPower_xy_mul :
    ∀ (m : ℕ) (a : KacEight k),
      sweedlerPower k (KacEight k) m ((KacEight.x * KacEight.y) * a) =
        (KacEight.x * KacEight.y) ^ m * sweedlerPower k (KacEight k) m a
  | 0, a => by simp [kacEight_counit_xy k, Bialgebra.counit_mul]
  | m + 1, a => by
      classical
      let c : KacEight k := KacEight.x * KacEight.y; let ra := ℛ k a
      let rca : Coalgebra.Repr k (c * a) _ :=
        ⟨ra.index, fun i ↦ c * ra.left i, fun i ↦ c * ra.right i, by
          rw [Bialgebra.comul_mul, kacEight_comul_xy k, ← ra.eq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (Algebra.TensorProduct.tmul_mul_tmul ..).symm⟩
      rw [Nat.cast_add, Nat.cast_one, sweedlerPower_add_one_sum m rca,
        sweedlerPower_add_one_sum m ra, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcomm : ∀ u : KacEight k, u * c = c * u := fun u ↦ by ext <;> simp [c]
      change sweedlerPower k (KacEight k) m (c * ra.left i) * (c * ra.right i) =
        c ^ (m + 1) * (sweedlerPower k (KacEight k) m (ra.left i) * ra.right i)
      rw [kacEight_sweedlerPower_xy_mul m (ra.left i), mul_assoc (c ^ m),
        ← mul_assoc (sweedlerPower k (KacEight k) m (ra.left i)) c, hcomm,
        ← mul_assoc, ← mul_assoc (c ^ m) c, ← pow_succ, mul_assoc]

private lemma kacEight_sweedlerPower_add_apply (m n : ℤ) (u : KacEight k)
    {t : KacEight k ⊗[k] KacEight k} (ht : Coalgebra.comul (R := k) u = t) :
    sweedlerPower k (KacEight k) (m + n) u = (LinearMap.mul' k (KacEight k) ∘ₗ
      TensorProduct.map (sweedlerPower k (KacEight k) m) (sweedlerPower k (KacEight k) n)) t := by
  rw [← ht]
  change _ = (WithConv.toConv (sweedlerPower k (KacEight k) m) *
    WithConv.toConv (sweedlerPower k (KacEight k) n)).ofConv u
  rw [← toConv_sweedlerPower_add]

private lemma kacEight_comul_xz :
    Coalgebra.comul (R := k) ((KacEight.x : KacEight k) * KacEight.z) =
      (2 : k)⁻¹ • ((KacEight.x * KacEight.z) ⊗ₜ[k] (KacEight.x * KacEight.z) +
        (KacEight.x * KacEight.z) ⊗ₜ[k] KacEight.z +
        (KacEight.x * KacEight.y * KacEight.z) ⊗ₜ[k] (KacEight.x * KacEight.z) -
        (KacEight.x * KacEight.y * KacEight.z) ⊗ₜ[k] KacEight.z) := by
  have hxxz : (KacEight.x : KacEight k) * (KacEight.x * KacEight.z) = KacEight.z := by
    rw [← mul_assoc, KacEight.x_mul_x, one_mul]
  rw [Bialgebra.comul_mul, KacEight.comul_x, KacEight.comul_z_expanded, mul_smul_comm]
  simp only [mul_add, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, hxxz, ← mul_assoc]

private lemma kacEight_odd_core :
    let odd := (KacEight.z : KacEight k) + KacEight.x * KacEight.z +
      KacEight.y * KacEight.z + KacEight.x * KacEight.y * KacEight.z
    sweedlerPower k (KacEight k) 2 odd = (2 : k) • (1 + KacEight.x * KacEight.y) ∧
    sweedlerPower k (KacEight k) 3 odd = odd ∧
    sweedlerPower k (KacEight k) 4 odd = (4 : k) • (KacEight.x * KacEight.y) ∧
    ∀ m : ℕ, sweedlerPower k (KacEight k) ((4 + m : ℕ) : ℤ) odd =
      (KacEight.x * KacEight.y) * sweedlerPower k (KacEight k) m odd := by
  have h2 := NeZero.ne (2 : k); have hp_xy := kacEight_sweedlerPower_xy_mul k
  have hxy2 := kacEight_xy_sq k; have hxy4 := kacEight_pow_four hxy2
  have hp_yz (m : ℕ) : sweedlerPower k (KacEight k) m (KacEight.y * KacEight.z) =
      (KacEight.x * KacEight.y) ^ m *
        sweedlerPower k (KacEight k) m (KacEight.x * KacEight.z) := by rw [kacEight_yz_eq, hp_xy m]
  have addZ (m n : ℤ) := kacEight_sweedlerPower_add_apply k m n _ KacEight.comul_z_expanded
  have addXZ (m n : ℤ) := kacEight_sweedlerPower_add_apply k m n _ (kacEight_comul_xz k)
  simp only [LinearMap.comp_apply, map_smul, map_sub, map_add, TensorProduct.map_tmul,
    LinearMap.mul'_apply] at addZ addXZ
  have hc41 : (2 : k)⁻¹ * ((2 : k)⁻¹ + (2 : k)⁻¹ + (2 : k)⁻¹ + (2 : k)⁻¹) = 1 := by
    field_simp; ring
  have p2z : sweedlerPower k (KacEight k) 2 KacEight.z =
      (2 : k)⁻¹ • (1 - KacEight.x + KacEight.y + KacEight.x * KacEight.y) := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, addZ 1 1, sweedlerPower_one]
    ext <;> simp [smul_eq_mul] <;> field_simp <;> ring
  have p2xz : sweedlerPower k (KacEight k) 2 (KacEight.x * KacEight.z) =
      (2 : k)⁻¹ • (1 + KacEight.x - KacEight.y + KacEight.x * KacEight.y) := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, addXZ 1 1, sweedlerPower_one]
    ext <;> simp [smul_eq_mul] <;> field_simp <;> ring
  have hyz2 : sweedlerPower k (KacEight k) 2 (KacEight.y * KacEight.z) =
      sweedlerPower k (KacEight k) 2 (KacEight.x * KacEight.z) := by
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, hp_yz 2, hxy2, one_mul]
  have hxyz2 : sweedlerPower k (KacEight k) 2 (KacEight.x * KacEight.y * KacEight.z) =
      sweedlerPower k (KacEight k) 2 KacEight.z := by
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, hp_xy 2, hxy2, one_mul]
  have p3z : sweedlerPower k (KacEight k) 3 KacEight.z =
      KacEight.x * KacEight.y * KacEight.z := by
    rw [show (3 : ℤ) = 2 + 1 by rfl, addZ 2 1, hyz2, p2z, p2xz, sweedlerPower_one]
    ext <;> simp [smul_eq_mul, hc41]
  have p3xz : sweedlerPower k (KacEight k) 3 (KacEight.x * KacEight.z) =
      KacEight.x * KacEight.z := by
    rw [show (3 : ℤ) = 2 + 1 by rfl, addXZ 2 1, hxyz2, p2z, p2xz, sweedlerPower_one]
    ext <;> simp [smul_eq_mul, hc41]
  have hyz3 : sweedlerPower k (KacEight k) 3 (KacEight.y * KacEight.z) =
      KacEight.y * KacEight.z := by
    rw [show (3 : ℤ) = (3 : ℕ) by rfl, hp_yz 3, kacEight_pow_three hxy2,
      show ((3 : ℕ) : ℤ) = 3 by rfl, p3xz, ← kacEight_yz_eq]
  have hxyz3 : sweedlerPower k (KacEight k) 3 (KacEight.x * KacEight.y * KacEight.z) =
      KacEight.z := by
    rw [show (3 : ℤ) = (3 : ℕ) by rfl, hp_xy 3, kacEight_pow_three hxy2,
      show ((3 : ℕ) : ℤ) = 3 by rfl, p3z, ← mul_assoc (KacEight.x * KacEight.y), ← sq, hxy2,
      one_mul]
  have p4z : sweedlerPower k (KacEight k) 4 KacEight.z = KacEight.x * KacEight.y := by
    rw [show (4 : ℤ) = 3 + 1 by rfl, addZ 3 1, p3z, hyz3, sweedlerPower_one]
    ext <;> simp [smul_eq_mul, hc41]
  have p4xz : sweedlerPower k (KacEight k) 4 (KacEight.x * KacEight.z) =
      KacEight.x * KacEight.y := by
    rw [show (4 : ℤ) = 3 + 1 by rfl, addXZ 3 1, p3xz, hxyz3, sweedlerPower_one]
    ext <;> simp [smul_eq_mul, hc41]
  have hyz4 : sweedlerPower k (KacEight k) 4 (KacEight.y * KacEight.z) =
      KacEight.x * KacEight.y := by
    rw [show (4 : ℤ) = (4 : ℕ) by rfl, hp_yz 4, hxy4, one_mul, show ((4 : ℕ) : ℤ) = 4 by rfl,
      p4xz]
  have hxyz4 : sweedlerPower k (KacEight k) 4 (KacEight.x * KacEight.y * KacEight.z) =
      KacEight.x * KacEight.y := by
    rw [show (4 : ℤ) = (4 : ℕ) by rfl, hp_xy 4, hxy4, one_mul, show ((4 : ℕ) : ℤ) = 4 by rfl, p4z]
  refine ⟨?_, ?_, ?_, fun m ↦ ?_⟩
  · simp only [map_add]; rw [hyz2, hxyz2, p2z, p2xz]
    ext <;> simp [smul_eq_mul] <;> field_simp <;> ring
  · simp only [map_add]; rw [p3z, p3xz, hyz3, hxyz3]; abel
  · simp only [map_add]; rw [p4z, p4xz, hyz4, hxyz4, show (4 : k) = 1 + 1 + 1 + 1 by norm_num]
    simp only [add_smul, one_smul]
  · have hcan (a b : KacEight k) : a + b + a - b = (2 : k) • a := by rw [two_smul]; abel
    have hz : sweedlerPower k (KacEight k) ((4 + m : ℕ) : ℤ) KacEight.z =
        (KacEight.x * KacEight.y) * sweedlerPower k (KacEight k) m KacEight.z := by
      rw [Nat.cast_add, Nat.cast_ofNat, addZ 4 m, p4z, hyz4, hcan, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    have hxz : sweedlerPower k (KacEight k) ((4 + m : ℕ) : ℤ) (KacEight.x * KacEight.z) =
        (KacEight.x * KacEight.y) * sweedlerPower k (KacEight k) m (KacEight.x * KacEight.z) := by
      rw [Nat.cast_add, Nat.cast_ofNat, addXZ 4 m, p4xz, hxyz4, hcan, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    have hsh (u : KacEight k) (hu : sweedlerPower k (KacEight k) ((4 + m : ℕ) : ℤ) u =
        (KacEight.x * KacEight.y) * sweedlerPower k (KacEight k) m u) :
        sweedlerPower k (KacEight k) ((4 + m : ℕ) : ℤ) ((KacEight.x * KacEight.y) * u) =
        (KacEight.x * KacEight.y) *
          sweedlerPower k (KacEight k) m ((KacEight.x * KacEight.y) * u) := by
      rw [hp_xy (4 + m), hp_xy m, pow_add, hxy4, one_mul, hu,
        ← mul_assoc ((KacEight.x * KacEight.y) ^ m), ← pow_succ, pow_succ', mul_assoc]
    simp only [map_add, hz, hxz, kacEight_yz_eq, hsh _ hxz, hsh _ hz, mul_add]

private lemma kacEight_nat_decomp (m : ℕ) :
    sweedlerPower k (KacEight k) m KacEight.idempotentIntegral =
      (8 : k)⁻¹ • ((1 + KacEight.x ^ m + KacEight.y ^ m + (KacEight.x * KacEight.y) ^ m) +
        sweedlerPower k (KacEight k) m (KacEight.z + KacEight.x * KacEight.z +
          KacEight.y * KacEight.z + KacEight.x * KacEight.y * KacEight.z)) := by
  have hexp : (KacEight.idempotentIntegral : KacEight k) =
      (8 : k)⁻¹ • ((1 + KacEight.x + KacEight.y + KacEight.x * KacEight.y) +
        (KacEight.z + KacEight.x * KacEight.z + KacEight.y * KacEight.z +
          KacEight.x * KacEight.y * KacEight.z)) := by
    rw [KacEight.idempotentIntegral_def]; congr 1; ext <;> simp
  rw [hexp, map_smul, map_add]; congr 1; refine congrArg (· + _) ?_
  simp only [map_add,
    kacEight_sweedlerPower_groupLike k (by simp [Algebra.TensorProduct.one_def])
      Bialgebra.counit_one m, one_pow,
    kacEight_sweedlerPower_groupLike k KacEight.comul_x KacEight.counit_x m,
    kacEight_sweedlerPower_groupLike k KacEight.comul_y KacEight.counit_y m,
    kacEight_sweedlerPower_groupLike k (kacEight_comul_xy k) (kacEight_counit_xy k) m]

private lemma kacEight_even_pow_add4 (m : ℕ) :
    sweedlerPower k (KacEight k) ((4 + m : ℕ) : ℤ) KacEight.idempotentIntegral =
      (8 : k)⁻¹ • ((1 + KacEight.x ^ m + KacEight.y ^ m + (KacEight.x * KacEight.y) ^ m) +
        (KacEight.x * KacEight.y) * sweedlerPower k (KacEight k) m
          (KacEight.z + KacEight.x * KacEight.z + KacEight.y * KacEight.z +
            KacEight.x * KacEight.y * KacEight.z)) := by
  obtain ⟨-, -, -, hshift⟩ := kacEight_odd_core k
  rw [kacEight_nat_decomp k (4 + m), pow_add, pow_add, pow_add,
    kacEight_pow_four KacEight.x_sq, kacEight_pow_four KacEight.y_sq,
    kacEight_pow_four (kacEight_xy_sq k), one_mul, one_mul, one_mul, hshift m]

theorem kacEight_sweedlerPower_zero :
    sweedlerPower k (KacEight k) 0 KacEight.idempotentIntegral = 1 :=
  sweedlerPower_zero_of_isIdempotent (isIdempotentLeftIntegral_kacEight k)
theorem kacEight_sweedlerPower_one :
    sweedlerPower k (KacEight k) 1 KacEight.idempotentIntegral = KacEight.idempotentIntegral :=
  sweedlerPower_one _

private lemma kacEight_powers_234 :
    sweedlerPower k (KacEight k) 2 KacEight.idempotentIntegral =
      (3 / 4 : k) • 1 + (4 : k)⁻¹ • (KacEight.x * KacEight.y) ∧
    sweedlerPower k (KacEight k) 3 KacEight.idempotentIntegral =
      sweedlerPower k (KacEight k) 1 KacEight.idempotentIntegral ∧
    sweedlerPower k (KacEight k) 4 KacEight.idempotentIntegral =
      (2 : k)⁻¹ • 1 + (2 : k)⁻¹ • (KacEight.x * KacEight.y) := by
  have h2 := NeZero.ne (2 : k); have h4 := four_ne_zero k; have h8 := eight_ne_zero k
  obtain ⟨hodd2, hodd3, hodd4, -⟩ := kacEight_odd_core k
  refine ⟨?_, ?_, ?_⟩
  · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, kacEight_nat_decomp k 2,
      KacEight.x_sq, KacEight.y_sq, kacEight_xy_sq, show ((2 : ℕ) : ℤ) = 2 from rfl, hodd2]
    ext <;> simp [smul_eq_mul] <;> field_simp <;> norm_num
  · rw [sweedlerPower_one, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
      kacEight_nat_decomp k 3, kacEight_pow_three KacEight.x_sq,
      kacEight_pow_three KacEight.y_sq, kacEight_pow_three (kacEight_xy_sq k),
      show ((3 : ℕ) : ℤ) = 3 from rfl, hodd3, KacEight.idempotentIntegral_def]
    congr 1; ext <;> simp
  · rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, kacEight_nat_decomp k 4,
      kacEight_pow_four KacEight.x_sq, kacEight_pow_four KacEight.y_sq,
      kacEight_pow_four (kacEight_xy_sq k), show ((4 : ℕ) : ℤ) = 4 from rfl, hodd4]
    ext <;> simp [smul_eq_mul] <;> field_simp <;> norm_num

/-- Second Sweedler power $P_2(\Lambda) = \frac{3}{4} + \frac{1}{4} x y$ on $K_8$. -/
theorem kacEight_sweedlerPower_two :
    sweedlerPower k (KacEight k) 2 KacEight.idempotentIntegral =
      (3 / 4 : k) • 1 + (4 : k)⁻¹ • (KacEight.x * KacEight.y) := (kacEight_powers_234 k).1
theorem kacEight_sweedlerPower_three :
    sweedlerPower k (KacEight k) 3 KacEight.idempotentIntegral =
      sweedlerPower k (KacEight k) 1 KacEight.idempotentIntegral := (kacEight_powers_234 k).2.1
/-- Fourth Sweedler power $P_4(\Lambda) = \frac{1}{2} + \frac{1}{2} x y$ on $K_8$. -/
theorem kacEight_sweedlerPower_four :
    sweedlerPower k (KacEight k) 4 KacEight.idempotentIntegral =
      (2 : k)⁻¹ • 1 + (2 : k)⁻¹ • (KacEight.x * KacEight.y) := (kacEight_powers_234 k).2.2
theorem kacEight_sweedlerPower_five :
    sweedlerPower k (KacEight k) 5 KacEight.idempotentIntegral =
      sweedlerPower k (KacEight k) 1 KacEight.idempotentIntegral := by
  have h := kacEight_even_pow_add4 k 1
  rw [show ((4 + 1 : ℕ) : ℤ) = 5 by rfl, Nat.cast_one, sweedlerPower_one] at h
  rw [h, sweedlerPower_one, KacEight.idempotentIntegral_def]; congr 1; ext <;> simp
theorem kacEight_sweedlerPower_six :
    sweedlerPower k (KacEight k) 6 KacEight.idempotentIntegral =
      sweedlerPower k (KacEight k) 2 KacEight.idempotentIntegral := by
  have h2 := NeZero.ne (2 : k); have h4 := four_ne_zero k; have h8 := eight_ne_zero k
  obtain ⟨hodd2, -⟩ := kacEight_odd_core k; have h := kacEight_even_pow_add4 k 2
  rw [show ((4 + 2 : ℕ) : ℤ) = 6 by rfl, Nat.cast_ofNat, KacEight.x_sq, KacEight.y_sq,
    kacEight_xy_sq, hodd2] at h
  rw [h, kacEight_sweedlerPower_two]; ext <;> simp [smul_eq_mul] <;> field_simp <;> norm_num
theorem kacEight_sweedlerPower_seven :
    sweedlerPower k (KacEight k) 7 KacEight.idempotentIntegral =
      sweedlerPower k (KacEight k) 1 KacEight.idempotentIntegral := by
  obtain ⟨-, hodd3, -⟩ := kacEight_odd_core k; have h := kacEight_even_pow_add4 k 3
  rw [show ((4 + 3 : ℕ) : ℤ) = 7 by rfl, Nat.cast_ofNat, kacEight_pow_three KacEight.x_sq,
    kacEight_pow_three KacEight.y_sq, kacEight_pow_three (kacEight_xy_sq k), hodd3] at h
  rw [h, sweedlerPower_one, KacEight.idempotentIntegral_def]; congr 1; ext <;> simp
theorem kacEight_sweedlerPower_eight :
    sweedlerPower k (KacEight k) 8 KacEight.idempotentIntegral =
      sweedlerPower k (KacEight k) 0 KacEight.idempotentIntegral := by
  have h2 := NeZero.ne (2 : k); have h8 := eight_ne_zero k
  obtain ⟨-, -, hodd4, -⟩ := kacEight_odd_core k; have h := kacEight_even_pow_add4 k 4
  rw [show ((4 + 4 : ℕ) : ℤ) = 8 by rfl, Nat.cast_ofNat, kacEight_pow_four KacEight.x_sq,
    kacEight_pow_four KacEight.y_sq, kacEight_pow_four (kacEight_xy_sq k), hodd4] at h
  have hc : (8 : k)⁻¹ + (8 : k)⁻¹ + (8 : k)⁻¹ + (8 : k)⁻¹ + (8 : k)⁻¹ * 4 = 1 := by
    field_simp; norm_num
  rw [h, kacEight_sweedlerPower_zero]; ext <;> simp [smul_eq_mul, hc]

theorem kacEight_table2_poly1_eq :
    sweedlerPower k (KacEight k) 4 KacEight.idempotentIntegral -
      sweedlerPower k (KacEight k) 0 KacEight.idempotentIntegral =
        (2 : k)⁻¹ • (KacEight.x * KacEight.y) - (2 : k)⁻¹ • 1 := by
  have h2 := NeZero.ne (2 : k)
  have hc : (2 : k)⁻¹ - 1 = -(2 : k)⁻¹ := by field_simp; norm_num
  rw [kacEight_sweedlerPower_four, kacEight_sweedlerPower_zero]; ext <;> simp [smul_eq_mul, hc]
theorem kacEight_table2_poly1_ne_zero :
    sweedlerPower k (KacEight k) 4 KacEight.idempotentIntegral -
      sweedlerPower k (KacEight k) 0 KacEight.idempotentIntegral ≠ 0 := by
  rw [kacEight_table2_poly1_eq]; intro h0
  exact inv_ne_zero (NeZero.ne (2 : k)) <| by
    simpa [smul_eq_mul] using congrArg (fun u : KacEight k ↦ u.e0.cxy) h0

end KacEightSweedler

/-! ### 5. Pairwise Gauge Inequivalence and Exact Hopf Orders -/

section GaugeInequivalenceAndHopfOrders

/-- Separating polynomial $\psi_1(X_0, X_1, X_2) = X_2 - X_0$ evaluated at `![0, 2, 4]`. -/
noncomputable def table2Poly1 (k : Type u) [Field k] : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 2 - MvPolynomial.X 0
/-- Separating polynomial $\psi_2(X_0, X_1, X_2) = 2 X_1^2 - X_1 - X_0$ at `![0, 2, 4]`. -/
noncomputable def table2Poly2 (k : Type u) [Field k] : MvPolynomial (Fin 3) k :=
  MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 - MvPolynomial.X 0

private lemma not_gaugeEq_poly {k : Type u} {A A' : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    [IsSemisimpleRing A] [Ring A'] [HopfAlgebra k A'] [IsSemisimpleRing A']
    {Λ : A} (hΛ : IsIdempotentLeftIntegral k A Λ)
    {Λ' : A'} (hΛ' : IsIdempotentLeftIntegral k A' Λ') (ψ : MvPolynomial (Fin 3) k)
    (hne : mvOrderedEval (fun i ↦ sweedlerPower k A (![0, 2, 4] i) Λ) ψ ≠ 0)
    (heq : mvOrderedEval (fun i ↦ sweedlerPower k A' (![0, 2, 4] i) Λ') ψ = 0) :
    ¬ IsGaugeEquivalent k A A' := by
  have _ := HopfAlgebra.finiteDimensional_of_isSemisimpleRing k A
  have _ := HopfAlgebra.finiteDimensional_of_isSemisimpleRing k A'
  have _ := HopfAlgebra.isUnimodular_of_isSemisimpleRing k A
  have _ := HopfAlgebra.isUnimodular_of_isSemisimpleRing k A'
  intro hG
  exact hne ((mvOrderedEval_sweedlerPower_idempotent_eq_zero_iff_of_isGaugeEquivalent
    hG hΛ hΛ' ![0, 2, 4] ψ).mpr heq)

private lemma eval_table2Poly2 {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    (Λ : A) : mvOrderedEval (fun i ↦ sweedlerPower k A (![0, 2, 4] i) Λ) (table2Poly2 k) =
      (2 : k) • sweedlerPower k A 2 Λ ^ 2 - sweedlerPower k A 2 Λ - sweedlerPower k A 0 Λ := by
  rw [table2Poly2, map_sub, map_sub, mvOrderedEval_X, mvOrderedEval_X, MvPolynomial.C_mul',
    map_smul, show (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ^ 2 =
      MvPolynomial.monomial (Finsupp.single 1 2) 1 from by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow]; simp,
    mvOrderedEval_monomial, one_smul]
  simp [List.ofFn_succ, sq]

variable (k : Type u) [Field k] [NeZero (2 : k)]

theorem not_isGaugeEquivalent_kacEight_dihedralFour :
    ¬ IsGaugeEquivalent k (KacEight k) (MonoidAlgebra k (DihedralGroup 4)) := by
  have _ := isSemisimpleRing_dihedralFour k
  refine not_gaugeEq_poly (isIdempotentLeftIntegral_kacEight k)
    (isIdempotentLeftIntegral_dihedralFourIntegral k) (table2Poly1 k) ?_ ?_
  · simpa [table2Poly1] using kacEight_table2_poly1_ne_zero k
  · simpa [table2Poly1] using dihedralFour_table2_poly1 k
theorem not_isGaugeEquivalent_dihedralFour_kacEight :
    ¬ IsGaugeEquivalent k (MonoidAlgebra k (DihedralGroup 4)) (KacEight k) :=
  fun hEq ↦ not_isGaugeEquivalent_kacEight_dihedralFour k hEq.symm
theorem not_isGaugeEquivalent_kacEight_quatEight :
    ¬ IsGaugeEquivalent k (KacEight k) (MonoidAlgebra k (QuaternionGroup 2)) := by
  have _ := isSemisimpleRing_quatEight k
  refine not_gaugeEq_poly (isIdempotentLeftIntegral_kacEight k)
    (isIdempotentLeftIntegral_quatEightIntegral k) (table2Poly1 k) ?_ ?_
  · simpa [table2Poly1] using kacEight_table2_poly1_ne_zero k
  · simpa [table2Poly1] using quatEight_table2_poly1 k
theorem not_isGaugeEquivalent_quatEight_kacEight :
    ¬ IsGaugeEquivalent k (MonoidAlgebra k (QuaternionGroup 2)) (KacEight k) :=
  fun hEq ↦ not_isGaugeEquivalent_kacEight_quatEight k hEq.symm
theorem not_isGaugeEquivalent_dihedralFour_quatEight :
    ¬ IsGaugeEquivalent k
      (MonoidAlgebra k (DihedralGroup 4)) (MonoidAlgebra k (QuaternionGroup 2)) := by
  have _ := isSemisimpleRing_dihedralFour k; have _ := isSemisimpleRing_quatEight k
  refine not_gaugeEq_poly (isIdempotentLeftIntegral_dihedralFourIntegral k)
    (isIdempotentLeftIntegral_quatEightIntegral k) (table2Poly2 k) ?_ ?_
  · rw [eval_table2Poly2]; exact dihedralFour_table2_poly2_ne_zero k
  · rw [eval_table2Poly2]; exact quatEight_table2_poly2 k
theorem not_isGaugeEquivalent_quatEight_dihedralFour :
    ¬ IsGaugeEquivalent k
      (MonoidAlgebra k (QuaternionGroup 2)) (MonoidAlgebra k (DihedralGroup 4)) :=
  fun hEq ↦ not_isGaugeEquivalent_dihedralFour_quatEight k hEq.symm

/-- Pairwise non-gauge-equivalence among $K_8$, $k D_4$, and $k Q_8$ when $(2 : k) ≠ 0$. -/
theorem semisimpleEight_pairwise_not_isGaugeEquivalent :
    ¬ IsGaugeEquivalent k (KacEight k) (MonoidAlgebra k (DihedralGroup 4)) ∧
    ¬ IsGaugeEquivalent k (MonoidAlgebra k (DihedralGroup 4)) (KacEight k) ∧
    ¬ IsGaugeEquivalent k (KacEight k) (MonoidAlgebra k (QuaternionGroup 2)) ∧
    ¬ IsGaugeEquivalent k (MonoidAlgebra k (QuaternionGroup 2)) (KacEight k) ∧
    ¬ IsGaugeEquivalent k
        (MonoidAlgebra k (DihedralGroup 4)) (MonoidAlgebra k (QuaternionGroup 2)) ∧
    ¬ IsGaugeEquivalent k
        (MonoidAlgebra k (QuaternionGroup 2)) (MonoidAlgebra k (DihedralGroup 4)) :=
  ⟨not_isGaugeEquivalent_kacEight_dihedralFour k, not_isGaugeEquivalent_dihedralFour_kacEight k,
   not_isGaugeEquivalent_kacEight_quatEight k, not_isGaugeEquivalent_quatEight_kacEight k,
   not_isGaugeEquivalent_dihedralFour_quatEight k, not_isGaugeEquivalent_quatEight_dihedralFour k⟩

private lemma quatEightIntegral_ne_one :
    quatEightIntegral k ≠ (1 : MonoidAlgebra k (QuaternionGroup 2)) := by
  rw [quatEightIntegral_def]
  exact monoidAlgebra_sum_coeff_ne_one (g := QuaternionGroup.xa 0) (inv_ne_zero (eight_ne_zero k))
    (by rw [QuaternionGroup.one_def]; rintro ⟨⟩)

/-- Over any field $k$ with $(2 : k) ≠ 0$ and $(3 : k) ≠ 0$, `quatEightIntegral k` has Hopf
order $4$. -/
theorem hopfOrder_quatEight [NeZero (3 : k)] :
    hopfOrder k (MonoidAlgebra k (QuaternionGroup 2)) (quatEightIntegral k) = 4 := by
  refine group8_hopfOrder_four (quatEight_sweedlerPower_zero k) (quatEight_sweedlerPower_one k)
    (quatEight_sweedlerPower_three k) (quatEight_sweedlerPower_four k)
    (quatEightIntegral_ne_one k) ?_
  rw [quatEight_sweedlerPower_two, ← sub_ne_zero, MonoidAlgebra.one_def]
  refine monoidAlgebra_combo_sub_one_ne_zero (div_ne_zero (NeZero.ne (3 : k)) (four_ne_zero k)) ?_
  rw [QuaternionGroup.one_def, ne_eq, QuaternionGroup.a.injEq]
  exact fun h ↦ absurd (congrArg ZMod.val h) (by decide)

theorem hopfOrder_quatEight_of_charZero (F : Type u) [Field F] [CharZero F] :
    hopfOrder F (MonoidAlgebra F (QuaternionGroup 2)) (quatEightIntegral F) = 4 := by
  have _ : NeZero (3 : F) := ⟨by norm_num⟩; exact hopfOrder_quatEight F

/-- When $(3 : k) = 0$ and $(2 : k) ≠ 0$, `quatEightIntegral k` has Hopf order $2$. -/
theorem hopfOrder_quatEight_of_three_eq_zero (h3 : (3 : k) = 0) :
    hopfOrder k (MonoidAlgebra k (QuaternionGroup 2)) (quatEightIntegral k) = 2 := by
  have h41 : (4 : k) = 1 := by rw [show (4 : k) = (3 : k) + 1 by norm_num, h3, zero_add]
  have hp2 : sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) ((2 : ℕ) : ℤ)
      (quatEightIntegral k) =
      sweedlerPower k (MonoidAlgebra k (QuaternionGroup 2)) 0 (quatEightIntegral k) := by
    rw [Nat.cast_ofNat, quatEight_sweedlerPower_two, quatEight_sweedlerPower_zero, h3, h41,
      inv_one, zero_div, one_smul, zero_smul, add_zero, MonoidAlgebra.one_def]
  refine (hopfOrder_eq_natCast_iff (m := 2)).mpr ⟨by omega, hp2, fun d hd1 hd2 ↦ ?_⟩
  obtain rfl : d = 1 := by omega
  rw [Nat.cast_one, quatEight_sweedlerPower_one, quatEight_sweedlerPower_zero]
  exact quatEightIntegral_ne_one k

/-- Sharp criterion on $k Q_8$: `hopfOrder = 4 ↔ (3 : k) ≠ 0` when $(2 : k) ≠ 0$. -/
theorem hopfOrder_quatEight_eq_four_iff :
    hopfOrder k (MonoidAlgebra k (QuaternionGroup 2)) (quatEightIntegral k) = 4 ↔
      (3 : k) ≠ 0 := by
  refine ⟨fun h h3 ↦ ?_, fun h3 ↦ @hopfOrder_quatEight k _ _ ⟨h3⟩⟩
  have h2 := (hopfOrder_quatEight_of_three_eq_zero k h3).symm.trans h; norm_num at h2

/-- Over any field $k$ with $(2 : k) ≠ 0$, `dihedralFourIntegral k` has Hopf order $4$. -/
theorem hopfOrder_dihedralFour :
    hopfOrder k (MonoidAlgebra k (DihedralGroup 4)) (dihedralFourIntegral k) = 4 := by
  refine group8_hopfOrder_four (dihedralFour_sweedlerPower_zero k)
    (dihedralFour_sweedlerPower_one k) (dihedralFour_sweedlerPower_three k)
    (dihedralFour_sweedlerPower_four k) ?_ ?_
  · rw [dihedralFourIntegral_def]
    exact monoidAlgebra_sum_coeff_ne_one (inv_ne_zero (eight_ne_zero k))
      (dihedralFour_one_ne_r 1 (by decide))
  · rw [dihedralFour_sweedlerPower_two, ← sub_ne_zero, MonoidAlgebra.one_def]
    exact monoidAlgebra_combo_sub_one_ne_zero (inv_ne_zero (four_ne_zero k))
      (dihedralFour_one_ne_r 2 (by decide))

/-- Over any field $k$ with $(2 : k) ≠ 0$, `KacEight.idempotentIntegral` has Hopf order $8$. -/
theorem hopfOrder_kacEight : hopfOrder k (KacEight k) KacEight.idempotentIntegral = 8 := by
  have hk1 : (KacEight.idempotentIntegral : KacEight k) ≠ 1 := fun h ↦
    inv_ne_zero (eight_ne_zero k) <| by
      simpa [KacEight.idempotentIntegral_def, smul_eq_mul] using
        congrArg (fun u : KacEight k ↦ u.e1.c1) h
  have hk2 : sweedlerPower k (KacEight k) 2 KacEight.idempotentIntegral ≠ 1 := by
    rw [kacEight_sweedlerPower_two]
    exact fun h ↦ inv_ne_zero (four_ne_zero k) <| by
      simpa [smul_eq_mul] using congrArg (fun u : KacEight k ↦ u.e0.cxy) h
  have hk4 : sweedlerPower k (KacEight k) 4 KacEight.idempotentIntegral ≠ 1 := fun h ↦
    kacEight_table2_poly1_ne_zero k (by rw [h, kacEight_sweedlerPower_zero, sub_self])
  refine (hopfOrder_eq_natCast_iff (m := 8)).mpr ⟨by omega, kacEight_sweedlerPower_eight k, ?_⟩
  intro d hd1 hd8; rw [kacEight_sweedlerPower_zero]
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Nat.cast_one, kacEight_sweedlerPower_one]; exact hk1
  · exact hk2
  · rw [Nat.cast_ofNat, kacEight_sweedlerPower_three, kacEight_sweedlerPower_one]; exact hk1
  · exact hk4
  · rw [Nat.cast_ofNat, kacEight_sweedlerPower_five, kacEight_sweedlerPower_one]; exact hk1
  · rw [Nat.cast_ofNat, kacEight_sweedlerPower_six]; exact hk2
  · rw [Nat.cast_ofNat, kacEight_sweedlerPower_seven, kacEight_sweedlerPower_one]; exact hk1

end GaugeInequivalenceAndHopfOrders

/-! ### 6. Concrete Instantiations over $\mathbb{Q}$, $\mathbb{F}_3$, and $\mathbb{F}_5$ -/

section ConcreteFieldWitnesses

local instance instSemisimpleEightNeZeroTwoZModThree : NeZero (2 : ZMod 3) := ⟨by decide⟩
local instance instSemisimpleEightFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instSemisimpleEightNeZeroTwoZModFive : NeZero (2 : ZMod 5) := ⟨by decide⟩
local instance instSemisimpleEightNeZeroThreeZModFive : NeZero (3 : ZMod 5) := ⟨by decide⟩

/-- Characteristic-zero witness over $\mathbb{Q}$ (`4, 4, 8`). -/
theorem semisimpleEight_rat_witness :
    IsSemisimpleRing (MonoidAlgebra ℚ (QuaternionGroup 2)) ∧
    IsSemisimpleRing (MonoidAlgebra ℚ (DihedralGroup 4)) ∧ IsSemisimpleRing (KacEight ℚ) ∧
    ¬ IsGaugeEquivalent ℚ (KacEight ℚ) (MonoidAlgebra ℚ (DihedralGroup 4)) ∧
    ¬ IsGaugeEquivalent ℚ (KacEight ℚ) (MonoidAlgebra ℚ (QuaternionGroup 2)) ∧
    ¬ IsGaugeEquivalent ℚ
        (MonoidAlgebra ℚ (DihedralGroup 4)) (MonoidAlgebra ℚ (QuaternionGroup 2)) ∧
    hopfOrder ℚ (MonoidAlgebra ℚ (QuaternionGroup 2)) (quatEightIntegral ℚ) = 4 ∧
    hopfOrder ℚ (MonoidAlgebra ℚ (DihedralGroup 4)) (dihedralFourIntegral ℚ) = 4 ∧
    hopfOrder ℚ (KacEight ℚ) KacEight.idempotentIntegral = 8 :=
  ⟨isSemisimpleRing_quatEight ℚ, isSemisimpleRing_dihedralFour ℚ, inferInstance,
   not_isGaugeEquivalent_kacEight_dihedralFour ℚ, not_isGaugeEquivalent_kacEight_quatEight ℚ,
   not_isGaugeEquivalent_dihedralFour_quatEight ℚ,
   hopfOrder_quatEight ℚ, hopfOrder_dihedralFour ℚ, hopfOrder_kacEight ℚ⟩

/-- Characteristic-$3$ counterexample on $\mathbb{F}_3 Q_8$: `hopfOrder = 2 ≠ 4`. -/
theorem hopfOrder_quatEight_zmodThree_counterexample :
    IsIdempotentLeftIntegral (ZMod 3)
      (MonoidAlgebra (ZMod 3) (QuaternionGroup 2)) (quatEightIntegral (ZMod 3)) ∧
    hopfOrder (ZMod 3)
      (MonoidAlgebra (ZMod 3) (QuaternionGroup 2)) (quatEightIntegral (ZMod 3)) = 2 ∧
    hopfOrder (ZMod 3)
      (MonoidAlgebra (ZMod 3) (QuaternionGroup 2)) (quatEightIntegral (ZMod 3)) ≠ 4 := by
  have hord := hopfOrder_quatEight_of_three_eq_zero (ZMod 3) (by decide)
  exact ⟨isIdempotentLeftIntegral_quatEightIntegral (ZMod 3), hord, by rw [hord]; norm_num⟩

/-- Positive-characteristic witness over $\mathbb{F}_3$ (`2, 4, 8`). -/
theorem semisimpleEight_zmodThree_witness :
    IsSemisimpleRing (MonoidAlgebra (ZMod 3) (QuaternionGroup 2)) ∧
    IsSemisimpleRing (MonoidAlgebra (ZMod 3) (DihedralGroup 4)) ∧
    IsSemisimpleRing (KacEight (ZMod 3)) ∧
    ¬ IsGaugeEquivalent (ZMod 3)
        (KacEight (ZMod 3)) (MonoidAlgebra (ZMod 3) (DihedralGroup 4)) ∧
    ¬ IsGaugeEquivalent (ZMod 3)
        (KacEight (ZMod 3)) (MonoidAlgebra (ZMod 3) (QuaternionGroup 2)) ∧
    ¬ IsGaugeEquivalent (ZMod 3)
        (MonoidAlgebra (ZMod 3) (DihedralGroup 4)) (MonoidAlgebra (ZMod 3) (QuaternionGroup 2)) ∧
    hopfOrder (ZMod 3)
      (MonoidAlgebra (ZMod 3) (QuaternionGroup 2)) (quatEightIntegral (ZMod 3)) = 2 ∧
    hopfOrder (ZMod 3)
      (MonoidAlgebra (ZMod 3) (DihedralGroup 4)) (dihedralFourIntegral (ZMod 3)) = 4 ∧
    hopfOrder (ZMod 3) (KacEight (ZMod 3)) KacEight.idempotentIntegral = 8 :=
  ⟨isSemisimpleRing_quatEight (ZMod 3), isSemisimpleRing_dihedralFour (ZMod 3), inferInstance,
   not_isGaugeEquivalent_kacEight_dihedralFour (ZMod 3),
   not_isGaugeEquivalent_kacEight_quatEight (ZMod 3),
   not_isGaugeEquivalent_dihedralFour_quatEight (ZMod 3),
   hopfOrder_quatEight_of_three_eq_zero (ZMod 3) (by decide),
   hopfOrder_dihedralFour (ZMod 3), hopfOrder_kacEight (ZMod 3)⟩

/-- Positive-characteristic witness over $\mathbb{F}_5$ (`4, 4, 8`). -/
theorem semisimpleEight_zmodFive_witness :
    ¬ IsGaugeEquivalent (ZMod 5)
        (KacEight (ZMod 5)) (MonoidAlgebra (ZMod 5) (DihedralGroup 4)) ∧
    ¬ IsGaugeEquivalent (ZMod 5)
        (MonoidAlgebra (ZMod 5) (DihedralGroup 4)) (MonoidAlgebra (ZMod 5) (QuaternionGroup 2)) ∧
    hopfOrder (ZMod 5)
      (MonoidAlgebra (ZMod 5) (QuaternionGroup 2)) (quatEightIntegral (ZMod 5)) = 4 ∧
    hopfOrder (ZMod 5)
      (MonoidAlgebra (ZMod 5) (DihedralGroup 4)) (dihedralFourIntegral (ZMod 5)) = 4 ∧
    hopfOrder (ZMod 5) (KacEight (ZMod 5)) KacEight.idempotentIntegral = 8 :=
  ⟨not_isGaugeEquivalent_kacEight_dihedralFour (ZMod 5),
   not_isGaugeEquivalent_dihedralFour_quatEight (ZMod 5),
   hopfOrder_quatEight (ZMod 5), hopfOrder_dihedralFour (ZMod 5), hopfOrder_kacEight (ZMod 5)⟩

end ConcreteFieldWitnesses

end Papers.arxiv_2201_10710
