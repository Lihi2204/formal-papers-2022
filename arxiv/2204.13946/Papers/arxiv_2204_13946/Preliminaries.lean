module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Ciobanu, Albert Garreta, "Group
   equations with abelian predicates", arXiv:2204.13946 (v1), https://arxiv.org/abs/2204.13946.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.Recognisable
public import PaperLib.GroupTheory.Equations.DirectProducts
public import PaperLib.GroupTheory.Equations.RingReduction
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic

public import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Preliminaries: Abelian-Primitive Elements, Exponent-Sums, and PE-Interpretability

Formalization of Section 2 (lines 194–549) of Laura Ciobanu and Albert
Garreta, *Group equations with abelian predicates* (`main__1_.tex`),
built strictly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Abelian-primitive elements (Definition 2.2, Example 2.3)**:
  `Papers.arxiv_2204_13946.IsAbelianPrimitive`, `Papers.arxiv_2204_13946.isAbelianPrimitive_def`,
  `Papers.arxiv_2204_13946.isAbelianPrimitive_iff`,
  `Papers.arxiv_2204_13946.isAbelianPrimitive_iff_exists_hom_int`,
  `Papers.arxiv_2204_13946.IsAbelianPrimitive.not_isOfFinOrder`,
  `Papers.arxiv_2204_13946.IsAbelianPrimitiveGen`,
  `Papers.arxiv_2204_13946.isAbelianPrimitiveGen_iff`,
  `Papers.arxiv_2204_13946.isAbelianPrimitiveGen_iff_exists_hom_int`,
  `Papers.arxiv_2204_13946.freeGroup_isAbelianPrimitive_of`,
  `Papers.arxiv_2204_13946.isAbelianPrimitive_raagGen`,
  `Papers.arxiv_2204_13946.raagGenerators`,
  `Papers.arxiv_2204_13946.isAbelianPrimitiveGen_raagGenerators`,
  `Papers.arxiv_2204_13946.pathGraphFour_commute_raagGen`.
- **Exponent-sum functions (Lemma 2.4, Remark 2.5, Lemma 2.6,
  Lemma 2.7)**:
  `Papers.arxiv_2204_13946.expSum`, `Papers.arxiv_2204_13946.IsMinExpPreimage`,
  `Papers.arxiv_2204_13946.exponentSum`,
  `Papers.arxiv_2204_13946.not_well_def_expSum_of_isAbelianPrimitive`,
  `Papers.arxiv_2204_13946.not_equivalences_of_isAbelianPrimitive`,
  `Papers.arxiv_2204_13946.not_isHom_exponentSum_of_isAbelianPrimitive`,
  `Papers.arxiv_2204_13946.expSum_eq_of_isAbelianPrimitiveGen`,
  `Papers.arxiv_2204_13946.IsAbelianPrimitive.mul_not_isOfFinOrder`,
  `Papers.arxiv_2204_13946.existsUnique_decomp_of_isAbelianPrimitiveGen`,
  `Papers.arxiv_2204_13946.exponentSumHom`, `Papers.arxiv_2204_13946.exponentSum_mul`.
- **Diophantine problems, constraints, and PE-interpretability**:
  `Papers.arxiv_2204_13946.isRecognisable_isRational`,
  `Papers.arxiv_2204_13946.not_isDecidableDPAb_prod_left`,
  `Papers.arxiv_2204_13946.not_isDecidableDPAb_prod_right`,
  `Papers.arxiv_2204_13946.isPEDefinableIn_centralizer_gen`,
  `Papers.arxiv_2204_13946.isPEDefinableIn_center`,
  `Papers.arxiv_2204_13946.equation_reduction_group_thm`,
  `Papers.arxiv_2204_13946.equation_reduction_ring_thm`, `Papers.arxiv_2204_13946.dp_red_group`,
  `Papers.arxiv_2204_13946.dp_red_ring`, `Papers.arxiv_2204_13946.not_isDecidableDP_of_pe_int`.

## Source correspondence

Anchored to `main__1_.tex` (Section 2, lines 194–549):

- Example 2.1: `Papers.arxiv_2204_13946.pathGraphFour_commute_raagGen`.
- Definition 2.2: `Papers.arxiv_2204_13946.IsAbelianPrimitive`,
  `Papers.arxiv_2204_13946.isAbelianPrimitive_iff_exists_hom_int`,
  `Papers.arxiv_2204_13946.IsAbelianPrimitive.not_isOfFinOrder`.
- Example 2.3: `Papers.arxiv_2204_13946.freeGroup_isAbelianPrimitive_of`,
  `Papers.arxiv_2204_13946.freeGroup_isAbelianPrimitiveGen_of`,
  `Papers.arxiv_2204_13946.isAbelianPrimitive_raagGen`,
  `Papers.arxiv_2204_13946.isAbelianPrimitiveGen_raagGenerators`.
- Lemma 2.4: `Papers.arxiv_2204_13946.not_well_def_expSum_of_isAbelianPrimitive` (disproof),
  `Papers.arxiv_2204_13946.expSum_eq_of_isAbelianPrimitiveGen` (repaired theorem).
- Remark 2.5: `Papers.arxiv_2204_13946.IsAbelianPrimitive.mul_not_isOfFinOrder`.
- Lemma 2.6: `Papers.arxiv_2204_13946.not_equivalences_of_isAbelianPrimitive` (disproof),
  `Papers.arxiv_2204_13946.existsUnique_decomp_of_isAbelianPrimitiveGen` (repaired theorem).
- Lemma 2.7: `Papers.arxiv_2204_13946.not_isHom_exponentSum_of_isAbelianPrimitive` (disproof),
  `Papers.arxiv_2204_13946.exponentSumHom`, `Papers.arxiv_2204_13946.exponentSum_mul` (repaired
  theorems).
- Definition 2.9: `Group.Generators.IsRecognisable`, `Group.Generators.IsRational`,
  `Papers.arxiv_2204_13946.isRecognisable_isRational`.
- Lemma 2.11: `Papers.arxiv_2204_13946.not_isDecidableDPAb_prod_left`,
  `Papers.arxiv_2204_13946.not_isDecidableDPAb_prod_right`.
- Definition 2.12, Example 2.13: `Set.IsPEDefinableIn`,
  `Papers.arxiv_2204_13946.isPEDefinableIn_centralizer_gen`,
  `Papers.arxiv_2204_13946.isPEDefinableIn_center`.
- Definition 2.14, Proposition 2.15, Lemma 2.16:
  `IsPEInterpretableGroup`, `IsPEInterpretableRing`,
  `Papers.arxiv_2204_13946.equation_reduction_group_thm`,
  `Papers.arxiv_2204_13946.equation_reduction_ring_thm`,
  `Papers.arxiv_2204_13946.dp_red_group`, `Papers.arxiv_2204_13946.dp_red_ring`,
  `Papers.arxiv_2204_13946.not_isDecidableDP_of_pe_int`.

## Formalization notes

- **Erratum (Section 2, Lemma 2.4, Lemma 2.6, Lemma 2.7,
  lines 247–318)**: As stated, Lemmas 2.4, 2.6, and 2.7 assume only that
  `s ∈ S` is abelian-primitive in `G` (`Papers.arxiv_2204_13946.IsAbelianPrimitive`), without
  requiring the remaining
  generators `S \ {s}` to project into the complementary factor `H` (`∀ i ≠ s, ab(P.val i) ∈ H`).
  This fails for `G = Multiplicative ℤ` with generating set `S = {ofAdd 1, ofAdd 2}` and
  `s = ofAdd 1` (witnessed by `not_well_def_expSum_of_isAbelianPrimitive`,
  `not_equivalences_of_isAbelianPrimitive`, `not_isHom_exponentSum_of_isAbelianPrimitive`). The
  repaired statements require `Papers.arxiv_2204_13946.IsAbelianPrimitiveGen P s`.
- Minor proof typo in Lemma 2.6 (line 295): `$c_g \in G'$` should read `$c_g \in G$`
  as in the lemma statement.
-/

public section

namespace Papers.arxiv_2204_13946

/-! ### 1. Right-Angled Artin Example and Abelian-Primitive Elements -/

/-- Example 2.1: in the RAAG on the `4`-vertex path graph, consecutive
generators commute (`[a, b] = [b, c] = [c, d] = 1`), while non-adjacent generators `0` and `2` do
not commute. -/
theorem pathGraphFour_commute_raagGen :
    Commute ((SimpleGraph.pathGraph 4).raagGen 0) ((SimpleGraph.pathGraph 4).raagGen 1) ∧
    Commute ((SimpleGraph.pathGraph 4).raagGen 1) ((SimpleGraph.pathGraph 4).raagGen 2) ∧
    Commute ((SimpleGraph.pathGraph 4).raagGen 2) ((SimpleGraph.pathGraph 4).raagGen 3) ∧
    ¬ Commute ((SimpleGraph.pathGraph 4).raagGen 0) ((SimpleGraph.pathGraph 4).raagGen 2) := by
  refine ⟨(SimpleGraph.pathGraph 4).commute_raagGen_of_adj
      (by rw [SimpleGraph.pathGraph_adj]; decide),
    (SimpleGraph.pathGraph 4).commute_raagGen_of_adj (by rw [SimpleGraph.pathGraph_adj]; decide),
    (SimpleGraph.pathGraph 4).commute_raagGen_of_adj (by rw [SimpleGraph.pathGraph_adj]; decide),
    ?_⟩
  intro hcomm
  let φ : (SimpleGraph.pathGraph 4).RightAngledArtinGroup →* FreeGroup (Fin 2) :=
    (SimpleGraph.pathGraph 4).raagLift
      (fun v ↦ if v = 0 then FreeGroup.of 0 else if v = 2 then FreeGroup.of 1 else 1)
      (fun {u v} hadj ↦ by
        rw [SimpleGraph.pathGraph_adj] at hadj
        fin_cases u <;> fin_cases v <;> simp_all [Commute.one_left, Commute.one_right])
  have hfg : Commute (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2)) := by
    simpa [φ] using hcomm.map φ
  have h01 : (0 : Fin 2) = 1 := FreeGroup.eq_of_commute_of_of hfg
  exact absurd h01 (by decide)

section AbelianPrimitive

variable {G : Type*} [Group G]

/-- An element `s : G` is *abelian-primitive* (Definition 2.2) if `Abelianization.of s`
generates an infinite cyclic direct factor `ℤ` in `Abelianization G`, i.e.
`Abelianization G` splits internally as `Subgroup.zpowers (Abelianization.of s) × H` with
`n ↦ (Abelianization.of s) ^ n` injective. -/
@[expose]
def IsAbelianPrimitive (s : G) : Prop :=
  ∃ H : Subgroup (Group.Abelianization G),
    IsCompl (Subgroup.zpowers (Group.Abelianization.of s)) H ∧
    Function.Injective (fun n : ℤ ↦ (Group.Abelianization.of s) ^ n)

/-- Definitional unfolding of `Papers.arxiv_2204_13946.IsAbelianPrimitive`. -/
theorem isAbelianPrimitive_def (s : G) :
    IsAbelianPrimitive s =
      (∃ H : Subgroup (Group.Abelianization G),
        IsCompl (Subgroup.zpowers (Group.Abelianization.of s)) H ∧
        Function.Injective (fun n : ℤ ↦ (Group.Abelianization.of s) ^ n)) := rfl

/-- Characterization of `Papers.arxiv_2204_13946.IsAbelianPrimitive`. -/
@[simp, grind =]
theorem isAbelianPrimitive_iff (s : G) :
    IsAbelianPrimitive s ↔
      ∃ H : Subgroup (Group.Abelianization G),
        IsCompl (Subgroup.zpowers (Group.Abelianization.of s)) H ∧
        Function.Injective (fun n : ℤ ↦ (Group.Abelianization.of s) ^ n) := Iff.rfl

private lemma abelianization_exists_unique_decomp {s : G} {H : Subgroup (Group.Abelianization G)}
    (hcompl : IsCompl (Subgroup.zpowers (Group.Abelianization.of s)) H)
    (hinj : Function.Injective (fun n : ℤ ↦ (Group.Abelianization.of s) ^ n))
    (x : Group.Abelianization G) :
    ∃! n : ℤ, ∃ h ∈ H, x = (Group.Abelianization.of s) ^ n * h := by
  have hsup : Subgroup.zpowers (Group.Abelianization.of s) ⊔ H = ⊤ := hcompl.sup_eq_top
  have hmem : x ∈ Subgroup.zpowers (Group.Abelianization.of s) ⊔ H := hsup ▸ Subgroup.mem_top x
  obtain ⟨k, hk, h, hh, hkh⟩ := Subgroup.mem_sup.mp hmem
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
  refine ⟨n, ⟨h, hh, hkh.symm⟩, ?_⟩
  rintro m ⟨h', hh', hx'⟩
  have hpow : (Group.Abelianization.of s) ^ (m - n) = h * h'⁻¹ := by
    rw [zpow_sub]
    have heq : (Group.Abelianization.of s) ^ m * h' = (Group.Abelianization.of s) ^ n * h :=
      hx'.symm.trans hkh.symm
    calc
      (Group.Abelianization.of s) ^ m * ((Group.Abelianization.of s) ^ n)⁻¹
        = (Group.Abelianization.of s) ^ m * (h' * h'⁻¹) * ((Group.Abelianization.of s) ^ n)⁻¹ := by
          simp
      _ = ((Group.Abelianization.of s) ^ m * h') * (h'⁻¹ * ((Group.Abelianization.of s) ^ n)⁻¹)
        := by
            simp only [mul_assoc]
      _ = ((Group.Abelianization.of s) ^ n * h) * (h'⁻¹ * ((Group.Abelianization.of s) ^ n)⁻¹) := by
        rw [heq]
      _ = (Group.Abelianization.of s) ^ n * ((Group.Abelianization.of s) ^ n)⁻¹ * (h * h'⁻¹) := by
            rw [mul_comm h'⁻¹ ((Group.Abelianization.of s) ^ n)⁻¹, mul_assoc,
              ← mul_assoc h ((Group.Abelianization.of s) ^ n)⁻¹ h'⁻¹,
              mul_comm h ((Group.Abelianization.of s) ^ n)⁻¹, mul_assoc, ← mul_assoc]
      _ = h * h'⁻¹ := by simp
  have hbot : (Group.Abelianization.of s) ^ (m - n) ∈
      Subgroup.zpowers (Group.Abelianization.of s) ⊓ H :=
    ⟨Subgroup.zpow_mem_zpowers _ _, hpow ▸ H.mul_mem hh (H.inv_mem hh')⟩
  rw [hcompl.inf_eq_bot, Subgroup.mem_bot] at hbot
  have hmn : m - n = 0 := hinj (by simpa using hbot)
  omega

/-- Equivalent homomorphism characterization of `Papers.arxiv_2204_13946.IsAbelianPrimitive`: `s :
G` is
abelian-primitive if and only if there exists a group homomorphism `φ : G →* Multiplicative ℤ`
sending `s` to `Multiplicative.ofAdd 1`. -/
theorem isAbelianPrimitive_iff_exists_hom_int (s : G) :
    IsAbelianPrimitive s ↔ ∃ φ : G →* Multiplicative ℤ, φ s = Multiplicative.ofAdd 1 := by
  classical
  constructor
  · rintro ⟨H, hcompl, hinj⟩
    choose n hn using fun x : Group.Abelianization G ↦
      (abelianization_exists_unique_decomp hcompl hinj x).exists
    let ψ : Group.Abelianization G →* Multiplicative ℤ :=
      { toFun := fun x ↦ Multiplicative.ofAdd (n x)
        map_one' := by
          have h1 : ∃ h ∈ H, (1 : Group.Abelianization G) =
            (Group.Abelianization.of s) ^ (0 : ℤ) * h :=
            ⟨1, H.one_mem, by simp⟩
          have hu : n 1 = 0 :=
            (abelianization_exists_unique_decomp hcompl hinj 1).unique (hn 1) h1
          simp [hu]
        map_mul' := fun x y ↦ by
          obtain ⟨hx, hhx, hxeq⟩ := hn x
          obtain ⟨hy, hhy, hyeq⟩ := hn y
          have hxy : ∃ h ∈ H, x * y = (Group.Abelianization.of s) ^ (n x + n y) * h := by
            refine ⟨hx * hy, H.mul_mem hhx hhy, ?_⟩
            conv_lhs => rw [hxeq, hyeq]
            rw [zpow_add]
            ac_rfl
          have hu :=
            (abelianization_exists_unique_decomp hcompl hinj (x * y)).unique (hn (x * y)) hxy
          rw [← ofAdd_add, hu] }
    refine ⟨ψ.comp Group.Abelianization.of, ?_⟩
    have hs : ∃ h ∈ H, Group.Abelianization.of s = (Group.Abelianization.of s) ^ (1 : ℤ) * h :=
      ⟨1, H.one_mem, by simp⟩
    have hu :=
      (abelianization_exists_unique_decomp hcompl hinj (Group.Abelianization.of s)).unique
        (hn (Group.Abelianization.of s)) hs
    change Multiplicative.ofAdd (n (Group.Abelianization.of s)) = Multiplicative.ofAdd 1
    rw [hu]
  · rintro ⟨φ, hφ⟩
    let φAb : Group.Abelianization G →* Multiplicative ℤ := Group.Abelianization.lift φ
    have hφAb : φAb (Group.Abelianization.of s) = Multiplicative.ofAdd 1 := by
      simp [φAb, hφ]
    refine ⟨φAb.ker, ?_, ?_⟩
    · rw [isCompl_iff]
      refine ⟨disjoint_iff.mpr (le_antisymm (fun x hx ↦ ?_) bot_le),
        codisjoint_iff.mpr (le_antisymm le_top (fun x _ ↦ ?_))⟩
      · obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx1
        change (Group.Abelianization.of s) ^ n ∈ φAb.ker at hx2
        rw [MonoidHom.mem_ker, map_zpow, hφAb, ← ofAdd_zsmul, zsmul_eq_mul, mul_one,
          ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff] at hx2
        subst hx2
        simp
      · let k : ℤ := Multiplicative.toAdd (φAb x)
        have hdecomp : x =
          (Group.Abelianization.of s) ^ k * ((Group.Abelianization.of s) ^ (-k) * x) := by
          simp [← mul_assoc]
        rw [hdecomp]
        refine Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers _ k))
          (Subgroup.mem_sup_right ?_)
        rw [MonoidHom.mem_ker, map_mul, map_zpow, hφAb]
        have hkx : φAb x = Multiplicative.ofAdd k := rfl
        have hadd : (-k • (1 : ℤ)) + k = 0 := by simp
        rw [hkx, ← ofAdd_zsmul, ← ofAdd_add, hadd, ofAdd_zero]
    · intro m n hmn
      have h := congrArg (Multiplicative.toAdd ∘ φAb) hmn
      simpa [hφAb] using h

/-- The abelianization image of an abelian-primitive element has infinite order (`orderOf = 0`). -/
theorem IsAbelianPrimitive.orderOf_abelianization_eq_zero {s : G} (hs : IsAbelianPrimitive s) :
    orderOf (Group.Abelianization.of s) = 0 := by
  obtain ⟨_, _, hinj⟩ := hs
  rw [orderOf_eq_zero_iff']
  intro n hn hpow
  have h0 : (Group.Abelianization.of s) ^ (n : ℤ) = (Group.Abelianization.of s) ^ (0 : ℤ) := by
    simpa [zpow_natCast] using hpow
  exact absurd (Int.natCast_eq_zero.mp (hinj h0)) hn.ne'

/-- Every abelian-primitive element has infinite order (`orderOf s = 0`). -/
theorem IsAbelianPrimitive.orderOf_eq_zero {s : G} (hs : IsAbelianPrimitive s) :
    orderOf s = 0 := by
  rw [orderOf_eq_zero_iff']
  intro n hn hpow
  have hab : (Group.Abelianization.of s) ^ n = 1 := by rw [← map_pow, hpow, map_one]
  exact absurd hab (orderOf_eq_zero_iff'.mp hs.orderOf_abelianization_eq_zero n hn)

/-- Note in Definition 2.2: every abelian-primitive element has infinite order in `G`. -/
theorem IsAbelianPrimitive.not_isOfFinOrder {s : G} (hs : IsAbelianPrimitive s) :
    ¬ IsOfFinOrder s := by
  rw [← orderOf_eq_zero_iff]
  exact hs.orderOf_eq_zero

/-- An abelian-primitive element is non-identity. -/
theorem IsAbelianPrimitive.ne_one {s : G} (hs : IsAbelianPrimitive s) : s ≠ 1 := by
  rintro rfl
  exact hs.not_isOfFinOrder IsOfFinOrder.one

/-- A group admitting an abelian-primitive element has infinite abelianization. -/
theorem IsAbelianPrimitive.infinite_abelianization {s : G} (hs : IsAbelianPrimitive s) :
    Infinite (Group.Abelianization G) :=
  Infinite.of_injective _ hs.choose_spec.2

/-- A group admitting an abelian-primitive element is infinite. -/
theorem IsAbelianPrimitive.infinite {s : G} (hs : IsAbelianPrimitive s) : Infinite G :=
  have := hs.infinite_abelianization
  Infinite.of_surjective Group.Abelianization.of QuotientGroup.mk_surjective

/-- Remark 2.5: if `s₁, s₂ ∈ G` are abelian-primitive elements whose cyclic
subgroups in `Abelianization G` intersect trivially (`Disjoint`), then `⟨ab(s₁), ab(s₂)⟩` is
torsion-free, and both `s₁ * s₂` and `Abelianization.of (s₁ * s₂)` have infinite order. -/
theorem IsAbelianPrimitive.mul_not_isOfFinOrder {s₁ s₂ : G}
    (hs₁ : IsAbelianPrimitive s₁) (hs₂ : IsAbelianPrimitive s₂)
    (hdisj : Disjoint (Subgroup.zpowers (Group.Abelianization.of s₁))
      (Subgroup.zpowers (Group.Abelianization.of s₂))) :
    ¬ IsOfFinOrder (s₁ * s₂) ∧ ¬ IsOfFinOrder (Group.Abelianization.of (s₁ * s₂)) ∧
      (∀ x ∈ Subgroup.zpowers (Group.Abelianization.of s₁) ⊔
          Subgroup.zpowers (Group.Abelianization.of s₂),
        x ≠ 1 → ¬ IsOfFinOrder x) := by
  have htf : ∀ x ∈ Subgroup.zpowers (Group.Abelianization.of s₁) ⊔
      Subgroup.zpowers (Group.Abelianization.of s₂), x ≠ 1 → ¬ IsOfFinOrder x := by
    intro x hx hx1 hfin
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := Subgroup.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk₁
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk₂
    rw [isOfFinOrder_iff_pow_eq_one] at hfin
    obtain ⟨n, hn, hpow⟩ := hfin
    have hpow' : (Group.Abelianization.of s₁) ^ (a * n) =
      (Group.Abelianization.of s₂) ^ (-(b * n)) := by
      rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at hpow
      rw [zpow_neg]
      exact eq_inv_of_mul_eq_one_left hpow
    have hmem : (Group.Abelianization.of s₁) ^ (a * n) ∈
        Subgroup.zpowers (Group.Abelianization.of s₁) ⊓
          Subgroup.zpowers (Group.Abelianization.of s₂) :=
      ⟨Subgroup.zpow_mem_zpowers _ _, hpow' ▸ Subgroup.zpow_mem_zpowers _ _⟩
    rw [hdisj.eq_bot, Subgroup.mem_bot] at hmem
    have ha0 : a = 0 := by
      have han : a * n = 0 := hs₁.choose_spec.2 (by simpa using hmem)
      exact (Int.mul_eq_zero.mp han).resolve_right (Int.natCast_ne_zero.mpr hn.ne')
    have hmem2 : (Group.Abelianization.of s₂) ^ (b * n) ∈
        Subgroup.zpowers (Group.Abelianization.of s₁) ⊓
          Subgroup.zpowers (Group.Abelianization.of s₂) := by
      rw [ha0, zero_mul, zpow_zero, eq_comm, zpow_neg, inv_eq_one] at hpow'
      exact ⟨hpow' ▸ Subgroup.one_mem _, Subgroup.zpow_mem_zpowers _ _⟩
    rw [hdisj.eq_bot, Subgroup.mem_bot] at hmem2
    have hb0 : b = 0 := by
      have hbn : b * n = 0 := hs₂.choose_spec.2 (by simpa using hmem2)
      exact (Int.mul_eq_zero.mp hbn).resolve_right (Int.natCast_ne_zero.mpr hn.ne')
    exact hx1 (by simp [ha0, hb0])
  have hab_ne : Group.Abelianization.of (s₁ * s₂) ≠ 1 := by
    intro h1
    rw [map_mul] at h1
    have heq : Group.Abelianization.of s₁ = (Group.Abelianization.of s₂)⁻¹ :=
      eq_inv_of_mul_eq_one_left h1
    have hmem : Group.Abelianization.of s₁ ∈
        Subgroup.zpowers (Group.Abelianization.of s₁) ⊓
          Subgroup.zpowers (Group.Abelianization.of s₂) :=
      ⟨Subgroup.mem_zpowers _, heq ▸ Subgroup.inv_mem _ (Subgroup.mem_zpowers _)⟩
    rw [hdisj.eq_bot, Subgroup.mem_bot] at hmem
    exact orderOf_eq_zero_iff'.mp hs₁.orderOf_abelianization_eq_zero 1 Nat.one_pos
      (by simpa using hmem)
  have hab : ¬ IsOfFinOrder (Group.Abelianization.of (s₁ * s₂)) := by
    refine htf _ ?_ hab_ne
    rw [map_mul]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  refine ⟨fun hfin ↦ hab ?_, hab, htf⟩
  rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
  obtain ⟨n, hn, hpow⟩ := hfin
  exact ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩

end AbelianPrimitive

/-! ### 2. Exponent-Sum Functions and Erratum Disproofs / Repaired Lemmas -/


/-- Repaired abelian-primitivity condition relative to a generating family
`P : Group.Generators G ι` and generator index `s : ι`: `Abelianization.of (P.val s)`
generates an infinite cyclic direct factor with complement `H` containing
`Abelianization.of (P.val i)` for all `i ≠ s`. -/
@[expose]
def IsAbelianPrimitiveGen {G ι : Type*} [Group G] (P : Group.Generators G ι) (s : ι) : Prop :=
  ∃ H : Subgroup (Group.Abelianization G),
    IsCompl (Subgroup.zpowers (Group.Abelianization.of (P.val s))) H ∧
    Function.Injective (fun n : ℤ ↦ (Group.Abelianization.of (P.val s)) ^ n) ∧
    ∀ i : ι, i ≠ s → Group.Abelianization.of (P.val i) ∈ H

/-- Definitional unfolding of `Papers.arxiv_2204_13946.IsAbelianPrimitiveGen`. -/
theorem isAbelianPrimitiveGen_def {G ι : Type*} [Group G] (P : Group.Generators G ι) (s : ι) :
    IsAbelianPrimitiveGen P s =
      (∃ H : Subgroup (Group.Abelianization G),
        IsCompl (Subgroup.zpowers (Group.Abelianization.of (P.val s))) H ∧
        Function.Injective (fun n : ℤ ↦ (Group.Abelianization.of (P.val s)) ^ n) ∧
        ∀ i : ι, i ≠ s → Group.Abelianization.of (P.val i) ∈ H) := rfl

/-- Characterization of `Papers.arxiv_2204_13946.IsAbelianPrimitiveGen`. -/
@[simp, grind =]
theorem isAbelianPrimitiveGen_iff {G ι : Type*} [Group G] (P : Group.Generators G ι) (s : ι) :
    IsAbelianPrimitiveGen P s ↔
      ∃ H : Subgroup (Group.Abelianization G),
        IsCompl (Subgroup.zpowers (Group.Abelianization.of (P.val s))) H ∧
        Function.Injective (fun n : ℤ ↦ (Group.Abelianization.of (P.val s)) ^ n) ∧
        ∀ i : ι, i ≠ s → Group.Abelianization.of (P.val i) ∈ H := Iff.rfl

/-- Every `IsAbelianPrimitiveGen` generator element is `IsAbelianPrimitive`. -/
theorem IsAbelianPrimitiveGen.isAbelianPrimitive {G ι : Type*} [Group G]
    {P : Group.Generators G ι} {s : ι} (h : IsAbelianPrimitiveGen P s) :
    IsAbelianPrimitive (P.val s) :=
  let ⟨H, hcompl, hinj, _⟩ := h
  ⟨H, hcompl, hinj⟩

/-- Homomorphism characterization of `Papers.arxiv_2204_13946.IsAbelianPrimitiveGen`: there exists
`φ : G →* Multiplicative ℤ` mapping `P.val s` to `Multiplicative.ofAdd 1` and every other
generator `P.val i` (`i ≠ s`) to `1`. -/
theorem isAbelianPrimitiveGen_iff_exists_hom_int {G ι : Type*} [Group G]
    (P : Group.Generators G ι) (s : ι) :
    IsAbelianPrimitiveGen P s ↔
      ∃ φ : G →* Multiplicative ℤ,
        φ (P.val s) = Multiplicative.ofAdd 1 ∧ ∀ i : ι, i ≠ s → φ (P.val i) = 1 := by
  classical
  constructor
  · rintro ⟨H, hcompl, hinj, hH⟩
    choose n hn using fun x : Group.Abelianization G ↦
      (abelianization_exists_unique_decomp hcompl hinj x).exists
    let ψ : Group.Abelianization G →* Multiplicative ℤ :=
      { toFun := fun x ↦ Multiplicative.ofAdd (n x)
        map_one' := by
          have h1 : ∃ h ∈ H, (1 : Group.Abelianization G) =
              (Group.Abelianization.of (P.val s)) ^ (0 : ℤ) * h :=
            ⟨1, H.one_mem, by simp⟩
          have hu := (abelianization_exists_unique_decomp hcompl hinj 1).unique
            (hn 1) h1
          simp [hu]
        map_mul' := fun x y ↦ by
          obtain ⟨hx, hhx, hxeq⟩ := hn x
          obtain ⟨hy, hhy, hyeq⟩ := hn y
          have hxy : ∃ h ∈ H, x * y = (Group.Abelianization.of (P.val s)) ^ (n x + n y) * h := by
            refine ⟨hx * hy, H.mul_mem hhx hhy, ?_⟩
            conv_lhs => rw [hxeq, hyeq]
            rw [zpow_add]
            ac_rfl
          have hu := (abelianization_exists_unique_decomp hcompl hinj (x * y)).unique
            (hn (x * y)) hxy
          rw [← ofAdd_add, hu] }
    refine ⟨ψ.comp Group.Abelianization.of, ?_, fun i hi ↦ ?_⟩
    · have hs : ∃ h ∈ H, Group.Abelianization.of (P.val s) =
          (Group.Abelianization.of (P.val s)) ^ (1 : ℤ) * h :=
        ⟨1, H.one_mem, by simp⟩
      have hu := (abelianization_exists_unique_decomp hcompl hinj
          (Group.Abelianization.of (P.val s))).unique (hn _) hs
      change Multiplicative.ofAdd (n (Group.Abelianization.of (P.val s))) = Multiplicative.ofAdd 1
      rw [hu]
    · have hi0 : ∃ h ∈ H, Group.Abelianization.of (P.val i) =
          (Group.Abelianization.of (P.val s)) ^ (0 : ℤ) * h :=
        ⟨Group.Abelianization.of (P.val i), hH i hi, by simp⟩
      have hu := (abelianization_exists_unique_decomp hcompl hinj
          (Group.Abelianization.of (P.val i))).unique (hn _) hi0
      change Multiplicative.ofAdd (n (Group.Abelianization.of (P.val i))) = 1
      rw [hu, ofAdd_zero]
  · rintro ⟨φ, hφs, hφi⟩
    let φAb : Group.Abelianization G →* Multiplicative ℤ := Group.Abelianization.lift φ
    have hφAb : φAb (Group.Abelianization.of (P.val s)) = Multiplicative.ofAdd 1 := by
      simp [φAb, hφs]
    refine ⟨φAb.ker, ?_, ?_, fun i hi ↦ ?_⟩
    · rw [isCompl_iff]
      refine ⟨disjoint_iff.mpr (le_antisymm (fun x hx ↦ ?_) bot_le),
        codisjoint_iff.mpr (le_antisymm le_top (fun x _ ↦ ?_))⟩
      · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx.1
        have hker : (Group.Abelianization.of (P.val s)) ^ n ∈ φAb.ker := hx.2
        rw [MonoidHom.mem_ker, map_zpow, hφAb, ← ofAdd_zsmul, zsmul_eq_mul, mul_one,
          ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff] at hker
        subst hker; simp
      · let k : ℤ := Multiplicative.toAdd (φAb x)
        have hdecomp : x = (Group.Abelianization.of (P.val s)) ^ k *
            ((Group.Abelianization.of (P.val s)) ^ (-k) * x) := by
          simp [← mul_assoc]
        rw [hdecomp]
        refine Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers _ k))
          (Subgroup.mem_sup_right ?_)
        rw [MonoidHom.mem_ker, map_mul, map_zpow, hφAb]
        have hkx : φAb x = Multiplicative.ofAdd k := rfl
        have hadd : (-k • (1 : ℤ)) + k = 0 := by simp
        rw [hkx, ← ofAdd_zsmul, ← ofAdd_add, hadd, ofAdd_zero]
    · intro m n hmn
      have h := congrArg (Multiplicative.toAdd ∘ φAb) hmn
      simpa [hφAb] using h
    · simp [φAb, hφi i hi]




/-- Free-group exponent sum `|w|_s` of generator `s : ι` in `w : FreeGroup ι`. -/
@[expose]
noncomputable def expSum {ι : Type*} (s : ι) (w : FreeGroup ι) : ℤ :=
  by classical exact FreeGroup.sum (FreeGroup.map (fun i ↦ if i = s then (1 : ℤ) else 0) w)

/-- Definitional unfolding of `expSum`. -/
theorem expSum_def {ι : Type*} (s : ι) (w : FreeGroup ι) :
    expSum s w =
      by classical exact FreeGroup.sum (FreeGroup.map (fun i ↦ if i = s then (1 : ℤ) else 0) w) :=
  rfl

@[simp, grind =]
theorem expSum_one {ι : Type*} (s : ι) : expSum s (1 : FreeGroup ι) = 0 := by
  classical simp [expSum_def]

@[simp, grind =]
theorem expSum_mul {ι : Type*} (s : ι) (u v : FreeGroup ι) :
    expSum s (u * v) = expSum s u + expSum s v := by
  classical simp [expSum_def]

@[simp, grind =]
theorem expSum_inv {ι : Type*} (s : ι) (u : FreeGroup ι) :
    expSum s u⁻¹ = -expSum s u := by
  classical simp [expSum_def]

@[simp, grind =]
theorem expSum_zpow {ι : Type*} (s : ι) (u : FreeGroup ι) (n : ℤ) :
    expSum s (u ^ n) = n * expSum s u := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, expSum_mul, ih]; ring
  | pred k ih => rw [zpow_sub_one, expSum_mul, expSum_inv, ih]; ring

@[simp, grind =]
theorem expSum_pow {ι : Type*} (s : ι) (u : FreeGroup ι) (n : ℕ) :
    expSum s (u ^ n) = n * expSum s u := by
  simpa [zpow_natCast] using expSum_zpow s u (n : ℤ)

@[simp, grind =]
theorem expSum_of_self {ι : Type*} (s : ι) : expSum s (FreeGroup.of s) = 1 := by
  classical simp [expSum_def]

theorem expSum_of_ne {ι : Type*} {s i : ι} (h : i ≠ s) :
    expSum s (FreeGroup.of i) = 0 := by
  classical simp [expSum_def, h]

theorem expSum_of {ι : Type*} [DecidableEq ι] (s i : ι) :
    expSum s (FreeGroup.of i) = if i = s then 1 else 0 := by
  by_cases h : i = s <;> simp [h, expSum_of_ne]

/-- Every free-group generator `FreeGroup.of a` is abelian-primitive (Example 2.3). -/
theorem freeGroup_isAbelianPrimitive_of {α : Type*} (a : α) :
    IsAbelianPrimitive (FreeGroup.of a) := by
  classical
  refine (isAbelianPrimitive_iff_exists_hom_int (FreeGroup.of a)).mpr
    ⟨FreeGroup.lift (fun x ↦ if x = a then Multiplicative.ofAdd 1 else 1), ?_⟩
  simp

/-- Standard free-group generators satisfy `IsAbelianPrimitiveGen` (Example 2.3). -/
theorem freeGroup_isAbelianPrimitiveGen_of {α : Type*} (a : α) :
    IsAbelianPrimitiveGen
      (Group.Generators.ofFreeGroupHom (MonoidHom.id (FreeGroup α)) Function.surjective_id) a := by
  classical
  refine (isAbelianPrimitiveGen_iff_exists_hom_int _ a).mpr
    ⟨FreeGroup.lift (fun x ↦ if x = a then Multiplicative.ofAdd 1 else 1), ?_, fun i hi ↦ ?_⟩
  · simp
  · simp [hi]



/-- Canonical generating family for `Γ.RightAngledArtinGroup` indexed by the vertices `V`. -/
@[expose]
noncomputable def raagGenerators {V : Type*} (Γ : SimpleGraph V) :
    Group.Generators Γ.RightAngledArtinGroup V where
  val := Γ.raagGen
  closure_eq_top := by
    have hgen : Γ.raagGen = TauCeti.ArtinGroup.gen Γ.rightAngledCoxeterMatrix :=
      funext Γ.raagGen_def
    rw [hgen]
    exact TauCeti.ArtinGroup.closure_range_gen Γ.rightAngledCoxeterMatrix

@[simp, grind =]
theorem raagGenerators_val {V : Type*} (Γ : SimpleGraph V) (v : V) :
    (raagGenerators Γ).val v = Γ.raagGen v := rfl

/-- Every standard RAAG generator `Γ.raagGen v` is abelian-primitive (Example 2.3). -/
theorem isAbelianPrimitive_raagGen {V : Type*} (Γ : SimpleGraph V) (v : V) :
    IsAbelianPrimitive (Γ.raagGen v) := by
  classical
  refine (isAbelianPrimitive_iff_exists_hom_int (Γ.raagGen v)).mpr
    ⟨Γ.raagLift (fun u ↦ if u = v then Multiplicative.ofAdd 1 else 1) (fun _ ↦ Commute.all _ _),
      ?_⟩
  simp

/-- Every standard vertex generator of `Γ.RightAngledArtinGroup` satisfies
`IsAbelianPrimitiveGen` (Example 2.3). -/
theorem isAbelianPrimitiveGen_raagGenerators {V : Type*} (Γ : SimpleGraph V) (v : V) :
    IsAbelianPrimitiveGen (raagGenerators Γ) v := by
  classical
  refine (isAbelianPrimitiveGen_iff_exists_hom_int _ v).mpr
    ⟨Γ.raagLift (fun u ↦ if u = v then Multiplicative.ofAdd 1 else 1) (fun _ ↦ Commute.all _ _),
      ?_, fun i hi ↦ ?_⟩
  · simp
  · simp [hi]



section ExponentSum

/-- A free-group word `w : FreeGroup ι` is a minimal-absolute-value `s`-exponent preimage of
`g : G` along `P : Group.Generators G ι` if `P.lift w = g` and `|w|_s` has minimal absolute value
among all preimages `w' ∈ P.lift ⁻¹' {g}`. -/
@[expose]
def IsMinExpPreimage {G ι : Type*} [Group G] (P : Group.Generators G ι) (s : ι) (g : G)
    (w : FreeGroup ι) : Prop :=
  P.lift w = g ∧
    ∀ w' : FreeGroup ι, P.lift w' = g →
      (expSum s w).natAbs ≤ (expSum s w').natAbs

/-- Definitional unfolding of `Papers.arxiv_2204_13946.IsMinExpPreimage`. -/
theorem isMinExpPreimage_def {G ι : Type*} [Group G] (P : Group.Generators G ι) (s : ι) (g : G)
    (w : FreeGroup ι) :
    IsMinExpPreimage P s g w =
      (P.lift w = g ∧ ∀ w' : FreeGroup ι, P.lift w' = g →
        (expSum s w).natAbs ≤ (expSum s w').natAbs) := rfl

/-- Characterization of `Papers.arxiv_2204_13946.IsMinExpPreimage`. -/
@[simp, grind =]
theorem isMinExpPreimage_iff {G ι : Type*} [Group G] (P : Group.Generators G ι) (s : ι) (g : G)
    (w : FreeGroup ι) :
    IsMinExpPreimage P s g w ↔
      P.lift w = g ∧ ∀ w' : FreeGroup ι, P.lift w' = g →
        (expSum s w).natAbs ≤ (expSum s w').natAbs := Iff.rfl

/-- Every element `g : G` admits a minimal-absolute-value `s`-exponent preimage in `FreeGroup ι`.
-/
theorem exists_isMinExpPreimage {G ι : Type*} [Group G] (P : Group.Generators G ι) (s : ι)
    (g : G) : ∃ w : FreeGroup ι, IsMinExpPreimage P s g w := by
  let S : Set ℕ := {k : ℕ | ∃ w : FreeGroup ι, P.lift w = g ∧ (expSum s w).natAbs = k}
  have hne : S.Nonempty := by
    obtain ⟨w, hw⟩ := P.lift_surjective g
    exact ⟨_, w, hw, rfl⟩
  obtain ⟨w₀, hw₀_lift, hw₀_min⟩ := Nat.sInf_mem hne
  refine ⟨w₀, hw₀_lift, fun w' hw' ↦ ?_⟩
  rw [hw₀_min]
  exact Nat.sInf_le ⟨w', hw', rfl⟩

/-- The exponent-sum `|g|_s` of generator `s : ι` in `g : G` relative to `P : Group.Generators G ι`,
defined as `expSum s w_g` for a preimage `w_g` minimizing `(expSum s w).natAbs`.
-/
@[expose]
noncomputable def exponentSum {G ι : Type*} [Group G] (P : Group.Generators G ι) (s : ι)
    (g : G) : ℤ :=
  expSum s (Classical.choose (exists_isMinExpPreimage P s g))

/-- Definitional unfolding of `Papers.arxiv_2204_13946.exponentSum`. -/
theorem exponentSum_def {G ι : Type*} [Group G] (P : Group.Generators G ι) (s : ι) (g : G) :
    exponentSum P s g = expSum s (Classical.choose (exists_isMinExpPreimage P s g)) :=
  rfl

private def intTwoGen : Group.Generators (Multiplicative ℤ) (Fin 2) where
  val := ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 2]
  closure_eq_top := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd x) := by
      simp [← ofAdd_zsmul]
    rw [hx]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range.mpr ⟨0, rfl⟩)) _

private lemma intTwoGen_isAbelianPrimitive_zero :
    IsAbelianPrimitive (intTwoGen.val 0) :=
  (isAbelianPrimitive_iff_exists_hom_int _).mpr ⟨MonoidHom.id (Multiplicative ℤ), rfl⟩

private lemma intTwoGen_lift_eq (w : FreeGroup (Fin 2)) :
    Multiplicative.toAdd (intTwoGen.lift w) =
      expSum 0 w + 2 * expSum 1 w := by
  induction w with
  | one => simp
  | of i => fin_cases i <;> simp [intTwoGen, expSum_of_ne]
  | inv_of i => fin_cases i <;> simp [intTwoGen, expSum_of_ne]
  | mul u v ihu ihv => simp [map_mul, ihu, ihv]; ring

/-- **Erratum disproof (Lemma 2.4)**: in `G = Multiplicative ℤ` generated by
`{ofAdd 1, ofAdd 2}`, `ofAdd 1` is abelian-primitive, yet `g = ofAdd 1` has two distinct
minimal-absolute-value preimages `w₁ ≠ w₂` with `expSum 0 w₁ = 1 ≠ -1 =
expSum 0 w₂`. -/
theorem not_well_def_expSum_of_isAbelianPrimitive :
    ∃ (G ι : Type) (_ : Group G) (P : Group.Generators G ι) (s : ι) (g : G)
      (w₁ w₂ : FreeGroup ι),
      IsAbelianPrimitive (P.val s) ∧
      w₁ ≠ w₂ ∧
      IsMinExpPreimage P s g w₁ ∧
      IsMinExpPreimage P s g w₂ ∧
      expSum s w₁ ≠ expSum s w₂ := by
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  let w₁ : FreeGroup (Fin 2) := FreeGroup.of 0
  let w₂ : FreeGroup (Fin 2) := FreeGroup.of 1 * (FreeGroup.of 0)⁻¹
  have hw_min : ∀ w : FreeGroup (Fin 2), intTwoGen.lift w = g →
      1 ≤ (expSum 0 w).natAbs := by
    intro w hw
    have h := congrArg Multiplicative.toAdd hw
    rw [intTwoGen_lift_eq] at h
    change expSum 0 w + 2 * expSum 1 w = 1 at h
    omega
  refine ⟨Multiplicative ℤ, Fin 2, inferInstance, intTwoGen, 0, g, w₁, w₂,
    intTwoGen_isAbelianPrimitive_zero, ?_, ?_, ?_, ?_⟩
  · intro h
    have hsum := congrArg (expSum 0) h
    simp [w₁, w₂, expSum_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hsum
  · refine ⟨by simp [w₁, intTwoGen, g], fun w hw ↦ ?_⟩
    simpa [w₁] using hw_min w hw
  · refine ⟨?_, fun w hw ↦ ?_⟩
    · simp only [w₂, map_mul, map_inv]
      change intTwoGen.val 1 * (intTwoGen.val 0)⁻¹ = g
      change Multiplicative.ofAdd (2 : ℤ) * (Multiplicative.ofAdd (1 : ℤ))⁻¹ = g
      rw [← ofAdd_neg, ← ofAdd_add]
      rfl
    · simpa [w₂, expSum_of_ne (by decide : (1 : Fin 2) ≠ 0)] using hw_min w hw
  · simp [w₁, w₂, expSum_of_ne (by decide : (1 : Fin 2) ≠ 0)]

/-- **Erratum disproof (Lemma 2.6)**: in `G = Multiplicative ℤ` with generating
family `intTwoGen`, `P.val 0 = ofAdd 1` is abelian-primitive with `H = ⊥`, yet for
`g = ofAdd 2`, the unique decomposition `g = (ofAdd 1)^2 * 1` has `t_g = 2`, whereas
`exponentSum P 0 g = 0`. -/
theorem not_equivalences_of_isAbelianPrimitive :
    ∃ (G ι : Type) (_ : Group G) (P : Group.Generators G ι) (s : ι)
      (H : Subgroup (Group.Abelianization G)) (g : G),
      IsCompl (Subgroup.zpowers (Group.Abelianization.of (P.val s))) H ∧
      Function.Injective (fun n : ℤ ↦ (Group.Abelianization.of (P.val s)) ^ n) ∧
      (∀ t : ℤ, ∀ c : G,
        g = P.val s ^ t * c → Group.Abelianization.of c ∈ H → t ≠ exponentSum P s g) := by
  let g : Multiplicative ℤ := Multiplicative.ofAdd 2
  have hzero : exponentSum intTwoGen 0 g = 0 := by
    have hspec := Classical.choose_spec (exists_isMinExpPreimage intTwoGen 0 g)
    have hle := hspec.2 (FreeGroup.of 1) (by simp [intTwoGen, g])
    rw [expSum_of_ne (by decide : (1 : Fin 2) ≠ 0), Int.natAbs_zero] at hle
    exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp hle)
  have hcompl : IsCompl (Subgroup.zpowers (Group.Abelianization.of (intTwoGen.val 0)))
      (⊥ : Subgroup (Group.Abelianization (Multiplicative ℤ))) := by
    have htop : Subgroup.zpowers (Group.Abelianization.of (intTwoGen.val 0)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      refine Subgroup.mem_zpowers_iff.mpr ⟨Multiplicative.toAdd y, ?_⟩
      rw [← map_zpow]
      refine congrArg Group.Abelianization.of ?_
      change (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd y) = y
      simp [← ofAdd_zsmul]
    rw [htop]
    exact isCompl_top_bot
  have hinj : Function.Injective
      (fun n : ℤ ↦ (Group.Abelianization.of (intTwoGen.val 0)) ^ n) := by
    intro m n hmn
    have h := congrArg (Multiplicative.toAdd ∘ Group.Abelianization.lift (MonoidHom.id _)) hmn
    simpa [intTwoGen] using h
  refine ⟨Multiplicative ℤ, Fin 2, inferInstance, intTwoGen, 0, ⊥, g, hcompl, hinj,
    fun t c htc hcH ↦ ?_⟩
  rw [Subgroup.mem_bot] at hcH
  have hc1 : c = 1 := by
    have h := congrArg (Group.Abelianization.lift (MonoidHom.id (Multiplicative ℤ))) hcH
    simpa using h
  subst hc1
  rw [mul_one] at htc
  have h2 : t = 2 := by
    have h := congrArg Multiplicative.toAdd htc
    simpa [intTwoGen, g] using h.symm
  omega

/-- **Erratum disproof (Lemma 2.7)**: in `G = Multiplicative ℤ` with generating
family `intTwoGen`, `P.val 0` is abelian-primitive, yet `exponentSum P 0` is not a homomorphism:
`exponentSum P 0 (g₁ * g₁) = 0 ≠ exponentSum P 0 g₁ + exponentSum P 0 g₁`. -/
theorem not_isHom_exponentSum_of_isAbelianPrimitive :
    ∃ (G ι : Type) (_ : Group G) (P : Group.Generators G ι) (s : ι) (g₁ g₂ : G),
      IsAbelianPrimitive (P.val s) ∧
      exponentSum P s (g₁ * g₂) ≠ exponentSum P s g₁ + exponentSum P s g₂ := by
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
  have h1 : (exponentSum intTwoGen 0 g₁).natAbs = 1 := by
    have hspec := Classical.choose_spec (exists_isMinExpPreimage intTwoGen 0 g₁)
    have hle1 : (expSum 0
        (Classical.choose (exists_isMinExpPreimage intTwoGen 0 g₁))).natAbs ≤ 1 := by
      simpa using hspec.2 (FreeGroup.of 0) (by simp [intTwoGen, g₁])
    have h := congrArg Multiplicative.toAdd hspec.1
    rw [intTwoGen_lift_eq] at h
    change expSum 0 _ + 2 * expSum 1 _ = 1 at h
    rw [exponentSum_def]
    omega
  have h2 : exponentSum intTwoGen 0 (g₁ * g₁) = 0 := by
    have hspec := Classical.choose_spec (exists_isMinExpPreimage intTwoGen 0 (g₁ * g₁))
    have hle := hspec.2 (FreeGroup.of 1) (by simp [intTwoGen, g₁, ← ofAdd_add])
    rw [expSum_of_ne (by decide : (1 : Fin 2) ≠ 0), Int.natAbs_zero] at hle
    exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp hle)
  refine ⟨Multiplicative ℤ, Fin 2, inferInstance, intTwoGen, 0, g₁, g₁,
    intTwoGen_isAbelianPrimitive_zero, ?_⟩
  intro heq
  rw [h2] at heq
  have h0 : exponentSum intTwoGen 0 g₁ = 0 := by omega
  rw [h0, Int.natAbs_zero] at h1
  omega

private lemma hom_int_eq_expSum {G ι : Type*} [Group G] {P : Group.Generators G ι} {s : ι}
    {φ : G →* Multiplicative ℤ} (hφs : φ (P.val s) = Multiplicative.ofAdd 1)
    (hφi : ∀ i : ι, i ≠ s → φ (P.val i) = 1) (w : FreeGroup ι) :
    φ (P.lift w) = Multiplicative.ofAdd (expSum s w) := by
  classical
  let ψ : FreeGroup ι →* Multiplicative ℤ :=
    { toFun := fun u ↦ Multiplicative.ofAdd (expSum s u)
      map_one' := by simp
      map_mul' := fun u v ↦ by simp [← ofAdd_add] }
  change (φ.comp P.lift) w = ψ w
  congr 1
  apply FreeGroup.ext_hom
  intro i
  by_cases hi : i = s
  · subst hi; simp [ψ, hφs]
  · simp [ψ, hφi i hi, expSum_of_ne hi]

/-- **Repaired Lemma 2.4**: under `IsAbelianPrimitiveGen P s`, any two
preimages `w₁, w₂ ∈ P.lift ⁻¹' {g}` have equal `s`-exponent sum `expSum s w₁ =
expSum s w₂` (so in particular minimal-absolute-value preimages have equal
exponent-sums). -/
theorem expSum_eq_of_isAbelianPrimitiveGen {G ι : Type*} [Group G] {P : Group.Generators G ι}
    {s : ι} (hs : IsAbelianPrimitiveGen P s) {g : G} {w₁ w₂ : FreeGroup ι}
    (hw₁ : P.lift w₁ = g) (hw₂ : P.lift w₂ = g) :
    expSum s w₁ = expSum s w₂ := by
  obtain ⟨φ, hφs, hφi⟩ := (isAbelianPrimitiveGen_iff_exists_hom_int P s).mp hs
  have h1 := hom_int_eq_expSum hφs hφi w₁
  have h2 := hom_int_eq_expSum hφs hφi w₂
  rw [hw₁] at h1
  rw [hw₂] at h2
  exact Multiplicative.ofAdd.injective (h1.symm.trans h2)

/-- Under `IsAbelianPrimitiveGen P s`, `exponentSum P s g` equals `expSum s w` for every
preimage `w` with `P.lift w = g`. -/
theorem exponentSum_eq_expSum_of_lift_eq {G ι : Type*} [Group G] {P : Group.Generators G ι}
    {s : ι} (hs : IsAbelianPrimitiveGen P s) {g : G} {w : FreeGroup ι} (hw : P.lift w = g) :
    exponentSum P s g = expSum s w :=
  expSum_eq_of_isAbelianPrimitiveGen hs
    (Classical.choose_spec (exists_isMinExpPreimage P s g)).1 hw

/-- **Repaired Lemma 2.6**: if `H ≤ Abelianization G` complements
`Subgroup.zpowers (Abelianization.of (P.val s))`, `n ↦ (Abelianization.of (P.val s)) ^ n` is
injective, and `Abelianization.of (P.val i) ∈ H` for all `i ≠ s`, then every `g : G` has a
unique decomposition `g = (P.val s) ^ t_g * c_g` with `Abelianization.of c_g ∈ H`, and
`t_g = exponentSum P s g`. -/
theorem existsUnique_decomp_of_isAbelianPrimitiveGen {G ι : Type*} [Group G]
    (P : Group.Generators G ι) (s : ι) (H : Subgroup (Group.Abelianization G))
    (hcompl : IsCompl (Subgroup.zpowers (Group.Abelianization.of (P.val s))) H)
    (hinj : Function.Injective (fun n : ℤ ↦ (Group.Abelianization.of (P.val s)) ^ n))
    (hH : ∀ i : ι, i ≠ s → Group.Abelianization.of (P.val i) ∈ H) (g : G) :
    ∃! p : ℤ × G, g = P.val s ^ p.1 * p.2 ∧ Group.Abelianization.of p.2 ∈ H ∧
      p.1 = exponentSum P s g := by
  have hs : IsAbelianPrimitiveGen P s := ⟨H, hcompl, hinj, hH⟩
  let t : ℤ := exponentSum P s g
  let c : G := P.val s ^ (-t) * g
  have htc : g = P.val s ^ t * c := by simp [c, ← mul_assoc]
  have hcH : Group.Abelianization.of c ∈ H := by
    obtain ⟨w, hw⟩ := P.lift_surjective g
    have htw : t = expSum s w := exponentSum_eq_expSum_of_lift_eq hs hw
    have hw_ab : ∀ u : FreeGroup ι, ∃ h ∈ H, Group.Abelianization.of (P.lift u) =
        (Group.Abelianization.of (P.val s)) ^ (expSum s u) * h := by
      intro u
      induction u with
      | one => exact ⟨1, H.one_mem, by simp⟩
      | of i =>
        by_cases hi : i = s
        · subst hi; exact ⟨1, H.one_mem, by simp⟩
        · exact ⟨Group.Abelianization.of (P.val i), hH i hi,
            by simp [expSum_of_ne hi]⟩
      | inv_of i =>
        by_cases hi : i = s
        · subst hi; exact ⟨1, H.one_mem, by simp⟩
        · exact ⟨(Group.Abelianization.of (P.val i))⁻¹, H.inv_mem (hH i hi),
            by simp [expSum_of_ne hi]⟩
      | mul u v ihu ihv =>
        obtain ⟨hu, hhu, hqu⟩ := ihu
        obtain ⟨hv, hhv, hqv⟩ := ihv
        refine ⟨hu * hv, H.mul_mem hhu hhv, ?_⟩
        rw [map_mul, map_mul, hqu, hqv, expSum_mul, zpow_add]
        ac_rfl
    obtain ⟨h, hhH, hq⟩ := hw_ab w
    rw [hw, ← htw] at hq
    have hceq : Group.Abelianization.of c = h := by
      simp only [c, map_mul, map_zpow, hq, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero,
        one_mul]
    exact hceq ▸ hhH
  refine ⟨(t, c), ⟨htc, hcH, rfl⟩, ?_⟩
  rintro ⟨t', c'⟩ ⟨htc', hc'H, rfl⟩
  have heq : P.val s ^ t * c' = P.val s ^ t * c := htc'.symm.trans htc
  have hcc' : c' = c := mul_left_cancel heq
  subst hcc'
  rfl

/-- **Repaired Lemma 2.7**: when `IsAbelianPrimitiveGen P s` holds,
`g ↦ Multiplicative.ofAdd (exponentSum P s g)` is a group homomorphism `G →* Multiplicative ℤ`. -/
@[expose]
noncomputable def exponentSumHom {G ι : Type*} [Group G] {P : Group.Generators G ι} {s : ι}
    (hs : IsAbelianPrimitiveGen P s) : G →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (exponentSum P s g)
  map_one' := by
    have h1 := exponentSum_eq_expSum_of_lift_eq hs (w := 1) (map_one P.lift)
    simp [h1]
  map_mul' g h := by
    obtain ⟨wg, hwg⟩ := P.lift_surjective g
    obtain ⟨wh, hwh⟩ := P.lift_surjective h
    have h1 := exponentSum_eq_expSum_of_lift_eq hs hwg
    have h2 := exponentSum_eq_expSum_of_lift_eq hs hwh
    have h3 := exponentSum_eq_expSum_of_lift_eq hs (w := wg * wh) (g := g * h)
      (by simp [map_mul, hwg, hwh])
    rw [h1, h2, h3, expSum_mul, ← ofAdd_add]

/-- **Repaired Lemma 2.7 (additive form)**: when `IsAbelianPrimitiveGen P s`
holds, `|g * h|_s = |g|_s + |h|_s` for all `g, h : G`. -/
theorem exponentSum_mul {G ι : Type*} [Group G] {P : Group.Generators G ι} {s : ι}
    (hs : IsAbelianPrimitiveGen P s) (g h : G) :
    exponentSum P s (g * h) = exponentSum P s g + exponentSum P s h := by
  have hm := congrArg Multiplicative.toAdd ((exponentSumHom hs).map_mul g h)
  simpa [exponentSumHom] using hm

/-! ### 3. Recognisability, Direct Products, PE-Definability, and Equation Reduction -/

/-- Definition 2.9: every recognisable subset of a group is rational. -/
theorem isRecognisable_isRational {G ι : Type*} [Group G] {P : Group.Generators G ι} {L : Set G}
    (h : P.IsRecognisable L) : P.IsRational L :=
  h.isRational

/-- Lemma 2.11 (left factor): if `DP(G₁, ab)` is undecidable
relative to a finite generating family `P₁`, then `DP(G₁ × G₂, ab)` is undecidable relative to any
finite generating family `P` of `G₁ × G₂`. -/
theorem not_isDecidableDPAb_prod_left {G₁ G₂ ι₁ ι₂ ι : Type*} [Group G₁] [Group G₂]
    [Finite ι₁] [Primcodable ι₁] [Finite ι₂] [Primcodable ι₂] [Finite ι] [Primcodable ι]
    (P₁ : Group.Generators G₁ ι₁) (P₂ : Group.Generators G₂ ι₂)
    (P : Group.Generators (G₁ × G₂) ι) (h : ¬ IsDecidableDPAb P₁) : ¬ IsDecidableDPAb P :=
  not_isDecidableDPAb_of_prod_left_finite P₁ P₂ P h

/-- Lemma 2.11 (right factor): if `DP(G₂, ab)` is undecidable
relative to a finite generating family `P₂`, then `DP(G₁ × G₂, ab)` is undecidable relative to any
finite generating family `P` of `G₁ × G₂`. -/
theorem not_isDecidableDPAb_prod_right {G₁ G₂ ι₁ ι₂ ι : Type*} [Group G₁] [Group G₂]
    [Finite ι₁] [Primcodable ι₁] [Finite ι₂] [Primcodable ι₂] [Finite ι] [Primcodable ι]
    (P₁ : Group.Generators G₁ ι₁) (P₂ : Group.Generators G₂ ι₂)
    (P : Group.Generators (G₁ × G₂) ι) (h : ¬ IsDecidableDPAb P₂) : ¬ IsDecidableDPAb P :=
  not_isDecidableDPAb_of_prod_right_finite P₁ P₂ P h

/-- Syntactic equation reduction (Lemma 2.16, group case): given a
PE-interpretation `(D, φ)` of `(H, R_H)` in `(G, P_G, R_G)`, any `m`-variable PE-formula over
`(P_H, R_H)` compiles to a PE-formula over `(P_G, R_G)` with equivalent solutions. -/
theorem equation_reduction_group_thm {H G ι_H ι_G : Type*} [Group H] [Group G] [Primcodable ι_H]
    [Primcodable ι_G] (P_H : Group.Generators H ι_H) (R_H : List (RelSpec H))
    (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (n : ℕ) (D : Set (Fin n → G)) (φ : D → H) (hsurj : Function.Surjective φ)
    (hD : Set.IsPEDefinableIn P_G R_G n D)
    (hmul : Set.IsPEDefinableIn P_G R_G (3 * n) (interpTuplePred D φ fun v ↦ v 0 * v 1 = v 2))
    (heq : Set.IsPEDefinableIn P_G R_G (2 * n) (interpTuplePred D φ fun v ↦ v 0 = v 1))
    (hrels : ∀ r ∈ R_H, Set.IsPEDefinableIn P_G R_G (r.1 * n) (interpTuplePred D φ r.2))
    (m : ℕ) (Φ : GroupEqFormula ι_H) :
    ∃ Ψ : GroupEqFormula ι_G, ∀ a : Fin (m * n) → G,
      (∃ hD_m : ∀ i : Fin m, (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) ∈ D,
        ∃ σ_H : ℕ → H,
          (∀ i : Fin m, σ_H i.1 = φ ⟨fun j : Fin n ↦ a (finProdFinEquiv (i, j)), hD_m i⟩) ∧
          Φ.Satisfies P_H R_H σ_H) ↔
      ∃ σ_G : ℕ → G, (∀ p : Fin (m * n), σ_G p.1 = a p) ∧ Ψ.Satisfies P_G R_G σ_G :=
  equation_reduction_group P_H R_H P_G R_G n D φ hsurj hD hmul heq hrels m Φ

/-- Syntactic equation reduction (Lemma 2.16, ring case): given a
PE-interpretation `(D, φ)` of a ring `(R_ring, R_rel)` in `(G, P_G, R_G)`, any `m`-variable ring
PE-formula compiles to a group PE-formula over `(P_G, R_G)` with equivalent solutions. -/
theorem equation_reduction_ring_thm (R_ring : Type*) {G ι_G : Type*} [Ring R_ring] [Group G]
    [Primcodable ι_G] (R_rel : List (RelSpec R_ring)) (P_G : Group.Generators G ι_G)
    (R_G : List (RelSpec G)) (n : ℕ) (D : Set (Fin n → G)) (φ : D → R_ring)
    (hsurj : Function.Surjective φ) (hD : Set.IsPEDefinableIn P_G R_G n D)
    (hadd : Set.IsPEDefinableIn P_G R_G (3 * n) (interpTuplePred D φ fun v ↦ v 0 + v 1 = v 2))
    (hmul : Set.IsPEDefinableIn P_G R_G (3 * n) (interpTuplePred D φ fun v ↦ v 0 * v 1 = v 2))
    (heq : Set.IsPEDefinableIn P_G R_G (2 * n) (interpTuplePred D φ fun v ↦ v 0 = v 1))
    (hrels : ∀ r ∈ R_rel, Set.IsPEDefinableIn P_G R_G (r.1 * n) (interpTuplePred D φ r.2))
    (m : ℕ) (Φ : RingEqFormula) :
    ∃ Ψ : GroupEqFormula ι_G, ∀ a : Fin (m * n) → G,
      (∃ hD_m : ∀ i : Fin m, (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) ∈ D,
        ∃ σ_R : ℕ → R_ring,
          (∀ i : Fin m, σ_R i.1 = φ ⟨fun j : Fin n ↦ a (finProdFinEquiv (i, j)), hD_m i⟩) ∧
          Φ.Satisfies R_rel σ_R) ↔
      ∃ σ_G : ℕ → G, (∀ p : Fin (m * n), σ_G p.1 = a p) ∧ Ψ.Satisfies P_G R_G σ_G :=
  equation_reduction_ring R_ring R_rel P_G R_G n D φ hsurj hD hadd hmul heq hrels m Φ

/-- Proposition 2.15 (group case): decidability transfer along
a group PE-interpretation. -/
theorem dp_red_group {H G ι_H ι_G : Type*} [Group H] [Group G]
    [Finite ι_H] [Primcodable ι_H] [Primcodable ι_G]
    (P_H : Group.Generators H ι_H) (R_H : List (RelSpec H))
    (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (h : IsPEInterpretableGroup R_H P_G R_G) (hG : IsDecidableDP P_G R_G) :
    IsDecidableDP P_H R_H :=
  isDecidableDP_of_isPEInterpretableGroup P_H R_H P_G R_G h hG

/-- Proposition 2.15 (ring case): decidability transfer along a
ring PE-interpretation. -/
theorem dp_red_ring (R_ring : Type*) {G ι_G : Type*} [Ring R_ring] [Group G] [Primcodable ι_G]
    (R_rel : List (RelSpec R_ring)) (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (h : IsPEInterpretableRing R_ring R_rel P_G R_G) (hG : IsDecidableDP P_G R_G) :
    IsDecidableRingDP R_ring R_rel :=
  isDecidableRingDP_of_isPEInterpretableRing R_ring R_rel P_G R_G h hG

/-- Undecidability via PE-interpretation of `ℤ` (Proposition 2.15). -/
theorem not_isDecidableDP_of_pe_int {G ι_G : Type*} [Group G] [Primcodable ι_G]
    (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (h : IsPEInterpretableRing ℤ [] P_G R_G) : ¬ IsDecidableDP P_G R_G :=
  not_isDecidableDP_of_isPEInterpretableRing_int P_G R_G h

end ExponentSum


section PEDefinabilityExamples

/-- Example 2.13 (centraliser): the centraliser `{h : G | h * g = g * h}` is
PE-definable in `(P, R)`. -/
theorem isPEDefinableIn_centralizer_gen {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (g : G) :
    Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 * g = g * a 0} :=
  Set.isPEDefinableIn_centralizer P R g

/-- Example 2.13 (centre of a finitely generated group): for a finite generating
family `P : Group.Generators G ι`, the centre `{x : G | ∀ h : G, x * h = h * x}` is PE-definable
in `(P, R)` via `[x, P.val i] = 1` for all `i : ι`. -/
theorem isPEDefinableIn_center {G ι : Type*} [Group G] [Finite ι]
    (P : Group.Generators G ι) (R : List (RelSpec G)) :
    Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | ∀ h : G, a 0 * h = h * a 0} := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let eqs : List (GroupEqWord ι) := Finset.univ.toList.map fun i ↦
    FreeGroup.of (.inr 0) * FreeGroup.of (.inl i) *
      (FreeGroup.of (.inr 0))⁻¹ * (FreeGroup.of (.inl i))⁻¹
  refine ⟨[⟨eqs, []⟩], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  constructor
  · intro hZ
    refine ⟨fun _ ↦ a 0, fun i ↦ by fin_cases i; rfl, fun w hw ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr,
      GroupEqWord.eval_of_inl]
    rw [hZ (P.val i), mul_assoc (P.val i), mul_inv_cancel, mul_one, mul_inv_cancel]
  · rintro ⟨σ, hσ, heqs⟩ h
    have h0 : σ 0 = a 0 := hσ 0
    have hgen : ∀ i : ι, a 0 * P.val i = P.val i * a 0 := fun i ↦ by
      have hw := heqs _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩)
      simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr,
        GroupEqWord.eval_of_inl, h0] at hw
      exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using hw)
    have hmem : h ∈ Subgroup.closure (Set.range P.val) := P.closure_eq_top ▸ Subgroup.mem_top h
    induction hmem using Subgroup.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hgen i
    | one => simp
    | mul x y _ _ ihx ihy => rw [← mul_assoc, ihx, mul_assoc, ihy, ← mul_assoc]
    | inv x _ ihx =>
      calc
        a 0 * x⁻¹ = x⁻¹ * (x * a 0) * x⁻¹ := by simp
        _ = x⁻¹ * (a 0 * x) * x⁻¹ := by rw [ihx]
        _ = x⁻¹ * a 0 := by simp [mul_assoc]

end PEDefinabilityExamples

end Papers.arxiv_2204_13946

end
