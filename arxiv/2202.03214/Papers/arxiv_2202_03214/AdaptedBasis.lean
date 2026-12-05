module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Zinbiel algebras", arXiv:2202.03214,
   https://arxiv.org/abs/2202.03214, DOI: https://doi.org/10.1080/00927872.2022.2134409.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2202_03214.Basic

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Adapted Bases for $p$-Filiform Zinbiel Algebras

Adapted-basis construction for finite-dimensional $p$-filiform Zinbiel algebras over an arbitrary
field $F$ (`main.tex`:176–190 of Ceballos–Towers, `arXiv:2202.03214`), proving both Lemma
 (`lemmafiliform`) and the strengthened form
`IsPFiliform.exists_basis_prec_eq_succ` covering all indices up to $n - 1$ under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2202_03214.submodule_union_avoidance`
- `Papers.arxiv_2202_03214.IsPFiliform.lowerSeries_eq_bot`,
  `Papers.arxiv_2202_03214.IsPFiliform.lowerSeries_eq_span_sup_succ`,
  `Papers.arxiv_2202_03214.IsPFiliform.exists_mem_lowerSeries_diff`
- `Papers.arxiv_2202_03214.hypStep`, `hypStep_ne_top`, `mem_hypStep_iff_of_gen`,
  `hypStep_eq_of_add_three_le`
- `Papers.arxiv_2202_03214.iterLeft`, `iterLeft_zero`, `iterLeft_succ`
- `Papers.arxiv_2202_03214.IsPFiliform.exists_basis_prec_eq_succ`, `lemmafiliform`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 4, Lemma  (L176–190).
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### 1. Subspace avoidance over arbitrary fields -/

section SubspaceAvoidance

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

/-- Over any field `F`, the union of two proper submodules of `A` cannot cover `A`. -/
theorem submodule_union_avoidance {U V : Submodule F A} (hU : U ≠ ⊤) (hV : V ≠ ⊤) :
    ∃ x : A, x ∉ U ∧ x ∉ V := by
  have ⟨u, hu⟩ : ∃ u : A, u ∉ U := by
    by_contra h; push Not at h; exact hU (eq_top_iff.mpr fun x _ ↦ h x)
  have ⟨v, hv⟩ : ∃ v : A, v ∉ V := by
    by_contra h; push Not at h; exact hV (eq_top_iff.mpr fun x _ ↦ h x)
  by_cases huv : u ∉ V
  · exact ⟨u, hu, huv⟩
  · push Not at huv
    by_cases hvu : v ∉ U
    · exact ⟨v, hvu, hv⟩
    · push Not at hvu
      refine ⟨u + v, ?_, ?_⟩
      · intro hsum
        exact hu (by simpa using U.sub_mem hsum hvu)
      · intro hsum
        exact hv (by simpa using V.sub_mem hsum huv)

private theorem submodule_union_three_avoidance (hchar : (2 : F) ≠ 0)
    {U V W : Submodule F A} (hU : U ≠ ⊤) (hV : V ≠ ⊤) (hW : W ≠ ⊤) :
    ∃ x : A, x ∉ U ∧ x ∉ V ∧ x ∉ W := by
  obtain ⟨x, hxU, hxV⟩ := submodule_union_avoidance hU hV
  by_cases hxW : x ∉ W
  · exact ⟨x, hxU, hxV, hxW⟩
  push Not at hxW
  have ⟨y, hyW⟩ : ∃ y : A, y ∉ W := by
    by_contra h; push Not at h; exact hW (eq_top_iff.mpr fun z _ ↦ h z)
  have h1W : x + y ∉ W := fun h ↦ hyW (by simpa using W.sub_mem h hxW)
  have h2W : x - y ∉ W := fun h ↦ hyW (by simpa using W.sub_mem hxW h)
  by_cases h1 : x + y ∉ U ∧ x + y ∉ V
  · exact ⟨x + y, h1.1, h1.2, h1W⟩
  by_cases h2 : x - y ∉ U ∧ x - y ∉ V
  · exact ⟨x - y, h2.1, h2.2, h2W⟩
  have h1' : x + y ∈ U ∨ x + y ∈ V := by tauto
  have h2' : x - y ∈ U ∨ x - y ∈ V := by tauto
  have htwo_x : ∀ S : Submodule F A, x ∉ S → ¬ (x + y ∈ S ∧ x - y ∈ S) := by
    intro S hxS ⟨ha, hb⟩
    have h2x : (2 : F) • x ∈ S := by
      have h := S.add_mem ha hb
      rwa [show (x + y) + (x - y) = x + x by abel, ← two_smul F x] at h
    exact hxS ((Submodule.smul_mem_iff S hchar).mp h2x)
  rcases h1' with h1U | h1V
  · have h2V : x - y ∈ V := h2'.resolve_left fun h2U ↦ htwo_x U hxU ⟨h1U, h2U⟩
    have hyU : y ∉ U := fun hy ↦ hxU (by simpa using U.sub_mem h1U hy)
    have hyV : y ∉ V := fun hy ↦ hxV (by simpa using V.add_mem h2V hy)
    exact ⟨y, hyU, hyV, hyW⟩
  · have h2U : x - y ∈ U := h2'.resolve_right fun h2V ↦ htwo_x V hxV ⟨h1V, h2V⟩
    have hyV : y ∉ V := fun hy ↦ hxV (by simpa using V.sub_mem h1V hy)
    have hyU : y ∉ U := fun hy ↦ hxU (by simpa using U.add_mem h2U hy)
    exact ⟨y, hyU, hyV, hyW⟩

end SubspaceAvoidance

/-! ### 2. Adapted basis of a $p$-filiform Zinbiel algebra -/

section PFiliformBasis

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] [Module.Finite F A]

omit [Module.Finite F A] in
private theorem mem_lowerSeries_one (Z : ZinbielAlgebra F A) (x : A) :
    x ∈ lowerSeries Z 1 := by
  rw [lowerSeries_one]; exact Submodule.mem_top

omit [Module.Finite F A] in
/-- Left multiplication by any element maps `lowerSeries Z k` into `lowerSeries Z (k + 1)`. -/
theorem prec_left_mem_lowerSeries_succ {Z : ZinbielAlgebra F A} {k : ℕ} (hk : 1 ≤ k)
    (x : A) {y : A} (hy : y ∈ lowerSeries Z k) :
    Z.prec x y ∈ lowerSeries Z (k + 1) := by
  have h := prec_mem_lowerSeries (Z := Z) (i := 1) (j := k) le_rfl hk
    (mem_lowerSeries_one Z x) hy
  rwa [Nat.add_comm 1 k] at h

omit [Module.Finite F A] in
/-- Right multiplication by any element maps `lowerSeries Z k` into `lowerSeries Z (k + 1)`. -/
theorem prec_right_mem_lowerSeries_succ {Z : ZinbielAlgebra F A} {k : ℕ} (hk : 1 ≤ k)
    {x : A} (hx : x ∈ lowerSeries Z k) (y : A) :
    Z.prec x y ∈ lowerSeries Z (k + 1) :=
  prec_mem_lowerSeries (Z := Z) (i := k) (j := 1) hk le_rfl hx (mem_lowerSeries_one Z y)

/-- In a `p`-filiform Zinbiel algebra of dimension `n`, `lowerSeries Z (n - p + 1) = ⊥`. -/
theorem IsPFiliform.lowerSeries_eq_bot {Z : ZinbielAlgebra F A} {p : ℕ}
    (hZ : IsPFiliform Z p) :
    lowerSeries Z (Module.finrank F A - p + 1) = ⊥ := by
  obtain ⟨_, hpn, hdim⟩ := isPFiliform_iff.mp hZ
  rcases hpn with hlt | ⟨hn0, _⟩
  · have h0 := hdim (Module.finrank F A - p + 1) (by omega) le_rfl
    rw [Nat.sub_self] at h0
    exact Submodule.finrank_eq_zero.mp h0
  · refine Submodule.finrank_eq_zero.mp ?_
    have hle := Submodule.finrank_le (lowerSeries Z (Module.finrank F A - p + 1))
    omega

/-- In a `p`-filiform Zinbiel algebra, any element of `lowerSeries Z k \ lowerSeries Z (k + 1)`
generates `lowerSeries Z k` over `lowerSeries Z (k + 1)`. -/
theorem IsPFiliform.lowerSeries_eq_span_sup_succ {Z : ZinbielAlgebra F A} {p : ℕ}
    (hZ : IsPFiliform Z p) {k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ Module.finrank F A - p)
    {w : A} (hw : w ∈ lowerSeries Z k) (hwnot : w ∉ lowerSeries Z (k + 1)) :
    Submodule.span F {w} ⊔ lowerSeries Z (k + 1) = lowerSeries Z k := by
  obtain ⟨_, hpn, hdim⟩ := isPFiliform_iff.mp hZ
  have hlt_pn : p < Module.finrank F A := hpn.resolve_right fun h ↦ by omega
  have hdk : Module.finrank F (lowerSeries Z k) = Module.finrank F A - p + 1 - k :=
    hdim k hk2 (by omega)
  have hdk1 : Module.finrank F (lowerSeries Z (k + 1)) = Module.finrank F A - p + 1 - (k + 1) :=
    hdim (k + 1) (by omega) (by omega)
  have hle : Submodule.span F {w} ⊔ lowerSeries Z (k + 1) ≤ lowerSeries Z k :=
    sup_le (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hw)
      (lowerSeries_antitone Z (by omega))
  have hstrict : lowerSeries Z (k + 1) < Submodule.span F {w} ⊔ lowerSeries Z (k + 1) := by
    refine lt_of_le_of_ne le_sup_right fun heq ↦ hwnot ?_
    rw [heq]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self w)
  have hlt_dim := Submodule.finrank_lt_finrank_of_lt hstrict
  have hle_dim := Submodule.finrank_mono hle
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- Existence of an element in `lowerSeries Z k \ lowerSeries Z (k + 1)` for `1 ≤ k ≤ n - p`. -/
theorem IsPFiliform.exists_mem_lowerSeries_diff {Z : ZinbielAlgebra F A} {p : ℕ}
    (hZ : IsPFiliform Z p) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ Module.finrank F A - p)
    (hn : 0 < Module.finrank F A) :
    ∃ w : A, w ∈ lowerSeries Z k ∧ w ∉ lowerSeries Z (k + 1) := by
  obtain ⟨_, hpn, hdim⟩ := isPFiliform_iff.mp hZ
  have hlt_pn : p < Module.finrank F A := hpn.resolve_right fun h ↦ by omega
  have hlt_dim : Module.finrank F (lowerSeries Z (k + 1)) < Module.finrank F (lowerSeries Z k) := by
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · rw [lowerSeries_one, finrank_top, hdim 2 le_rfl (by omega)]
      omega
    · rw [hdim (k + 1) (by omega) (by omega), hdim k (by omega) (by omega)]
      omega
  have hnot_le : ¬ (lowerSeries Z k ≤ lowerSeries Z (k + 1)) :=
    fun hle ↦ (not_le_of_gt hlt_dim) (Submodule.finrank_mono hle)
  exact IsConcreteLE.not_le_iff_exists.mp hnot_le

private def hypOne (Z : ZinbielAlgebra F A) : Submodule F A where
  carrier := {x : A | ∀ y : A, Z.prec x y ∈ lowerSeries Z 3}
  add_mem' {a b} ha hb y := by
    rw [map_add, LinearMap.add_apply]; exact (lowerSeries Z 3).add_mem (ha y) (hb y)
  zero_mem' y := by rw [map_zero, LinearMap.zero_apply]; exact (lowerSeries Z 3).zero_mem
  smul_mem' r {a} ha y := by
    rw [map_smul, LinearMap.smul_apply]; exact (lowerSeries Z 3).smul_mem r (ha y)

omit [Module.Finite F A] in
/-- Submodule of elements `x : A` whose left multiplication maps `lowerSeries Z k` into
`lowerSeries Z (k + 2)`. -/
def hypStep (Z : ZinbielAlgebra F A) (k : ℕ) : Submodule F A where
  carrier := {x : A | ∀ y ∈ lowerSeries Z k, Z.prec x y ∈ lowerSeries Z (k + 2)}
  add_mem' {a b} ha hb y hy := by
    rw [map_add, LinearMap.add_apply]; exact (lowerSeries Z (k + 2)).add_mem (ha y hy) (hb y hy)
  zero_mem' y _ := by rw [map_zero, LinearMap.zero_apply]; exact (lowerSeries Z (k + 2)).zero_mem
  smul_mem' r {a} ha y hy := by
    rw [map_smul, LinearMap.smul_apply]; exact (lowerSeries Z (k + 2)).smul_mem r (ha y hy)

omit [Module.Finite F A] in
@[simp] theorem mem_hypStep_iff {Z : ZinbielAlgebra F A} {k : ℕ} {x : A} :
    x ∈ hypStep Z k ↔ ∀ y ∈ lowerSeries Z k, Z.prec x y ∈ lowerSeries Z (k + 2) := Iff.rfl

private theorem hypOne_ne_top {Z : ZinbielAlgebra F A} {p : ℕ} (hZ : IsPFiliform Z p)
    (hm : 2 ≤ Module.finrank F A - p) :
    hypOne Z ≠ ⊤ := by
  intro htop
  have hle : lowerSeries Z 2 ≤ lowerSeries Z 3 := by
    rw [lowerSeries_two, mulSubmodule_le_iff]
    intro x _ y _
    have hx : x ∈ hypOne Z := htop ▸ Submodule.mem_top
    exact hx y
  obtain ⟨w, hw2, hw3⟩ := hZ.exists_mem_lowerSeries_diff (k := 2) (by omega) hm (by omega)
  exact hw3 (hle hw2)

/-- For `1 ≤ k` and `k + 1 ≤ n - p`, `hypStep Z k` is a proper submodule of `A`. -/
theorem hypStep_ne_top {Z : ZinbielAlgebra F A} {p : ℕ} (hZ : IsPFiliform Z p)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k + 1 ≤ Module.finrank F A - p) :
    hypStep Z k ≠ ⊤ := by
  intro htop
  have hle : lowerSeries Z (k + 1) ≤ lowerSeries Z (k + 2) := by
    rw [lowerSeries_succ Z hk1, mulSubmodule_le_iff]
    intro x _ y hy
    have hx : x ∈ hypStep Z k := htop ▸ Submodule.mem_top
    exact hx y hy
  obtain ⟨w, hwk1, hwk2⟩ :=
    hZ.exists_mem_lowerSeries_diff (k := k + 1) (by omega) hkm (by omega)
  exact hwk2 (hle hwk1)

/-- Membership in `hypStep Z k` tested on a single generator of
`lowerSeries Z k / lowerSeries Z (k + 1)`. -/
theorem mem_hypStep_iff_of_gen {Z : ZinbielAlgebra F A} {p : ℕ} (hZ : IsPFiliform Z p)
    {k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ Module.finrank F A - p)
    {ek : A} (hek : ek ∈ lowerSeries Z k) (hek_not : ek ∉ lowerSeries Z (k + 1)) (x : A) :
    x ∈ hypStep Z k ↔ Z.prec x ek ∈ lowerSeries Z (k + 2) := by
  refine ⟨fun hx ↦ hx ek hek, fun hx y hy ↦ ?_⟩
  have hdecomp := hZ.lowerSeries_eq_span_sup_succ hk2 hkm hek hek_not
  rw [← hdecomp] at hy
  rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  rw [map_add, map_smul]
  have hxv : Z.prec x v ∈ lowerSeries Z (k + 2) :=
    prec_left_mem_lowerSeries_succ (by omega) x hv
  exact (lowerSeries Z (k + 2)).add_mem ((lowerSeries Z (k + 2)).smul_mem c hx) hxv

private theorem finrank_quot_hypStep_eq_one {Z : ZinbielAlgebra F A} {p : ℕ}
    (hZ : IsPFiliform Z p) {k : ℕ} (hk2 : 2 ≤ k) (hkm : k + 1 ≤ Module.finrank F A - p) :
    Module.finrank F (A ⧸ hypStep Z k) = 1 := by
  obtain ⟨ek, hek, hek_not⟩ :=
    hZ.exists_mem_lowerSeries_diff (k := k) (by omega) (by omega) (by omega)
  let φ : A →ₗ[F] A ⧸ lowerSeries Z (k + 2) :=
    (lowerSeries Z (k + 2)).mkQ.comp (Z.prec.flip ek)
  have hker : LinearMap.ker φ = hypStep Z k := by
    ext x
    change (lowerSeries Z (k + 2)).mkQ (Z.prec x ek) = 0 ↔ x ∈ hypStep Z k
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (mem_hypStep_iff_of_gen hZ hk2 (by omega) hek hek_not x).symm
  have hrange_le : LinearMap.range φ ≤
      (lowerSeries Z (k + 1)).map (lowerSeries Z (k + 2)).mkQ := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_map_of_mem (prec_left_mem_lowerSeries_succ (by omega) x hek)
  have hmap_dim :
      Module.finrank F ((lowerSeries Z (k + 1)).map (lowerSeries Z (k + 2)).mkQ) ≤ 1 := by
    obtain ⟨_, hpn, hdim⟩ := isPFiliform_iff.mp hZ
    have hlt_pn : p < Module.finrank F A := hpn.resolve_right fun h ↦ by omega
    have hd1 := hdim (k + 1) (by omega) (by omega)
    have hd2 := hdim (k + 2) (by omega) (by omega)
    let f : ↥(lowerSeries Z (k + 1)) →ₗ[F] A ⧸ lowerSeries Z (k + 2) :=
      (lowerSeries Z (k + 2)).mkQ.comp (lowerSeries Z (k + 1)).subtype
    have hrf : LinearMap.range f = (lowerSeries Z (k + 1)).map (lowerSeries Z (k + 2)).mkQ := by
      ext q; simp [f]
    have hkf : Module.finrank F (LinearMap.ker f) = Module.finrank F (lowerSeries Z (k + 2)) := by
      have hle21 : lowerSeries Z (k + 2) ≤ lowerSeries Z (k + 1) :=
        lowerSeries_antitone Z (by omega)
      have hker_eq : LinearMap.ker f = (lowerSeries Z (k + 2)).comap
          (lowerSeries Z (k + 1)).subtype := by
        ext x; simp [f]
      rw [hker_eq]
      exact (Submodule.comapSubtypeEquivOfLe hle21).finrank_eq
    have hrk := f.finrank_range_add_finrank_ker
    rw [hrf, hkf, hd1, hd2] at hrk
    omega
  have hr_le : Module.finrank F (LinearMap.range φ) ≤ 1 :=
    (Submodule.finrank_mono hrange_le).trans hmap_dim
  have hr_pos : 0 < Module.finrank F (LinearMap.range φ) := by
    by_contra h0
    have hker_top : LinearMap.ker φ = ⊤ := by
      have hrk := φ.finrank_range_add_finrank_ker
      exact Submodule.eq_top_of_finrank_eq (by omega)
    exact hypStep_ne_top hZ (by omega) hkm (hker ▸ hker_top)
  have hquot_eq := (φ.quotKerEquivRange).finrank_eq
  rw [hker] at hquot_eq
  omega

omit [Module.Finite F A] in
private theorem eq_of_le_of_finrank_quot_eq_one {U V : Submodule F A}
    (hU : Module.finrank F (A ⧸ U) = 1) (hle : U ≤ V) (hV : V ≠ ⊤) :
    U = V := by
  by_contra hne
  have hlt : U < V := lt_of_le_of_ne hle hne
  obtain ⟨v, hvV, hvU⟩ := IsConcreteLE.exists_of_lt hlt
  have htop := sup_span_singleton_eq_top_of_finrank_quot_eq_one hU hvU
  have hleV : U ⊔ Submodule.span F {v} ≤ V :=
    sup_le hle (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hvV)
  exact hV (top_unique (htop ▸ hleV))

/-- If `2 ≤ k` and `k + 3 ≤ n - p`, then `hypStep Z (k + 1) = hypStep Z k`. -/
theorem hypStep_eq_of_add_three_le {Z : ZinbielAlgebra F A} {p : ℕ}
    (hZ : IsPFiliform Z p) :
    ∀ k : ℕ, 2 ≤ k → k + 3 ≤ Module.finrank F A - p → hypStep Z (k + 1) = hypStep Z k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk2 hk3m
    by_contra hjump
    have hq_k : Module.finrank F (A ⧸ hypStep Z k) = 1 :=
      finrank_quot_hypStep_eq_one hZ hk2 (by omega)
    have hq_k1 : Module.finrank F (A ⧸ hypStep Z (k + 1)) = 1 :=
      finrank_quot_hypStep_eq_one hZ (by omega) (by omega)
    have hnot_le1 : ¬ (hypStep Z (k + 1) ≤ hypStep Z k) := fun hle ↦
      hjump (eq_of_le_of_finrank_quot_eq_one hq_k1 hle (hypStep_ne_top hZ (by omega) (by omega)))
    have hnot_le2 : ¬ (hypStep Z k ≤ hypStep Z (k + 1)) := fun hle ↦
      hjump (eq_of_le_of_finrank_quot_eq_one hq_k hle
        (hypStep_ne_top hZ (by omega) (by omega))).symm
    obtain ⟨a, ha_k1, ha_not_k⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le1
    obtain ⟨b, hb_k, hb_not_k1⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le2
    obtain ⟨ek, hek, hek_not⟩ :=
      hZ.exists_mem_lowerSeries_diff (k := k) (by omega) (by omega) (by omega)
    have hclaimA_ek : ∀ y : A, Z.prec ek y + Z.prec y ek ∈ lowerSeries Z (k + 2) := by
      intro y
      have hbek : Z.prec b ek ∈ lowerSeries Z (k + 2) := hb_k ek hek
      have hLHS : Z.prec (Z.prec b ek) y ∈ lowerSeries Z (k + 3) :=
        prec_right_mem_lowerSeries_succ (by omega) hbek y
      rw [Z.prec_prec b ek y] at hLHS
      have hsum_k1 : Z.prec ek y + Z.prec y ek ∈ lowerSeries Z (k + 1) :=
        (lowerSeries Z (k + 1)).add_mem
          (prec_right_mem_lowerSeries_succ (by omega) hek y)
          (prec_left_mem_lowerSeries_succ (by omega) y hek)
      by_contra hnot_k2
      exact hb_not_k1
        ((mem_hypStep_iff_of_gen hZ (by omega) (by omega) hsum_k1 hnot_k2 b).mpr hLHS)
    let ek1 : A := Z.prec a ek
    have hek1 : ek1 ∈ lowerSeries Z (k + 1) :=
      prec_left_mem_lowerSeries_succ (by omega) a hek
    have hek1_not : ek1 ∉ lowerSeries Z (k + 2) := fun hmem ↦
      ha_not_k ((mem_hypStep_iff_of_gen hZ hk2 (by omega) hek hek_not a).mpr hmem)
    have hclaimB_ek1 : ∀ y : A, Z.prec ek1 y ∈ lowerSeries Z (k + 3) := by
      intro y
      change Z.prec (Z.prec a ek) y ∈ lowerSeries Z (k + 3)
      rw [Z.prec_prec a ek y]
      exact prec_left_mem_lowerSeries_succ (by omega) a (hclaimA_ek y)
    let ek2 : A := Z.prec b ek1
    have hek2 : ek2 ∈ lowerSeries Z (k + 2) :=
      prec_left_mem_lowerSeries_succ (by omega) b hek1
    have hek2_not : ek2 ∉ lowerSeries Z (k + 3) := fun hmem ↦
      hb_not_k1 ((mem_hypStep_iff_of_gen hZ (by omega) (by omega) hek1 hek1_not b).mpr hmem)
    have hle_12 : hypStep Z (k + 1) ≤ hypStep Z (k + 2) := by
      intro x hx
      rw [mem_hypStep_iff_of_gen hZ (by omega) (by omega) hek2 hek2_not]
      have hx_ek1 : Z.prec x ek1 ∈ lowerSeries Z (k + 3) := hx ek1 hek1
      have hLHS : Z.prec (Z.prec x ek1) b ∈ lowerSeries Z (k + 4) :=
        prec_right_mem_lowerSeries_succ (by omega) hx_ek1 b
      rw [Z.prec_prec x ek1 b, map_add] at hLHS
      have hx_ek1_b : Z.prec x (Z.prec ek1 b) ∈ lowerSeries Z (k + 4) :=
        prec_left_mem_lowerSeries_succ (by omega) x (hclaimB_ek1 b)
      have hdiff := (lowerSeries Z (k + 4)).sub_mem hLHS hx_ek1_b
      rwa [add_sub_cancel_left] at hdiff
    have heq_21 : hypStep Z (k + 2) = hypStep Z (k + 1) :=
      (eq_of_le_of_finrank_quot_eq_one hq_k1 hle_12 (hypStep_ne_top hZ (by omega) hk3m)).symm
    have hact_triv : ∀ x ∈ hypStep Z (k + 1), ∀ y : A,
        Z.prec (Z.prec x y) ek1 ∈ lowerSeries Z (k + 4) := by
      intro x hx y
      rw [Z.prec_prec x y ek1, map_add]
      have hx2 : x ∈ hypStep Z (k + 2) := heq_21 ▸ hx
      have h1 : Z.prec x (Z.prec y ek1) ∈ lowerSeries Z (k + 4) :=
        hx2 (Z.prec y ek1) (prec_left_mem_lowerSeries_succ (by omega) y hek1)
      have h2 : Z.prec x (Z.prec ek1 y) ∈ lowerSeries Z (k + 4) :=
        prec_left_mem_lowerSeries_succ (by omega) x (hclaimB_ek1 y)
      exact (lowerSeries Z (k + 4)).add_mem h1 h2
    have hbb_not : Z.prec (Z.prec b b) ek1 ∉ lowerSeries Z (k + 4) := by
      intro hmem
      rw [Z.prec_prec b b ek1, map_add] at hmem
      have hb_ek1_b : Z.prec b (Z.prec ek1 b) ∈ lowerSeries Z (k + 4) :=
        prec_left_mem_lowerSeries_succ (by omega) b (hclaimB_ek1 b)
      have hdiff := (lowerSeries Z (k + 4)).sub_mem hmem hb_ek1_b
      rw [add_sub_cancel_right] at hdiff
      have hb2 : b ∈ hypStep Z (k + 2) :=
        (mem_hypStep_iff_of_gen hZ (by omega) (by omega) hek2 hek2_not b).mpr hdiff
      exact hb_not_k1 (heq_21 ▸ hb2)
    have hbb_2 : Z.prec b b ∈ lowerSeries Z 2 := by
      rw [lowerSeries_two]; exact prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
    have hbb_not_3 : Z.prec b b ∉ lowerSeries Z 3 := by
      intro h3
      have := prec_mem_lowerSeries (Z := Z) (i := 3) (j := k + 1) (by omega) (by omega) h3 hek1
      rw [show 3 + (k + 1) = k + 4 by omega] at this
      exact hbb_not this
    have hmem3_of_act : ∀ w ∈ lowerSeries Z 2,
        Z.prec w ek1 ∈ lowerSeries Z (k + 4) → w ∈ lowerSeries Z 3 := by
      intro w hw hact
      have hdecomp := hZ.lowerSeries_eq_span_sup_succ (k := 2) le_rfl (by omega) hbb_2 hbb_not_3
      rw [← hdecomp] at hw
      rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, hw_eq⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rw [← hw_eq, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply] at hact
      have hv_act : Z.prec v ek1 ∈ lowerSeries Z (k + 4) := by
        have := prec_mem_lowerSeries (Z := Z) (i := 3) (j := k + 1) (by omega) (by omega) hv hek1
        rwa [show 3 + (k + 1) = k + 4 by omega] at this
      have hc_act : c • Z.prec (Z.prec b b) ek1 ∈ lowerSeries Z (k + 4) := by
        have hdiff := (lowerSeries Z (k + 4)).sub_mem hact hv_act
        rwa [add_sub_cancel_right] at hdiff
      have hc0 : c = 0 := by
        by_contra hcne
        exact hbb_not ((Submodule.smul_mem_iff _ hcne).mp hc_act)
      rw [← hw_eq, hc0, zero_smul, zero_add]
      exact hv
    have hle_k1_one : hypStep Z (k + 1) ≤ hypOne Z := fun x hx y ↦
      hmem3_of_act (Z.prec x y)
        (by rw [lowerSeries_two]; exact prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top)
        (hact_triv x hx y)
    have ha_one : a ∈ hypOne Z := hle_k1_one ha_k1
    have hba_3 : Z.prec b a ∈ lowerSeries Z 3 := by
      refine hmem3_of_act (Z.prec b a)
        (by rw [lowerSeries_two]; exact prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top)
        ?_
      rw [Z.prec_prec b a ek1, map_add]
      exact (lowerSeries Z (k + 4)).add_mem
        (prec_left_mem_lowerSeries_succ (by omega) b (ha_k1 ek1 hek1))
        (prec_left_mem_lowerSeries_succ (by omega) b (hclaimB_ek1 a))
    have hbba_4 : Z.prec (Z.prec b b) a ∈ lowerSeries Z 4 := by
      rw [Z.prec_prec b b a]
      exact prec_left_mem_lowerSeries_succ (by omega) b
        ((lowerSeries Z 3).add_mem hba_3 (ha_one b))
    have haabb_5 : Z.prec (Z.prec a a) (Z.prec b b) ∈ lowerSeries Z 5 := by
      have := prec_mem_lowerSeries (Z := Z) (i := 3) (j := 2) (by omega) (by omega)
        (ha_one a) hbb_2
      rwa [show (3 : ℕ) + 2 = 5 by omega] at this
    rw [Z.prec_prec a a (Z.prec b b), map_add] at haabb_5
    have ha_bba_5 : Z.prec a (Z.prec (Z.prec b b) a) ∈ lowerSeries Z 5 :=
      prec_left_mem_lowerSeries_succ (by omega) a hbba_4
    have ha_abb_5 : Z.prec a (Z.prec a (Z.prec b b)) ∈ lowerSeries Z 5 := by
      have hdiff := (lowerSeries Z 5).sub_mem haabb_5 ha_bba_5
      rwa [add_sub_cancel_right] at hdiff
    rcases eq_or_lt_of_le hk2 with rfl | hk3
    · have hdecomp := hZ.lowerSeries_eq_span_sup_succ (k := 2) le_rfl (by omega) hek hek_not
      have hbb_mem : Z.prec b b ∈ Submodule.span F {ek} ⊔ lowerSeries Z 3 := hdecomp ▸ hbb_2
      rcases Submodule.mem_sup.mp hbb_mem with ⟨u, hu, v, hv, hbb_eq⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      have hclaimA_bb : Z.prec (Z.prec b b) a + Z.prec a (Z.prec b b) ∈ lowerSeries Z 4 := by
        rw [← hbb_eq]
        have heq : Z.prec (c • ek + v) a + Z.prec a (c • ek + v) =
            c • (Z.prec ek a + Z.prec a ek) + (Z.prec v a + Z.prec a v) := by
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add]; abel
        rw [heq]
        exact (lowerSeries Z 4).add_mem ((lowerSeries Z 4).smul_mem c (hclaimA_ek a))
          ((lowerSeries Z 4).add_mem (prec_right_mem_lowerSeries_succ (by omega) hv a)
            (prec_left_mem_lowerSeries_succ (by omega) a hv))
      have habb_4 : Z.prec a (Z.prec b b) ∈ lowerSeries Z 4 := by
        have hdiff := (lowerSeries Z 4).sub_mem hclaimA_bb hbba_4
        rwa [add_sub_cancel_left] at hdiff
      exact ha_not_k ((mem_hypStep_iff_of_gen hZ le_rfl (by omega) hbb_2 hbb_not_3 a).mpr habb_4)
    · have hconst : ∀ j : ℕ, 2 ≤ j → j ≤ k → hypStep Z j = hypStep Z 2 := by
        intro j hj2 hjk
        induction j with
        | zero => omega
        | succ j ihj =>
          rcases eq_or_lt_of_le hj2 with heq | hj3
          · rw [← heq]
          · exact (ih j (by omega) (by omega) (by omega)).trans (ihj (by omega) (by omega))
      have hk_eq_2 : hypStep Z k = hypStep Z 2 := hconst k hk2 le_rfl
      have h3_eq_2 : hypStep Z 3 = hypStep Z 2 := hconst 3 (by omega) hk3
      have ha_not_2 : a ∉ hypStep Z 2 := hk_eq_2 ▸ ha_not_k
      have habb_3 : Z.prec a (Z.prec b b) ∈ lowerSeries Z 3 :=
        prec_left_mem_lowerSeries_succ (by omega) a hbb_2
      have habb_not_4 : Z.prec a (Z.prec b b) ∉ lowerSeries Z 4 := fun h4 ↦
        ha_not_2 ((mem_hypStep_iff_of_gen hZ le_rfl (by omega) hbb_2 hbb_not_3 a).mpr h4)
      have ha_3 : a ∈ hypStep Z 3 :=
        (mem_hypStep_iff_of_gen hZ (by omega) (by omega) habb_3 habb_not_4 a).mpr ha_abb_5
      exact ha_not_2 (h3_eq_2 ▸ ha_3)

private theorem exists_good_generator {Z : ZinbielAlgebra F A} {p : ℕ}
    (hZ : IsPFiliform Z p) (hm : 2 ≤ Module.finrank F A - p) :
    ∃ e₁ : A, e₁ ∉ hypOne Z ∧
      ∀ k : ℕ, 2 ≤ k → k + 1 ≤ Module.finrank F A - p → e₁ ∉ hypStep Z k := by
  set m := Module.finrank F A - p
  have hH1 : hypOne Z ≠ ⊤ := hypOne_ne_top hZ hm
  by_cases hm2 : m = 2
  · obtain ⟨e₁, he₁, _⟩ := submodule_union_avoidance hH1 hH1
    exact ⟨e₁, he₁, fun k hk2 hk1 ↦ by omega⟩
  have hm3 : 3 ≤ m := by omega
  have hconst : ∀ k : ℕ, 2 ≤ k → k + 2 ≤ m → hypStep Z k = hypStep Z 2 := by
    intro k hk2 hk2m
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk2 with heq | hk3
      · rw [← heq]
      · exact (hypStep_eq_of_add_three_le hZ k (by omega) (by omega)).trans
          (ih (by omega) (by omega))
  have htwo_vals : ∀ k : ℕ, 2 ≤ k → k + 1 ≤ m →
      hypStep Z k = hypStep Z 2 ∨ hypStep Z k = hypStep Z (m - 1) := by
    intro k hk2 hk1m
    rcases eq_or_lt_of_le hk1m with heq | hlt
    · right; rw [show k = m - 1 by omega]
    · left; exact hconst k hk2 (by omega)
  have hH2 : hypStep Z 2 ≠ ⊤ := hypStep_ne_top hZ (by omega) hm3
  have hHm1 : hypStep Z (m - 1) ≠ ⊤ := hypStep_ne_top hZ (by omega) (by omega)
  by_cases hsame : hypStep Z (m - 1) = hypStep Z 2
  · obtain ⟨e₁, he₁, he₂⟩ := submodule_union_avoidance hH1 hH2
    refine ⟨e₁, he₁, fun k hk2 hk1m ↦ ?_⟩
    rcases htwo_vals k hk2 hk1m with h | h <;> rw [h]
    · exact he₂
    · rwa [hsame]
  have hm4 : 4 ≤ m := by
    by_contra hlt4
    exact hsame (by rw [show m - 1 = 2 by omega])
  by_cases hchar : (2 : F) ≠ 0
  · obtain ⟨e₁, he₁, he₂, hem⟩ := submodule_union_three_avoidance hchar hH1 hH2 hHm1
    refine ⟨e₁, he₁, fun k hk2 hk1m ↦ ?_⟩
    rcases htwo_vals k hk2 hk1m with h | h <;> rw [h]
    · exact he₂
    · exact hem
  · push Not at hchar
    by_cases hsym : ∃ x y : A, Z.prec x y + Z.prec y x ∉ lowerSeries Z 3
    · rcases hsym with ⟨x₀, y₀, hxy₀⟩
      have hxy2 : Z.prec x₀ y₀ + Z.prec y₀ x₀ ∈ lowerSeries Z 2 := by
        rw [lowerSeries_two]
        exact (mulSubmodule Z ⊤ ⊤).add_mem
          (prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top)
          (prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top)
      have hle12 : hypOne Z ≤ hypStep Z 2 := by
        intro u hu
        rw [mem_hypStep_iff_of_gen hZ le_rfl (by omega) hxy2 hxy₀]
        rw [← Z.prec_prec u x₀ y₀]
        exact prec_right_mem_lowerSeries_succ (by omega) (hu x₀) y₀
      obtain ⟨e₁, he₂, hem⟩ := submodule_union_avoidance hH2 hHm1
      have he₁ : e₁ ∉ hypOne Z := fun h1 ↦ he₂ (hle12 h1)
      refine ⟨e₁, he₁, fun k hk2 hk1m ↦ ?_⟩
      rcases htwo_vals k hk2 hk1m with h | h <;> rw [h]
      · exact he₂
      · exact hem
    · push Not at hsym
      let Q : Submodule F A :=
        { carrier := {x : A | Z.prec x x ∈ lowerSeries Z 3}
          add_mem' := fun {x y} hx hy ↦ by
            change Z.prec (x + y) (x + y) ∈ lowerSeries Z 3
            have hexp : Z.prec (x + y) (x + y) =
                Z.prec x x + (Z.prec x y + Z.prec y x) + Z.prec y y := by
              simp only [map_add, LinearMap.add_apply]; abel
            rw [hexp]
            exact (lowerSeries Z 3).add_mem
              ((lowerSeries Z 3).add_mem hx (hsym x y)) hy
          zero_mem' := by
            change Z.prec 0 0 ∈ lowerSeries Z 3
            simp
          smul_mem' := fun r {x} hx ↦ by
            change Z.prec (r • x) (r • x) ∈ lowerSeries Z 3
            have h1 : Z.prec (r • x) (r • x) = (r * r) • Z.prec x x := by
              simp [smul_smul]
            rw [h1]
            exact (lowerSeries Z 3).smul_mem (r * r) hx }
      have hH1_le_Q : hypOne Z ≤ Q := fun x hx ↦ hx x
      let R4 : Submodule F A :=
        { carrier := {w : A | ∀ z : A, Z.prec w z ∈ lowerSeries Z 4}
          add_mem' := fun {u₁ u₂} h₁ h₂ z ↦ by
            rw [map_add, LinearMap.add_apply]; exact (lowerSeries Z 4).add_mem (h₁ z) (h₂ z)
          zero_mem' := fun z ↦ by
            rw [map_zero, LinearMap.zero_apply]; exact (lowerSeries Z 4).zero_mem
          smul_mem' := fun r {u} hu z ↦ by
            rw [map_smul, LinearMap.smul_apply]; exact (lowerSeries Z 4).smul_mem r (hu z) }
      have hZ2_Z : ∀ w ∈ lowerSeries Z 2, ∀ z : A, Z.prec w z ∈ lowerSeries Z 4 := by
        have hle : mulSubmodule Z ⊤ ⊤ ≤ R4 := by
          rw [mulSubmodule_le_iff]
          intro u _ v _ z
          rw [Z.prec_prec u v z]
          exact prec_left_mem_lowerSeries_succ (by omega) u (hsym v z)
        intro w hw z
        rw [lowerSeries_two] at hw
        exact hle hw z
      obtain ⟨e2, he2, he2_not⟩ :=
        hZ.exists_mem_lowerSeries_diff (k := 2) (by omega) (by omega) (by omega)
      have hQ_union : ∀ x ∈ Q, x ∈ hypStep Z 2 ∨ x ∈ hypStep Z 3 := by
        intro x hxQ
        by_cases hx2 : x ∈ hypStep Z 2
        · exact Or.inl hx2
        · right
          have hxe2_3 : Z.prec x e2 ∈ lowerSeries Z 3 :=
            prec_left_mem_lowerSeries_succ (by omega) x he2
          have hxe2_not_4 : Z.prec x e2 ∉ lowerSeries Z 4 := fun h4 ↦
            hx2 ((mem_hypStep_iff_of_gen hZ le_rfl (by omega) he2 he2_not x).mpr h4)
          rw [mem_hypStep_iff_of_gen hZ (by omega) (by omega) hxe2_3 hxe2_not_4]
          have hLHS : Z.prec (Z.prec x x) e2 ∈ lowerSeries Z 5 := by
            have := prec_mem_lowerSeries (Z := Z) (i := 3) (j := 2) (by omega) (by omega)
              hxQ he2
            rwa [show (3 : ℕ) + 2 = 5 by omega] at this
          rw [Z.prec_prec x x e2, map_add] at hLHS
          have hx_e2x : Z.prec x (Z.prec e2 x) ∈ lowerSeries Z 5 :=
            prec_left_mem_lowerSeries_succ (by omega) x (hZ2_Z e2 he2 x)
          have hdiff := (lowerSeries Z 5).sub_mem hLHS hx_e2x
          rwa [add_sub_cancel_right] at hdiff
      have hQ_le : Q ≤ hypStep Z 2 ∨ Q ≤ hypStep Z 3 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨u, huQ, hu2⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
        obtain ⟨v, hvQ, hv3⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
        have hu3 : u ∈ hypStep Z 3 := (hQ_union u huQ).resolve_left hu2
        have hv2 : v ∈ hypStep Z 2 := (hQ_union v hvQ).resolve_right hv3
        rcases hQ_union (u + v) (Q.add_mem huQ hvQ) with huv2 | huv3
        · exact hu2 (by simpa using (hypStep Z 2).sub_mem huv2 hv2)
        · exact hv3 (by simpa using (hypStep Z 3).sub_mem huv3 hu3)
      obtain ⟨e₁, he₂, hem⟩ := submodule_union_avoidance hH2 hHm1
      have he3 : e₁ ∉ hypStep Z 3 := by
        rcases htwo_vals 3 (by omega) (by omega) with h | h <;> rw [h]
        · exact he₂
        · exact hem
      have heQ : e₁ ∉ Q := by
        rcases hQ_le with hle2 | hle3
        · exact fun h ↦ he₂ (hle2 h)
        · exact fun h ↦ he3 (hle3 h)
      have he₁ : e₁ ∉ hypOne Z := fun h1 ↦ heQ (hH1_le_Q h1)
      refine ⟨e₁, he₁, fun k hk2 hk1m ↦ ?_⟩
      rcases htwo_vals k hk2 hk1m with h | h <;> rw [h]
      · exact he₂
      · exact hem

omit [Module.Finite F A] in
/-- Iterated left multiplication `(Z.prec x)^[k] y`. -/
def iterLeft (Z : ZinbielAlgebra F A) (x y : A) : ℕ → A
  | 0 => y
  | k + 1 => Z.prec x (iterLeft Z x y k)

omit [Module.Finite F A] in
@[simp] theorem iterLeft_zero (Z : ZinbielAlgebra F A) (x y : A) :
    iterLeft Z x y 0 = y := by rfl

omit [Module.Finite F A] in
@[simp] theorem iterLeft_succ (Z : ZinbielAlgebra F A) (x y : A) (k : ℕ) :
    iterLeft Z x y (k + 1) = Z.prec x (iterLeft Z x y k) := by rfl

omit [Module.Finite F A] in
private theorem disjoint_and_pair_li_of_not_mem_sup {S : Submodule F A} {u v : A}
    (hu : u ∉ S) (hv : v ∉ S ⊔ Submodule.span F {u}) :
    Disjoint S (Submodule.span F {u, v}) ∧ LinearIndependent F ![u, v] := by
  have hu0 : u ≠ 0 := fun h0 ↦ hu (h0 ▸ S.zero_mem)
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxS hx_span
    rw [Submodule.mem_span_pair] at hx_span
    rcases hx_span with ⟨a, b, rfl⟩
    by_cases hb0 : b = 0
    · subst hb0; simp only [zero_smul, add_zero] at hxS ⊢
      by_cases ha0 : a = 0
      · simp [ha0]
      · exact (hu ((Submodule.smul_mem_iff _ ha0).mp hxS)).elim
    · exfalso; refine hv ?_
      have h1 : b • v = (a • u + b • v) - a • u := by abel
      have hb_mem : b • v ∈ S ⊔ Submodule.span F {u} := by
        rw [h1]
        exact (S ⊔ Submodule.span F {u}).sub_mem (Submodule.mem_sup_left hxS)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨a, rfl⟩))
      exact (Submodule.smul_mem_iff _ hb0).mp hb_mem
  · rw [LinearIndependent.pair_iff]
    intro a b hab
    by_cases hb0 : b = 0
    · subst hb0; simp only [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.mp hab).resolve_right hu0, rfl⟩
    · exfalso; refine hv ?_
      have hb_eq : b • v = -(a • u) := eq_neg_of_add_eq_zero_right hab
      have hb_mem : b • v ∈ S ⊔ Submodule.span F {u} := by
        rw [hb_eq]
        exact (S ⊔ Submodule.span F {u}).neg_mem
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨a, rfl⟩))
      exact (Submodule.smul_mem_iff _ hb0).mp hb_mem

/-- Over any field `F`, every `n`-dimensional `p`-filiform Zinbiel algebra admits a basis
`b : Module.Basis (Fin n) F A` such that `[b 0, b i] = b (i + 1)` for all `p ≤ i` with
`i + 1 < n`, with `b 0, ..., b p ∉ Z^2` and `b (p + k - 1) ∈ Z^k \ Z^{k+1}` for `2 ≤ k ≤ n - p`. -/
theorem IsPFiliform.exists_basis_prec_eq_succ {Z : ZinbielAlgebra F A} {p : ℕ}
    (hZ : IsPFiliform Z p) :
    ∃ b : Module.Basis (Fin (Module.finrank F A)) F A,
      (∀ j : Fin (Module.finrank F A), j.1 ≤ p → b j ∉ lowerSeries Z 2) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ Module.finrank F A - p →
        ∀ hlt : p + k - 1 < Module.finrank F A,
          b ⟨p + k - 1, hlt⟩ ∈ lowerSeries Z k ∧
          b ⟨p + k - 1, hlt⟩ ∉ lowerSeries Z (k + 1)) ∧
      (∀ (i : ℕ) (_ : p ≤ i) (hi1 : i + 1 < Module.finrank F A),
        Z.prec (b ⟨0, by omega⟩) (b ⟨i, by omega⟩) = b ⟨i + 1, hi1⟩) := by
  set n := Module.finrank F A
  obtain ⟨_, hpn, hdim⟩ := isPFiliform_iff.mp hZ
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · refine ⟨Module.finBasis F A, ?_, ?_, ?_⟩
    · intro j; exact Fin.elim0 (hn0 ▸ j)
    · intro k hk2 _; omega
    · intro i _ hi1; omega
  have hp_lt_n : p < n := hpn.resolve_right fun h ↦ by omega
  by_cases hm1 : n - p = 1
  · have hbot2 : lowerSeries Z 2 = ⊥ := by
      have := hZ.lowerSeries_eq_bot
      rwa [show n - p + 1 = 2 by omega] at this
    let b := Module.finBasis F A
    refine ⟨b, ?_, ?_, ?_⟩
    · intro j _ hj2
      rw [hbot2, Submodule.mem_bot] at hj2
      exact b.ne_zero j hj2
    · intro k hk2 hkm; omega
    · intro i hi hi1; omega
  have hm2 : 2 ≤ n - p := by omega
  obtain ⟨e₁, he₁_not_H1, he₁_not_Hk⟩ := exists_good_generator hZ hm2
  have ⟨y₀, hy₀⟩ : ∃ y₀ : A, Z.prec e₁ y₀ ∉ lowerSeries Z 3 := by
    by_contra h; push Not at h; exact he₁_not_H1 h
  have he₁_not_Z2 : e₁ ∉ lowerSeries Z 2 := fun h2 ↦
    hy₀ (prec_right_mem_lowerSeries_succ (by omega) h2 y₀)
  have hy₀_not_Z2 : y₀ ∉ lowerSeries Z 2 := fun h2 ↦
    hy₀ (prec_left_mem_lowerSeries_succ (by omega) e₁ h2)
  have hex_pair : ∃ (v₀ vp : A),
      (v₀ ∉ hypOne Z ∧ ∀ k : ℕ, 2 ≤ k → k + 1 ≤ n - p → v₀ ∉ hypStep Z k) ∧
      v₀ ∉ lowerSeries Z 2 ∧ vp ∉ lowerSeries Z 2 ∧
      Z.prec v₀ vp ∉ lowerSeries Z 3 ∧
      (p = 0 → vp = v₀) ∧
      (1 ≤ p → Disjoint (lowerSeries Z 2) (Submodule.span F {v₀, vp}) ∧
        LinearIndependent F ![v₀, vp]) := by
    by_cases hp0 : p = 0
    · have hd2 : Module.finrank F (lowerSeries Z 2) = n - 1 := by
        have := hdim 2 le_rfl (by omega); omega
      have hq2 : Module.finrank F (A ⧸ lowerSeries Z 2) = 1 := by
        have := (lowerSeries Z 2).finrank_quotient_add_finrank; omega
      have htop := sup_span_singleton_eq_top_of_finrank_quot_eq_one hq2 he₁_not_Z2
      have hy_mem : y₀ ∈ lowerSeries Z 2 ⊔ Submodule.span F {e₁} := htop ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hy_mem with ⟨z, hz, w, hw, hzw⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      have he₁e₁_not_3 : Z.prec e₁ e₁ ∉ lowerSeries Z 3 := by
        intro h3
        refine hy₀ ?_
        rw [← hzw, map_add, map_smul]
        exact (lowerSeries Z 3).add_mem (prec_left_mem_lowerSeries_succ (by omega) e₁ hz)
          ((lowerSeries Z 3).smul_mem c h3)
      refine ⟨e₁, e₁, ⟨he₁_not_H1, he₁_not_Hk⟩, he₁_not_Z2, he₁_not_Z2, he₁e₁_not_3,
        fun _ ↦ rfl, fun hp1 ↦ by omega⟩
    · by_cases hdep : y₀ ∈ lowerSeries Z 2 ⊔ Submodule.span F {e₁}
      · rcases Submodule.mem_sup.mp hdep with ⟨z, hz, w, hw, hzw⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        have he₁e₁_not_3 : Z.prec e₁ e₁ ∉ lowerSeries Z 3 := by
          intro h3
          refine hy₀ ?_
          rw [← hzw, map_add, map_smul]
          exact (lowerSeries Z 3).add_mem (prec_left_mem_lowerSeries_succ (by omega) e₁ hz)
            ((lowerSeries Z 3).smul_mem c h3)
        have hproper : lowerSeries Z 2 ⊔ Submodule.span F {e₁} ≠ ⊤ := by
          intro htop
          have hd2 := hdim 2 le_rfl (by omega)
          have he₁_ne : e₁ ≠ 0 := fun h0 ↦ he₁_not_Z2 (h0 ▸ (lowerSeries Z 2).zero_mem)
          have hd_sup :=
            Submodule.finrank_sup_add_finrank_inf_eq (lowerSeries Z 2) (Submodule.span F {e₁})
          have hd_span : Module.finrank F (Submodule.span F {e₁}) = 1 :=
            finrank_span_singleton he₁_ne
          rw [htop, finrank_top, hd_span] at hd_sup
          omega
        obtain ⟨w₀, hw₀, _⟩ := submodule_union_avoidance hproper hproper
        classical
        let vp : A := if Z.prec e₁ w₀ ∈ lowerSeries Z 3 then e₁ + w₀ else w₀
        have hvp_not_sup : vp ∉ lowerSeries Z 2 ⊔ Submodule.span F {e₁} := by
          dsimp only [vp]
          split_ifs with h3
          · intro hmem
            have he₁_mem : e₁ ∈ lowerSeries Z 2 ⊔ Submodule.span F {e₁} :=
              Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₁)
            exact hw₀ (by simpa using
              (lowerSeries Z 2 ⊔ Submodule.span F {e₁}).sub_mem hmem he₁_mem)
          · exact hw₀
        have hvp_not_Z2 : vp ∉ lowerSeries Z 2 := fun h2 ↦
          hvp_not_sup (Submodule.mem_sup_left h2)
        have hv₀vp_not_3 : Z.prec e₁ vp ∉ lowerSeries Z 3 := by
          dsimp only [vp]
          split_ifs with h3
          · intro hsum
            rw [map_add] at hsum
            exact he₁e₁_not_3 (by simpa using (lowerSeries Z 3).sub_mem hsum h3)
          · exact h3
        exact ⟨e₁, vp, ⟨he₁_not_H1, he₁_not_Hk⟩, he₁_not_Z2, hvp_not_Z2, hv₀vp_not_3,
          fun h0 ↦ by omega, fun _ ↦ disjoint_and_pair_li_of_not_mem_sup he₁_not_Z2 hvp_not_sup⟩
      · exact ⟨e₁, y₀, ⟨he₁_not_H1, he₁_not_Hk⟩, he₁_not_Z2, hy₀_not_Z2, hy₀,
          fun h0 ↦ by omega, fun _ ↦ disjoint_and_pair_li_of_not_mem_sup he₁_not_Z2 hdep⟩
  obtain ⟨v₀, vp, ⟨_, hv₀_Hk⟩, hv₀_Z2, hvp_Z2, hv₀vp_Z3, hp0_eq, hp1_ind⟩ := hex_pair
  have ht_mem : ∀ r : ℕ, 1 ≤ r → r + 1 ≤ n - p →
      iterLeft Z v₀ vp r ∈ lowerSeries Z (r + 1) ∧
      iterLeft Z v₀ vp r ∉ lowerSeries Z (r + 2) := by
    intro r hr1 hrm
    induction r with
    | zero => omega
    | succ r ihr =>
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp only [iterLeft_succ, iterLeft_zero]
        refine ⟨?_, hv₀vp_Z3⟩
        rw [lowerSeries_two]
        exact prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
      · obtain ⟨hr_in, hr_out⟩ := ihr hr_pos (by omega)
        simp only [iterLeft_succ]
        refine ⟨prec_left_mem_lowerSeries_succ (by omega) v₀ hr_in, fun hmem ↦ ?_⟩
        exact hv₀_Hk (r + 1) (by omega) hrm
          ((mem_hypStep_iff_of_gen hZ (by omega) (by omega) hr_in hr_out v₀).mpr hmem)
  let S₀ : Submodule F A := lowerSeries Z 2 ⊔ Submodule.span F {v₀, vp}
  obtain ⟨W, hW_compl⟩ := S₀.exists_isCompl
  have hdim_W : Module.finrank F W = p - 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW_compl
    have hd2 : Module.finrank F (lowerSeries Z 2) = n - p + 1 - 2 := hdim 2 le_rfl (by omega)
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · have hvp_eq := hp0_eq rfl
      have hpair_eq : ({v₀, vp} : Set A) = {v₀} := by rw [hvp_eq, Set.pair_eq_singleton]
      have hS₀_top : S₀ = ⊤ := by
        dsimp only [S₀]; rw [hpair_eq]
        have hq2 : Module.finrank F (A ⧸ lowerSeries Z 2) = 1 := by
          have := (lowerSeries Z 2).finrank_quotient_add_finrank; omega
        exact sup_span_singleton_eq_top_of_finrank_quot_eq_one hq2 hv₀_Z2
      rw [hS₀_top, finrank_top] at hadd
      change n + Module.finrank F W = n at hadd
      omega
    · obtain ⟨hdisj, hli2⟩ := hp1_ind hp_pos
      have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq (lowerSeries Z 2)
        (Submodule.span F {v₀, vp})
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup_inf
      have hspan2 : Module.finrank F (Submodule.span F {v₀, vp}) = 2 := by
        have hrng : Set.range ![v₀, vp] = ({v₀, vp} : Set A) := by
          ext x
          simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
        rw [← hrng, finrank_span_eq_card hli2, Fintype.card_fin]
      have hS₀_dim : Module.finrank F S₀ = n - p + 1 := by
        dsimp only [S₀]
        omega
      change Module.finrank F S₀ + Module.finrank F W = n at hadd
      omega
  let bW : Module.Basis (Fin (p - 1)) F W := Module.finBasisOfFinrankEq F W hdim_W
  let vec : Fin n → A := fun j ↦
    if hj0 : j.1 = 0 then v₀
    else if hjp : j.1 < p then (bW ⟨j.1 - 1, by omega⟩ : A)
    else iterLeft Z v₀ vp (j.1 - p)
  have hvec_zero : vec ⟨0, hn_pos⟩ = v₀ := by simp [vec]
  have hvec_mid : ∀ (j : Fin n) (_ : 0 < j.1) (hj_lt : j.1 < p),
      vec j = (bW ⟨j.1 - 1, by omega⟩ : A) := by
    intro j hj_pos hj_lt
    simp [vec, hj_pos.ne', hj_lt]
  have hvec_ge_p : ∀ (j : ℕ) (hjp : p ≤ j) (hjn : j < n),
      vec ⟨j, hjn⟩ = iterLeft Z v₀ vp (j - p) := by
    intro j hjp hjn
    dsimp only [vec]
    split_ifs with hj0 hlt
    · have hp0 : p = 0 := by omega
      subst hp0
      rw [hj0, Nat.sub_zero, iterLeft_zero, hp0_eq rfl]
    · omega
    · rfl
  have hli_vec : LinearIndependent F vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmem_Z2_gt : ∀ j : Fin n, p < j.1 → vec j ∈ lowerSeries Z 2 := by
      intro j hgt
      rw [hvec_ge_p j.1 (by omega) j.2]
      have h1 := (ht_mem (j.1 - p) (by omega) (by omega)).1
      exact lowerSeries_antitone Z (by omega) h1
    have hsum_split : (∑ j : Fin n, g j • vec j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ p), g j • vec j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ p < j.1), g j • vec j) := by
      rw [← Finset.sum_union]
      · congr 1; ext j; simp; omega
      · rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    have htail_Z2 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ p < j.1), g j • vec j) ∈
        lowerSeries Z 2 :=
      Submodule.sum_mem _ fun j hj ↦
        (lowerSeries Z 2).smul_mem (g j) (hmem_Z2_gt j (Finset.mem_filter.mp hj).2)
    have hhead_Z2 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ p), g j • vec j) ∈
        lowerSeries Z 2 := by
      have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ p), g j • vec j) =
          (∑ j : Fin n, g j • vec j) -
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ p < j.1), g j • vec j) := by
        rw [hsum_split]; abel
      rw [h0, hg, zero_sub]
      exact (lowerSeries Z 2).neg_mem htail_Z2
    have hhead_split :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ p), g j • vec j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 = 0 ∨ j.1 = p), g j • vec j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ j.1 < p), g j • vec j) := by
      rw [← Finset.sum_union]
      · congr 1; ext j; simp; omega
      · rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    have hpair_mem :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 = 0 ∨ j.1 = p), g j • vec j) ∈
          Submodule.span F {v₀, vp} := by
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ (g j) ?_
      rcases (Finset.mem_filter.mp hj).2 with hj0 | hjp
      · have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj0
        rw [hj_eq, hvec_zero]
        exact Submodule.subset_span (Set.mem_insert v₀ {vp})
      · have hj_eq : j = ⟨p, hp_lt_n⟩ := Fin.ext hjp
        rw [hj_eq, hvec_ge_p p le_rfl hp_lt_n, Nat.sub_self, iterLeft_zero]
        exact Submodule.subset_span (Set.mem_insert_of_mem v₀ rfl)
    have hW_mem :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ j.1 < p), g j • vec j) ∈ W := by
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ (g j) ?_
      obtain ⟨hj_pos, hj_lt⟩ := (Finset.mem_filter.mp hj).2
      rw [hvec_mid j hj_pos hj_lt]
      exact (bW _).2
    have hW_zero :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ j.1 < p), g j • vec j) = 0 := by
      have hS₀_mem :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ j.1 < p), g j • vec j) ∈ S₀ := by
        have hsub :
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ j.1 < p), g j • vec j) =
              (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ p), g j • vec j) -
              (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 = 0 ∨ j.1 = p), g j • vec j) := by
          rw [hhead_split]; abel
        rw [hsub]
        exact S₀.sub_mem (Submodule.mem_sup_left hhead_Z2) (Submodule.mem_sup_right hpair_mem)
      exact (Submodule.mem_bot F).mp (hW_compl.disjoint.le_bot ⟨hS₀_mem, hW_mem⟩)
    have hg_mid : ∀ j : Fin n, 0 < j.1 → j.1 < p → g j = 0 := by
      intro j hj_pos hj_lt
      have hsum_bW : ∑ idx : Fin (p - 1), g ⟨idx.1 + 1, by omega⟩ • bW idx = 0 := by
        apply Subtype.ext
        push_cast
        rw [← hW_zero]
        refine Finset.sum_bij (fun idx _ ↦ ⟨idx.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
        · intro idx _; simp; omega
        · intro a _ b _ hab; exact Fin.ext (by simpa using Fin.ext_iff.mp hab)
        · intro k hk
          obtain ⟨hk1, hk2⟩ := (Finset.mem_filter.mp hk).2
          exact ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
        · intro idx _
          rw [hvec_mid ⟨idx.1 + 1, by omega⟩ (by simp) (by simp; omega)]
          simp
      have hlin := Fintype.linearIndependent_iff.mp bW.linearIndependent
        (fun idx ↦ g ⟨idx.1 + 1, by omega⟩) hsum_bW ⟨j.1 - 1, by omega⟩
      have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
      rwa [hj_eq] at hlin
    rw [hhead_split, hW_zero, add_zero] at hhead_Z2
    have hg_0_p : g ⟨0, hn_pos⟩ = 0 ∧ g ⟨p, hp_lt_n⟩ = 0 := by
      rcases Nat.eq_zero_or_pos p with rfl | hp_pos
      · have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 = 0 ∨ j.1 = 0) = {⟨0, hn_pos⟩} := by
          ext j; simp [Fin.ext_iff]
        rw [hfilt, Finset.sum_singleton, hvec_zero] at hhead_Z2
        have hg0 : g ⟨0, hn_pos⟩ = 0 := by
          by_contra hne
          exact hv₀_Z2 ((Submodule.smul_mem_iff _ hne).mp hhead_Z2)
        exact ⟨hg0, hg0⟩
      · obtain ⟨hdisj, hli2⟩ := hp1_ind hp_pos
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 = 0 ∨ j.1 = p) =
            {⟨0, hn_pos⟩, ⟨p, hp_lt_n⟩} := by
          ext j; simp [Fin.ext_iff]
        have hne_0p : (⟨0, hn_pos⟩ : Fin n) ≠ ⟨p, hp_lt_n⟩ := by
          intro h; have := Fin.ext_iff.mp h; simp at this; omega
        rw [hfilt, Finset.sum_pair hne_0p, hvec_zero,
          hvec_ge_p p le_rfl hp_lt_n, Nat.sub_self, iterLeft_zero] at hhead_Z2
        have hzero_pair : g ⟨0, hn_pos⟩ • v₀ + g ⟨p, hp_lt_n⟩ • vp = 0 :=
          (Submodule.mem_bot F).mp (hdisj.le_bot ⟨hhead_Z2,
            Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩⟩)
        exact (LinearIndependent.pair_iff.mp hli2) _ _ hzero_pair
    have hg_le_p : ∀ j : Fin n, j.1 ≤ p → g j = 0 := by
      intro j hle
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
      · exact (Fin.ext hj0 : j = ⟨0, hn_pos⟩) ▸ hg_0_p.1
      · rcases eq_or_lt_of_le hle with hjp | hj_lt
        · exact (Fin.ext hjp : j = ⟨p, hp_lt_n⟩) ▸ hg_0_p.2
        · exact hg_mid j hj_pos hj_lt
    intro i
    have hall : ∀ m : ℕ, ∀ j : Fin n, j.1 = m → g j = 0 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro j hjm
        subst hjm
        by_cases hle : j.1 ≤ p
        · exact hg_le_p j hle
        · have hgt : p < j.1 := by omega
          by_contra hgj
          have hmem_next : g j • vec j ∈ lowerSeries Z (j.1 - p + 2) := by
            have hsplit : g j • vec j + ∑ k ∈ Finset.univ.erase j, g k • vec k = 0 := by
              rw [Finset.add_sum_erase _ (fun k ↦ g k • vec k) (Finset.mem_univ j), hg]
            have heq_neg : g j • vec j = - ∑ k ∈ Finset.univ.erase j, g k • vec k :=
              eq_neg_of_add_eq_zero_left hsplit
            rw [heq_neg]
            refine (lowerSeries Z (j.1 - p + 2)).neg_mem (Submodule.sum_mem _ fun k hk ↦ ?_)
            have hkj : k.1 ≠ j.1 := fun heq ↦ (Finset.mem_erase.mp hk).1 (Fin.ext heq)
            rcases lt_or_gt_of_ne hkj with hlt | hgt_k
            · rw [ihm k.1 hlt k rfl, zero_smul]
              exact (lowerSeries Z (j.1 - p + 2)).zero_mem
            · rw [hvec_ge_p k.1 (by omega) k.2]
              have hk_mem := (ht_mem (k.1 - p) (by omega) (by omega)).1
              exact (lowerSeries Z (j.1 - p + 2)).smul_mem (g k)
                (lowerSeries_antitone Z (by omega) hk_mem)
          have hvec_mem := (Submodule.smul_mem_iff _ hgj).mp hmem_next
          rw [hvec_ge_p j.1 (by omega) j.2] at hvec_mem
          exact (ht_mem (j.1 - p) (by omega) (by omega)).2 hvec_mem
    exact hall i.1 i rfl
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let b : Module.Basis (Fin n) F A :=
    basisOfLinearIndependentOfCardEqFinrank hli_vec (Fintype.card_fin n)
  have hb_apply : ∀ j : Fin n, b j = vec j :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli_vec (Fintype.card_fin n))
  refine ⟨b, ?_, ?_, ?_⟩
  · intro j hjp
    rw [hb_apply]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj0
      rw [hj_eq, hvec_zero]; exact hv₀_Z2
    · rcases eq_or_lt_of_le hjp with heq | hlt
      · have hj_eq : j = ⟨p, hp_lt_n⟩ := Fin.ext heq
        rw [hj_eq, hvec_ge_p p le_rfl hp_lt_n, Nat.sub_self, iterLeft_zero]; exact hvp_Z2
      · rw [hvec_mid j hj_pos hlt]
        intro h2
        have h0 : (bW ⟨j.1 - 1, by omega⟩ : A) = 0 :=
          (Submodule.mem_bot F).mp (hW_compl.disjoint.le_bot
            ⟨Submodule.mem_sup_left h2, (bW _).2⟩)
        exact bW.ne_zero ⟨j.1 - 1, by omega⟩ (Subtype.ext h0)
  · intro k hk2 hkm hlt
    rw [hb_apply, hvec_ge_p (p + k - 1) (by omega) hlt,
      show p + k - 1 - p = k - 1 by omega]
    have hm := ht_mem (k - 1) (by omega) (by omega)
    rwa [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hm
  · intro i hi hi1
    rw [hb_apply ⟨0, _⟩, hb_apply ⟨i, _⟩, hb_apply ⟨i + 1, hi1⟩]
    have h0 : (⟨0, by omega⟩ : Fin n) = ⟨0, hn_pos⟩ := rfl
    rw [h0, hvec_zero, hvec_ge_p i hi (by omega), hvec_ge_p (i + 1) (by omega) hi1,
      show i + 1 - p = (i - p) + 1 by omega, iterLeft_succ]

/-- Over an arbitrary field `F`, every `n`-dimensional `p`-filiform Zinbiel algebra admits a basis
`b : Module.Basis (Fin n) F A` such that `[b 0, b i] = b (i + 1)` for all `p ≤ i` satisfying
`i + p + 1 < n` (corresponding in 1-indexed notation to `p + 1 ≤ i ≤ n - p - 1`). -/
theorem lemmafiliform {Z : ZinbielAlgebra F A} {p : ℕ} (hZ : IsPFiliform Z p) :
    ∃ b : Module.Basis (Fin (Module.finrank F A)) F A,
      ∀ (i : ℕ) (_ : p ≤ i) (hi2 : i + p + 1 < Module.finrank F A),
        Z.prec (b ⟨0, by omega⟩) (b ⟨i, by omega⟩) = b ⟨i + 1, by omega⟩ := by
  obtain ⟨b, _, _, hb⟩ := hZ.exists_basis_prec_eq_succ
  exact ⟨b, fun i hi hi2 ↦ hb i hi (by omega)⟩

end PFiliformBasis

end Papers.arxiv_2202_03214
