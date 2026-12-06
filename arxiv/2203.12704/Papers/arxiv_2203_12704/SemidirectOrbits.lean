module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramadan Elsharif, Mark L. Lewis, "The
   Average of Some Irreducible Character Degrees", arXiv:2203.12704 (v1),
   https://arxiv.org/abs/2203.12704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12704.SemidirectCharacters

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup

/-!
# Faithful Irreducible Modules, Frobenius Orbits, and Lemma 4.2

This module formalizes the module-theoretic and orbit-counting results for a semidirect product
$G = V \rtimes H$ where $V$ is a normal elementary abelian $p$-subgroup viewed as a faithful,
irreducible $H$-module under conjugation:

* `Papers.arxiv_2203_12704.isCyclic_of_isMulCommutative_faithful_irred`: Schur's lemma on the
  commuting endomorphism algebra and Lemma 0.5 of Manz–Wolf (an abelian group acting faithfully
  and irreducibly on a finite abelian group is cyclic).
* `Papers.arxiv_2203_12704.stabilizer_eq_bot_of_ne_one_of_isMulCommutative` and
  `Papers.arxiv_2203_12704.frobenius_acdSubfield_eq`: when $H$ is nontrivial abelian, $G = HV$
  is a Frobenius group with $|H| \mid (|V| - 1)$, $p \nmid |H|$,
  $\mathrm{Irr}_{k,p'}(G) = \mathrm{Irr}_k(G)$, and
  $$\mathrm{acd}_k(G) = \frac{|H|(|H : A^k(H)| + |V| - 1)}{|H||H : A^k(H)| + |V| - 1}.$$
* `Papers.arxiv_2203_12704.semidirect_irrSubfieldPPrime_card_and_sum`: Lemma 4.2 of the paper,
  expressing $|\mathrm{Irr}_{k,p'}(G)|$ and bounding
  $\sum_{\chi \in \mathrm{Irr}_{k,p'}(G)} \chi(1)$ when $H$ is nonabelian of odd order.

## Source correspondence

* Section 3 (lines 182–186, 203–209): `isCyclic_of_isMulCommutative_faithful_irred`,
  `stabilizer_eq_bot_of_ne_one_of_isMulCommutative`, `frobenius_acdSubfield_eq`.
* Section 4 (Lemma 4.2, lines 332–361): `semidirect_irrSubfieldPPrime_card_and_sum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_12704

/-! ### Faithful and irreducible conjugation modules -/

section ModulePredicates

variable {G : Type*} [Group G]

/-- Conjugation action of `H` on a normal subgroup `V` of `G`: `h` sends `v` to `h v h⁻¹`. -/
@[expose]
def conjSubgroupAct (V H : Subgroup G) [V.Normal] (h : H) (v : V) : V :=
  ⟨(h : G) * (v : G) * (h : G)⁻¹, ‹V.Normal›.conj_mem _ v.2 (h : G)⟩

/-- Coercion to `G` of `conjSubgroupAct V H h v`. -/
@[simp]
theorem conjSubgroupAct_apply (V H : Subgroup G) [V.Normal] (h : H) (v : V) :
    (conjSubgroupAct V H h v : G) = (h : G) * (v : G) * (h : G)⁻¹ :=
  rfl

/-- `H` acts faithfully by conjugation on the normal subgroup `V`. -/
@[expose]
def IsFaithfulConjAction (V H : Subgroup G) : Prop :=
  ∀ h : H, (∀ v : V, (h : G) * (v : G) * (h : G)⁻¹ = (v : G)) → h = 1

/-- `V` is an irreducible `H`-module under conjugation: no proper nontrivial subgroup of `V`
is preserved by conjugation by elements of `H`. -/
@[expose]
def IsIrredConjModule (V H : Subgroup G) [V.Normal] : Prop :=
  ∀ W : Subgroup V,
    (∀ (h : H) (w : V), w ∈ W → conjSubgroupAct V H h w ∈ W) → W = ⊥ ∨ W = ⊤

/-- `V` is a nontrivial elementary abelian `p`-group. -/
@[expose]
def IsElemAbelianPGroup (p : ℕ) (V : Subgroup G) : Prop :=
  Nontrivial V ∧ IsMulCommutative V ∧ ∀ v : V, v ^ p = 1

/-- Any finite nontrivial elementary abelian `p`-group has cardinality `p ^ a` with `1 ≤ a`. -/
theorem card_eq_prime_pow_of_isElemAbelianPGroup {p : ℕ} (hp : p.Prime)
    (V : Subgroup G) [Finite V] (hV : IsElemAbelianPGroup p V) :
    ∃ a : ℕ, 1 ≤ a ∧ Nat.card V = p ^ a := by
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p V := fun v ↦ ⟨1, by simpa using hV.2.2 v⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hpg
  have h1 : 1 < Nat.card V := Finite.one_lt_card_iff_nontrivial.mpr hV.1
  refine ⟨a, ?_, ha⟩
  by_contra hlt
  have ha0 : a = 0 := by omega
  rw [ha0, pow_zero] at ha
  omega

end ModulePredicates

/-! ### Schur's lemma and cyclicity of abelian faithful irreducible groups (Lemma 0.5) -/

section AbelianFaithfulIrred

variable {G : Type*} [Group G] (V H : Subgroup G) [V.Normal]

/-- The group automorphism of `V` given by conjugation by `h : H`. -/
@[expose]
def conjAutOfSubgroup (h : H) : V →* V where
  toFun := conjSubgroupAct V H h
  map_one' := by
    apply Subtype.ext
    simp [conjSubgroupAct]
  map_mul' x y := by
    apply Subtype.ext
    simp only [conjSubgroupAct, Subgroup.coe_mul]
    group

@[simp]
theorem conjAutOfSubgroup_apply (h : H) (v : V) :
    (conjAutOfSubgroup V H h v : G) = (h : G) * (v : G) * (h : G)⁻¹ := rfl

theorem conjAutOfSubgroup_mul (h₁ h₂ : H) (v : V) :
    conjAutOfSubgroup V H (h₁ * h₂) v =
      conjAutOfSubgroup V H h₁ (conjAutOfSubgroup V H h₂ v) := by
  apply Subtype.ext
  simp only [conjAutOfSubgroup_apply, Subgroup.coe_mul]
  group

/-- Endomorphisms of `V` that commute with the conjugation action of `H`. -/
@[expose]
def ConjCommEnd : Type _ :=
  { φ : V →* V // ∀ (h : H) (v : V), φ (conjSubgroupAct V H h v) = conjSubgroupAct V H h (φ v) }

/-- Central elements of `ConjCommEnd V H`, which form a finite field when `V` is finite abelian
and `H` acts irreducibly. -/
@[expose]
def CenterConjCommEnd : Type _ :=
  { φ : ConjCommEnd V H // ∀ ψ : ConjCommEnd V H, ∀ v : V, φ.1 (ψ.1 v) = ψ.1 (φ.1 v) }

private def conjEndOfSubgroup [IsMulCommutative H] (h : H) : CenterConjCommEnd V H :=
  ⟨⟨conjAutOfSubgroup V H h, fun k v ↦ by
      change conjAutOfSubgroup V H h (conjAutOfSubgroup V H k v) =
        conjAutOfSubgroup V H k (conjAutOfSubgroup V H h v)
      rw [← conjAutOfSubgroup_mul, ← conjAutOfSubgroup_mul, mul_comm' h k]⟩,
    fun ψ v ↦ (ψ.2 h v).symm⟩

private lemma conjCommEnd_bijective_of_ne_one [Finite V]
    (hirr : IsIrredConjModule V H) {φ : ConjCommEnd V H} (hne : φ.1 ≠ 1) :
    Function.Bijective φ.1 := by
  let _ : Fintype V := Fintype.ofFinite V
  have hker : φ.1.ker = ⊥ := by
    have hinv : ∀ (h : H) (w : V), w ∈ φ.1.ker → conjSubgroupAct V H h w ∈ φ.1.ker := by
      intro h w hw
      rw [MonoidHom.mem_ker] at hw ⊢
      rw [φ.2 h w, hw]
      apply Subtype.ext
      simp [conjSubgroupAct]
    rcases hirr φ.1.ker hinv with hbot | htop
    · exact hbot
    · exfalso
      apply hne
      ext v
      have hv : v ∈ φ.1.ker := htop ▸ Subgroup.mem_top v
      exact congrArg Subtype.val ((MonoidHom.mem_ker.mp hv).trans (MonoidHom.one_apply v).symm)
  have hinj : Function.Injective φ.1 := (MonoidHom.ker_eq_bot_iff φ.1).mp hker
  exact (Fintype.bijective_iff_injective_and_card φ.1).mpr ⟨hinj, rfl⟩

@[instance_reducible]
private noncomputable def centerConjCommEndInvAux [Finite V]
    (hirr : IsIrredConjModule V H) (a : CenterConjCommEnd V H) (hne1 : a.1.1 ≠ 1) :
    CenterConjCommEnd V H :=
  let e := Equiv.ofBijective a.1.1 (conjCommEnd_bijective_of_ne_one V H hirr hne1)
  ⟨⟨{ toFun := e.symm
      map_one' := e.injective (by
        rw [e.apply_symm_apply]
        exact (map_one a.1.1).symm)
      map_mul' := fun x y ↦ e.injective (by
        rw [e.apply_symm_apply]
        change x * y = a.1.1 (e.symm x * e.symm y)
        rw [map_mul]
        exact congrArg₂ (· * ·) (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm) },
    fun h v ↦ e.injective (by
      have h1 : e (e.symm (conjSubgroupAct V H h v)) = conjSubgroupAct V H h v :=
        e.apply_symm_apply _
      have h2 : e (conjSubgroupAct V H h (e.symm v)) = conjSubgroupAct V H h v := by
        change a.1.1 (conjSubgroupAct V H h (e.symm v)) = _
        rw [a.1.2]
        congr 1
        exact e.apply_symm_apply v
      exact h1.trans h2.symm)⟩,
    fun ψ v ↦ e.injective (by
      have h1 : e (e.symm (ψ.1 v)) = ψ.1 v := e.apply_symm_apply _
      have h2 : e (ψ.1 (e.symm v)) = ψ.1 v := by
        change a.1.1 (ψ.1 (e.symm v)) = _
        rw [a.2]
        congr 1
        exact e.apply_symm_apply v
      exact h1.trans h2.symm)⟩

@[instance_reducible]
private noncomputable def centerConjCommEndField [Finite V] [Nontrivial V]
    [IsMulCommutative V]
    (hirr : IsIrredConjModule V H) : Field (CenterConjCommEnd V H) := by
  classical
  let F := CenterConjCommEnd V H
  have hmul_comm : ∀ x y : V, x * y = y * x := IsMulCommutative.is_comm.comm
  let instZero : Zero F := ⟨⟨⟨1, fun _ _ ↦ by
      simp only [MonoidHom.one_apply]
      exact Subtype.ext (by simp [conjSubgroupAct])⟩,
    fun ψ v ↦ by
      change (1 : V →* V) (ψ.1 v) = ψ.1 ((1 : V →* V) v)
      simp only [MonoidHom.one_apply, map_one]⟩⟩
  let instOne : One F := ⟨⟨⟨MonoidHom.id V, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩⟩
  let instAdd : Add F := ⟨fun a b ↦
    ⟨⟨{ toFun := fun v ↦ a.1.1 v * b.1.1 v
        map_one' := by simp
        map_mul' := fun x y ↦ by
          simp only [map_mul]
          calc
            a.1.1 x * a.1.1 y * (b.1.1 x * b.1.1 y) =
                a.1.1 x * (a.1.1 y * b.1.1 x) * b.1.1 y := by group
            _ = a.1.1 x * (b.1.1 x * a.1.1 y) * b.1.1 y := by rw [hmul_comm (a.1.1 y) (b.1.1 x)]
            _ = a.1.1 x * b.1.1 x * (a.1.1 y * b.1.1 y) := by group },
      fun h v ↦ by
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, a.1.2, b.1.2]
        apply Subtype.ext
        simp only [conjSubgroupAct, Subgroup.coe_mul]
        group⟩,
      fun ψ v ↦ by
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_mul, a.2 ψ v, b.2 ψ v]⟩⟩
  let instNeg : Neg F := ⟨fun a ↦
    ⟨⟨{ toFun := fun v ↦ (a.1.1 v)⁻¹
        map_one' := by simp
        map_mul' := fun x y ↦ by
          simp only [map_mul, mul_inv_rev, hmul_comm] },
      fun h v ↦ by
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, a.1.2]
        apply Subtype.ext
        simp only [conjSubgroupAct, Subgroup.coe_inv]
        group⟩,
      fun ψ v ↦ by
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_inv, a.2 ψ v]⟩⟩
  let instMul : Mul F := ⟨fun a b ↦
    ⟨⟨a.1.1.comp b.1.1, fun h v ↦ by
        simp only [MonoidHom.comp_apply, b.1.2, a.1.2]⟩,
      fun ψ v ↦ by
        change a.1.1 (b.1.1 (ψ.1 v)) = ψ.1 (a.1.1 (b.1.1 v))
        rw [b.2 ψ v, a.2 ψ (b.1.1 v)]⟩⟩
  have hF_ext : ∀ {a b : F}, (∀ v : V, a.1.1 v = b.1.1 v) → a = b := fun h ↦
    Subtype.ext (Subtype.ext (MonoidHom.ext h))
  let instInv : Inv F := ⟨fun a ↦
    if ha : a.1.1 = 1 then instZero.zero else centerConjCommEndInvAux V H hirr a ha⟩
  exact
    { toAdd := instAdd
      add_assoc := fun a b c ↦ hF_ext fun v ↦ mul_assoc _ _ _
      toZero := instZero
      zero_add := fun a ↦ hF_ext fun v ↦ one_mul _
      add_zero := fun a ↦ hF_ext fun v ↦ mul_one _
      nsmul := nsmulRec
      toNeg := instNeg
      neg_add_cancel := fun a ↦ hF_ext fun v ↦ inv_mul_cancel _
      zsmul := zsmulRec
      add_comm := fun a b ↦ hF_ext fun v ↦ hmul_comm _ _
      toMul := instMul
      mul_assoc := fun a b c ↦ hF_ext fun v ↦ rfl
      toOne := instOne
      one_mul := fun a ↦ hF_ext fun v ↦ rfl
      mul_one := fun a ↦ hF_ext fun v ↦ rfl
      npow := npowRec
      left_distrib := fun a b c ↦ hF_ext fun v ↦ map_mul a.1.1 _ _
      right_distrib := fun a b c ↦ hF_ext fun v ↦ rfl
      zero_mul := fun a ↦ hF_ext fun v ↦ rfl
      mul_zero := fun a ↦ hF_ext fun v ↦ map_one a.1.1
      mul_comm := fun a b ↦ hF_ext fun v ↦ a.2 b.1 v
      exists_pair_ne := ⟨instZero.zero, instOne.one, fun h01 ↦ by
        obtain ⟨v, w, hvw⟩ := ‹Nontrivial V›.exists_pair_ne
        have hv : instZero.zero.1.1 v = instOne.one.1.1 v := congrArg (fun f : F ↦ f.1.1 v) h01
        have hw : instZero.zero.1.1 w = instOne.one.1.1 w := congrArg (fun f : F ↦ f.1.1 w) h01
        exact hvw (hv.symm.trans hw)⟩
      toInv := instInv
      inv_zero := dite_eq_left rfl
      mul_inv_cancel := fun a ha ↦ by
        have hne1 : a.1.1 ≠ 1 := fun h1 ↦ ha (Subtype.ext (Subtype.ext h1))
        have hinv : instInv.inv a = centerConjCommEndInvAux V H hirr a hne1 := dite_eq_right hne1
        apply hF_ext
        intro v
        change a.1.1 ((instInv.inv a).1.1 v) = v
        rw [hinv]
        let e := Equiv.ofBijective a.1.1 (conjCommEnd_bijective_of_ne_one V H hirr hne1)
        exact e.apply_symm_apply v
      nnqsmul := _
      nnqsmul_def := fun _ _ ↦ rfl
      qsmul := _
      qsmul_def := fun _ _ ↦ rfl }

/-- When `V` is finite nontrivial abelian and `H` is abelian acting faithfully and irreducibly
on `V` by conjugation, `H` is cyclic (Lemma 0.5 of Manz–Wolf). -/
theorem isCyclic_of_isMulCommutative_faithful_irred [Finite V] [Nontrivial V]
    [IsMulCommutative V] [IsMulCommutative H]
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H) :
    IsCyclic H := by
  classical
  let F := CenterConjCommEnd V H
  let _ : Field F := centerConjCommEndField V H hirr
  have hF_ext : ∀ {a b : F}, (∀ v : V, a.1.1 v = b.1.1 v) → a = b := fun h ↦
    Subtype.ext (Subtype.ext (MonoidHom.ext h))
  have _ : Finite F := by
    have hinj : Function.Injective (fun a : F ↦ (a.1.1 : V → V)) := fun a b h ↦
      Subtype.ext (Subtype.ext (DFunLike.coe_injective h))
    exact Finite.of_injective _ hinj
  let emb : H →* Fˣ :=
    { toFun := fun h ↦
        { val := conjEndOfSubgroup V H h
          inv := conjEndOfSubgroup V H h⁻¹
          val_inv := hF_ext fun v ↦ by
            change conjAutOfSubgroup V H h (conjAutOfSubgroup V H h⁻¹ v) = v
            rw [← conjAutOfSubgroup_mul, mul_inv_cancel]
            apply Subtype.ext
            simp [conjAutOfSubgroup, conjSubgroupAct]
          inv_val := hF_ext fun v ↦ by
            change conjAutOfSubgroup V H h⁻¹ (conjAutOfSubgroup V H h v) = v
            rw [← conjAutOfSubgroup_mul, inv_mul_cancel]
            apply Subtype.ext
            simp [conjAutOfSubgroup, conjSubgroupAct] }
      map_one' := by
        apply Units.ext
        exact hF_ext fun v ↦ by
          dsimp [conjEndOfSubgroup, conjAutOfSubgroup, conjSubgroupAct]
          simp only [mul_one, inv_one]
          exact Subtype.ext (one_mul (v : G))
      map_mul' := fun h₁ h₂ ↦ by
        apply Units.ext
        exact hF_ext fun v ↦ conjAutOfSubgroup_mul V H h₁ h₂ v }
  have hemb_inj : Function.Injective emb := by
    intro h₁ h₂ heq
    have h12 : h₁⁻¹ * h₂ = 1 := hfaith (h₁⁻¹ * h₂) fun v ↦ by
      have hv : (h₁ : G) * (v : G) * (h₁ : G)⁻¹ = (h₂ : G) * (v : G) * (h₂ : G)⁻¹ :=
        congrArg (fun u : Fˣ ↦ (u.val.1.1 v : G)) heq
      calc
        ((h₁⁻¹ * h₂ : H) : G) * (v : G) * ((h₁⁻¹ * h₂ : H) : G)⁻¹ =
            (h₁ : G)⁻¹ * ((h₂ : G) * (v : G) * (h₂ : G)⁻¹) * (h₁ : G) := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          group
        _ = (h₁ : G)⁻¹ * ((h₁ : G) * (v : G) * (h₁ : G)⁻¹) * (h₁ : G) := by rw [← hv]
        _ = (v : G) := by group
    exact mul_left_cancel (a := h₁⁻¹) ((inv_mul_cancel h₁).trans h12.symm)
  let e : H ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
    ⟨fun a b hab ↦ hemb_inj (congrArg Subtype.val hab), emb.rangeRestrict_surjective⟩
  obtain ⟨r₀, hr₀⟩ := IsCyclic.exists_generator (α := emb.range)
  refine ⟨⟨e.symm r₀, fun h ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := hr₀ (e h)
  dsimp only at hk ⊢
  exact ⟨k, by rw [← map_zpow, hk, e.symm_apply_apply]⟩

/-- When `H` is abelian acting faithfully and irreducibly on a finite abelian `V`, every
nontrivial linear character `φ : V →* ℂˣ` (`φ ≠ 1`) has trivial stabilizer in `H`. -/
theorem stabilizer_eq_bot_of_ne_one_of_isMulCommutative [Finite V]
    [IsMulCommutative V] [IsMulCommutative H]
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H)
    {φ : V →* ℂˣ} (hφ : φ ≠ 1) :
    let _ := conjLinearCharMulAction V H
    MulAction.stabilizer H φ = ⊥ := by
  classical
  let _ := conjLinearCharMulAction V H
  rw [eq_bot_iff]
  intro h hh
  rw [Subgroup.mem_bot]
  by_contra hh1
  have hmul_comm : ∀ x y : V, x * y = y * x := IsMulCommutative.is_comm.comm
  let ψ : V →* V :=
    { toFun := fun v ↦ conjSubgroupAct V H h v * v⁻¹
      map_one' := by
        apply Subtype.ext
        simp [conjSubgroupAct]
      map_mul' := fun x y ↦ by
        have hmap : conjSubgroupAct V H h (x * y) =
            conjSubgroupAct V H h x * conjSubgroupAct V H h y :=
          map_mul (conjAutOfSubgroup V H h) x y
        rw [hmap, mul_inv_rev]
        calc
          conjSubgroupAct V H h x * conjSubgroupAct V H h y * (y⁻¹ * x⁻¹) =
              conjSubgroupAct V H h x * (conjSubgroupAct V H h y * y⁻¹) * x⁻¹ := by group
          _ = conjSubgroupAct V H h x * ((conjSubgroupAct V H h y * y⁻¹) * x⁻¹) := by
            rw [mul_assoc (conjSubgroupAct V H h x)]
          _ = conjSubgroupAct V H h x * (x⁻¹ * (conjSubgroupAct V H h y * y⁻¹)) := by
            rw [hmul_comm (conjSubgroupAct V H h y * y⁻¹) x⁻¹]
          _ = (conjSubgroupAct V H h x * x⁻¹) * (conjSubgroupAct V H h y * y⁻¹) := by group }
  have hψ_comm : ∀ (k : H) (v : V), ψ (conjSubgroupAct V H k v) = conjSubgroupAct V H k (ψ v) := by
    intro k v
    apply Subtype.ext
    dsimp [ψ, conjSubgroupAct]
    have hhk : (h : G) * (k : G) = (k : G) * (h : G) := by
      have hk := congrArg Subtype.val (mul_comm' h k)
      simpa using hk
    calc
      (h : G) * ((k : G) * (v : G) * (k : G)⁻¹) * (h : G)⁻¹ * ((k : G) * (v : G) * (k : G)⁻¹)⁻¹ =
          ((h : G) * (k : G)) * (v : G) * ((h : G) * (k : G))⁻¹ *
            ((k : G) * (v : G)⁻¹ * (k : G)⁻¹) := by group
      _ = ((k : G) * (h : G)) * (v : G) * ((k : G) * (h : G))⁻¹ *
            ((k : G) * (v : G)⁻¹ * (k : G)⁻¹) := by rw [hhk]
      _ = (k : G) * ((h : G) * (v : G) * (h : G)⁻¹ * (v : G)⁻¹) * (k : G)⁻¹ := by group
  have hψ_ne1 : ψ ≠ 1 := by
    intro h1
    apply hh1
    refine hfaith h fun v ↦ ?_
    have hv := congrArg (fun f : V →* V ↦ f v) h1
    dsimp [ψ, conjSubgroupAct] at hv
    have hv' := congrArg Subtype.val hv
    simp only [OneMemClass.coe_one] at hv'
    exact mul_inv_eq_one.mp hv'
  let ψEnd : ConjCommEnd V H := ⟨ψ, hψ_comm⟩
  have hψ_surj : Function.Surjective ψ :=
    (conjCommEnd_bijective_of_ne_one V H hirr (φ := ψEnd) hψ_ne1).2
  apply hφ
  ext v
  obtain ⟨w, rfl⟩ := hψ_surj v
  dsimp [ψ]
  rw [map_mul, map_inv]
  have hstab := MulAction.mem_stabilizer_iff.mp hh
  have hinv_stab : h⁻¹ • φ = φ := by
    have hact := congrArg (h⁻¹ • ·) hstab
    rw [inv_smul_smul] at hact
    exact hact.symm
  have hw := congrFun (congrArg DFunLike.coe hinv_stab) w
  have hsmul_w : (h⁻¹ • φ) w = φ (conjSubgroupAct V H h w) := by
    rw [conjLinearCharMulAction_smul_apply]
    exact congrArg φ (Subtype.ext (by simp [conjSubgroupAct]))
  rw [← hsmul_w, hw, mul_inv_cancel]
  rfl

end AbelianFaithfulIrred

private lemma irrSet_comp_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (e : G₁ ≃* G₂) {γ : G₂ → ℂ} (hγ : γ ∈ irrSet G₂) :
    (fun x : G₁ ↦ γ (e x)) ∈ irrSet G₁ := by
  rcases TauCeti.mem_irreducibleCharacters_iff.mp (mem_irrSet_iff.mp hγ) with
    ⟨d, σ, hσ_irr, hσ_eq⟩
  rw [mem_irrSet_iff]
  refine TauCeti.mem_irreducibleCharacters_iff.mpr ⟨d, σ.comp e.toMonoidHom, ?_, ?_⟩
  · have hnt : Nontrivial (Subrepresentation (σ.comp e.toMonoidHom)) := by
      refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
      have hsub : (⊥ : Submodule ℂ (Fin d → ℂ)) = ⊤ :=
        congrArg Subrepresentation.toSubmodule h
      have hbot_top : (⊥ : Subrepresentation σ) = ⊤ := Subrepresentation.ext hsub
      obtain ⟨W₁, W₂, hne⟩ :=
        (inferInstance : Nontrivial (Subrepresentation σ)).exists_pair_ne
      rcases hσ_irr.eq_bot_or_eq_top W₁ with rfl | rfl <;>
        rcases hσ_irr.eq_bot_or_eq_top W₂ with rfl | rfl <;>
        simp_all
    exact @IsSimpleOrder.mk (Subrepresentation (σ.comp e.toMonoidHom)) _ _ hnt fun W ↦ by
      let W₀ : Subrepresentation σ :=
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := fun g v hv ↦ by
            have hmem := W.apply_mem_toSubmodule (e.symm g) hv
            simpa using hmem }
      rcases hσ_irr.eq_bot_or_eq_top W₀ with hbot | htop
      · left
        have hsub : W₀.toSubmodule = (⊥ : Subrepresentation σ).toSubmodule :=
          congrArg Subrepresentation.toSubmodule hbot
        exact Subrepresentation.ext hsub
      · right
        have hsub : W₀.toSubmodule = (⊤ : Subrepresentation σ).toSubmodule :=
          congrArg Subrepresentation.toSubmodule htop
        exact Subrepresentation.ext hsub
  · ext x
    exact congrFun hσ_eq (e x)

private lemma charDeg_comp_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (e : G₁ ≃* G₂) {γ : G₂ → ℂ} (hγ : γ ∈ irrSet G₂) :
    charDeg (fun x : G₁ ↦ γ (e x)) = charDeg γ := by
  apply @Nat.cast_injective ℂ
  rw [natCast_charDeg (mem_irrSet_iff.mp (irrSet_comp_mulEquiv e hγ)),
    natCast_charDeg (mem_irrSet_iff.mp hγ)]
  simp

private lemma smul_one_conjLinearChar {G : Type*} [Group G] (V H : Subgroup G) [V.Normal] (h : H) :
    let _ := conjLinearCharMulAction V H
    h • (1 : V →* ℂˣ) = 1 :=
  MonoidHom.ext fun _ ↦ Units.ext (by simp [conjLinearCharMulAction_smul_apply])

/-! ### Frobenius average formula when `H` is nontrivial abelian -/

section FrobeniusFormula

/-- The closed-form rational expression
$$\frac{|H|(|H : A^k(H)| + q - 1)}{|H||H : A^k(H)| + q - 1}$$
for $\mathrm{acd}_k(G)$ in a Frobenius group $G = V \rtimes H$ with $|V| = q$. -/
@[expose]
noncomputable def frobeniusSubfieldAvg (h l q : ℕ) : ℝ :=
  (h * (l + q - 1) : ℝ) / (h * l + q - 1 : ℝ)

/-- Definitional expansion of `frobeniusSubfieldAvg`. -/
theorem frobeniusSubfieldAvg_def (h l q : ℕ) :
    frobeniusSubfieldAvg h l q = (h * (l + q - 1) : ℝ) / (h * l + q - 1 : ℝ) :=
  rfl

/-- In a semidirect product `G = V ⋊ H` where `H` is nontrivial abelian acting faithfully and
irreducibly on the elementary abelian `p`-group `V`, and `k : Subfield ℂ` contains a primitive
`p`-th root of unity, we have `|H| ∣ |V| - 1`, `¬ p ∣ |H|`,
`irrSubfieldPPrime k p G = irrSubfield k G`, `acdSubfieldPPrime k p G = acdSubfield k G`, and
`acdSubfield k G = frobeniusSubfieldAvg (Nat.card H) (charKernelSubfield k H).index (Nat.card V)`.
-/
theorem frobenius_acdSubfield_eq {G : Type*} [Group G] [Finite G]
    (V H : Subgroup G) [V.Normal] (hVH : V.IsComplement' H)
    {p : ℕ} (hp : p.Prime) (hV : IsElemAbelianPGroup p V)
    [Nontrivial H] [IsMulCommutative H]
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H)
    (k : Subfield ℂ) (hk : ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧ ζ ∈ k) :
    Nat.card H ∣ Nat.card V - 1 ∧
      ¬ p ∣ Nat.card H ∧
      irrSubfieldPPrime k p G = irrSubfield k G ∧
      acdSubfieldPPrime k p G = acdSubfield k G ∧
      acdSubfield k G =
        frobeniusSubfieldAvg (Nat.card H) (charKernelSubfield k H).index (Nat.card V) := by
  classical
  have : Nontrivial V := hV.1
  have : IsMulCommutative V := hV.2.1
  let _ := conjLinearCharMulAction V H
  let Ω := Quotient (MulAction.orbitRel H (V →* ℂˣ))
  have hfin_hom : Finite (V →* ℂˣ) := by
    have hcard := card_mulHom_units_eq_card V
    exact Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (V →* ℂˣ) := Fintype.ofFinite (V →* ℂˣ)
  let ω₀ : Ω := Quotient.mk'' (1 : V →* ℂˣ)
  have hstab1 : ∀ {φ : V →* ℂˣ}, φ = 1 → MulAction.stabilizer H φ = ⊤ := by
    rintro φ rfl
    ext h
    exact ⟨fun _ ↦ Subgroup.mem_top h, fun _ ↦ smul_one_conjLinearChar V H h⟩
  have hout_ω₀ : Quotient.out ω₀ = (1 : V →* ℂˣ) := by
    obtain ⟨h, hh⟩ := Quotient.exact' (Quotient.out_eq' ω₀)
    exact hh.symm.trans (smul_one_conjLinearChar V H h)
  have horb_card_ne : ∀ ω : Ω, ω ≠ ω₀ →
      Nat.card (MulAction.orbit H (Quotient.out ω)) = Nat.card H := by
    intro ω hne
    have hout_ne1 : Quotient.out ω ≠ 1 := by
      intro h1
      apply hne
      rw [← Quotient.out_eq' ω, h1]
    have hstab_bot := stabilizer_eq_bot_of_ne_one_of_isMulCommutative V H hfaith hirr hout_ne1
    have horb := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H (Quotient.out ω))
    rw [horb, hstab_bot]
    exact Nat.card_congr (QuotientGroup.quotientBot (G := H)).toEquiv
  have horb_sum : ∑ ω : Ω, Nat.card (MulAction.orbit H (Quotient.out ω)) =
      Nat.card (V →* ℂˣ) := by
    have hbij : (Σ ω : Ω, MulAction.orbit H (Quotient.out ω)) ≃ (V →* ℂˣ) :=
      { toFun p := p.2.1
        invFun φ := ⟨Quotient.mk'' φ, ⟨φ, by
          obtain ⟨h, hh⟩ := Quotient.exact' (Quotient.out_eq' (Quotient.mk'' φ : Ω))
          refine ⟨h⁻¹, ?_⟩
          dsimp only
          rw [← hh, inv_smul_smul]⟩⟩
        left_inv := by
          rintro ⟨ω, φ, hφ⟩
          have hq : (Quotient.mk'' φ : Ω) = ω :=
            (Quotient.sound' hφ).trans (Quotient.out_eq' ω)
          subst hq
          rfl
        right_inv _ := rfl }
    have hc := Nat.card_congr hbij
    rwa [Nat.card_sigma] at hc
  have horb_ω₀ : Nat.card (MulAction.orbit H (Quotient.out ω₀)) = 1 := by
    rw [hout_ω₀]
    have hsub : MulAction.orbit H (1 : V →* ℂˣ) = {1} := by
      ext φ
      simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h, hh⟩ ↦ hh ▸ smul_one_conjLinearChar V H h,
        fun h1 ↦ ⟨1, h1 ▸ one_smul (↥H) (1 : V →* ℂˣ)⟩⟩
    rw [hsub]
    simp
  have hsplit_hom : Nat.card V = 1 + (Finset.univ.erase ω₀).card * Nat.card H := by
    have h1 := horb_sum
    rw [card_mulHom_units_eq_card V, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀),
      horb_ω₀] at h1
    have hrest : ∑ ω ∈ Finset.univ.erase ω₀, Nat.card (MulAction.orbit H (Quotient.out ω)) =
        (Finset.univ.erase ω₀).card * Nat.card H := by
      rw [Finset.sum_congr rfl fun ω hω ↦ horb_card_ne ω (Finset.ne_of_mem_erase hω)]
      simp [Finset.sum_const, smul_eq_mul]
    omega
  have hH_dvd : Nat.card H ∣ Nat.card V - 1 :=
    ⟨(Finset.univ.erase ω₀).card, by rw [mul_comm]; omega⟩
  obtain ⟨a, ha_pos, ha_card⟩ := card_eq_prime_pow_of_isElemAbelianPGroup hp V hV
  have hp_not_dvd_H : ¬ p ∣ Nat.card H := by
    intro hpdvd
    have hp_dvd_V : p ∣ Nat.card V := ha_card ▸ dvd_pow_self p (by omega)
    have hp_dvd_sub : p ∣ Nat.card V - 1 := dvd_trans hpdvd hH_dvd
    have hV_ge : 1 ≤ Nat.card V := Nat.card_pos
    have hp_dvd_1 : p ∣ 1 := (Nat.dvd_add_iff_right hp_dvd_sub).mpr
      (by rwa [Nat.sub_add_cancel hV_ge])
    exact hp.not_dvd_one hp_dvd_1
  let f : (p : (ω : Ω) × irrSet (MulAction.stabilizer H (Quotient.out ω))) → (G → ℂ) :=
    fun p ↦ indSemidirectChar V H hVH (Quotient.out p.1) p.2.1
  have hf_inj : Function.Injective f := by
    rintro ⟨ω₁, θ₁, hθ₁⟩ ⟨ω₂, θ₂, hθ₂⟩ heq
    have hω : ω₁ = ω₂ := by
      by_contra hne
      have horb : MulAction.orbit H (Quotient.out ω₁) ≠ MulAction.orbit H (Quotient.out ω₂) := by
        intro horb_eq
        obtain ⟨h, hh⟩ := MulAction.orbit_eq_iff.mp horb_eq
        apply hne
        rw [← Quotient.out_eq' ω₁, ← Quotient.out_eq' ω₂]
        exact Quotient.sound' ⟨h, hh⟩
      have horth1 := sum_inv_mul_indSemidirectChar_eq_of_eq V H hVH (Quotient.out ω₁) hθ₁ 1
      have horth2 := sum_inv_mul_indSemidirectChar_eq_zero_of_orbit_ne V H hVH horb θ₂
      have hsum_eq :
          (∑ v : V, (((Quotient.out ω₁) v)⁻¹ : ℂ) *
            indSemidirectChar V H hVH (Quotient.out ω₁) θ₁
              ((v : G) * (((1 : MulAction.stabilizer H (Quotient.out ω₁)).1 : H) : G))) =
          (∑ v : V, (((Quotient.out ω₁) v)⁻¹ : ℂ) *
            indSemidirectChar V H hVH (Quotient.out ω₂) θ₂ (v : G)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hv1 : (v : G) * (((1 : MulAction.stabilizer H (Quotient.out ω₁)).1 : H) : G) =
            (v : G) := by simp
        have heq' := congrFun heq (v : G)
        dsimp [f] at heq'
        rw [hv1, heq']
      rw [horth1, horth2] at hsum_eq
      have hcard_ne : (Nat.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hθ1_one : θ₁ 1 = 0 := (mul_eq_zero.mp hsum_eq).resolve_left hcard_ne
      have hdeg_pos : 0 < charDeg θ₁ := charDeg_pos (mem_irrSet_iff.mp hθ₁)
      have hdeg_zero : (charDeg θ₁ : ℂ) = 0 := by
        rw [natCast_charDeg (mem_irrSet_iff.mp hθ₁), hθ1_one]
      exact hdeg_pos.ne' (Nat.cast_injective (hdeg_zero.trans Nat.cast_zero.symm))
    subst hω
    suffices hθ_eq : θ₁ = θ₂ by
      subst hθ_eq
      rfl
    ext t
    have horth1 := sum_inv_mul_indSemidirectChar_eq_of_eq V H hVH (Quotient.out ω₁) hθ₁ t
    have horth2 := sum_inv_mul_indSemidirectChar_eq_of_eq V H hVH (Quotient.out ω₁) hθ₂ t
    have hsum_eq :
        (∑ v : V, (((Quotient.out ω₁) v)⁻¹ : ℂ) *
          indSemidirectChar V H hVH (Quotient.out ω₁) θ₁ ((v : G) * ((t.1 : H) : G))) =
        (∑ v : V, (((Quotient.out ω₁) v)⁻¹ : ℂ) *
          indSemidirectChar V H hVH (Quotient.out ω₁) θ₂ ((v : G) * ((t.1 : H) : G))) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have heq' := congrFun heq ((v : G) * ((t.1 : H) : G))
      dsimp [f] at heq'
      rw [heq']
    rw [horth1, horth2] at hsum_eq
    have hcard_ne : (Nat.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact mul_left_cancel₀ hcard_ne hsum_eq
  have hirr_eq : irrSubfieldPPrime k p G = irrSubfield k G := by
    ext χ
    simp only [mem_irrSubfieldPPrime_iff, mem_irrSubfield_iff]
    refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
    rw [← mem_irrSet_iff, irrSet_eq_image_sigma_indSemidirectChar V H hVH] at h1
    rcases Finset.mem_image.mp h1 with ⟨⟨ω, θ, hθ⟩, _, rfl⟩
    rw [charDeg_indSemidirectChar V H hVH (Quotient.out ω) hθ]
    by_cases hω : ω = ω₀
    · subst hω
      have hT_top : MulAction.stabilizer H (Quotient.out ω₀) = ⊤ := hstab1 hout_ω₀
      have hidx1 : (MulAction.stabilizer H (Quotient.out ω₀)).index = 1 := by
        rw [hT_top]
        exact Subgroup.index_top
      have hdeg1 : charDeg θ = 1 := by
        have : IsMulCommutative (MulAction.stabilizer H (Quotient.out ω₀)) :=
          ⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : H) (b : H))⟩⟩
        exact charDeg_eq_one_of_isMulCommutative hθ
      rw [hidx1, hdeg1, mul_one]
      exact hp.not_dvd_one
    · have hout_ne1 : Quotient.out ω ≠ 1 := fun h1 ↦ hω (by rw [← Quotient.out_eq' ω, h1])
      have hT_bot := stabilizer_eq_bot_of_ne_one_of_isMulCommutative V H hfaith hirr hout_ne1
      have hidxH : (MulAction.stabilizer H (Quotient.out ω)).index = Nat.card H := by
        rw [hT_bot, Subgroup.index_bot]
      have hdeg1 : charDeg θ = 1 := by
        have : IsMulCommutative (MulAction.stabilizer H (Quotient.out ω)) :=
          ⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : H) (b : H))⟩⟩
        exact charDeg_eq_one_of_isMulCommutative hθ
      rw [hidxH, hdeg1, mul_one]
      exact hp_not_dvd_H
  have hacd_pprime_eq : acdSubfieldPPrime k p G = acdSubfield k G := by
    simp [acdSubfieldPPrime_def, acdSubfield_def, hirr_eq]
  let S := Finset.univ.filter (fun x : (ω : Ω) × irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
    f x ∈ irrSubfieldPPrime k p G)
  have hS_image : S.image f = irrSubfieldPPrime k p G := by
    ext χ
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx_mem, rfl⟩
      exact hx_mem
    · intro hχ
      have hχ_irr : χ ∈ irrSet G := mem_irrSet_iff.mpr (mem_irrSubfieldPPrime_iff.mp hχ).1
      rw [irrSet_eq_image_sigma_indSemidirectChar V H hVH] at hχ_irr
      rcases Finset.mem_image.mp hχ_irr with ⟨x, _, rfl⟩
      exact ⟨x, hχ, rfl⟩
  have hcard_irr : (irrSubfieldPPrime k p G).card =
      (charKernelSubfield k H).index + (Finset.univ.erase ω₀).card := by
    rw [← hS_image, Finset.card_image_of_injective _ hf_inj]
    have hS_sigma : S.card = ∑ ω : Ω,
        (Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
          f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G)).card := by
      simp only [S, Finset.card_filter, Fintype.sum_sigma]
    rw [hS_sigma, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀)]
    have hω₀_term :
        (Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω₀)) ↦
          f ⟨ω₀, θ⟩ ∈ irrSubfieldPPrime k p G)).card = (charKernelSubfield k H).index := by
      let T₀ := MulAction.stabilizer H (Quotient.out ω₀)
      have hT₀_top : T₀ = ⊤ := hstab1 hout_ω₀
      let eT₀ : T₀ ≃* H := (MulEquiv.subgroupCongr hT₀_top).trans Subgroup.topEquiv
      have hbij : (Finset.univ.filter (fun θ : irrSet T₀ ↦
          f ⟨ω₀, θ⟩ ∈ irrSubfieldPPrime k p G)).card = (irrSubfield k H).card := by
        refine Finset.card_bij
          (fun θ _ ↦ fun h ↦ θ.1 (eT₀.symm h))
          (fun θ hθ ↦ ?_)
          (fun θ₁ _ θ₂ _ heq ↦ ?_)
          (fun γ hγ ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hθ
          rw [indSemidirectChar_mem_irrSubfieldPPrime_iff V H hVH hp hV.2.2 k hk
            (Quotient.out ω₀) θ.2] at hθ
          rcases mem_irrSubfieldPPrime_iff.mp hθ.1 with ⟨hirr_θ, hk_θ, _⟩
          exact mem_irrSubfield_iff.mpr
            ⟨mem_irrSet_iff.mp (irrSet_comp_mulEquiv eT₀.symm (mem_irrSet_iff.mpr hirr_θ)),
              fun h ↦ hk_θ (eT₀.symm h)⟩
        · apply Subtype.ext
          ext t
          have h := congrFun heq (eT₀ t)
          simpa using h
        · rcases mem_irrSubfield_iff.mp hγ with ⟨hirr_γ, hk_γ⟩
          have hirr_θ : (fun t : T₀ ↦ γ (eT₀ t)) ∈ irrSet T₀ :=
            irrSet_comp_mulEquiv eT₀ (mem_irrSet_iff.mpr hirr_γ)
          refine ⟨⟨fun t : T₀ ↦ γ (eT₀ t), hirr_θ⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
            rw [indSemidirectChar_mem_irrSubfieldPPrime_iff V H hVH hp hV.2.2 k hk
              (Quotient.out ω₀) hirr_θ]
            have hT₀_idx : T₀.index = 1 := by
              rw [hT₀_top]
              exact Subgroup.index_top
            refine ⟨mem_irrSubfieldPPrime_iff.mpr ⟨mem_irrSet_iff.mp hirr_θ,
              fun t ↦ hk_γ (eT₀ t), ?_⟩, ?_⟩
            · have : IsMulCommutative T₀ :=
                ⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : H) (b : H))⟩⟩
              rw [charDeg_eq_one_of_isMulCommutative hirr_θ]
              exact hp.not_dvd_one
            · rw [hT₀_idx]
              exact hp.not_dvd_one
          · ext h
            simp
      have hlin_H : (irrSubfield k H).filter (fun χ ↦ charDeg χ = 1) = irrSubfield k H := by
        ext χ
        simp only [Finset.mem_filter, mem_irrSubfield_iff, and_iff_left_iff_imp]
        intro hχ
        exact charDeg_eq_one_of_isMulCommutative (mem_irrSet_iff.mpr hχ.1)
      rw [hbij, ← hlin_H, card_irrSubfield_linear_eq_index]
    have hrest_terms : ∀ ω ∈ Finset.univ.erase ω₀,
        (Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
          f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G)).card = 1 := by
      intro ω hω
      have hout_ne1 : Quotient.out ω ≠ 1 :=
        fun h1 ↦ Finset.ne_of_mem_erase hω (by rw [← Quotient.out_eq' ω, h1])
      have hT_bot := stabilizer_eq_bot_of_ne_one_of_isMulCommutative V H hfaith hirr hout_ne1
      let T := MulAction.stabilizer H (Quotient.out ω)
      have hT_card1 : Nat.card T = 1 := by
        dsimp [T]
        rw [hT_bot]
        exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
      have hT_idx : T.index = Nat.card H := by
        dsimp [T]
        rw [hT_bot, Subgroup.index_bot]
      have hfilter_eq : (Finset.univ.filter (fun θ : irrSet T ↦
          f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G)) = Finset.univ := by
        ext θ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, f]
        rw [indSemidirectChar_mem_irrSubfieldPPrime_iff V H hVH hp hV.2.2 k hk
          (Quotient.out ω) θ.2, hT_idx]
        refine ⟨mem_irrSubfieldPPrime_iff.mpr ⟨mem_irrSet_iff.mp θ.2, fun t ↦ ?_, ?_⟩,
          hp_not_dvd_H⟩
        · have ht1 : t = 1 := by
            apply Subtype.ext
            have ht_mem : (t : H) ∈ (⊥ : Subgroup H) := hT_bot ▸ t.2
            exact Subgroup.mem_bot.mp ht_mem
          subst ht1
          have hdeg1 : charDeg θ.1 = 1 := by
            have : IsMulCommutative T :=
              ⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : H) (b : H))⟩⟩
            exact charDeg_eq_one_of_isMulCommutative θ.2
          have h1 : θ.1 1 = 1 := by
            have hc := natCast_charDeg (mem_irrSet_iff.mp θ.2)
            rw [hdeg1, Nat.cast_one] at hc
            exact hc.symm
          rw [h1]
          exact k.one_mem
        · have : IsMulCommutative T :=
            ⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : H) (b : H))⟩⟩
          rw [charDeg_eq_one_of_isMulCommutative θ.2]
          exact hp.not_dvd_one
      rw [hfilter_eq, Finset.card_univ, Fintype.card_coe]
      have hsq := sum_charDeg_sq_eq_card T
      rw [hT_card1] at hsq
      have hpos_sum : (irrSet T).card ≤ ∑ χ ∈ irrSet T, charDeg χ ^ 2 := by
        calc
          (irrSet T).card = ∑ _ ∈ irrSet T, 1 := by simp
          _ ≤ ∑ χ ∈ irrSet T, charDeg χ ^ 2 := by
            refine Finset.sum_le_sum fun χ hχ ↦ ?_
            have hp_deg := charDeg_pos (mem_irrSet_iff.mp hχ)
            nlinarith
      have hne_empty : (irrSet T).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hsq
        omega
      have hpos1 : 1 ≤ (irrSet T).card := Finset.card_pos.mpr hne_empty
      linarith
    rw [hω₀_term, Finset.sum_congr rfl hrest_terms]
    simp
  have hsum_irr : ∑ χ ∈ irrSubfieldPPrime k p G, charDeg χ =
      (charKernelSubfield k H).index + (Finset.univ.erase ω₀).card * Nat.card H := by
    rw [← hS_image, Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)]
    have hS_sum : ∑ x ∈ S, charDeg (f x) = ∑ ω : Ω,
        ∑ θ ∈ Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
          f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G), charDeg (f ⟨ω, θ⟩) := by
      simp only [S, Finset.sum_filter, Fintype.sum_sigma]
    rw [hS_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀)]
    have hω₀_sum :
        (∑ θ ∈ Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω₀)) ↦
          f ⟨ω₀, θ⟩ ∈ irrSubfieldPPrime k p G), charDeg (f ⟨ω₀, θ⟩)) =
          (charKernelSubfield k H).index := by
      have hdeg_one : ∀ θ ∈ Finset.univ.filter
          (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω₀)) ↦
            f ⟨ω₀, θ⟩ ∈ irrSubfieldPPrime k p G), charDeg (f ⟨ω₀, θ⟩) = 1 := by
        intro θ _
        dsimp [f]
        rw [charDeg_indSemidirectChar V H hVH (Quotient.out ω₀) θ.2]
        have hT₀_top : MulAction.stabilizer H (Quotient.out ω₀) = ⊤ := hstab1 hout_ω₀
        have hidx1 : (MulAction.stabilizer H (Quotient.out ω₀)).index = 1 := by
          rw [hT₀_top]
          exact Subgroup.index_top
        have hdeg1 : charDeg θ.1 = 1 := by
          have : IsMulCommutative (MulAction.stabilizer H (Quotient.out ω₀)) :=
            ⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : H) (b : H))⟩⟩
          exact charDeg_eq_one_of_isMulCommutative θ.2
        rw [hidx1, hdeg1, mul_one]
      rw [Finset.sum_congr rfl hdeg_one, Finset.sum_const, smul_eq_mul, mul_one]
      have hS_sigma' : (irrSubfieldPPrime k p G).card =
          (Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω₀)) ↦
            f ⟨ω₀, θ⟩ ∈ irrSubfieldPPrime k p G)).card +
          ∑ ω ∈ Finset.univ.erase ω₀,
            (Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
              f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G)).card := by
        have hcardS : (irrSubfieldPPrime k p G).card = S.card := by
          rw [← hS_image, Finset.card_image_of_injective _ hf_inj]
        rw [hcardS]
        simp only [S, Finset.card_filter, Fintype.sum_sigma]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀)]
      have hrest_cards : ∑ ω ∈ Finset.univ.erase ω₀,
          (Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
            f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G)).card = (Finset.univ.erase ω₀).card := by
        have h1 : ∀ ω ∈ Finset.univ.erase ω₀,
            (Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
              f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G)).card = 1 := by
          intro ω hω
          have hout_ne1 : Quotient.out ω ≠ 1 :=
            fun h1 ↦ Finset.ne_of_mem_erase hω (by rw [← Quotient.out_eq' ω, h1])
          have hT_bot := stabilizer_eq_bot_of_ne_one_of_isMulCommutative V H hfaith hirr hout_ne1
          let T := MulAction.stabilizer H (Quotient.out ω)
          have hT_card1 : Nat.card T = 1 := by
            dsimp [T]
            rw [hT_bot]
            exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
          have hT_idx : T.index = Nat.card H := by
            dsimp [T]
            rw [hT_bot, Subgroup.index_bot]
          have hfilter_eq : (Finset.univ.filter (fun θ : irrSet T ↦
              f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G)) = Finset.univ := by
            ext θ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, f]
            rw [indSemidirectChar_mem_irrSubfieldPPrime_iff V H hVH hp hV.2.2 k hk
              (Quotient.out ω) θ.2, hT_idx]
            refine ⟨mem_irrSubfieldPPrime_iff.mpr ⟨mem_irrSet_iff.mp θ.2, fun t ↦ ?_, ?_⟩,
              hp_not_dvd_H⟩
            · have ht1 : t = 1 := by
                apply Subtype.ext
                have ht_mem : (t : H) ∈ (⊥ : Subgroup H) := hT_bot ▸ t.2
                exact Subgroup.mem_bot.mp ht_mem
              subst ht1
              have hdeg1 : charDeg θ.1 = 1 := by
                have : IsMulCommutative T :=
                  ⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : H) (b : H))⟩⟩
                exact charDeg_eq_one_of_isMulCommutative θ.2
              have h1 : θ.1 1 = 1 := by
                have hc := natCast_charDeg (mem_irrSet_iff.mp θ.2)
                rw [hdeg1, Nat.cast_one] at hc
                exact hc.symm
              rw [h1]
              exact k.one_mem
            · have : IsMulCommutative T :=
                ⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : H) (b : H))⟩⟩
              rw [charDeg_eq_one_of_isMulCommutative θ.2]
              exact hp.not_dvd_one
          rw [hfilter_eq, Finset.card_univ, Fintype.card_coe]
          have hsq := sum_charDeg_sq_eq_card T
          rw [hT_card1] at hsq
          have hpos_sum : (irrSet T).card ≤ ∑ χ ∈ irrSet T, charDeg χ ^ 2 := by
            calc
              (irrSet T).card = ∑ _ ∈ irrSet T, 1 := by simp
              _ ≤ ∑ χ ∈ irrSet T, charDeg χ ^ 2 := by
                refine Finset.sum_le_sum fun χ hχ ↦ ?_
                have hp_deg := charDeg_pos (mem_irrSet_iff.mp hχ)
                nlinarith
          have hne_empty : (irrSet T).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            rw [hempty, Finset.sum_empty] at hsq
            omega
          have hpos1 : 1 ≤ (irrSet T).card := Finset.card_pos.mpr hne_empty
          linarith
        rw [Finset.sum_congr rfl h1]
        simp
      omega
    have hrest_sum : ∑ ω ∈ Finset.univ.erase ω₀,
        ∑ θ ∈ Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
          f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G), charDeg (f ⟨ω, θ⟩) =
        (Finset.univ.erase ω₀).card * Nat.card H := by
      have hterm : ∀ ω ∈ Finset.univ.erase ω₀,
          (∑ θ ∈ Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
            f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G), charDeg (f ⟨ω, θ⟩)) = Nat.card H := by
        intro ω hω
        have hout_ne1 : Quotient.out ω ≠ 1 :=
          fun h1 ↦ Finset.ne_of_mem_erase hω (by rw [← Quotient.out_eq' ω, h1])
        have hT_bot := stabilizer_eq_bot_of_ne_one_of_isMulCommutative V H hfaith hirr hout_ne1
        let T := MulAction.stabilizer H (Quotient.out ω)
        have hT_card1 : Nat.card T = 1 := by
          dsimp [T]
          rw [hT_bot]
          exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
        have hT_idx : T.index = Nat.card H := by
          dsimp [T]
          rw [hT_bot, Subgroup.index_bot]
        have hdeg_H : ∀ θ : irrSet T, charDeg (f ⟨ω, θ⟩) = Nat.card H := fun θ ↦ by
          dsimp [f]
          rw [charDeg_indSemidirectChar V H hVH (Quotient.out ω) θ.2, hT_idx]
          have hdeg1 : charDeg θ.1 = 1 := by
            have : IsMulCommutative T :=
              ⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : H) (b : H))⟩⟩
            exact charDeg_eq_one_of_isMulCommutative θ.2
          rw [hdeg1, mul_one]
        have hfilter_eq : (Finset.univ.filter (fun θ : irrSet T ↦
            f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G)) = Finset.univ := by
          ext θ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, f]
          rw [indSemidirectChar_mem_irrSubfieldPPrime_iff V H hVH hp hV.2.2 k hk
            (Quotient.out ω) θ.2, hT_idx]
          refine ⟨mem_irrSubfieldPPrime_iff.mpr ⟨mem_irrSet_iff.mp θ.2, fun t ↦ ?_, ?_⟩,
            hp_not_dvd_H⟩
          · have ht1 : t = 1 := by
              apply Subtype.ext
              have ht_mem : (t : H) ∈ (⊥ : Subgroup H) := hT_bot ▸ t.2
              exact Subgroup.mem_bot.mp ht_mem
            subst ht1
            have hdeg1 : charDeg θ.1 = 1 := by
              have : IsMulCommutative T :=
                ⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : H) (b : H))⟩⟩
              exact charDeg_eq_one_of_isMulCommutative θ.2
            have h1 : θ.1 1 = 1 := by
              have hc := natCast_charDeg (mem_irrSet_iff.mp θ.2)
              rw [hdeg1, Nat.cast_one] at hc
              exact hc.symm
            rw [h1]
            exact k.one_mem
          · have : IsMulCommutative T :=
              ⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : H) (b : H))⟩⟩
            rw [charDeg_eq_one_of_isMulCommutative θ.2]
            exact hp.not_dvd_one
        rw [hfilter_eq]
        simp_rw [hdeg_H, Finset.sum_const, smul_eq_mul]
        have hcardT1 : (irrSet T).card = 1 := by
          have hsq := sum_charDeg_sq_eq_card T
          rw [hT_card1] at hsq
          have hpos_sum : (irrSet T).card ≤ ∑ χ ∈ irrSet T, charDeg χ ^ 2 := by
            calc
              (irrSet T).card = ∑ _ ∈ irrSet T, 1 := by simp
              _ ≤ ∑ χ ∈ irrSet T, charDeg χ ^ 2 := by
                refine Finset.sum_le_sum fun χ hχ ↦ ?_
                have hp_deg := charDeg_pos (mem_irrSet_iff.mp hχ)
                nlinarith
          have hne_empty : (irrSet T).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            rw [hempty, Finset.sum_empty] at hsq
            omega
          have hpos1 : 1 ≤ (irrSet T).card := Finset.card_pos.mpr hne_empty
          linarith
        rw [Finset.card_univ, Fintype.card_coe, hcardT1, one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rw [hω₀_sum, hrest_sum]
  refine ⟨hH_dvd, hp_not_dvd_H, hirr_eq, hacd_pprime_eq, ?_⟩
  rw [← hacd_pprime_eq]
  rw [acdSubfieldPPrime_def, frobeniusSubfieldAvg_def]
  rw [← Nat.cast_sum, hsum_irr, hcard_irr]
  set l := (charKernelSubfield k H).index
  set m := (Finset.univ.erase ω₀).card
  set h := Nat.card H
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hV_eq : Nat.card V = 1 + m * h := hsplit_hom
  have hsub1 : (Nat.card V : ℝ) - 1 = (m : ℝ) * (h : ℝ) := by
    rw [hV_eq]
    push_cast
    ring
  have hdenom_ne : (l : ℝ) + (m : ℝ) ≠ 0 := by
    have hl_pos : 0 < l := Subgroup.index_pos
    positivity
  calc
    ((l + m * h : ℕ) : ℝ) / ((l + m : ℕ) : ℝ) =
        ((h : ℝ) * ((l : ℝ) + (m : ℝ) * (h : ℝ))) / ((h : ℝ) * ((l : ℝ) + (m : ℝ))) := by
      push_cast
      field_simp [hh_ne, hdenom_ne]
    _ = ((h : ℝ) * ((l : ℝ) + ((Nat.card V : ℝ) - 1))) /
          ((h : ℝ) * (l : ℝ) + ((Nat.card V : ℝ) - 1)) := by
      rw [hsub1]
      ring
    _ = ((h : ℝ) * ((l : ℝ) + (Nat.card V : ℝ) - 1)) /
          ((h : ℝ) * (l : ℝ) + (Nat.card V : ℝ) - 1) := by
      ring

end FrobeniusFormula

/-! ### Lemma 4.2: Character count and degree lower bound when `H` is nonabelian -/

section NonabelianSemidirect

/-- **Lemma 4.2** of Elsharif–Lewis (`arXiv:2203.12704` v1):
When `G = V ⋊ H` has odd order, `V` is an elementary abelian `p`-group, and `k` contains a
primitive `p`-th root of unity, let `Ω_{p'}` be the nontrivial `H`-orbits on `V →* ℂˣ` whose
lengths `|H : Stab_H(φ_ω)|` are not divisible by `p`. Then:
1. `|Irr_{k,p'}(G)| = |H : A^k(H)| + |nl_{k,p'}(H)| + ∑_{ω ∈ Ω_{p'}} |Irr_{k,p'}(T_ω)|`.
2. If `p ≠ 3`, `∑_{χ ∈ Irr_{k,p'}(G)} χ(1) ≥ |H : A^k(H)| + 3 |nl_{k,p'}(H)| +
   ∑_{ω ∈ Ω_{p'}} |H : T_ω| |Irr_{k,p'}(T_ω)|`.
3. If `p = 3`, `∑_{χ ∈ Irr_{k,3'}(G)} χ(1) ≥ |H : A^k(H)| + 5 |nl_{k,3'}(H)| +
   ∑_{ω ∈ Ω_{3'}} |H : T_ω| |Irr_{k,3'}(T_ω)|`. -/
theorem semidirect_irrSubfieldPPrime_card_and_sum {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G))
    (V H : Subgroup G) [V.Normal] (hVH : V.IsComplement' H)
    {p : ℕ} (hp : p.Prime) (hV : IsElemAbelianPGroup p V)
    (k : Subfield ℂ) (hk : ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧ ζ ∈ k) :
    let _ := conjLinearCharMulAction V H
    let _ : Fintype (Quotient (MulAction.orbitRel H (V →* ℂˣ))) :=
      @Fintype.ofFinite _ (Finite.of_surjective _ Quotient.mk_surjective)
    let _ : DecidablePred
      (fun ω : Quotient (MulAction.orbitRel H (V →* ℂˣ)) ↦
        ω ≠ Quotient.mk'' (1 : V →* ℂˣ) ∧
          ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω)).index) :=
      Classical.decPred _
    let Ωp' := Finset.univ.filter
      (fun ω : Quotient (MulAction.orbitRel H (V →* ℂˣ)) ↦
        ω ≠ Quotient.mk'' (1 : V →* ℂˣ) ∧
          ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω)).index)
    (irrSubfieldPPrime k p G).card =
        (charKernelSubfield k H).index + (nlSubfieldPPrime k p H).card +
          ∑ ω ∈ Ωp', (irrSubfieldPPrime k p (MulAction.stabilizer H (Quotient.out ω))).card ∧
      (p ≠ 3 →
        (charKernelSubfield k H).index + 3 * (nlSubfieldPPrime k p H).card +
          ∑ ω ∈ Ωp', (MulAction.stabilizer H (Quotient.out ω)).index *
            (irrSubfieldPPrime k p (MulAction.stabilizer H (Quotient.out ω))).card ≤
          ∑ χ ∈ irrSubfieldPPrime k p G, charDeg χ) ∧
      (p = 3 →
        (charKernelSubfield k H).index + 5 * (nlSubfieldPPrime k 3 H).card +
          ∑ ω ∈ Ωp', (MulAction.stabilizer H (Quotient.out ω)).index *
            (irrSubfieldPPrime k 3 (MulAction.stabilizer H (Quotient.out ω))).card ≤
          ∑ χ ∈ irrSubfieldPPrime k 3 G, charDeg χ) := by
  classical
  have : IsMulCommutative V := hV.2.1
  let _ := conjLinearCharMulAction V H
  let Ω := Quotient (MulAction.orbitRel H (V →* ℂˣ))
  let _ : Fintype Ω := @Fintype.ofFinite _ (Finite.of_surjective _ Quotient.mk_surjective)
  let ω₀ : Ω := Quotient.mk'' (1 : V →* ℂˣ)
  have hoddH : Odd (Nat.card H) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)
  have hout_ω₀ : Quotient.out ω₀ = (1 : V →* ℂˣ) := by
    obtain ⟨h, hh⟩ := Quotient.exact' (Quotient.out_eq' ω₀)
    exact hh.symm.trans (smul_one_conjLinearChar V H h)
  let f : (x : (ω : Ω) × irrSet (MulAction.stabilizer H (Quotient.out ω))) → (G → ℂ) :=
    fun x ↦ indSemidirectChar V H hVH (Quotient.out x.1) x.2.1
  have hf_inj : Function.Injective f := by
    rintro ⟨ω₁, θ₁, hθ₁⟩ ⟨ω₂, θ₂, hθ₂⟩ heq
    let _ : Fintype V := Fintype.ofFinite V
    have hω : ω₁ = ω₂ := by
      by_contra hne
      have horb : MulAction.orbit H (Quotient.out ω₁) ≠ MulAction.orbit H (Quotient.out ω₂) := by
        intro horb_eq
        obtain ⟨h, hh⟩ := MulAction.orbit_eq_iff.mp horb_eq
        apply hne
        rw [← Quotient.out_eq' ω₁, ← Quotient.out_eq' ω₂]
        exact Quotient.sound' ⟨h, hh⟩
      have horth1 := sum_inv_mul_indSemidirectChar_eq_of_eq V H hVH (Quotient.out ω₁) hθ₁ 1
      have horth2 := sum_inv_mul_indSemidirectChar_eq_zero_of_orbit_ne V H hVH horb θ₂
      have hsum_eq :
          (∑ v : V, (((Quotient.out ω₁) v)⁻¹ : ℂ) *
            indSemidirectChar V H hVH (Quotient.out ω₁) θ₁
              ((v : G) * (((1 : MulAction.stabilizer H (Quotient.out ω₁)).1 : H) : G))) =
          (∑ v : V, (((Quotient.out ω₁) v)⁻¹ : ℂ) *
            indSemidirectChar V H hVH (Quotient.out ω₂) θ₂ (v : G)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hv1 : (v : G) * (((1 : MulAction.stabilizer H (Quotient.out ω₁)).1 : H) : G) =
            (v : G) := by simp
        have heq' := congrFun heq (v : G)
        dsimp [f] at heq'
        rw [hv1, heq']
      rw [horth1, horth2] at hsum_eq
      have hcard_ne : (Nat.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hθ1_one : θ₁ 1 = 0 := (mul_eq_zero.mp hsum_eq).resolve_left hcard_ne
      have hdeg_pos : 0 < charDeg θ₁ := charDeg_pos (mem_irrSet_iff.mp hθ₁)
      have hdeg_zero : (charDeg θ₁ : ℂ) = 0 := by
        rw [natCast_charDeg (mem_irrSet_iff.mp hθ₁), hθ1_one]
      exact hdeg_pos.ne' (Nat.cast_injective (hdeg_zero.trans Nat.cast_zero.symm))
    subst hω
    suffices hθ_eq : θ₁ = θ₂ by
      subst hθ_eq
      rfl
    ext t
    have horth1 := sum_inv_mul_indSemidirectChar_eq_of_eq V H hVH (Quotient.out ω₁) hθ₁ t
    have horth2 := sum_inv_mul_indSemidirectChar_eq_of_eq V H hVH (Quotient.out ω₁) hθ₂ t
    have hsum_eq :
        (∑ v : V, (((Quotient.out ω₁) v)⁻¹ : ℂ) *
          indSemidirectChar V H hVH (Quotient.out ω₁) θ₁ ((v : G) * ((t.1 : H) : G))) =
        (∑ v : V, (((Quotient.out ω₁) v)⁻¹ : ℂ) *
          indSemidirectChar V H hVH (Quotient.out ω₁) θ₂ ((v : G) * ((t.1 : H) : G))) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have heq' := congrFun heq ((v : G) * ((t.1 : H) : G))
      dsimp [f] at heq'
      rw [heq']
    rw [horth1, horth2] at hsum_eq
    have hcard_ne : (Nat.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact mul_left_cancel₀ hcard_ne hsum_eq
  let S := Finset.univ.filter (fun x : (ω : Ω) × irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
    f x ∈ irrSubfieldPPrime k p G)
  have hS_image : S.image f = irrSubfieldPPrime k p G := by
    ext χ
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx_mem, rfl⟩
      exact hx_mem
    · intro hχ
      have hχ_irr : χ ∈ irrSet G := mem_irrSet_iff.mpr (mem_irrSubfieldPPrime_iff.mp hχ).1
      rw [irrSet_eq_image_sigma_indSemidirectChar V H hVH] at hχ_irr
      rcases Finset.mem_image.mp hχ_irr with ⟨x, _, rfl⟩
      exact ⟨x, hχ, rfl⟩
  let T₀ := MulAction.stabilizer H (Quotient.out ω₀)
  have hT₀_top : T₀ = ⊤ := by
    ext h
    simp only [Subgroup.mem_top, iff_true]
    change h • Quotient.out ω₀ = Quotient.out ω₀
    rw [hout_ω₀]
    exact smul_one_conjLinearChar V H h
  let eT₀ : T₀ ≃* H := (MulEquiv.subgroupCongr hT₀_top).trans Subgroup.topEquiv
  let gT₀ : irrSet T₀ → (H → ℂ) := fun θ h ↦ θ.1 (eT₀.symm h)
  have hgT₀_inj : Function.Injective gT₀ := by
    intro θ₁ θ₂ heq
    apply Subtype.ext
    ext t
    have h := congrFun heq (eT₀ t)
    simpa [gT₀] using h
  have hω₀_image :
      (Finset.univ.filter (fun θ : irrSet T₀ ↦
        indSemidirectChar V H hVH (Quotient.out ω₀) θ.1 ∈ irrSubfieldPPrime k p G)).image gT₀ =
        irrSubfieldPPrime k p H := by
    ext γ
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      rw [indSemidirectChar_mem_irrSubfieldPPrime_iff V H hVH hp hV.2.2 k hk
        (Quotient.out ω₀) θ.2] at hθ
      rcases mem_irrSubfieldPPrime_iff.mp hθ.1 with ⟨hirr_θ, hk_θ, hp_θ⟩
      exact mem_irrSubfieldPPrime_iff.mpr
        ⟨mem_irrSet_iff.mp (irrSet_comp_mulEquiv eT₀.symm (mem_irrSet_iff.mpr hirr_θ)),
          fun h ↦ hk_θ (eT₀.symm h),
          (charDeg_comp_mulEquiv eT₀.symm (mem_irrSet_iff.mpr hirr_θ)).symm ▸ hp_θ⟩
    · intro hγ
      rcases mem_irrSubfieldPPrime_iff.mp hγ with ⟨hirr_γ, hk_γ, hp_γ⟩
      have hirr_θ : (fun t : T₀ ↦ γ (eT₀ t)) ∈ irrSet T₀ :=
        irrSet_comp_mulEquiv eT₀ (mem_irrSet_iff.mpr hirr_γ)
      have hdeg_eq : charDeg (fun t : T₀ ↦ γ (eT₀ t)) = charDeg γ :=
        charDeg_comp_mulEquiv eT₀ (mem_irrSet_iff.mpr hirr_γ)
      refine ⟨⟨fun t : T₀ ↦ γ (eT₀ t), hirr_θ⟩, ?_, ?_⟩
      · rw [indSemidirectChar_mem_irrSubfieldPPrime_iff V H hVH hp hV.2.2 k hk
          (Quotient.out ω₀) hirr_θ]
        have hT₀_idx : T₀.index = 1 := by
          rw [hT₀_top]
          exact Subgroup.index_top
        refine ⟨mem_irrSubfieldPPrime_iff.mpr ⟨mem_irrSet_iff.mp hirr_θ,
          fun t ↦ hk_γ (eT₀ t), hdeg_eq ▸ hp_γ⟩, ?_⟩
        rw [hT₀_idx]
        exact hp.not_dvd_one
      · ext h
        simp [gT₀]
  have hω₀_bij :
      (Finset.univ.filter (fun θ : irrSet T₀ ↦
        indSemidirectChar V H hVH (Quotient.out ω₀) θ.1 ∈ irrSubfieldPPrime k p G)).card =
        (irrSubfieldPPrime k p H).card := by
    rw [← hω₀_image, Finset.card_image_of_injective _ hgT₀_inj]
  have hω₀_sum_eq :
      (∑ θ ∈ Finset.univ.filter (fun θ : irrSet T₀ ↦
        indSemidirectChar V H hVH (Quotient.out ω₀) θ.1 ∈ irrSubfieldPPrime k p G),
          charDeg θ.1) =
        ∑ γ ∈ irrSubfieldPPrime k p H, charDeg γ := by
    rw [← hω₀_image, Finset.sum_image (fun a _ b _ hab ↦ hgT₀_inj hab)]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    exact (charDeg_comp_mulEquiv eT₀.symm θ.2).symm
  have hrest_bij : ∀ (ω : Ω),
      (Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
        indSemidirectChar V H hVH (Quotient.out ω) θ.1 ∈ irrSubfieldPPrime k p G)).card =
        if ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω)).index then
          (irrSubfieldPPrime k p (MulAction.stabilizer H (Quotient.out ω))).card
        else 0 := by
    intro ω
    by_cases hp_idx : ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω)).index
    · simp only [hp_idx, not_false_eq_true, ↓reduceIte]
      refine Finset.card_bij
        (fun θ _ ↦ θ.1)
        (fun θ hθ ↦ ?_)
        (fun θ₁ _ θ₂ _ heq ↦ Subtype.ext (heq : θ₁.1 = θ₂.1))
        (fun γ hγ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
        exact ((indSemidirectChar_mem_irrSubfieldPPrime_iff V H hVH hp hV.2.2 k hk
          (Quotient.out ω) θ.2).mp hθ).1
      · refine ⟨⟨γ, mem_irrSet_iff.mpr (mem_irrSubfieldPPrime_iff.mp hγ).1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (indSemidirectChar_mem_irrSubfieldPPrime_iff V H hVH hp hV.2.2 k hk
          (Quotient.out ω) (mem_irrSet_iff.mpr (mem_irrSubfieldPPrime_iff.mp hγ).1)).mpr
          ⟨hγ, hp_idx⟩
    · simp only [hp_idx, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro θ _ hθ
      exact hp_idx ((indSemidirectChar_mem_irrSubfieldPPrime_iff V H hVH hp hV.2.2 k hk
        (Quotient.out ω) θ.2).mp hθ).2
  have hlin_filter_eq :
      (irrSubfieldPPrime k p H).filter (fun χ ↦ charDeg χ = 1) =
        (irrSubfield k H).filter (fun χ ↦ charDeg χ = 1) := by
    ext χ
    simp only [Finset.mem_filter, mem_irrSubfieldPPrime_iff, mem_irrSubfield_iff]
    refine ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2, ?_⟩, h3⟩⟩
    rw [h3]
    exact hp.not_dvd_one
  have hnl_filter_eq :
      (irrSubfieldPPrime k p H).filter (fun χ ↦ ¬ charDeg χ = 1) =
        nlSubfieldPPrime k p H := by
    ext χ
    simp only [Finset.mem_filter, mem_nlSubfieldPPrime_iff, mem_irrSubfieldPPrime_iff]
    tauto
  have hH_split_card :
      (irrSubfieldPPrime k p H).card =
        (charKernelSubfield k H).index + (nlSubfieldPPrime k p H).card := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := irrSubfieldPPrime k p H) (p := fun χ ↦ charDeg χ = 1)
    rw [hlin_filter_eq, hnl_filter_eq, card_irrSubfield_linear_eq_index] at hpart
    exact hpart.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← hS_image, Finset.card_image_of_injective _ hf_inj]
    have hS_sigma : S.card = ∑ ω : Ω,
        (Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
          f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G)).card := by
      simp only [S, Finset.card_filter, Fintype.sum_sigma]
    rw [hS_sigma, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀),
      hω₀_bij, hH_split_card]
    congr 1
    rw [Finset.sum_filter, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀)]
    simp only [ω₀, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hne : ω ≠ ω₀ := Finset.ne_of_mem_erase hω
    dsimp only [ω₀] at hne
    simp only [hne, not_false_eq_true, true_and]
    exact hrest_bij ω
  · intro _
    rw [← hS_image, Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)]
    have hS_sum : ∑ x ∈ S, charDeg (f x) = ∑ ω : Ω,
        ∑ θ ∈ Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
          f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G), charDeg (f ⟨ω, θ⟩) := by
      simp only [S, Finset.sum_filter, Fintype.sum_sigma]
    rw [hS_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀)]
    have hω₀_bound :
        (charKernelSubfield k H).index + 3 * (nlSubfieldPPrime k p H).card ≤
          ∑ θ ∈ Finset.univ.filter (fun θ : irrSet T₀ ↦
            f ⟨ω₀, θ⟩ ∈ irrSubfieldPPrime k p G), charDeg (f ⟨ω₀, θ⟩) := by
      have hdeg_T₀ : ∀ θ : irrSet T₀, charDeg (f ⟨ω₀, θ⟩) = charDeg θ.1 := fun θ ↦ by
        dsimp [f]
        rw [charDeg_indSemidirectChar V H hVH (Quotient.out ω₀) θ.2]
        have hidx1 : T₀.index = 1 := by
          rw [hT₀_top]
          exact Subgroup.index_top
        rw [hidx1, one_mul]
      simp_rw [hdeg_T₀]
      rw [hω₀_sum_eq]
      have hpart := Finset.sum_filter_add_sum_filter_not
        (s := irrSubfieldPPrime k p H) (p := fun χ ↦ charDeg χ = 1) (f := charDeg)
      rw [hlin_filter_eq, hnl_filter_eq] at hpart
      rw [← hpart]
      have hlin_sum : ∑ χ ∈ (irrSubfield k H).filter (fun χ ↦ charDeg χ = 1), charDeg χ =
          (charKernelSubfield k H).index := by
        have h1 : ∀ χ ∈ (irrSubfield k H).filter (fun χ ↦ charDeg χ = 1), charDeg χ = 1 :=
          fun χ hχ ↦ (Finset.mem_filter.mp hχ).2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
          card_irrSubfield_linear_eq_index]
      have hnl_sum :
          3 * (nlSubfieldPPrime k p H).card ≤ ∑ χ ∈ nlSubfieldPPrime k p H, charDeg χ := by
        calc
          3 * (nlSubfieldPPrime k p H).card = ∑ _ ∈ nlSubfieldPPrime k p H, 3 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ χ ∈ nlSubfieldPPrime k p H, charDeg χ := by
            refine Finset.sum_le_sum fun γ hγ ↦ ?_
            have hmem := mem_nlSubfieldPPrime_iff.mp hγ
            have hdvd : charDeg γ ∣ Nat.card H := charDeg_dvd_card hmem.1
            have hodd_deg : Odd (charDeg γ) := hoddH.of_dvd_nat hdvd
            have hpos := charDeg_pos hmem.1
            have hne1 := hmem.2.2.2
            obtain ⟨m, hm⟩ := hodd_deg
            omega
      omega
    have hrest_bound :
        (∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦
          ω ≠ ω₀ ∧ ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω)).index),
          (MulAction.stabilizer H (Quotient.out ω)).index *
            (irrSubfieldPPrime k p (MulAction.stabilizer H (Quotient.out ω))).card) ≤
        ∑ ω ∈ Finset.univ.erase ω₀,
          ∑ θ ∈ Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
            f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G), charDeg (f ⟨ω, θ⟩) := by
      rw [Finset.sum_filter, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀)]
      have h0 : (if ω₀ ≠ ω₀ ∧ ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω₀)).index then
          (MulAction.stabilizer H (Quotient.out ω₀)).index *
            (irrSubfieldPPrime k p (MulAction.stabilizer H (Quotient.out ω₀))).card else 0) =
          0 := by
        simp
      rw [h0, zero_add]
      refine Finset.sum_le_sum fun ω hω ↦ ?_
      have hne : ω ≠ ω₀ := Finset.ne_of_mem_erase hω
      simp only [hne, ne_eq, not_false_eq_true, true_and]
      by_cases hp_idx : ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω)).index
      · simp only [hp_idx, not_false_eq_true, ↓reduceIte]
        have hdeg_ge : ∀ θ : irrSet (MulAction.stabilizer H (Quotient.out ω)),
            (MulAction.stabilizer H (Quotient.out ω)).index ≤ charDeg (f ⟨ω, θ⟩) := fun θ ↦ by
          dsimp [f]
          rw [charDeg_indSemidirectChar V H hVH (Quotient.out ω) θ.2]
          exact Nat.le_mul_of_pos_right _ (charDeg_pos (mem_irrSet_iff.mp θ.2))
        calc
          (MulAction.stabilizer H (Quotient.out ω)).index *
              (irrSubfieldPPrime k p (MulAction.stabilizer H (Quotient.out ω))).card =
            (MulAction.stabilizer H (Quotient.out ω)).index *
              (Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
                f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G)).card := by
            have hb := hrest_bij ω
            simp only [hp_idx, not_false_eq_true, ↓reduceIte] at hb
            rw [hb]
          _ = ∑ _ ∈ Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
                f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G),
              (MulAction.stabilizer H (Quotient.out ω)).index := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ θ ∈ Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
                f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k p G), charDeg (f ⟨ω, θ⟩) :=
            Finset.sum_le_sum fun θ _ ↦ hdeg_ge θ
      · simp only [hp_idx, ↓reduceIte]
        exact Nat.zero_le _
    convert add_le_add hω₀_bound hrest_bound
  · rintro rfl
    rw [← hS_image, Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)]
    have hS_sum : ∑ x ∈ S, charDeg (f x) = ∑ ω : Ω,
        ∑ θ ∈ Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
          f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k 3 G), charDeg (f ⟨ω, θ⟩) := by
      simp only [S, Finset.sum_filter, Fintype.sum_sigma]
    rw [hS_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀)]
    have hω₀_bound3 :
        (charKernelSubfield k H).index + 5 * (nlSubfieldPPrime k 3 H).card ≤
          ∑ θ ∈ Finset.univ.filter (fun θ : irrSet T₀ ↦
            f ⟨ω₀, θ⟩ ∈ irrSubfieldPPrime k 3 G), charDeg (f ⟨ω₀, θ⟩) := by
      have hdeg_T₀ : ∀ θ : irrSet T₀, charDeg (f ⟨ω₀, θ⟩) = charDeg θ.1 := fun θ ↦ by
        dsimp [f]
        rw [charDeg_indSemidirectChar V H hVH (Quotient.out ω₀) θ.2]
        have hidx1 : T₀.index = 1 := by
          rw [hT₀_top]
          exact Subgroup.index_top
        rw [hidx1, one_mul]
      simp_rw [hdeg_T₀]
      rw [hω₀_sum_eq]
      have hpart := Finset.sum_filter_add_sum_filter_not
        (s := irrSubfieldPPrime k 3 H) (p := fun χ ↦ charDeg χ = 1) (f := charDeg)
      rw [hlin_filter_eq, hnl_filter_eq] at hpart
      rw [← hpart]
      have hlin_sum : ∑ χ ∈ (irrSubfield k H).filter (fun χ ↦ charDeg χ = 1), charDeg χ =
          (charKernelSubfield k H).index := by
        have h1 : ∀ χ ∈ (irrSubfield k H).filter (fun χ ↦ charDeg χ = 1), charDeg χ = 1 :=
          fun χ hχ ↦ (Finset.mem_filter.mp hχ).2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
          card_irrSubfield_linear_eq_index]
      have hnl_sum :
          5 * (nlSubfieldPPrime k 3 H).card ≤ ∑ χ ∈ nlSubfieldPPrime k 3 H, charDeg χ := by
        calc
          5 * (nlSubfieldPPrime k 3 H).card = ∑ _ ∈ nlSubfieldPPrime k 3 H, 5 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ χ ∈ nlSubfieldPPrime k 3 H, charDeg χ := by
            refine Finset.sum_le_sum fun γ hγ ↦ ?_
            have hmem := mem_nlSubfieldPPrime_iff.mp hγ
            have hdvd : charDeg γ ∣ Nat.card H := charDeg_dvd_card hmem.1
            have hodd_deg : Odd (charDeg γ) := hoddH.of_dvd_nat hdvd
            have hpos := charDeg_pos hmem.1
            have hne1 := hmem.2.2.2
            have hndvd3 : ¬ 3 ∣ charDeg γ := hmem.2.2.1
            obtain ⟨m, hm⟩ := hodd_deg
            omega
      omega
    have hrest_bound3 :
        (∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦
          ω ≠ ω₀ ∧ ¬ 3 ∣ (MulAction.stabilizer H (Quotient.out ω)).index),
          (MulAction.stabilizer H (Quotient.out ω)).index *
            (irrSubfieldPPrime k 3 (MulAction.stabilizer H (Quotient.out ω))).card) ≤
        ∑ ω ∈ Finset.univ.erase ω₀,
          ∑ θ ∈ Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
            f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k 3 G), charDeg (f ⟨ω, θ⟩) := by
      rw [Finset.sum_filter, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀)]
      have h0 : (if ω₀ ≠ ω₀ ∧ ¬ 3 ∣ (MulAction.stabilizer H (Quotient.out ω₀)).index then
          (MulAction.stabilizer H (Quotient.out ω₀)).index *
            (irrSubfieldPPrime k 3 (MulAction.stabilizer H (Quotient.out ω₀))).card else 0) =
          0 := by
        simp
      rw [h0, zero_add]
      refine Finset.sum_le_sum fun ω hω ↦ ?_
      have hne : ω ≠ ω₀ := Finset.ne_of_mem_erase hω
      simp only [hne, ne_eq, not_false_eq_true, true_and]
      by_cases hp_idx : ¬ 3 ∣ (MulAction.stabilizer H (Quotient.out ω)).index
      · simp only [hp_idx, not_false_eq_true, ↓reduceIte]
        have hdeg_ge : ∀ θ : irrSet (MulAction.stabilizer H (Quotient.out ω)),
            (MulAction.stabilizer H (Quotient.out ω)).index ≤ charDeg (f ⟨ω, θ⟩) := fun θ ↦ by
          dsimp [f]
          rw [charDeg_indSemidirectChar V H hVH (Quotient.out ω) θ.2]
          exact Nat.le_mul_of_pos_right _ (charDeg_pos (mem_irrSet_iff.mp θ.2))
        calc
          (MulAction.stabilizer H (Quotient.out ω)).index *
              (irrSubfieldPPrime k 3 (MulAction.stabilizer H (Quotient.out ω))).card =
            (MulAction.stabilizer H (Quotient.out ω)).index *
              (Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
                f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k 3 G)).card := by
            have hb := hrest_bij ω
            simp only [hp_idx, not_false_eq_true, ↓reduceIte] at hb
            rw [hb]
          _ = ∑ _ ∈ Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
                f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k 3 G),
              (MulAction.stabilizer H (Quotient.out ω)).index := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ θ ∈ Finset.univ.filter (fun θ : irrSet (MulAction.stabilizer H (Quotient.out ω)) ↦
                f ⟨ω, θ⟩ ∈ irrSubfieldPPrime k 3 G), charDeg (f ⟨ω, θ⟩) :=
            Finset.sum_le_sum fun θ _ ↦ hdeg_ge θ
      · simp only [hp_idx, ↓reduceIte]
        exact Nat.zero_le _
    convert add_le_add hω₀_bound3 hrest_bound3

end NonabelianSemidirect

end Papers.arxiv_2203_12704

end
