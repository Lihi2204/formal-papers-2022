module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Pluta, Bernard Russo, "Ternary rings
   of operators arising from inverse semigroups", arXiv:2203.06564,
   https://arxiv.org/abs/2203.06564. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.ExtendedBicyclic
public import PaperLib.GroupTheory.Semigroup.Semiheap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

/-!
# Preliminaries, Extended Bicyclic Realization, and Idempotent Cuts

Formalizes Section 1 of Robert Pluta and Bernard Russo, *"Ternary rings of operators arising from
inverse semigroups"* (`arXiv:2203.06564`):

1. **Semiheaps and Inverse Semigroups (Sections 1.1–1.2)**: paper notation `a i j` on
   `E := Semigroup.ExtendedBicyclic`, the canonical semiheap triple product `x * star y * z`
   (Definition 1.1), the regular-with-commuting-idempotents characterization of inverse semigroups
   (Remark 1.2) and unique-idempotent group characterization, and the symmetric inverse semigroup
   `PartialPerm X` with the Wagner–Preston embedding (Example 1.3).
2. **Extended Bicyclic Realization and Idempotent Cuts (Section 1.3)**: quadrants `E11`–`E22`,
   the faithful partial-isometry operator realization `shiftOp i j` on $\ell^2(\mathbb{Z})$, and
   left, right, and two-sided idempotent cuts (Example 1.4).

## Main declarations

- `E`, `a`, `a_mul_a_eq_min`, `a_mul_a_eq_ite`, `triple_eq`, `remark_inverseSemigroup_iff`,
  `groupOfUniqueIdempotent`, `partialPermIdemEquiv`, `permToPartialPerm`, `wagnerPreston_embedding`,
  `wagnerPrestonLeftActionEquiv`.
- `E11`, `E12`, `E21`, `E22`, `E_eq_union`, `shiftOp`, `shiftOp_single`, `shiftOp_adjoint`,
  `shiftOp_comp`, `shiftOp_isPartialIsometry`, `shiftOp_ne_zero`, `shiftOp_injective`, `shiftOpHom`,
  `idem_mul_E_eq`, `E_mul_idem_eq`, `idem_mul_E_mul_idem_eq`, `a00_mul_E_eq`, `E_mul_a00_eq`,
  `idem_sandwich_line279_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2203.06564`, Section 1):
  - Section 1.1 (`eq:0121221`, Definition 1.1): `triple_eq`, `triple_E_eq`, `triple_para_assoc`.
  - Section 1.2 (Remark 1.2, Example 1.3, Wagner–Preston): `remark_inverseSemigroup_iff`,
    `groupOfUniqueIdempotent`, `partialPermIdemEquiv`, `permToPartialPerm`,
    `wagnerPreston_embedding`, `wagnerPrestonLeftActionEquiv`.
  - Section 1.3 (`exam:0916212`, `eq:0927211`): `E`, `a`, `E11`–`E22`, `E_eq_union`, `shiftOp`,
    `shiftOp_single`, `shiftOp_adjoint`, `shiftOp_comp`, `shiftOp_isPartialIsometry`,
    `shiftOp_ne_zero`, `shiftOp_injective`, `shiftOpHom`, `idem_mul_E_eq`, `E_mul_idem_eq`,
    `idem_mul_E_mul_idem_eq`, `a00_mul_E_eq`, `E_mul_a00_eq`,
    `idem_sandwich_line279_counterexample`.

## Formalization Notes

- Section 1.3 (`main.tex:279`): the second branch of $a_{ii} a_{pq} a_{jj}$ for
  $p \le i \land j \ge q + i - p$ is printed as $a_{j - q + p, q}$ instead of $a_{j - q + p, j}$;
  witnessed by `idem_sandwich_line279_counterexample` and repaired in
  `idem_mul_a_mul_idem_eq_cases`.
-/

public section

namespace Papers.arxiv_2203_06564

open Semigroup InverseSemigroup

/-! ### Section 1.1–1.2: Extended Bicyclic Carrier, Semiheaps, and Inverse Semigroups -/

/-- The extended bicyclic inverse semigroup $E = \mathbb{Z} \times \mathbb{Z}$. -/
abbrev E : Type := Semigroup.ExtendedBicyclic

/-- The element $a_{i, j} = (i, j) \in E$ for $i, j \in \mathbb{Z}$. -/
@[expose] def a (i j : ℤ) : E := ⟨i, j⟩

/-- Definitional expansion of `a i j`. -/
lemma a_def (i j : ℤ) : a i j = ⟨i, j⟩ := rfl

@[simp] lemma a_left (i j : ℤ) : (a i j).left = i := rfl

@[simp] lemma a_right (i j : ℤ) : (a i j).right = j := rfl

@[simp] lemma a_eta (x : E) : a x.left x.right = x := rfl

@[simp] theorem a_inj {i j p q : ℤ} : a i j = a p q ↔ i = p ∧ j = q := by
  simp only [a_def, ExtendedBicyclic.mk.injEq]

@[simp] theorem star_a (i j : ℤ) : star (a i j) = a j i := rfl

/-- Minimum-based multiplication law in $E$:
$a_{i, j} a_{p, q} = a_{i + p - \min(j, p),\, j + q - \min(j, p)}$. -/
theorem a_mul_a_eq_min (i j p q : ℤ) :
    a i j * a p q = a (i + p - min j p) (j + q - min j p) := rfl

/-- Two-branch piecewise multiplication law in $E$:
$a_{i, j} a_{p, q} = a_{i, q + j - p}$ if $p \le j$, and $a_{i + p - j, q}$ otherwise. -/
theorem a_mul_a_eq_ite (i j p q : ℤ) :
    a i j * a p q = if p ≤ j then a i (q + j - p) else a (i + p - j) q := by
  simpa only [a_def] using ExtendedBicyclic.mul_mk_eq_ite i j p q

/-- Matching-index product in $E$: $a_{i, j} a_{j, q} = a_{i, q}$. -/
theorem a_mul_a_eq_of_eq (i j q : ℤ) : a i j * a j q = a i q := by
  ext <;> simp only [a_mul_a_eq_min, a_left, a_right, min_self] <;> omega

/-- Product of diagonal idempotents in $E$: $a_{i, i} a_{p, p} = a_{\max(i, p), \max(i, p)}$. -/
theorem a_idem_mul_a_idem (i p : ℤ) : a i i * a p p = a (max i p) (max i p) := by
  ext <;> simp only [a_mul_a_eq_min, a_left, a_right] <;> omega

/-- Identification of `a i i` with the canonical diagonal idempotent `ExtendedBicyclic.idem i`. -/
theorem a_idem (i : ℤ) : a i i = ExtendedBicyclic.idem i := rfl

/-- An element $a_{i, j} \in E$ is idempotent if and only if $i = j$. -/
theorem isIdempotentElem_a_iff (i j : ℤ) : IsIdempotentElem (a i j) ↔ i = j := by
  rw [ExtendedBicyclic.isIdempotentElem_iff, a_left, a_right]

/-- Order on idempotents of $E$: $a_{i, i} a_{j, j} = a_{i, i}$ if and only if $j \le i$. -/
theorem a_idem_le_iff (i j : ℤ) : a i i * a j j = a i i ↔ j ≤ i := by
  rw [a_idem_mul_a_idem, a_inj, and_self]
  exact ⟨fun h ↦ by omega, fun h ↦ max_eq_left h⟩

/-- The canonical ternary semiheap operation on any inverse semigroup is $[x, y, z] = x y^* z$. -/
theorem triple_eq {S : Type*} [InverseSemigroup S] (x y z : S) :
    Semiheap.triple x y z = x * star y * z :=
  InverseSemigroup.triple_def x y z

/-- The ternary semiheap operation on $E$ is $[x, y, z] = x y^* z$. -/
theorem triple_E_eq (x y z : E) : Semiheap.triple x y z = x * star y * z :=
  triple_eq x y z

/-- Para-associativity identity of a semiheap:
$[[k_1, k_2, k_3], k_4, k_5] = [k_1, [k_4, k_3, k_2], k_5] = [k_1, k_2, [k_3, k_4, k_5]]$. -/
theorem triple_para_assoc {S : Type*} [Semiheap S] (k₁ k₂ k₃ k₄ k₅ : S) :
    Semiheap.triple (Semiheap.triple k₁ k₂ k₃) k₄ k₅ =
      Semiheap.triple k₁ (Semiheap.triple k₄ k₃ k₂) k₅ ∧
    Semiheap.triple k₁ (Semiheap.triple k₄ k₃ k₂) k₅ =
      Semiheap.triple k₁ k₂ (Semiheap.triple k₃ k₄ k₅) :=
  ⟨Semiheap.triple_assoc_left k₁ k₂ k₃ k₄ k₅, Semiheap.triple_assoc_right k₁ k₂ k₃ k₄ k₅⟩

/-- Characterization of inverse semigroups: every element has a unique generalized inverse if and
only if the semigroup is regular and any two idempotents commute. -/
theorem remark_inverseSemigroup_iff {S : Type*} [Semigroup S] :
    HasUniqueInverses S ↔
      IsRegular S ∧ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e :=
  hasUniqueInverses_iff_isRegular_and_comm

/-- An inverse semigroup containing a unique idempotent $e$ is a group with identity $e$ and
inversion `star`. -/
@[instance_reducible] def groupOfUniqueIdempotent {S : Type*} [InverseSemigroup S] (e : S)
    (he : ∀ f : S, IsIdempotentElem f → f = e) : Group S where
  one := e
  inv := star
  one_mul x := by
    have hmul : x * star x = e := he (x * star x) (InverseSemigroup.mul_star_self_mem_idempotents x)
    change e * x = x
    rw [← hmul]
    exact InverseSemigroup.mul_star_mul_self x
  mul_one x := by
    have hmul : star x * x = e := he (star x * x) (InverseSemigroup.star_mul_self_mem_idempotents x)
    change x * e = x
    rw [← hmul, ← mul_assoc]
    exact InverseSemigroup.mul_star_mul_self x
  inv_mul_cancel x := he (star x * x) (InverseSemigroup.star_mul_self_mem_idempotents x)

/-- Bijection between subsets of $X$ and idempotents of the symmetric inverse semigroup
`PartialPerm X`, sending $A \subseteq X$ to the partial identity $1_A$. -/
@[expose] noncomputable def partialPermIdemEquiv (X : Type*) :
    Set X ≃ InverseSemigroup.idempotents (PartialPerm X) where
  toFun A := ⟨PartialPerm.partialId A, PartialPerm.partialId_mem_idempotents A⟩
  invFun e := e.1.dom
  left_inv A := PartialPerm.dom_partialId A
  right_inv e := Subtype.ext (PartialPerm.mem_idempotents_iff_eq_partialId.mp e.2).symm

@[simp] lemma partialPermIdemEquiv_apply (X : Type*) (A : Set X) :
    (partialPermIdemEquiv X A : PartialPerm X) = PartialPerm.partialId A := rfl

@[simp] lemma partialPermIdemEquiv_symm_apply (X : Type*)
    (e : InverseSemigroup.idempotents (PartialPerm X)) :
    (partialPermIdemEquiv X).symm e = e.1.dom := rfl

/-- The empty partial identity $1_\emptyset$ is a left absorbing zero in `PartialPerm X`. -/
theorem partialId_empty_mul {X : Type*} (f : PartialPerm X) :
    PartialPerm.partialId ∅ * f = PartialPerm.partialId ∅ := by
  refine PartialPerm.ext_mem_iff fun x z ↦ ?_
  simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, PartialPerm.mem_toPEquiv_partialId_iff,
    Set.mem_empty_iff_false, false_and, exists_false]

/-- The empty partial identity $1_\emptyset$ is a right absorbing zero in `PartialPerm X`. -/
theorem mul_partialId_empty {X : Type*} (f : PartialPerm X) :
    f * PartialPerm.partialId ∅ = PartialPerm.partialId ∅ := by
  refine PartialPerm.ext_mem_iff fun x z ↦ ?_
  simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, PartialPerm.mem_toPEquiv_partialId_iff,
    Set.mem_empty_iff_false, false_and, and_false, exists_false]

/-- The full identity $1_X$ is a left identity in `PartialPerm X`. -/
theorem partialId_univ_mul {X : Type*} (f : PartialPerm X) :
    PartialPerm.partialId Set.univ * f = f := by
  refine PartialPerm.ext_mem_iff fun x z ↦ ?_
  simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, PartialPerm.mem_toPEquiv_partialId_iff,
    Set.mem_univ, true_and, exists_eq_left']

/-- The full identity $1_X$ is a right identity in `PartialPerm X`. -/
theorem mul_partialId_univ {X : Type*} (f : PartialPerm X) :
    f * PartialPerm.partialId Set.univ = f := by
  refine PartialPerm.ext_mem_iff fun x z ↦ ?_
  simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, PartialPerm.mem_toPEquiv_partialId_iff,
    Set.mem_univ, true_and, exists_eq_right]

/-- Faithful semigroup homomorphism embedding the symmetric group `Equiv.Perm X` into
`PartialPerm X` (via inverse partial bijections to align left composition with `PEquiv.trans`). -/
@[expose] def permToPartialPerm (X : Type*) : Equiv.Perm X →ₙ* PartialPerm X where
  toFun σ := ⟨σ.symm.toPEquiv⟩
  map_mul' σ τ := by
    refine PartialPerm.ext_mem_iff fun x z ↦ ?_
    change z ∈ ((σ * τ).symm.toPEquiv) x ↔
      z ∈ (PartialPerm.mk σ.symm.toPEquiv * PartialPerm.mk τ.symm.toPEquiv).toPEquiv x
    rw [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, PartialPerm.mk_toPEquiv]
    simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    exact ⟨fun h ↦ ⟨σ.symm x, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩

/-- `permToPartialPerm X` is injective. -/
theorem permToPartialPerm_injective (X : Type*) : Function.Injective (permToPartialPerm X) := by
  intro σ τ h
  have hsymm : σ.symm = τ.symm := by
    ext x
    have hx := congrArg (fun f : PartialPerm X ↦ f.toPEquiv x) h
    exact Option.some.inj hx
  exact Equiv.symm_bijective.injective hsymm

/-- `permToPartialPerm X` sends the identity permutation to $1_X$. -/
theorem permToPartialPerm_one (X : Type*) :
    permToPartialPerm X 1 = PartialPerm.partialId Set.univ := by
  refine PartialPerm.ext_mem_iff fun x z ↦ ?_
  change z ∈ (Equiv.refl X).toPEquiv x ↔ z ∈ (PartialPerm.partialId Set.univ).toPEquiv x
  rw [PartialPerm.mem_toPEquiv_partialId_iff]
  simp only [Equiv.toPEquiv_apply, Equiv.refl_apply, Option.mem_def, Option.some.injEq,
    Set.mem_univ, true_and]

/-- `permToPartialPerm X` intertwines group inversion with `star`. -/
theorem permToPartialPerm_inv (X : Type*) (σ : Equiv.Perm X) :
    permToPartialPerm X σ⁻¹ = star (permToPartialPerm X σ) := by
  refine PartialPerm.ext_mem_iff fun x z ↦ ?_
  change z ∈ σ.toPEquiv x ↔ z ∈ (star (PartialPerm.mk σ.symm.toPEquiv)).toPEquiv x
  rw [PartialPerm.toPEquiv_star, PartialPerm.mk_toPEquiv]
  simp only [Equiv.toPEquiv_symm]
  rfl

/-- Wagner–Preston Representation Theorem: every inverse semigroup embeds faithfully into the
symmetric inverse semigroup `PartialPerm S`. -/
theorem wagnerPreston_embedding {S : Type*} [InverseSemigroup S] :
    Function.Injective (wagnerPrestonHom : S →ₙ* PartialPerm S) :=
  wagnerPrestonHom_injective

/-- For any $a$ in an inverse semigroup $S$, left multiplication $x \mapsto a x$ defines a
bijection from $a^* S$ onto $a S$ with inverse $y \mapsto a^* y$. -/
def wagnerPrestonLeftActionEquiv {S : Type*} [InverseSemigroup S] (x : S) :
    {s : S // ∃ t : S, s = star x * t} ≃ {s : S // ∃ t : S, s = x * t} where
  toFun s := ⟨x * s.1, s.1, rfl⟩
  invFun s := ⟨star x * s.1, s.1, rfl⟩
  left_inv s := by
    rcases s with ⟨s, t, rfl⟩
    apply Subtype.ext
    change star x * (x * (star x * t)) = star x * t
    rw [← mul_assoc, ← mul_assoc, InverseSemigroup.star_mul_self_mul_star]
  right_inv s := by
    rcases s with ⟨s, t, rfl⟩
    apply Subtype.ext
    change x * (star x * (x * t)) = x * t
    rw [← mul_assoc, ← mul_assoc, InverseSemigroup.mul_star_mul_self]

/-! ### Section 1.3: Quadrants, $\ell^2(\mathbb{Z})$ Operator Realization, and Idempotent Cuts -/

/-- The quadrant $E_{11} = \{a_{i, j} : i < 0,\, j < 0\}$. -/
@[expose] def E11 : Set E := {x : E | x.left < 0 ∧ x.right < 0}

/-- The quadrant $E_{12} = \{a_{i, j} : i < 0,\, 0 \le j\}$. -/
@[expose] def E12 : Set E := {x : E | x.left < 0 ∧ 0 ≤ x.right}

/-- The quadrant $E_{21} = \{a_{i, j} : 0 \le i,\, j < 0\}$. -/
@[expose] def E21 : Set E := {x : E | 0 ≤ x.left ∧ x.right < 0}

/-- The bicyclic quadrant $E_{22} = \{a_{i, j} : 0 \le i,\, 0 \le j\}$. -/
@[expose] def E22 : Set E := {x : E | 0 ≤ x.left ∧ 0 ≤ x.right}

/-- Definitional expansion of `E11`. -/
lemma E11_def : E11 = {x : E | x.left < 0 ∧ x.right < 0} := rfl
/-- Definitional expansion of `E12`. -/
lemma E12_def : E12 = {x : E | x.left < 0 ∧ 0 ≤ x.right} := rfl
/-- Definitional expansion of `E21`. -/
lemma E21_def : E21 = {x : E | 0 ≤ x.left ∧ x.right < 0} := rfl
/-- Definitional expansion of `E22`. -/
lemma E22_def : E22 = {x : E | 0 ≤ x.left ∧ 0 ≤ x.right} := rfl

@[simp] theorem mem_E11_iff {x : E} : x ∈ E11 ↔ x.left < 0 ∧ x.right < 0 := Iff.rfl
@[simp] theorem mem_E12_iff {x : E} : x ∈ E12 ↔ x.left < 0 ∧ 0 ≤ x.right := Iff.rfl
@[simp] theorem mem_E21_iff {x : E} : x ∈ E21 ↔ 0 ≤ x.left ∧ x.right < 0 := Iff.rfl
@[simp] theorem mem_E22_iff {x : E} : x ∈ E22 ↔ 0 ≤ x.left ∧ 0 ≤ x.right := Iff.rfl

/-- Partition of the extended bicyclic semigroup into its four quadrants:
$E = E_{11} \cup E_{12} \cup E_{21} \cup E_{22}$. -/
theorem E_eq_union : (Set.univ : Set E) = E11 ∪ E12 ∪ E21 ∪ E22 := by
  ext x
  simp only [Set.mem_univ, Set.mem_union, mem_E11_iff, mem_E12_iff, mem_E21_iff, mem_E22_iff,
    true_iff]
  omega

private def shiftFun (i j : ℤ) (ξ : lp (fun _ : ℤ ↦ ℂ) 2) : ℤ → ℂ :=
  fun r ↦ if i ≤ r then ξ (r - i + j) else 0

private lemma shiftFun_memℓp (i j : ℤ) (ξ : lp (fun _ : ℤ ↦ ℂ) 2) :
    Memℓp (shiftFun i j ξ) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  refine memℓp_gen ?_
  have hsum : Summable (fun r : ℤ ↦ ‖ξ (r - i + j)‖ ^ (2 : ENNReal).toReal) := by
    have he := ((Equiv.addRight (j - i)).summable_iff (f := fun k : ℤ ↦
      ‖ξ k‖ ^ (2 : ENNReal).toReal)).mpr ((lp.memℓp ξ).summable hp)
    refine he.congr fun r ↦ ?_
    have hr : r + (j - i) = r - i + j := by omega
    simp only [Function.comp_apply, Equiv.coe_addRight, hr]
  refine Summable.of_nonneg_of_le (fun r ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun r ↦ ?_) hsum
  dsimp only [shiftFun]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, Real.zero_rpow (ne_of_gt hp)]
    exact Real.rpow_nonneg (norm_nonneg _) _

private lemma shiftFun_norm_le (i j : ℤ) (ξ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖(⟨shiftFun i j ξ, shiftFun_memℓp i j ξ⟩ : lp (fun _ : ℤ ↦ ℂ) 2)‖ ≤ ‖ξ‖ := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  refine lp.norm_le_of_tsum_le hp (norm_nonneg ξ) ?_
  have hsum_shift : Summable (fun r : ℤ ↦ ‖ξ (r - i + j)‖ ^ (2 : ENNReal).toReal) := by
    have he := ((Equiv.addRight (j - i)).summable_iff (f := fun k : ℤ ↦
      ‖ξ k‖ ^ (2 : ENNReal).toReal)).mpr ((lp.memℓp ξ).summable hp)
    refine he.congr fun r ↦ ?_
    have hr : r + (j - i) = r - i + j := by omega
    simp only [Function.comp_apply, Equiv.coe_addRight, hr]
  have htsum_eq :
      ∑' r : ℤ, ‖ξ (r - i + j)‖ ^ (2 : ENNReal).toReal = ‖ξ‖ ^ (2 : ENNReal).toReal := by
    rw [lp.norm_rpow_eq_tsum hp ξ]
    have h1 := (Equiv.addRight (j - i)).tsum_eq (fun k : ℤ ↦ ‖ξ k‖ ^ (2 : ENNReal).toReal)
    rw [← h1]
    refine tsum_congr fun r ↦ ?_
    have hr : r + (j - i) = r - i + j := by omega
    simp only [Equiv.coe_addRight, hr]
  rw [← htsum_eq]
  refine Summable.tsum_le_tsum (fun r ↦ ?_)
    ((shiftFun_memℓp i j ξ).summable hp) hsum_shift
  change ‖shiftFun i j ξ r‖ ^ (2 : ENNReal).toReal ≤ ‖ξ (r - i + j)‖ ^ (2 : ENNReal).toReal
  dsimp only [shiftFun]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, Real.zero_rpow (ne_of_gt hp)]
    exact Real.rpow_nonneg (norm_nonneg _) _

/-- Concrete operator realization of $a_{i, j} = \sum_{k \ge 0} e_{i + k, j + k}$ on
$\ell^2(\mathbb{Z})$, mapping $(\xi_r)_{r \in \mathbb{Z}}$ to
$r \mapsto \mathbf{1}_{i \le r}\, \xi_{r - i + j}$. -/
noncomputable def shiftOp (i j : ℤ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨shiftFun i j ξ, shiftFun_memℓp i j ξ⟩
      map_add' := fun ξ η ↦ by
        ext r
        change shiftFun i j (ξ + η) r = shiftFun i j ξ r + shiftFun i j η r
        dsimp only [shiftFun]
        split_ifs
        · rfl
        · simp only [add_zero]
      map_smul' := fun c ξ ↦ by
        ext r
        change shiftFun i j (c • ξ) r = c * shiftFun i j ξ r
        dsimp only [shiftFun]
        split_ifs
        · rfl
        · simp only [mul_zero] }
    1 (fun ξ ↦ by
      rw [one_mul]
      exact shiftFun_norm_le i j ξ)

@[simp] theorem shiftOp_apply (i j : ℤ) (ξ : lp (fun _ : ℤ ↦ ℂ) 2) (r : ℤ) :
    shiftOp i j ξ r = if i ≤ r then ξ (r - i + j) else 0 := by
  change shiftFun i j ξ r = _
  rfl

/-- Action of `shiftOp i j` on standard basis vectors `lp.single 2 p 1` of $\ell^2(\mathbb{Z})$:
it sends $e_p$ to $e_{i + p - j}$ if $j \le p$ and to $0$ otherwise. -/
theorem shiftOp_single (i j p : ℤ) :
    shiftOp i j (lp.single 2 p (1 : ℂ)) =
      if j ≤ p then lp.single 2 (i + p - j) (1 : ℂ) else 0 := by
  split_ifs with hjp
  · ext r
    rw [shiftOp_apply, lp.single_apply, lp.single_apply]
    split_ifs with hir
    · by_cases hEq : r - i + j = p
      · have hr : r = i + p - j := by omega
        rw [hEq, hr, Pi.single_eq_same, Pi.single_eq_same]
      · have hr : r ≠ i + p - j := by omega
        rw [Pi.single_eq_of_ne hEq, Pi.single_eq_of_ne hr]
    · have hr : r ≠ i + p - j := by omega
      rw [Pi.single_eq_of_ne hr]
  · ext r
    rw [shiftOp_apply, lp.coeFn_zero, Pi.zero_apply]
    split_ifs with hir
    · have hne : r - i + j ≠ p := by omega
      rw [lp.single_apply, Pi.single_eq_of_ne hne]
    · rfl

/-- The Hilbert-space adjoint of `shiftOp i j` is `shiftOp j i`. -/
theorem shiftOp_adjoint (i j : ℤ) : (shiftOp i j).adjoint = shiftOp j i := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have h1 := (Equiv.addRight (i - j)).tsum_eq
    (fun r : ℤ ↦ inner ℂ (ξ r) (shiftOp i j η r))
  rw [← h1]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight, shiftOp_apply]
  have hiff : j ≤ k ↔ i ≤ k + (i - j) := by omega
  have hidx1 : k - j + i = k + (i - j) := by omega
  have hidx2 : k + (i - j) - i + j = k := by omega
  by_cases hjk : j ≤ k
  · have hik : i ≤ k + (i - j) := hiff.mp hjk
    simp only [hjk, hik, ↓reduceIte, hidx1, hidx2]
  · have hik : ¬ i ≤ k + (i - j) := fun h ↦ hjk (hiff.mpr h)
    simp only [hjk, hik, ↓reduceIte, inner_zero_left, inner_zero_right]

/-- Composition law of shift operators on $\ell^2(\mathbb{Z})$, matching multiplication in $E$:
`shiftOp i j ∘L shiftOp p q = shiftOp (i + p - min j p) (j + q - min j p)`. -/
theorem shiftOp_comp (i j p q : ℤ) :
    (shiftOp i j).comp (shiftOp p q) = shiftOp (i + p - min j p) (j + q - min j p) := by
  ext ξ r
  simp only [ContinuousLinearMap.comp_apply, shiftOp_apply]
  by_cases hcond : i + p - min j p ≤ r
  · have hi : i ≤ r := by omega
    have hp : p ≤ r - i + j := by omega
    have hidx : r - i + j - p + q = r - (i + p - min j p) + (j + q - min j p) := by omega
    simp only [hcond, hi, hp, ↓reduceIte, hidx]
  · simp only [hcond, ↓reduceIte]
    split_ifs with hi hp
    · omega
    · rfl
    · rfl

/-- Every operator `shiftOp i j` is a partial isometry on $\ell^2(\mathbb{Z})$. -/
theorem shiftOp_isPartialIsometry (i j : ℤ) : (shiftOp i j).IsPartialIsometry := by
  rw [ContinuousLinearMap.isPartialIsometry_iff, shiftOp_adjoint, shiftOp_comp, shiftOp_comp]
  have h1 : i + (j + i - min i i) - min j (j + i - min i i) = i := by omega
  have h2 : j + (i + j - min i i) - min j (j + i - min i i) = j := by omega
  rw [h1, h2]

/-- Every shift operator `shiftOp i j` is nonzero. -/
theorem shiftOp_ne_zero (i j : ℤ) : shiftOp i j ≠ 0 := by
  intro h
  have hv := congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦
    T (lp.single 2 j (1 : ℂ)) i) h
  rw [shiftOp_single, ite_eq_left_iff.mpr (fun hlt ↦ absurd le_rfl hlt)] at hv
  have hi : i + j - j = i := by omega
  rw [hi, lp.single_apply_self] at hv
  simp only [zero_apply, lp.coeFn_zero, Pi.zero_apply, one_ne_zero] at hv

/-- The operator realization $x \mapsto \mathrm{shiftOp}\,x_1\,x_2$ is injective on $E$. -/
theorem shiftOp_injective : Function.Injective (fun x : E ↦ shiftOp x.left x.right) := by
  rintro ⟨i, j⟩ ⟨p, q⟩ h
  have h1 : q ≤ j ∧ i = p + j - q := by
    have hv := congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦
      T (lp.single 2 j (1 : ℂ))) h
    dsimp only at hv
    rw [shiftOp_single, shiftOp_single, ite_eq_left_iff.mpr (fun hlt ↦ absurd le_rfl hlt)] at hv
    have hi : i + j - j = i := by omega
    rw [hi] at hv
    by_cases hqj : q ≤ j
    · rw [ite_eq_left_iff.mpr (fun hlt ↦ absurd hqj hlt)] at hv
      have hval := congrArg (fun ξ : lp (fun _ : ℤ ↦ ℂ) 2 ↦ ξ i) hv
      rw [lp.single_apply_self, lp.single_apply] at hval
      by_contra hne
      have hne' : i ≠ p + j - q := fun heq ↦ hne ⟨hqj, heq⟩
      rw [Pi.single_eq_of_ne hne'] at hval
      exact one_ne_zero hval
    · rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle hqj)] at hv
      have hval := congrArg (fun ξ : lp (fun _ : ℤ ↦ ℂ) 2 ↦ ξ i) hv
      rw [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at hval
      exact absurd hval one_ne_zero
  have h2 : j ≤ q := by
    have hv := congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦
      T (lp.single 2 q (1 : ℂ))) h.symm
    dsimp only at hv
    rw [shiftOp_single, shiftOp_single, ite_eq_left_iff.mpr (fun hlt ↦ absurd le_rfl hlt)] at hv
    have hp : p + q - q = p := by omega
    rw [hp] at hv
    by_contra hjq
    rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle hjq)] at hv
    have hval := congrArg (fun ξ : lp (fun _ : ℤ ↦ ℂ) 2 ↦ ξ p) hv
    rw [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at hval
    exact one_ne_zero hval
  ext <;> dsimp only <;> omega

/-- Faithful `*`-semigroup homomorphism realizing $E$ inside $B(\ell^2(\mathbb{Z}))$. -/
@[expose] noncomputable def shiftOpHom :
    E →ₙ* (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) where
  toFun x := shiftOp x.left x.right
  map_mul' x y := (shiftOp_comp x.left x.right y.left y.right).symm

@[simp] theorem shiftOpHom_apply (x : E) : shiftOpHom x = shiftOp x.left x.right := rfl

/-- `shiftOpHom` preserves the involution `star` (adjoint on $B(\ell^2(\mathbb{Z}))$). -/
theorem shiftOpHom_star (x : E) : shiftOpHom (star x) = star (shiftOpHom x) := by
  rw [ContinuousLinearMap.star_eq_adjoint, shiftOpHom_apply, shiftOpHom_apply,
    shiftOp_adjoint, ExtendedBicyclic.star_left, ExtendedBicyclic.star_right]

/-- `shiftOpHom` is injective. -/
theorem shiftOpHom_injective : Function.Injective shiftOpHom := shiftOp_injective

/-- Left idempotent action formula: $a_{i, i} a_{p, q} = a_{i, q + i - p}$ if $p \le i$, and
$a_{p, q}$ otherwise. -/
theorem idem_mul_a_eq_ite (i p q : ℤ) :
    a i i * a p q = if p ≤ i then a i (q + i - p) else a p q := by
  rw [a_idem, a_def, ExtendedBicyclic.idem_mul_mk i p q, a_def]

/-- Right idempotent action formula: $a_{p, q} a_{j, j} = a_{p, q}$ if $j \le q$, and
$a_{p + j - q, j}$ otherwise. -/
theorem a_mul_idem_eq_ite (p q j : ℤ) :
    a p q * a j j = if j ≤ q then a p q else a (p + j - q) j := by
  rw [a_idem, a_def, ExtendedBicyclic.mk_mul_idem p q j, a_def]

/-- Repaired four-case formula for the two-sided idempotent sandwich $a_{i, i} a_{p, q} a_{j, j}$
(note the second branch ends in $j$, correcting the printed $q$). -/
theorem idem_mul_a_mul_idem_eq_cases (i p q j : ℤ) :
    (p ≤ i ∧ j ≤ q + i - p → a i i * a p q * a j j = a i (q + i - p)) ∧
    (p ≤ i ∧ q + i - p ≤ j → a i i * a p q * a j j = a (j - q + p) j) ∧
    (i ≤ p ∧ j ≤ q → a i i * a p q * a j j = a p q) ∧
    (i ≤ p ∧ q ≤ j → a i i * a p q * a j j = a (p + j - q) j) := by
  simpa only [a_idem, a_def] using ExtendedBicyclic.idem_mul_mul_idem_eq_cases i p q j

/-- Counterexample to the printed second branch $a_{j - q + p, q}$ of the idempotent sandwich
display at `main.tex:279`: for $i = 1, p = 0, q = 0, j = 2$, $p \le i$ and $j \ge q + i - p$,
yet $a_{1, 1} a_{0, 0} a_{2, 2} = a_{2, 2} \ne a_{2, 0}$. -/
theorem idem_sandwich_line279_counterexample :
    a 1 1 * a 0 0 * a 2 2 = a 2 2 ∧ a 2 2 ≠ a (2 - 0 + 0) 0 := by
  refine ⟨?_, ?_⟩
  · ext <;> simp only [a_mul_a_eq_min, a_left, a_right] <;> omega
  · intro h
    rw [a_inj] at h
    omega

/-- Description of the left idempotent cut: $a_{i, i} E = \{x \in E \mid i \le x_1\}$. -/
theorem idem_mul_E_eq (i : ℤ) : {x : E | ∃ y : E, a i i * y = x} = {x : E | i ≤ x.left} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    simp only [a_def, ExtendedBicyclic.mul_left]
    omega
  · simpa only [a_idem] using ExtendedBicyclic.idem_mul_of_ge hx

theorem a_mem_idempotents (i : ℤ) : a i i ∈ idempotents E := by
  rw [a_idem]
  exact ExtendedBicyclic.idem_mem_idempotents i

/-- Carrier of the bundled `leftIdempotentCut` at $a_{i, i}$. -/
theorem coe_leftIdempotentCut_a (i : ℤ) :
    (leftIdempotentCut (a i i) (a_mem_idempotents i) : Set E) =
      {x : E | i ≤ x.left} := by
  ext x
  rw [SetLike.mem_coe, mem_leftIdempotentCut_iff, ← Set.ext_iff.mp (idem_mul_E_eq i) x]
  simp only [Set.mem_ofPred_eq, eq_comm]

/-- Description of the right idempotent cut: $E a_{j, j} = \{x \in E \mid j \le x_2\}$. -/
theorem E_mul_idem_eq (j : ℤ) : {x : E | ∃ y : E, y * a j j = x} = {x : E | j ≤ x.right} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    simp only [a_def, ExtendedBicyclic.mul_right]
    omega
  · simpa only [a_idem] using ExtendedBicyclic.mul_idem_of_le hx

/-- Carrier of the bundled `rightIdempotentCut` at $a_{j, j}$. -/
theorem coe_rightIdempotentCut_a (j : ℤ) :
    (rightIdempotentCut (a j j) (a_mem_idempotents j) : Set E) =
      {x : E | j ≤ x.right} := by
  ext x
  rw [SetLike.mem_coe, mem_rightIdempotentCut_iff, ← Set.ext_iff.mp (E_mul_idem_eq j) x]
  simp only [Set.mem_ofPred_eq, eq_comm]

/-- Description of the two-sided idempotent cut:
$a_{i, i} E a_{j, j} = \{x \in E \mid i \le x_1 \land j \le x_2\}$. -/
theorem idem_mul_E_mul_idem_eq (i j : ℤ) :
    {x : E | ∃ y : E, a i i * y * a j j = x} = {x : E | i ≤ x.left ∧ j ≤ x.right} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hi, hj⟩ ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    simp only [a_def, ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right]
    omega
  · rw [a_idem, a_idem, ExtendedBicyclic.idem_mul_of_ge hi, ExtendedBicyclic.mul_idem_of_le hj]

/-- Carrier of the bundled two-sided `idempotentCut` at $(a_{i, i}, a_{j, j})$. -/
theorem coe_idempotentCut_a (i j : ℤ) :
    (idempotentCut (a i i) (a j j) (a_mem_idempotents i) (a_mem_idempotents j) : Set E) =
      {x : E | i ≤ x.left ∧ j ≤ x.right} := by
  ext x
  rw [SetLike.mem_coe, mem_idempotentCut_iff, ← Set.ext_iff.mp (idem_mul_E_mul_idem_eq i j) x]
  simp only [Set.mem_ofPred_eq, eq_comm]

/-- Quadrant decomposition of $a_{0, 0} E$: $a_{0, 0} E = E_{21} \cup E_{22}$. -/
theorem a00_mul_E_eq : {x : E | ∃ y : E, a 0 0 * y = x} = E21 ∪ E22 := by
  rw [idem_mul_E_eq]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_E21_iff, mem_E22_iff]
  omega

/-- Quadrant decomposition of $E a_{0, 0}$: $E a_{0, 0} = E_{12} \cup E_{22}$. -/
theorem E_mul_a00_eq : {x : E | ∃ y : E, y * a 0 0 = x} = E12 ∪ E22 := by
  rw [E_mul_idem_eq]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_E12_iff, mem_E22_iff]
  omega

/-- The two-sided idempotent cut $a_{i, i} E a_{j, j}$ is an inverse subsemigroup of $E$ if and
only if $i = j$. -/
theorem isInverseSubsemigroup_idem_cut_iff (i j : ℤ) :
    IsInverseSubsemigroup {x : E | i ≤ x.left ∧ j ≤ x.right} ↔ i = j := by
  rw [isInverseSubsemigroup_iff]
  constructor
  · rintro ⟨_, hstar⟩
    have hmem : star (a i j) ∈ {x : E | i ≤ x.left ∧ j ≤ x.right} :=
      hstar (show a i j ∈ {x : E | i ≤ x.left ∧ j ≤ x.right} from ⟨le_rfl, le_rfl⟩)
    simp only [Set.mem_ofPred_eq, star_a, a_left, a_right] at hmem
    omega
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rintro x y ⟨hxl, hxr⟩ ⟨hyl, hyr⟩
      simp only [Set.mem_ofPred_eq, ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right]
      omega
    · rintro x ⟨hxl, hxr⟩
      simp only [Set.mem_ofPred_eq, ExtendedBicyclic.star_left, ExtendedBicyclic.star_right]
      exact ⟨hxr, hxl⟩

end Papers.arxiv_2203_06564

end
