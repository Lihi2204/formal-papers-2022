module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. R. Filimoshina, D. S. Shirokov, "On
   generalization of Lipschitz groups and spin groups", arXiv:2205.06045,
   https://arxiv.org/abs/2205.06045, DOI: https://doi.org/10.1002/mma.8530. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Lie.OfAssociative
public import Papers.arxiv_2205_06045.SpinDefs
public import TauCeti.LinearAlgebra.CliffordAlgebra.Quadratic.Lie.Subalgebra

import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Quadratic.Lie.Characterization
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Lie Algebras of Generalized Lipschitz and Spin Groups

This module defines the Lie subalgebras and subspaces of `CliffordAlgebra Q` (under `⁅U, V⁆ =
U * V - V * U`) associated with the parity, norm, quaternion-type, Lipschitz, and generalized spin
groups, proves their first-order algebraic and `infinitesimalTwistedAd` stabilizer
characterizations, and establishes their inclusion, intersection, coincidence, and distinctness.

## Source correspondence

Section 9, Equations `(\ref{gl})`–`(\ref{s})`, Table 1, and
Theorem 9.1 (`(\ref{alg1})`–`(\ref{s2})`) in `wileyNJD-Doc.tex`.
See `Papers/arxiv_2205_06045/Errata.lean` and `Papers/arxiv_2205_06045/README.md`
(`## Formalization Notes`) regarding `𝔞'` and `𝔟'` for `4 ∣ n`. -/

public section

namespace Papers.arxiv_2205_06045

open CliffordAlgebra Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Lie subalgebras, subspaces, and first-order characterizations -/

section LieSubalgebras
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)

private lemma involute_reverse_comm' (x : CliffordAlgebra Q) :
    involute (reverse x) = reverse (involute x) := (star_def' x).symm.trans (star_def x)
private lemma star_eq_reverse_of_involute_eq {x : CliffordAlgebra Q} (hx : involute x = x) :
    star x = reverse x := by rw [star_def, hx]
private lemma mul_mem_evenOdd {i j : ZMod 2} {x y : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q i) (hy : y ∈ evenOdd Q j) : x * y ∈ evenOdd Q (i + j) :=
  evenOdd_mul_le Q i j (Submodule.mul_mem_mul hx hy)
private lemma lie_mem_of_mem_sup_comm (L : LieSubalgebra K (CliffordAlgebra Q))
    {C : Submodule K (CliffordAlgebra Q)} (hL : ∀ u ∈ L.toSubmodule, ∀ z ∈ C, u * z = z * u)
    (hC : ∀ z₁ ∈ C, ∀ z₂ ∈ C, z₁ * z₂ = z₂ * z₁) {x y : CliffordAlgebra Q}
    (hx : x ∈ L.toSubmodule ⊔ C) (hy : y ∈ L.toSubmodule ⊔ C) : ⁅x, y⁆ ∈ L.toSubmodule := by
  obtain ⟨u₁, hu₁, z₁, hz₁, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u₂, hu₂, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hy
  rw [add_lie, lie_add, lie_add, show ⁅u₁, z₂⁆ = 0 from sub_eq_zero.mpr (hL u₁ hu₁ z₂ hz₂),
    show ⁅z₁, u₂⁆ = 0 from sub_eq_zero.mpr (hL u₂ hu₂ z₁ hz₁).symm,
    show ⁅z₁, z₂⁆ = 0 from sub_eq_zero.mpr (hC z₁ hz₁ z₂ hz₂), add_zero, add_zero, add_zero]
  exact L.lie_mem hu₁ hu₂
private lemma lie_mem_sup_center (L : LieSubalgebra K (CliffordAlgebra Q)) {x y : CliffordAlgebra Q}
    (hx : x ∈ L.toSubmodule ⊔ (Subalgebra.center K (CliffordAlgebra Q)).toSubmodule)
    (hy : y ∈ L.toSubmodule ⊔ (Subalgebra.center K (CliffordAlgebra Q)).toSubmodule) :
    ⁅x, y⁆ ∈ L.toSubmodule ⊔ (Subalgebra.center K (CliffordAlgebra Q)).toSubmodule :=
  Submodule.mem_sup_left (lie_mem_of_mem_sup_comm Q L
    (fun u _ _ hz ↦ Subalgebra.mem_center_iff.mp (show _ ∈ Subalgebra.center K _ from hz) u)
    (fun z₁ _ _ hz₂ ↦ Subalgebra.mem_center_iff.mp (show _ ∈ Subalgebra.center K _ from hz₂) z₁)
    hx hy)

/-- The parity Lie subalgebra `𝔭^± = C^{(0)}`. -/
def liePPlusMinus : LieSubalgebra K (CliffordAlgebra Q) :=
  { toSubmodule := evenOdd Q 0
    lie_mem' := fun hx hy ↦ Submodule.sub_mem _ ((zero_add (0 : ZMod 2)) ▸ mul_mem_evenOdd Q hx hy)
      ((zero_add (0 : ZMod 2)) ▸ mul_mem_evenOdd Q hy hx) }
@[simp] theorem liePPlusMinus_toSubmodule : (liePPlusMinus Q).toSubmodule = evenOdd Q 0 := by rfl
variable {Q} in
@[simp] theorem mem_liePPlusMinus_iff {x : CliffordAlgebra Q} :
    x ∈ liePPlusMinus Q ↔ x ∈ evenOdd Q 0 := by rfl

section WithInvTwo
variable [Invertible (2 : K)]
variable {Q} in
theorem mem_liePPlusMinus_iff_involute {x : CliffordAlgebra Q} :
    x ∈ liePPlusMinus Q ↔ involute x = x := involute_eq_self_iff.symm

private lemma eq_zero_of_two_smul_eq_zero {x : CliffordAlgebra Q} (h : (2 : K) • x = 0) :
    x = 0 := by
  rw [← one_smul K x, ← invOf_mul_self (2 : K), ← smul_smul, h, smul_zero]
private lemma eq_zero_of_eq_and_eq_neg {x y : CliffordAlgebra Q} (hp : y = x) (hn : y = -x) :
    x = 0 := eq_zero_of_two_smul_eq_zero Q
  (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hp.symm.trans hn))
private lemma eq_zero_of_mem_evenOdd_zero_and_one {x : CliffordAlgebra Q}
    (h0 : x ∈ evenOdd Q 0) (h1 : x ∈ evenOdd Q 1) : x = 0 :=
  eq_zero_of_eq_and_eq_neg Q (involute_eq_self_iff.mpr h0) (involute_eq_neg_iff.mpr h1)
private lemma half_add_sub_eq (x y : CliffordAlgebra Q) :
    (⅟(2 : K)) • (y + x) + (⅟(2 : K)) • (x - y) = x := by
  rw [← smul_add, show y + x + (x - y) = (2 : K) • x by module, smul_smul, invOf_mul_self, one_smul]
private lemma lie_mem_zero_sup (L : LieSubalgebra K (CliffordAlgebra Q))
    {x y : CliffordAlgebra Q} (hx : x ∈ gradeSubmodule Q 0 ⊔ L.toSubmodule)
    (hy : y ∈ gradeSubmodule Q 0 ⊔ L.toSubmodule) :
    ⁅x, y⁆ ∈ gradeSubmodule Q 0 ⊔ L.toSubmodule := by
  have hc (w : CliffordAlgebra Q) {z : CliffordAlgebra Q} (hz : z ∈ gradeSubmodule Q 0) :
      w * z = z * w := by
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp ((gradeSubmodule_zero Q) ▸ hz)
    exact hr ▸ (Algebra.commutes r w).symm
  rw [sup_comm] at hx hy
  exact Submodule.mem_sup_right (lie_mem_of_mem_sup_comm Q L (fun u _ _ hz ↦ hc u hz)
    (fun z₁ _ _ hz₂ ↦ hc z₁ hz₂) hx hy)
private lemma mem_sup_neg_iff (f : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q)
    (hf : ∀ z, f (f z) = z) {S N : Submodule K (CliffordAlgebra Q)} (hS : ∀ a ∈ S, f a = a)
    (hN : ∀ b, b ∈ N ↔ f b = -b) {x : CliffordAlgebra Q} : x ∈ S ⊔ N ↔ f x + x ∈ S := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ Submodule.mem_sup.mpr ⟨(⅟(2 : K)) • (f x + x),
    Submodule.smul_mem _ _ hx, (⅟(2 : K)) • (x - f x),
    (hN _).mpr (by rw [map_smul, map_sub, hf]; module), half_add_sub_eq Q x (f x)⟩⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  exact (show f (a + b) + (a + b) = (2 : K) • a by rw [map_add, hS a ha, (hN b).mp hb]; module) ▸
    Submodule.smul_mem _ 2 ha
private lemma mem_sup_neg_iff_sup_neg (f : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q)
    (hf : ∀ z, f (f z) = z) {S T N : Submodule K (CliffordAlgebra Q)} (hS : ∀ a ∈ S, f a = a)
    (hT : ∀ c ∈ T, f c = -c) (hN : ∀ b, b ∈ N ↔ f b = -b) {x : CliffordAlgebra Q} :
    x ∈ S ⊔ N ↔ f x + x ∈ S ⊔ T := by
  rw [mem_sup_neg_iff Q f hf hS hN]; refine ⟨fun hx ↦ Submodule.mem_sup_left hx, fun hx ↦ ?_⟩
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hx; have hf_sum : f a + f c = a + c := by
    simpa only [← hac, map_add] using (show f (f x + x) = f x + x by rw [map_add, hf, add_comm])
  rwa [← hac, eq_zero_of_eq_and_eq_neg Q (add_left_cancel ((hS a ha) ▸ hf_sum)) (hT c hc), add_zero]
private def starLinearMap : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q :=
  { toFun := star, map_add' := star_add, map_smul' := CliffordAlgebra.star_smul }

/-- The standard spin Lie subalgebra `𝔰 = C^2`, defined as `quadraticLieSubalgebra Q`. -/
noncomputable def lieSpinStd : LieSubalgebra K (CliffordAlgebra Q) := quadraticLieSubalgebra Q
theorem lieSpinStd_def : lieSpinStd Q = quadraticLieSubalgebra Q := by rfl
@[simp] theorem lieSpinStd_toSubmodule : (lieSpinStd Q).toSubmodule = gradeSubmodule Q 2 :=
  (gradeSubmodule_two Q).symm
/-- The Lipschitz Lie subalgebra `γ̌ = C^0 ⊕ C^2`. -/
noncomputable def lieLipschitz : LieSubalgebra K (CliffordAlgebra Q) :=
  { toSubmodule := gradeSubmodule Q 0 ⊔ gradeSubmodule Q 2, lie_mem' := fun hx hy ↦ by
      change ⁅_, _⁆ ∈ gradeSubmodule Q 0 ⊔ gradeSubmodule Q 2; rw [← lieSpinStd_toSubmodule]
      exact lie_mem_zero_sup Q (lieSpinStd Q)
        (by rwa [lieSpinStd_toSubmodule]) (by rwa [lieSpinStd_toSubmodule]) }
@[simp] theorem lieLipschitz_toSubmodule :
    (lieLipschitz Q).toSubmodule = gradeSubmodule Q 0 ⊔ gradeSubmodule Q 2 := by rfl
/-- The generalized spin Lie subalgebra `𝔰^A = C^{\overline{23}}` (`reverse x + x = 0`). -/
def lieSpinA : LieSubalgebra K (CliffordAlgebra Q) :=
  { toSubmodule := quatSubspace Q 2 ⊔ quatSubspace Q 3
    lie_mem' := fun hx hy ↦ mem_quatSubspace_two_sup_three_iff.mpr (by
      rw [Ring.lie_def, map_sub, reverse.map_mul, reverse.map_mul,
        mem_quatSubspace_two_sup_three_iff.mp hx, mem_quatSubspace_two_sup_three_iff.mp hy]
      noncomm_ring) }
@[simp] theorem lieSpinA_toSubmodule :
    (lieSpinA Q).toSubmodule = quatSubspace Q 2 ⊔ quatSubspace Q 3 := by rfl
/-- The generalized spin Lie subalgebra `𝔰^B = C^{\overline{12}}` (`star x + x = 0`). -/
def lieSpinB : LieSubalgebra K (CliffordAlgebra Q) :=
  { toSubmodule := quatSubspace Q 1 ⊔ quatSubspace Q 2
    lie_mem' := fun hx hy ↦ mem_quatSubspace_one_sup_two_iff.mpr (by
      rw [Ring.lie_def, star_sub, star_mul, star_mul,
        mem_quatSubspace_one_sup_two_iff.mp hx, mem_quatSubspace_one_sup_two_iff.mp hy]
      noncomm_ring) }
@[simp] theorem lieSpinB_toSubmodule :
    (lieSpinB Q).toSubmodule = quatSubspace Q 1 ⊔ quatSubspace Q 2 := by rfl
/-- The generalized spin Lie subalgebra `𝔰^Q = C^{\overline{2}}`. -/
def lieSpinQ : LieSubalgebra K (CliffordAlgebra Q) :=
  { toSubmodule := quatSubspace Q 2, lie_mem' := fun hx hy ↦ by
      rcases mem_quatSubspace_two_iff.mp hx with ⟨hix, hrx⟩
      rcases mem_quatSubspace_two_iff.mp hy with ⟨hiy, hry⟩
      exact mem_quatSubspace_two_iff.mpr ⟨involute_eq_self_iff.mpr ((liePPlusMinus Q).lie_mem
        (involute_eq_self_iff.mp hix) (involute_eq_self_iff.mp hiy)),
        mem_quatSubspace_two_sup_three_iff.mp ((lieSpinA Q).lie_mem
          (mem_quatSubspace_two_sup_three_iff.mpr hrx)
          (mem_quatSubspace_two_sup_three_iff.mpr hry))⟩ }
@[simp] theorem lieSpinQ_toSubmodule : (lieSpinQ Q).toSubmodule = quatSubspace Q 2 := by rfl
/-- The Lie subalgebra `𝔞_± = C^{0\overline{23}}` of elements `x` with `reverse x + x ∈ C^0`. -/
def lieAPlusMinus : LieSubalgebra K (CliffordAlgebra Q) :=
  { toSubmodule := gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3)
    lie_mem' := lie_mem_zero_sup Q (lieSpinA Q) }
@[simp] theorem lieAPlusMinus_toSubmodule : (lieAPlusMinus Q).toSubmodule =
    gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3) := by rfl
/-- The Lie subalgebra `𝔟_± = C^{0\overline{12}}` of elements `x` with `star x + x ∈ C^0`. -/
def lieBPlusMinus : LieSubalgebra K (CliffordAlgebra Q) :=
  { toSubmodule := gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2)
    lie_mem' := lie_mem_zero_sup Q (lieSpinB Q) }
@[simp] theorem lieBPlusMinus_toSubmodule : (lieBPlusMinus Q).toSubmodule =
    gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2) := by rfl
/-- The Lie subalgebra `𝔮^± = C^{0\overline{2}}`, defined as `liePPlusMinus Q ⊓ lieAPlusMinus Q`. -/
def lieQPlusMinus : LieSubalgebra K (CliffordAlgebra Q) := liePPlusMinus Q ⊓ lieAPlusMinus Q
theorem lieQPlusMinus_def : lieQPlusMinus Q = liePPlusMinus Q ⊓ lieAPlusMinus Q := by rfl
/-- The subspace `𝔞'` (`C^{0\overline{23}n}` if `n ≡ 0, 1 (mod 4)`, else `C^{0\overline{23}}`). -/
noncomputable def lieAPrimeSubspace [FiniteDimensional K V] : Submodule K (CliffordAlgebra Q) :=
  let n := Fintype.card (Module.Free.ChooseBasisIndex K V)
  if (n : ZMod 4) = 0 ∨ (n : ZMod 4) = 1 then
    gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3) ⊔ gradeSubmodule Q n
  else gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3)
theorem lieAPrimeSubspace_def [FiniteDimensional K V] : lieAPrimeSubspace Q =
    if (finrank K V : ZMod 4) = 0 ∨ (finrank K V : ZMod 4) = 1 then
      gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3) ⊔ gradeSubmodule Q (finrank K V)
    else gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3) := by
  simp only [lieAPrimeSubspace, Module.finrank_eq_card_chooseBasisIndex]
/-- The subspace `𝔟'` (`C^{0\overline{12}n}` if `n ≡ 0, 3 (mod 4)`, else `C^{0\overline{12}}`). -/
noncomputable def lieBPrimeSubspace [FiniteDimensional K V] : Submodule K (CliffordAlgebra Q) :=
  let n := Fintype.card (Module.Free.ChooseBasisIndex K V)
  if (n : ZMod 4) = 0 ∨ (n : ZMod 4) = 3 then
    gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2) ⊔ gradeSubmodule Q n
  else gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2)
theorem lieBPrimeSubspace_def [FiniteDimensional K V] : lieBPrimeSubspace Q =
    if (finrank K V : ZMod 4) = 0 ∨ (finrank K V : ZMod 4) = 3 then
      gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2) ⊔ gradeSubmodule Q (finrank K V)
    else gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2) := by
  simp only [lieBPrimeSubspace, Module.finrank_eq_card_chooseBasisIndex]

private lemma zmod4_dichotomy {r : ZMod 4} (hr : r = 1 ∨ r = 3) (k : ZMod 4) :
    (k = 0 ∨ k = r) ∨ k = 2 ∨ k = -r := by rcases hr with rfl | rfl <;> revert k <;> decide
private lemma mem_primeSubspace_iff (f : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q)
    (hf : ∀ z, f (f z) = z) {N : Submodule K (CliffordAlgebra Q)} (hN : ∀ b, b ∈ N ↔ f b = -b)
    (r : ZMod 4) (hr : r = 1 ∨ r = 3) (h2N : quatSubspace Q 2 ≤ N) (hmrN : quatSubspace Q (-r) ≤ N)
    (h0 : ∀ a ∈ quatSubspace Q 0, f a = a) (hrf : ∀ a ∈ quatSubspace Q r, f a = a)
    {x : CliffordAlgebra Q} :
    x ∈ (if (finrank K V : ZMod 4) = 0 ∨ (finrank K V : ZMod 4) = r then
      gradeSubmodule Q 0 ⊔ N ⊔ gradeSubmodule Q (finrank K V) else gradeSubmodule Q 0 ⊔ N) ↔
      f x + x ∈ gradePair Q 0 (finrank K V) := by
  have hg0 : ∀ a ∈ gradeSubmodule Q 0, f a = a :=
    fun a ha ↦ h0 a (gradeSubmodule_le_quatSubspace Q 0 ha)
  rw [gradePair_def]; split_ifs with hp
  · rw [show gradeSubmodule Q 0 ⊔ N ⊔ gradeSubmodule Q (finrank K V) =
      (gradeSubmodule Q 0 ⊔ gradeSubmodule Q (finrank K V)) ⊔ N by ac_rfl]
    refine mem_sup_neg_iff Q f hf (fun a ha ↦ ?_) hN
    obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := Submodule.mem_sup.mp ha; rw [map_add, hg0 a₀ ha₀]
    have hq := gradeSubmodule_le_quatSubspace Q (finrank K V) ha₁
    rcases hp with h0n | hrn <;> [rw [h0 a₁ (h0n ▸ hq)]; rw [hrf a₁ (hrn ▸ hq)]]
  · refine mem_sup_neg_iff_sup_neg Q f hf hg0 (fun c hc ↦ (hN c).mp ?_) hN
    have hq := gradeSubmodule_le_quatSubspace Q (finrank K V) hc
    rcases zmod4_dichotomy hr (finrank K V : ZMod 4) with hpr | h2 | hmr
    · exact absurd hpr hp
    · exact h2N (h2 ▸ hq)
    · exact hmrN (hmr ▸ hq)

section MemIff
variable {Q}
@[simp] theorem mem_lieSpinStd_iff {x : CliffordAlgebra Q} :
    x ∈ lieSpinStd Q ↔ x ∈ gradeSubmodule Q 2 := by
  rw [← LieSubalgebra.mem_toSubmodule, lieSpinStd_toSubmodule]
@[simp] theorem mem_lieLipschitz_iff {x : CliffordAlgebra Q} :
    x ∈ lieLipschitz Q ↔ x ∈ gradeSubmodule Q 0 ⊔ gradeSubmodule Q 2 := by rfl
@[simp] theorem mem_lieSpinA_iff {x : CliffordAlgebra Q} :
    x ∈ lieSpinA Q ↔ x ∈ quatSubspace Q 2 ⊔ quatSubspace Q 3 := by rfl
theorem mem_lieSpinA_iff_reverse_add_self {x : CliffordAlgebra Q} :
    x ∈ lieSpinA Q ↔ reverse x + x = 0 := by
  rw [mem_lieSpinA_iff, mem_quatSubspace_two_sup_three_iff, add_eq_zero_iff_eq_neg]
@[simp] theorem mem_lieSpinB_iff {x : CliffordAlgebra Q} :
    x ∈ lieSpinB Q ↔ x ∈ quatSubspace Q 1 ⊔ quatSubspace Q 2 := by rfl
theorem mem_lieSpinB_iff_star_add_self {x : CliffordAlgebra Q} :
    x ∈ lieSpinB Q ↔ star x + x = 0 := by
  rw [mem_lieSpinB_iff, mem_quatSubspace_one_sup_two_iff, add_eq_zero_iff_eq_neg]
@[simp] theorem mem_lieSpinQ_iff {x : CliffordAlgebra Q} :
    x ∈ lieSpinQ Q ↔ x ∈ quatSubspace Q 2 := by rfl
theorem mem_lieSpinQ_iff_evenOdd_and_reverse {x : CliffordAlgebra Q} :
    x ∈ lieSpinQ Q ↔ x ∈ evenOdd Q 0 ∧ reverse x + x = 0 := by
  rw [mem_lieSpinQ_iff, mem_quatSubspace_two_iff, involute_eq_self_iff, add_eq_zero_iff_eq_neg]
@[simp] theorem mem_lieAPlusMinus_iff {x : CliffordAlgebra Q} :
    x ∈ lieAPlusMinus Q ↔ x ∈ gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3) := by rfl
theorem mem_lieAPlusMinus_iff_reverse_add_self {x : CliffordAlgebra Q} :
    x ∈ lieAPlusMinus Q ↔ reverse x + x ∈ gradeSubmodule Q 0 :=
  mem_sup_neg_iff Q (reverse (Q := Q)) reverse_reverse
    (fun _ ha ↦ (mem_quatSubspace_zero_iff.mp (gradeSubmodule_le_quatSubspace Q 0 ha)).2)
    (fun _ ↦ mem_quatSubspace_two_sup_three_iff)
@[simp] theorem mem_lieBPlusMinus_iff {x : CliffordAlgebra Q} :
    x ∈ lieBPlusMinus Q ↔ x ∈ gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2) := by rfl
theorem mem_lieBPlusMinus_iff_star_add_self {x : CliffordAlgebra Q} :
    x ∈ lieBPlusMinus Q ↔ star x + x ∈ gradeSubmodule Q 0 :=
  mem_sup_neg_iff Q (starLinearMap Q) star_star (fun _ ha ↦ mem_quatSubspace_zero_sup_three_iff.mp
    (Submodule.mem_sup_left (gradeSubmodule_le_quatSubspace Q 0 ha)))
    (fun _ ↦ mem_quatSubspace_one_sup_two_iff)
end MemIff

@[simp] theorem lieQPlusMinus_toSubmodule :
    (lieQPlusMinus Q).toSubmodule = gradeSubmodule Q 0 ⊔ quatSubspace Q 2 := by
  rw [lieQPlusMinus_def, LieSubalgebra.inf_toSubmodule, liePPlusMinus_toSubmodule]
  refine le_antisymm (fun x ⟨heven, ha⟩ ↦ ?_) (sup_le (le_inf (gradeSubmodule_le_evenOdd Q 0)
    (by rw [lieAPlusMinus_toSubmodule]; exact le_sup_left))
    (le_inf (quatSubspace_zero_sup_two Q ▸ le_sup_right)
      (by rw [lieAPlusMinus_toSubmodule]; exact le_sup_of_le_right le_sup_left)))
  refine Submodule.mem_sup.mpr ⟨(⅟(2 : K)) • (reverse x + x),
    Submodule.smul_mem _ _ (mem_lieAPlusMinus_iff_reverse_add_self.mp ha),
    (⅟(2 : K)) • (x - reverse x), ?_, half_add_sub_eq Q x (reverse x)⟩
  rw [mem_quatSubspace_two_iff, map_smul, map_sub, involute_reverse_comm',
    involute_eq_self_iff.mpr heven, map_smul, map_sub, reverse_reverse]; exact ⟨rfl, by module⟩

section MemQAndPrime
variable {Q}
@[simp] theorem mem_lieQPlusMinus_iff {x : CliffordAlgebra Q} :
    x ∈ lieQPlusMinus Q ↔ x ∈ gradeSubmodule Q 0 ⊔ quatSubspace Q 2 := by
  rw [← LieSubalgebra.mem_toSubmodule, lieQPlusMinus_toSubmodule]
theorem mem_lieQPlusMinus_iff_evenOdd_and_reverse {x : CliffordAlgebra Q} :
    x ∈ lieQPlusMinus Q ↔ x ∈ evenOdd Q 0 ∧ reverse x + x ∈ gradeSubmodule Q 0 := by
  rw [← LieSubalgebra.mem_toSubmodule, lieQPlusMinus_def, LieSubalgebra.inf_toSubmodule,
    Submodule.mem_inf, liePPlusMinus_toSubmodule, LieSubalgebra.mem_toSubmodule,
    mem_lieAPlusMinus_iff_reverse_add_self]
theorem mem_lieAPrimeSubspace_iff_reverse_add_self [FiniteDimensional K V] {x : CliffordAlgebra Q} :
    x ∈ lieAPrimeSubspace Q ↔ reverse x + x ∈ gradePair Q 0 (finrank K V) := by
  rw [lieAPrimeSubspace_def]; exact mem_primeSubspace_iff Q (reverse (Q := Q)) reverse_reverse
    (fun _ ↦ mem_quatSubspace_two_sup_three_iff) 1 (Or.inl rfl) le_sup_left
    (show quatSubspace Q (-1) ≤ _ from le_sup_right)
    (fun _ ha ↦ (mem_quatSubspace_zero_iff.mp ha).2)
    (fun _ ha ↦ (mem_quatSubspace_one_iff.mp ha).2)
theorem mem_lieBPrimeSubspace_iff_star_add_self [FiniteDimensional K V] {x : CliffordAlgebra Q} :
    x ∈ lieBPrimeSubspace Q ↔ star x + x ∈ gradePair Q 0 (finrank K V) := by
  rw [lieBPrimeSubspace_def]; exact mem_primeSubspace_iff Q (starLinearMap Q) star_star
    (fun _ ↦ mem_quatSubspace_one_sup_two_iff) 3 (Or.inr rfl) le_sup_right
    (show quatSubspace Q (-3) ≤ _ from le_sup_left)
    (fun _ ha ↦ mem_quatSubspace_zero_sup_three_iff.mp (Submodule.mem_sup_left ha))
    (fun _ ha ↦ mem_quatSubspace_zero_sup_three_iff.mp (Submodule.mem_sup_right ha))
end MemQAndPrime

section FiniteDim
variable [FiniteDimensional K V]
private lemma gradeSubmodule_top_comm (hQ : Q.Nondegenerate) {z : CliffordAlgebra Q}
    (hz : z ∈ gradeSubmodule Q (finrank K V)) :
    (∀ y ∈ evenOdd Q 0, z * y = y * z) ∧ ∀ w ∈ gradeSubmodule Q (finrank K V), z * w = w * z := by
  obtain ⟨b, hortho, _⟩ := hQ.exists_orthogonal_basis
  have hb_ortho : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  let ω : CliffordAlgebra Q := basis Q b Finset.univ
  have hrepr {u : CliffordAlgebra Q} (hu : u ∈ gradeSubmodule Q (finrank K V)) :
      u = (basis Q b).repr u Finset.univ • ω := by
    conv_lhs => rw [← (basis Q b).sum_repr u]
    exact Finset.sum_eq_single Finset.univ (fun s _ hs ↦ by
      rw [(mem_gradeSubmodule_iff_basis_repr_eq_zero Q b).mp hu s
        (fun h ↦ hs (Finset.eq_univ_of_card s (by simpa using h))), zero_smul]) (by simp)
  have hω_ι (v : V) : ω * ι Q v = (-1 : K) ^ (finrank K V - 1) • (ι Q v * ω) := by
    rw [← b.sum_repr v, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_comm]; congr 1
    simpa [ω] using basis_mul_ι_of_mem hb_ortho (Finset.mem_univ i)
  rw [hrepr hz]; refine ⟨fun y hy ↦ ?_, fun w hw ↦ ?_⟩
  · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]; congr 1
    induction y, hy using CliffordAlgebra.even_induction with
    | algebraMap r => exact (Algebra.commutes r ω).symm
    | add x u _ _ hx hu => rw [mul_add, add_mul, hx, hu]
    | ι_mul_ι_mul v₁ v₂ u _ hu =>
      simp only [← mul_assoc, hω_ι v₁, Algebra.smul_mul_assoc]; rw [mul_assoc (ι Q v₁), hω_ι v₂]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_smul, mul_assoc, hu]
  · rw [hrepr hw, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_comm]
private lemma lie_mem_sup_gradeSubmodule_top (hQ : Q.Nondegenerate)
    (L : LieSubalgebra K (CliffordAlgebra Q)) (hL : L.toSubmodule ≤ evenOdd Q 0)
    {x y : CliffordAlgebra Q} (hx : x ∈ L.toSubmodule ⊔ gradeSubmodule Q (finrank K V))
    (hy : y ∈ L.toSubmodule ⊔ gradeSubmodule Q (finrank K V)) :
    ⁅x, y⁆ ∈ L.toSubmodule ⊔ gradeSubmodule Q (finrank K V) :=
  Submodule.mem_sup_left (lie_mem_of_mem_sup_comm Q L
    (fun u hu _ hz ↦ ((gradeSubmodule_top_comm Q hQ hz).1 u (hL hu)).symm)
    (fun _ hz₁ _ hz₂ ↦ (gradeSubmodule_top_comm Q hQ hz₁).2 _ hz₂) hx hy)

/-- The Lie subalgebra of `Γ̌^{0n}` (`C^{(0)}` for even `n`, `C^{(0)} ⊕ C^n` for odd `n`). -/
noncomputable def lieGammaCheckZeroTop (hQ : Q.Nondegenerate) :
    LieSubalgebra K (CliffordAlgebra Q) :=
  if Even (finrank K V) then liePPlusMinus Q
  else { toSubmodule := evenOdd Q 0 ⊔ gradeSubmodule Q (finrank K V)
         lie_mem' := lie_mem_sup_gradeSubmodule_top Q hQ (liePPlusMinus Q) le_rfl }
@[simp] theorem lieGammaCheckZeroTop_toSubmodule (hQ : Q.Nondegenerate) :
    (lieGammaCheckZeroTop Q hQ).toSubmodule = if Even (finrank K V) then evenOdd Q 0
      else evenOdd Q 0 ⊔ gradeSubmodule Q (finrank K V) := by
  change (if Even (finrank K V) then liePPlusMinus Q else _).toSubmodule = _; split_ifs <;> rfl
variable {Q} in
@[simp] theorem mem_lieGammaCheckZeroTop_iff (hQ : Q.Nondegenerate) {x : CliffordAlgebra Q} :
    x ∈ lieGammaCheckZeroTop Q hQ ↔ x ∈ (if Even (finrank K V) then evenOdd Q 0
      else evenOdd Q 0 ⊔ gradeSubmodule Q (finrank K V)) := by
  rw [← LieSubalgebra.mem_toSubmodule, lieGammaCheckZeroTop_toSubmodule]
/-- The Lie subalgebra `𝔮'` (`C^{0\overline{2}}` if `n ≡ 2 (mod 4)`, else `C^{0\overline{2}n}`). -/
noncomputable def lieQPrime (hQ : Q.Nondegenerate) : LieSubalgebra K (CliffordAlgebra Q) :=
  if (finrank K V : ZMod 4) = 2 then lieQPlusMinus Q
  else { toSubmodule := gradeSubmodule Q 0 ⊔ quatSubspace Q 2 ⊔ gradeSubmodule Q (finrank K V)
         lie_mem' := fun hx hy ↦ by
           change ⁅_, _⁆ ∈ gradeSubmodule Q 0 ⊔ quatSubspace Q 2 ⊔ gradeSubmodule Q (finrank K V)
           rw [← lieQPlusMinus_toSubmodule]; exact lie_mem_sup_gradeSubmodule_top Q hQ
             (lieQPlusMinus Q) (show (liePPlusMinus Q ⊓ lieAPlusMinus Q).toSubmodule ≤ evenOdd Q 0
               from inf_le_left) (by rwa [lieQPlusMinus_toSubmodule])
             (by rwa [lieQPlusMinus_toSubmodule]) }
@[simp] theorem lieQPrime_toSubmodule (hQ : Q.Nondegenerate) : (lieQPrime Q hQ).toSubmodule =
    if (finrank K V : ZMod 4) = 2 then gradeSubmodule Q 0 ⊔ quatSubspace Q 2
    else gradeSubmodule Q 0 ⊔ quatSubspace Q 2 ⊔ gradeSubmodule Q (finrank K V) := by
  change (if (finrank K V : ZMod 4) = 2 then lieQPlusMinus Q else _).toSubmodule = _
  split_ifs <;> [exact lieQPlusMinus_toSubmodule Q; rfl]
theorem lieQPrime_toSubmodule_eq_sup (hQ : Q.Nondegenerate) : (lieQPrime Q hQ).toSubmodule =
    gradeSubmodule Q 0 ⊔ quatSubspace Q 2 ⊔ gradeSubmodule Q (finrank K V) := by
  rw [lieQPrime_toSubmodule]; split_ifs with hmod
  · exact (sup_eq_left.mpr
      (le_trans (gradeSubmodule_le_quatSubspace Q _) (hmod ▸ le_sup_right))).symm
  · rfl
variable {Q} in
@[simp] theorem mem_lieQPrime_iff (hQ : Q.Nondegenerate) {x : CliffordAlgebra Q} :
    x ∈ lieQPrime Q hQ ↔
      x ∈ (if (finrank K V : ZMod 4) = 2 then gradeSubmodule Q 0 ⊔ quatSubspace Q 2
        else gradeSubmodule Q 0 ⊔ quatSubspace Q 2 ⊔ gradeSubmodule Q (finrank K V)) := by
  rw [← LieSubalgebra.mem_toSubmodule, lieQPrime_toSubmodule]

private lemma mod_four_of_cast_eq {j r : ℕ} (hr : r < 4) (h : (j : ZMod 4) = (r : ZMod 4)) :
    j % 4 = r := by simpa [ZMod.val_natCast, ZMod.val_natCast_of_lt hr] using congrArg ZMod.val h
private lemma odd_of_zmod4 {n : ℕ} {k : ZMod 4} (hk : k = 1 ∨ k = 3) (h : (n : ZMod 4) = k) :
    Odd n := by
  rcases hk with rfl | rfl <;> [have := mod_four_of_cast_eq (r := 1) (by decide) h;
    have := mod_four_of_cast_eq (r := 3) (by decide) h] <;> exact ⟨n / 2, by omega⟩
private lemma center_toSubmodule_of_even (hQ : Q.Nondegenerate) (heven : Even (finrank K V)) :
    (Subalgebra.center K (CliffordAlgebra Q)).toSubmodule = gradeSubmodule Q 0 := by
  have hcent := isCentral_of_even_finrank hQ heven
  ext x; rw [gradeSubmodule_zero, Submodule.mem_one, Subalgebra.mem_toSubmodule]
  exact ⟨fun hx ↦ Algebra.mem_bot.mp (hcent.out hx),
    fun ⟨r, hr⟩ ↦ hr ▸ Subalgebra.algebraMap_mem _ r⟩
private lemma ite_prime_eq_sup_center (hQ : Q.Nondegenerate) (hmod : (finrank K V : ZMod 4) ≠ 0)
    {N : Submodule K (CliffordAlgebra Q)} (r : ZMod 4) (hr : r = 1 ∨ r = 3)
    (hmrN : quatSubspace Q (-r) ≤ N) :
    (if (finrank K V : ZMod 4) = 0 ∨ (finrank K V : ZMod 4) = r then
      gradeSubmodule Q 0 ⊔ N ⊔ gradeSubmodule Q (finrank K V) else gradeSubmodule Q 0 ⊔ N) =
      (gradeSubmodule Q 0 ⊔ N) ⊔ (Subalgebra.center K (CliffordAlgebra Q)).toSubmodule := by
  rcases zmod4_dichotomy hr (finrank K V : ZMod 4) with (h0 | hrn) | h2 | hmr
  · exact absurd h0 hmod
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hrn) h,
      ← gradePair_zero_top_eq_center Q hQ (odd_of_zmod4 hr hrn), gradePair_def]; ac_rfl
  · have := mod_four_of_cast_eq (r := 2) (by decide) h2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [h2]; rcases hr with rfl | rfl <;> decide),
      center_toSubmodule_of_even Q hQ ⟨finrank K V / 2, by omega⟩]
    exact (sup_eq_left.mpr le_sup_left).symm
  · have hmr' : -r = 1 ∨ -r = 3 := by rcases hr with rfl | rfl <;> decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hmr]; rcases hr with rfl | rfl <;> decide),
      ← gradePair_zero_top_eq_center Q hQ (odd_of_zmod4 hmr' hmr), gradePair_def]
    exact (sup_eq_left.mpr (sup_le le_sup_left (le_sup_of_le_right
      (le_trans (hmr ▸ gradeSubmodule_le_quatSubspace Q _) hmrN)))).symm

theorem lieAPrimeSubspace_eq_sup_center (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 0) : lieAPrimeSubspace Q =
      (lieAPlusMinus Q).toSubmodule ⊔ (Subalgebra.center K (CliffordAlgebra Q)).toSubmodule := by
  rw [lieAPrimeSubspace_def, lieAPlusMinus_toSubmodule]
  exact ite_prime_eq_sup_center Q hQ hmod 1 (Or.inl rfl)
    (show quatSubspace Q (-1) ≤ _ from le_sup_right)
theorem lieBPrimeSubspace_eq_sup_center (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 0) : lieBPrimeSubspace Q =
      (lieBPlusMinus Q).toSubmodule ⊔ (Subalgebra.center K (CliffordAlgebra Q)).toSubmodule := by
  rw [lieBPrimeSubspace_def, lieBPlusMinus_toSubmodule]
  exact ite_prime_eq_sup_center Q hQ hmod 3 (Or.inr rfl)
    (show quatSubspace Q (-3) ≤ _ from le_sup_left)
section LieMemPrime
variable {Q}
theorem lie_mem_lieAPrimeSubspace (hQ : Q.Nondegenerate) (hmod : (finrank K V : ZMod 4) ≠ 0)
    {x y : CliffordAlgebra Q} (hx : x ∈ lieAPrimeSubspace Q) (hy : y ∈ lieAPrimeSubspace Q) :
    ⁅x, y⁆ ∈ lieAPrimeSubspace Q := by
  rw [lieAPrimeSubspace_eq_sup_center Q hQ hmod] at hx hy ⊢
  exact lie_mem_sup_center Q (lieAPlusMinus Q) hx hy
theorem lie_mem_lieBPrimeSubspace (hQ : Q.Nondegenerate) (hmod : (finrank K V : ZMod 4) ≠ 0)
    {x y : CliffordAlgebra Q} (hx : x ∈ lieBPrimeSubspace Q) (hy : y ∈ lieBPrimeSubspace Q) :
    ⁅x, y⁆ ∈ lieBPrimeSubspace Q := by
  rw [lieBPrimeSubspace_eq_sup_center Q hQ hmod] at hx hy ⊢
  exact lie_mem_sup_center Q (lieBPlusMinus Q) hx hy
end LieMemPrime
end FiniteDim
end WithInvTwo
end LieSubalgebras

/-! ### Infinitesimal twisted-adjoint characterizations -/

section InfinitesimalTwistedAd
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)

/-- Differential `X ↦ (U ↦ involute X * U - U * X)` of `twistedAd` at `1`. -/
def infinitesimalTwistedAd (X U : CliffordAlgebra Q) : CliffordAlgebra Q := involute X * U - U * X
@[simp] theorem infinitesimalTwistedAd_apply (X U : CliffordAlgebra Q) :
    infinitesimalTwistedAd Q X U = involute X * U - U * X := by rfl

private lemma mem_center_of_comm_ι {x : CliffordAlgebra Q} (hc : ∀ v : V, x * ι Q v = ι Q v * x) :
    x ∈ Subalgebra.center K (CliffordAlgebra Q) := by
  rw [Subalgebra.mem_center_iff]; intro y; induction y using CliffordAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r x | ι v => exact (hc v).symm
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

variable [Invertible (2 : K)]
theorem setOf_infinitesimalTwistedAd_evenOdd_zero_eq_liePPlusMinus :
    {X : CliffordAlgebra Q | ∀ U ∈ evenOdd Q 0, infinitesimalTwistedAd Q X U ∈ evenOdd Q 0} =
      (liePPlusMinus Q : Set (CliffordAlgebra Q)) := by
  ext X; change (∀ U ∈ evenOdd Q 0, involute X * U - U * X ∈ evenOdd Q 0) ↔ X ∈ evenOdd Q 0
  refine ⟨fun h ↦ ?_,
    fun hX U hU ↦ (involute_eq_self_iff.mpr hX).symm ▸ (liePPlusMinus Q).lie_mem hX hU⟩
  have h1 := h 1 (one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨1, map_one _⟩))
  rw [mul_one, one_mul] at h1; exact involute_eq_self_iff.mp (sub_eq_zero.mp
    (eq_zero_of_eq_and_eq_neg Q (involute_eq_self_iff.mpr h1)
      (by rw [map_sub, involute_involute]; abel)))

variable [FiniteDimensional K V]
private lemma eq_zero_of_mem_evenOdd_one_of_anticomm_ι (hQ : Q.Nondegenerate)
    {X₁ : CliffordAlgebra Q} (hX₁ : X₁ ∈ evenOdd Q 1)
    (hanti : ∀ v : V, X₁ * ι Q v + ι Q v * X₁ = 0) : X₁ = 0 := by
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb_ortho : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  apply (basis Q b).repr.injective; ext s; rw [map_zero, Finsupp.zero_apply]
  rcases Nat.even_or_odd s.card with hs_even | hs_odd
  · have hinv := basis_repr_involute hb_ortho X₁ s
    rw [involute_eq_neg_iff.mpr hX₁, map_neg, Finsupp.neg_apply, hs_even.neg_one_pow,
      one_mul] at hinv
    exact (mul_eq_zero.mp (show (2 : K) * (basis Q b).repr X₁ s = 0 by
      linear_combination -hinv)).resolve_left (Invertible.ne_zero 2)
  · obtain ⟨i, hi⟩ : s.Nonempty := Finset.card_pos.mp (by obtain ⟨k, hk⟩ := hs_odd; omega)
    have heven_sub : Even (s.card - 1) := by obtain ⟨k, hk⟩ := hs_odd; exact ⟨k, by omega⟩
    have hrev_comm : ι Q (b i) * reverse (basis Q b s) = reverse (basis Q b s) * ι Q (b i) := by
      simpa only [reverse.map_mul, reverse_ι] using congrArg reverse
        (show basis Q b s * ι Q (b i) = ι Q (b i) * basis Q b s by
          rw [basis_mul_ι_of_mem hb_ortho hi, heven_sub.neg_one_pow, one_smul])
    have hsq (z : CliffordAlgebra Q) : ι Q (b i) * (ι Q (b i) * z) = Q (b i) • z := by
      rw [← mul_assoc, ι_sq_scalar, Algebra.smul_def]
    have h0 := congrArg (fun z ↦ scalarTrace Q ((ι Q (b i) * reverse (basis Q b s)) * z))
      (hanti (b i))
    rw [mul_zero, map_zero, mul_add, map_add, ← mul_assoc _ X₁, scalarTrace_mul_comm _ (ι Q (b i)),
      ← mul_assoc (ι Q (b i)), hsq, Algebra.smul_mul_assoc, hrev_comm, mul_assoc (reverse _), hsq,
      Algebra.mul_smul_comm, map_smul, smul_eq_mul, scalarTrace_reverse_basis_mul hb_ortho s X₁,
      ← two_mul] at h0
    have h1 := (mul_eq_zero.mp
      ((mul_eq_zero.mp h0).resolve_left (Invertible.ne_zero 2))).resolve_left (haniso i)
    exact (mul_eq_zero.mp h1).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ haniso j)

private lemma mem_evenOdd_zero_of_infinitesimalTwistedAd_ι_mem_odd (hQ : Q.Nondegenerate)
    {X : CliffordAlgebra Q} (h : ∀ v : V, involute X * ι Q v - ι Q v * X ∈ evenOdd Q 1) :
    X ∈ evenOdd Q 0 := by
  let X₀ := (⅟(2 : K)) • (involute X + X); let X₁ := (⅟(2 : K)) • (X - involute X)
  have hX₀ : X₀ ∈ evenOdd Q 0 := by
    rw [← involute_eq_self_iff, map_smul, map_add, involute_involute, add_comm]
  have hX₁ : X₁ ∈ evenOdd Q 1 := by
    rw [← involute_eq_neg_iff, map_smul, map_sub, involute_involute]; module
  have hdecomp : X = X₀ + X₁ := (half_add_sub_eq Q X (involute X)).symm
  refine (hdecomp.trans ?_) ▸ hX₀
  rw [eq_zero_of_mem_evenOdd_one_of_anticomm_ι Q hQ hX₁ fun v ↦ ?_, add_zero]
  have hι := gradeSubmodule_le_evenOdd Q 1 (gradeSubmodule_one Q ▸ LinearMap.mem_range_self (ι Q) v)
  have hexp : involute X * ι Q v - ι Q v * X =
      (X₀ * ι Q v - ι Q v * X₀) - (X₁ * ι Q v + ι Q v * X₁) := by
    rw [show involute X = X₀ - X₁ by
      rw [hdecomp, map_add, involute_eq_self_iff.mpr hX₀, involute_eq_neg_iff.mpr hX₁]; abel]
    conv_lhs => rhs; rw [hdecomp]
    noncomm_ring
  have hodd_p : X₀ * ι Q v - ι Q v * X₀ ∈ evenOdd Q 1 := Submodule.sub_mem _
    ((zero_add (1 : ZMod 2)) ▸ mul_mem_evenOdd Q hX₀ hι)
    ((add_zero (1 : ZMod 2)) ▸ mul_mem_evenOdd Q hι hX₀)
  exact eq_zero_of_mem_evenOdd_zero_and_one Q (Submodule.add_mem _
    ((show (1 : ZMod 2) + 1 = 0 by decide) ▸ mul_mem_evenOdd Q hX₁ hι)
    ((show (1 : ZMod 2) + 1 = 0 by decide) ▸ mul_mem_evenOdd Q hι hX₁))
    (by simpa only [hexp, sub_sub_cancel] using Submodule.sub_mem _ hodd_p (h v))

theorem setOf_infinitesimalTwistedAd_evenOdd_one_eq_liePPlusMinus (hQ : Q.Nondegenerate) :
    {X : CliffordAlgebra Q | ∀ U ∈ evenOdd Q 1, infinitesimalTwistedAd Q X U ∈ evenOdd Q 1} =
      (liePPlusMinus Q : Set (CliffordAlgebra Q)) := by
  ext X; change (∀ U ∈ evenOdd Q 1, involute X * U - U * X ∈ evenOdd Q 1) ↔ X ∈ evenOdd Q 0
  refine ⟨fun h ↦ mem_evenOdd_zero_of_infinitesimalTwistedAd_ι_mem_odd Q hQ fun v ↦
    h (ι Q v) (gradeSubmodule_le_evenOdd Q 1
      (gradeSubmodule_one Q ▸ LinearMap.mem_range_self (ι Q) v)), fun hX U hU ↦ ?_⟩
  rw [involute_eq_self_iff.mpr hX]; exact Submodule.sub_mem _
    ((zero_add (1 : ZMod 2)) ▸ mul_mem_evenOdd Q hX hU)
    ((add_zero (1 : ZMod 2)) ▸ mul_mem_evenOdd Q hU hX)

theorem setOf_infinitesimalTwistedAd_gradePair_zero_top_eq_lieGammaCheckZeroTop
    (hQ : Q.Nondegenerate) : {X : CliffordAlgebra Q | ∀ U ∈ gradePair Q 0 (finrank K V),
      infinitesimalTwistedAd Q X U ∈ gradePair Q 0 (finrank K V)} =
      (lieGammaCheckZeroTop Q hQ : Set (CliffordAlgebra Q)) := by
  ext X; change (∀ U ∈ gradePair Q 0 (finrank K V),
    infinitesimalTwistedAd Q X U ∈ gradePair Q 0 (finrank K V)) ↔ X ∈ lieGammaCheckZeroTop Q hQ
  simp only [mem_lieGammaCheckZeroTop_iff, infinitesimalTwistedAd_apply]
  refine ⟨fun h ↦ ?_, fun hX U hU ↦ ?_⟩
  · have h1 : (1 : CliffordAlgebra Q) ∈ gradePair Q 0 (finrank K V) := mem_gradePair_iff.mpr
      (Submodule.mem_sup_left ((gradeSubmodule_zero Q).symm ▸ Submodule.mem_one.mpr ⟨1, map_one _⟩))
    have hdiff := mem_gradePair_iff.mp (by simpa only [mul_one, one_mul] using h 1 h1)
    have hX₀ : (⅟(2 : K)) • (involute X + X) ∈ evenOdd Q 0 := by
      rw [← involute_eq_self_iff, map_smul, map_add, involute_involute, add_comm]
    rw [← half_add_sub_eq Q X (involute X),
      show (⅟(2 : K)) • (X - involute X) = -((⅟(2 : K)) • (involute X - X)) by module]
    split_ifs with heven
    · have htop : gradeSubmodule Q (finrank K V) ≤ evenOdd Q 0 :=
        (ZMod.natCast_eq_zero_iff_even.mpr heven) ▸ gradeSubmodule_le_evenOdd Q (finrank K V)
      exact Submodule.add_mem _ hX₀ (Submodule.neg_mem _
        (Submodule.smul_mem _ _ (sup_le (gradeSubmodule_le_evenOdd Q 0) htop hdiff)))
    · exact Submodule.add_mem _ (Submodule.mem_sup_left hX₀) (Submodule.neg_mem _
        (sup_le_sup_right (gradeSubmodule_le_evenOdd Q 0) _ (Submodule.smul_mem _ _ hdiff)))
  · split_ifs at hX with heven
    · rw [involute_eq_self_iff.mpr hX]
      obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hU)
      obtain ⟨r, rfl⟩ := Submodule.mem_one.mp ((gradeSubmodule_zero Q) ▸ ha)
      rw [mul_add, add_mul, Algebra.commutes, ((gradeSubmodule_top_comm Q hQ hz).1 X hX).symm,
        sub_self]; exact Submodule.zero_mem _
    · have hodd : Odd (finrank K V) := Nat.not_even_iff_odd.mp heven
      rw [gradePair_zero_top_eq_center Q hQ hodd] at hU ⊢
      obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hX
      have hz_odd := (ZMod.natCast_eq_one_iff_odd.mpr hodd) ▸ gradeSubmodule_le_evenOdd Q _ hz
      have hz_cent : z ∈ Subalgebra.center K (CliffordAlgebra Q) := by
        rw [← Subalgebra.mem_toSubmodule, ← gradePair_zero_top_eq_center Q hQ hodd, gradePair_def]
        exact Submodule.mem_sup_right hz
      have hU' : U ∈ Subalgebra.center K (CliffordAlgebra Q) := hU
      rw [show involute (u + z) * U - U * (u + z) = ((-2 : K) • z) * U by
        rw [map_add, involute_eq_self_iff.mpr hu, involute_eq_neg_iff.mpr hz_odd,
          (Subalgebra.mem_center_iff.mp hU' (u + z)).symm, neg_smul, two_smul, neg_mul,
          add_mul, add_mul, add_mul, neg_mul, neg_add]; abel]
      exact Subalgebra.mul_mem _ (Subalgebra.smul_mem _ hz_cent (-2 : K)) hU'

theorem setOf_infinitesimalTwistedAd_gradeSubmodule_one_eq_lieLipschitz (hQ : Q.Nondegenerate) :
    {X : CliffordAlgebra Q | ∀ U ∈ gradeSubmodule Q 1,
      infinitesimalTwistedAd Q X U ∈ gradeSubmodule Q 1} =
      (lieLipschitz Q : Set (CliffordAlgebra Q)) := by
  ext X; change (∀ U ∈ gradeSubmodule Q 1, infinitesimalTwistedAd Q X U ∈ gradeSubmodule Q 1) ↔
    X ∈ lieLipschitz Q; simp only [mem_lieLipschitz_iff, infinitesimalTwistedAd_apply]
  refine ⟨fun h ↦ ?_, fun hX U hU ↦ ?_⟩
  · have hX_even : X ∈ evenOdd Q 0 := mem_evenOdd_zero_of_infinitesimalTwistedAd_ι_mem_odd Q hQ
      fun v ↦ gradeSubmodule_le_evenOdd Q 1
        (h (ι Q v) (gradeSubmodule_one Q ▸ LinearMap.mem_range_self (ι Q) v))
    have hlie_ι (v : V) : ⁅X, ι Q v⁆ ∈ LinearMap.range (ι Q) := by
      rw [← gradeSubmodule_one, Ring.lie_def]; simpa only [involute_eq_self_iff.mpr hX_even] using
        h (ι Q v) (gradeSubmodule_one Q ▸ LinearMap.mem_range_self (ι Q) v)
    have hrev_even : reverse X ∈ evenOdd Q 0 := by
      rw [← involute_eq_self_iff, involute_reverse_comm', involute_eq_self_iff.mpr hX_even]
    have hsum_cent : reverse X + X ∈ Subalgebra.center K (CliffordAlgebra Q) :=
      mem_center_of_comm_ι Q fun v ↦ sub_eq_zero.mp (by
        obtain ⟨w, hw⟩ := hlie_ι v; rw [← Ring.lie_def, add_lie, add_comm]
        refine add_eq_zero_iff_eq_neg.mpr ((show ⁅X, ι Q v⁆ = reverse ⁅X, ι Q v⁆ by
          rw [← hw, reverse_ι]).trans ?_)
        rw [Ring.lie_def, Ring.lie_def, map_sub, reverse.map_mul, reverse.map_mul, reverse_ι]; abel)
    have hsum_g0 : reverse X + X ∈ gradeSubmodule Q 0 := by
      rcases Nat.even_or_odd (finrank K V) with heven | hodd
      · rw [← center_toSubmodule_of_even Q hQ heven]; exact hsum_cent
      · obtain ⟨a, ha, z, hz, haz⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp
          (by rw [gradePair_zero_top_eq_center Q hQ hodd]; exact hsum_cent))
        have hz_odd := (ZMod.natCast_eq_one_iff_odd.mpr hodd) ▸ gradeSubmodule_le_evenOdd Q _ hz
        have hz_even : z ∈ evenOdd Q 0 := by
          simpa only [← haz, add_sub_cancel_left] using Submodule.sub_mem _
            (Submodule.add_mem _ hrev_even hX_even) (gradeSubmodule_le_evenOdd Q 0 ha)
        rwa [← haz, eq_zero_of_mem_evenOdd_zero_and_one Q hz_even hz_odd, add_zero]
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp
      ((gradeSubmodule_zero Q) ▸ Submodule.smul_mem _ (⅟(2 : K)) hsum_g0)
    let Xneg := (⅟(2 : K)) • (X - reverse X)
    have hsumX : X = algebraMap K (CliffordAlgebra Q) r + Xneg :=
      hr.symm ▸ (half_add_sub_eq Q X (reverse X)).symm
    have hXneg_g2 : Xneg ∈ gradeSubmodule Q 2 := (gradeSubmodule_two Q).symm ▸
      mem_quadraticLieSubalgebra_of_mem_even_of_reverse_eq_neg_of_lie_ι_mem_range_ι Q hQ
        (Submodule.smul_mem _ _ (Submodule.sub_mem _ hX_even hrev_even))
        (by simp only [Xneg, map_smul, map_sub, reverse_reverse]; module) fun v ↦ by
          rw [eq_sub_of_add_eq' hsumX.symm, sub_lie, show ⁅algebraMap K _ r, ι Q v⁆ = 0 from
            sub_eq_zero.mpr (Algebra.commutes r _), sub_zero]; exact hlie_ι v
    rw [hsumX]; exact Submodule.add_mem _
      (Submodule.mem_sup_left ((gradeSubmodule_zero Q).symm ▸ Submodule.mem_one.mpr ⟨r, rfl⟩))
      (Submodule.mem_sup_right hXneg_g2)
  · obtain ⟨a, ha, B, hB, rfl⟩ := Submodule.mem_sup.mp hX
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp ((gradeSubmodule_zero Q) ▸ ha)
    rw [gradeSubmodule_two] at hB; rw [gradeSubmodule_one] at hU ⊢; obtain ⟨v, rfl⟩ := hU
    rw [involute_eq_self_iff.mpr (Submodule.add_mem _
      (one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨r, rfl⟩))
      (quadraticLieSubalgebra_le_evenOdd_zero Q hB)), ← Ring.lie_def, add_lie,
      show ⁅algebraMap K (CliffordAlgebra Q) r, ι Q v⁆ = 0 from
        sub_eq_zero.mpr (Algebra.commutes r _), zero_add]
    exact lie_ι_mem_range_ι_of_mem_quadraticLieSubalgebra Q hB v
end InfinitesimalTwistedAd

/-! ### Inclusion, intersection, coincidence, and distinctness relations -/

section Relations
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
private lemma lie_le {L₁ L₂ : LieSubalgebra K (CliffordAlgebra Q)}
    (h : L₁.toSubmodule ≤ L₂.toSubmodule) : L₁ ≤ L₂ := by
  rwa [← LieSubalgebra.toSubmodule_le_toSubmodule]

variable [Invertible (2 : K)]
theorem lieLipschitz_le_lieQPlusMinus : lieLipschitz Q ≤ lieQPlusMinus Q :=
  lie_le Q (by rw [lieLipschitz_toSubmodule, lieQPlusMinus_toSubmodule]; exact
    sup_le_sup_left (gradeSubmodule_le_quatSubspace Q 2) _)
theorem lieQPlusMinus_le_liePPlusMinus : lieQPlusMinus Q ≤ liePPlusMinus Q := by
  rw [lieQPlusMinus_def]; exact inf_le_left
theorem lieQPlusMinus_le_lieAPlusMinus : lieQPlusMinus Q ≤ lieAPlusMinus Q := by
  rw [lieQPlusMinus_def]; exact inf_le_right
theorem lieQPlusMinus_le_lieBPlusMinus : lieQPlusMinus Q ≤ lieBPlusMinus Q := fun _ hx ↦ by
  rcases mem_lieQPlusMinus_iff_evenOdd_and_reverse.mp hx with ⟨he, hr⟩
  exact mem_lieBPlusMinus_iff_star_add_self.mpr
    ((star_eq_reverse_of_involute_eq Q (involute_eq_self_iff.mpr he)).symm ▸ hr)
theorem lieQPlusMinus_eq_lieAPlusMinus_inf_liePPlusMinus :
    lieQPlusMinus Q = lieAPlusMinus Q ⊓ liePPlusMinus Q := by rw [lieQPlusMinus_def, inf_comm]
theorem lieQPlusMinus_eq_lieBPlusMinus_inf_liePPlusMinus :
    lieQPlusMinus Q = lieBPlusMinus Q ⊓ liePPlusMinus Q :=
  le_antisymm (le_inf (lieQPlusMinus_le_lieBPlusMinus Q) (lieQPlusMinus_le_liePPlusMinus Q))
    fun x hx ↦ by
      have hb := mem_lieBPlusMinus_iff_star_add_self.mp
        ((inf_le_left : lieBPlusMinus Q ⊓ liePPlusMinus Q ≤ lieBPlusMinus Q) hx)
      have hp := mem_liePPlusMinus_iff.mp
        ((inf_le_right : lieBPlusMinus Q ⊓ liePPlusMinus Q ≤ liePPlusMinus Q) hx)
      exact mem_lieQPlusMinus_iff_evenOdd_and_reverse.mpr
        ⟨hp, (star_eq_reverse_of_involute_eq Q (involute_eq_self_iff.mpr hp)) ▸ hb⟩
theorem lieQPlusMinus_eq_lieAPlusMinus_inf_lieBPlusMinus :
    lieQPlusMinus Q = lieAPlusMinus Q ⊓ lieBPlusMinus Q :=
  le_antisymm (le_inf (lieQPlusMinus_le_lieAPlusMinus Q) (lieQPlusMinus_le_lieBPlusMinus Q))
    fun x hx ↦ by
      have ha := mem_lieAPlusMinus_iff_reverse_add_self.mp
        ((inf_le_left : lieAPlusMinus Q ⊓ lieBPlusMinus Q ≤ lieAPlusMinus Q) hx)
      have hb := mem_lieBPlusMinus_iff_star_add_self.mp
        ((inf_le_right : lieAPlusMinus Q ⊓ lieBPlusMinus Q ≤ lieBPlusMinus Q) hx)
      have hdiff := gradeSubmodule_le_evenOdd Q 0 ((show reverse x + x - (star x + x) =
        reverse x - star x by abel) ▸ Submodule.sub_mem _ ha hb)
      have h0 := eq_zero_of_eq_and_eq_neg Q (involute_eq_self_iff.mpr hdiff)
        (by rw [star_def', map_sub, involute_involute]; abel)
      have hrev_eq : reverse x = reverse (involute x) := by rw [← star_def, sub_eq_zero.mp h0]
      exact mem_lieQPlusMinus_iff_evenOdd_and_reverse.mpr ⟨involute_eq_self_iff.mp
        (by rw [← reverse_reverse (involute x), ← hrev_eq, reverse_reverse]), ha⟩
theorem lieSpinStd_le_lieSpinQ : lieSpinStd Q ≤ lieSpinQ Q :=
  lie_le Q (by rw [lieSpinStd_toSubmodule, lieSpinQ_toSubmodule]; exact
    gradeSubmodule_le_quatSubspace Q 2)
theorem lieSpinQ_le_lieSpinA : lieSpinQ Q ≤ lieSpinA Q :=
  lie_le Q (by rw [lieSpinQ_toSubmodule, lieSpinA_toSubmodule]; exact le_sup_left)
theorem lieSpinA_le_lieAPlusMinus : lieSpinA Q ≤ lieAPlusMinus Q :=
  lie_le Q (by rw [lieSpinA_toSubmodule, lieAPlusMinus_toSubmodule]; exact le_sup_right)
theorem lieAPlusMinus_le_lieAPrimeSubspace [FiniteDimensional K V] :
    (lieAPlusMinus Q).toSubmodule ≤ lieAPrimeSubspace Q := by
  rw [lieAPlusMinus_toSubmodule, lieAPrimeSubspace_def]; split_ifs <;> [exact le_sup_left; rfl]
theorem lieSpinQ_le_lieSpinB : lieSpinQ Q ≤ lieSpinB Q :=
  lie_le Q (by rw [lieSpinQ_toSubmodule, lieSpinB_toSubmodule]; exact le_sup_right)
theorem lieSpinB_le_lieBPlusMinus : lieSpinB Q ≤ lieBPlusMinus Q :=
  lie_le Q (by rw [lieSpinB_toSubmodule, lieBPlusMinus_toSubmodule]; exact le_sup_right)
theorem lieBPlusMinus_le_lieBPrimeSubspace [FiniteDimensional K V] :
    (lieBPlusMinus Q).toSubmodule ≤ lieBPrimeSubspace Q := by
  rw [lieBPlusMinus_toSubmodule, lieBPrimeSubspace_def]; split_ifs <;> [exact le_sup_left; rfl]

variable [FiniteDimensional K V]
private lemma exists_ne_zero_mem_gradeSubmodule {k : ℕ} (hk : k ≤ finrank K V) :
    ∃ x ∈ gradeSubmodule Q k, x ≠ 0 := by
  obtain ⟨⟨x, hx⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    ((finrank_gradeSubmodule_eq_choose Q k).symm ▸ Nat.choose_pos hk)
  exact ⟨x, hx, fun h0 ↦ hne (Subtype.ext h0)⟩
private lemma ne_of_gradeSubmodule_le {k : ℕ} (hk : k ≤ finrank K V)
    {L₁ L₂ : LieSubalgebra K (CliffordAlgebra Q)} (h₂ : gradeSubmodule Q k ≤ L₂.toSubmodule)
    (h₁ : ∀ x ∈ L₁, gradeProj Q k x = 0) : L₁ ≠ L₂ := fun heq ↦ by
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_mem_gradeSubmodule Q hk
  exact hne ((gradeProj_eq_self_of_mem hx).symm.trans (h₁ x (heq.symm ▸ h₂ hx)))
private lemma quatSubspace_le_of_le (k : ZMod 4) {S : Submodule K (CliffordAlgebra Q)}
    (h : ∀ j ≤ finrank K V, (j : ZMod 4) = k → gradeSubmodule Q j ≤ S) : quatSubspace Q k ≤ S := by
  rw [quatSubspace_eq_iSup_gradeSubmodule]; refine iSup_le fun ⟨j, hj⟩ ↦ ?_
  by_cases hle : j ≤ finrank K V <;> [exact h j hle hj;
    exact (gradeSubmodule_eq_bot_of_finrank_lt Q (Nat.lt_of_not_ge hle)) ▸ bot_le]
private lemma quatSubspace_two_eq_of_le_five (hn : finrank K V ≤ 5) :
    quatSubspace Q 2 = gradeSubmodule Q 2 :=
  le_antisymm (quatSubspace_le_of_le Q 2 fun j hj hmod ↦ by
    have := mod_four_of_cast_eq (r := 2) (by decide) hmod; exact (show j = 2 by omega) ▸ le_rfl)
    (gradeSubmodule_le_quatSubspace Q 2)

theorem lieQPlusMinus_lt_lieBPlusMinus (hpos : 0 < finrank K V) :
    lieQPlusMinus Q < lieBPlusMinus Q :=
  lt_of_le_of_ne (lieQPlusMinus_le_lieBPlusMinus Q) (ne_of_gradeSubmodule_le Q hpos
    (by
      rw [lieBPlusMinus_toSubmodule]
      exact le_sup_of_le_right (le_trans (gradeSubmodule_le_quatSubspace Q 1) le_sup_left))
    fun x hx ↦ ((mem_evenOdd_iff_forall_gradeProj Q).mp
      (lieQPlusMinus_le_liePPlusMinus Q hx)) 1 (by decide))
theorem lieAPlusMinus_ne_lieBPlusMinus (hpos : 0 < finrank K V) :
    lieAPlusMinus Q ≠ lieBPlusMinus Q := fun heq ↦
  lt_irrefl _ (by simpa only [lieQPlusMinus_eq_lieAPlusMinus_inf_lieBPlusMinus, heq, inf_idem]
    using lieQPlusMinus_lt_lieBPlusMinus Q hpos)
theorem liePPlusMinus_ne_lieBPlusMinus (hpos : 0 < finrank K V) :
    liePPlusMinus Q ≠ lieBPlusMinus Q := fun heq ↦
  lt_irrefl _ (by simpa only [lieQPlusMinus_eq_lieBPlusMinus_inf_liePPlusMinus, heq, inf_idem]
    using lieQPlusMinus_lt_lieBPlusMinus Q hpos)
theorem lieQPlusMinus_eq_liePPlusMinus_of_finrank_le_three (hn : finrank K V ≤ 3) :
    lieQPlusMinus Q = liePPlusMinus Q := LieSubalgebra.toSubmodule_injective (by
  have hq0 : quatSubspace Q 0 = gradeSubmodule Q 0 :=
    le_antisymm (quatSubspace_le_of_le Q 0 fun j hj hmod ↦ by
      have := mod_four_of_cast_eq (r := 0) (by decide) hmod; exact (show j = 0 by omega) ▸ le_rfl)
      (gradeSubmodule_le_quatSubspace Q 0)
  rw [lieQPlusMinus_toSubmodule, liePPlusMinus_toSubmodule, ← quatSubspace_zero_sup_two Q, hq0])
theorem liePPlusMinus_eq_lieAPlusMinus_of_finrank_le_two (hn : finrank K V ≤ 2) :
    liePPlusMinus Q = lieAPlusMinus Q := by
  have hq3 : quatSubspace Q 3 = ⊥ := eq_bot_iff.mpr (quatSubspace_le_of_le Q 3 fun j hj hmod ↦ by
    have := mod_four_of_cast_eq (r := 3) (by decide) hmod; omega)
  rw [← lieQPlusMinus_eq_liePPlusMinus_of_finrank_le_three Q (by omega)]
  exact LieSubalgebra.toSubmodule_injective
    (by rw [lieQPlusMinus_toSubmodule, lieAPlusMinus_toSubmodule, hq3, sup_bot_eq])
theorem lieQPlusMinus_eq_liePPlusMinus_and_lieAPlusMinus_of_one_or_two
    (hn : finrank K V = 1 ∨ finrank K V = 2) :
    lieQPlusMinus Q = liePPlusMinus Q ∧ liePPlusMinus Q = lieAPlusMinus Q ∧
      lieAPlusMinus Q ≠ lieBPlusMinus Q :=
  ⟨lieQPlusMinus_eq_liePPlusMinus_of_finrank_le_three Q (by omega),
    liePPlusMinus_eq_lieAPlusMinus_of_finrank_le_two Q (by omega),
    lieAPlusMinus_ne_lieBPlusMinus Q (by omega)⟩
theorem liePPlusMinus_ne_lieAPlusMinus (hn : 3 ≤ finrank K V) :
    liePPlusMinus Q ≠ lieAPlusMinus Q := ne_of_gradeSubmodule_le Q hn
  (by
    rw [lieAPlusMinus_toSubmodule]
    exact le_sup_of_le_right (le_trans (gradeSubmodule_le_quatSubspace Q 3) le_sup_right))
  fun x hx ↦ ((mem_evenOdd_iff_forall_gradeProj Q).mp hx) 3 (by decide)
theorem lieQPlusMinus_eq_liePPlusMinus_and_ne_of_finrank_eq_three (hn : finrank K V = 3) :
    lieQPlusMinus Q = liePPlusMinus Q ∧ liePPlusMinus Q ≠ lieAPlusMinus Q ∧
      lieAPlusMinus Q ≠ lieBPlusMinus Q :=
  ⟨lieQPlusMinus_eq_liePPlusMinus_of_finrank_le_three Q (by omega),
    liePPlusMinus_ne_lieAPlusMinus Q (by omega), lieAPlusMinus_ne_lieBPlusMinus Q (by omega)⟩
theorem lieQPlusMinus_ne_liePPlusMinus (hn : 4 ≤ finrank K V) :
    lieQPlusMinus Q ≠ liePPlusMinus Q := ne_of_gradeSubmodule_le Q hn
  (by
    rw [liePPlusMinus_toSubmodule]
    exact (show ((4 : ℕ) : ZMod 2) = 0 by decide) ▸ gradeSubmodule_le_evenOdd Q 4)
  fun x hx ↦ eq_zero_of_two_smul_eq_zero Q (by
    have h := gradeProj_eq_zero_of_mem (by decide : 4 ≠ 0)
      (mem_lieQPlusMinus_iff_evenOdd_and_reverse.mp hx).2
    rwa [map_add, gradeProj_reverse, show (4 : ℕ).choose 2 = 6 by decide,
      Even.neg_one_pow ⟨3, rfl⟩, one_smul, ← two_smul K] at h)
theorem lieLipschitz_eq_lieQPlusMinus_of_finrank_le_five (hn : finrank K V ≤ 5) :
    lieLipschitz Q = lieQPlusMinus Q := LieSubalgebra.toSubmodule_injective
  (by rw [lieLipschitz_toSubmodule, lieQPlusMinus_toSubmodule, quatSubspace_two_eq_of_le_five Q hn])
theorem lieSpinStd_eq_lieSpinQ_of_finrank_le_five (hn : finrank K V ≤ 5) :
    lieSpinStd Q = lieSpinQ Q := LieSubalgebra.toSubmodule_injective
  (by rw [lieSpinStd_toSubmodule, lieSpinQ_toSubmodule, quatSubspace_two_eq_of_le_five Q hn])
theorem lieLipschitz_ne_lieQPlusMinus_of_six_le_finrank (hn : 6 ≤ finrank K V) :
    lieLipschitz Q ≠ lieQPlusMinus Q := ne_of_gradeSubmodule_le Q hn
  (by
    rw [lieQPlusMinus_toSubmodule]
    exact le_sup_of_le_right
      ((show ((6 : ℕ) : ZMod 4) = 2 by decide) ▸ gradeSubmodule_le_quatSubspace Q 6))
  fun x hx ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, gradeProj_eq_zero_of_mem (by decide : 6 ≠ 0) ha,
      gradeProj_eq_zero_of_mem (by decide : 6 ≠ 2) hb, add_zero]
theorem lieLipschitz_ne_lieQPlusMinus_of_finrank_eq_six (hn : finrank K V = 6) :
    lieLipschitz Q ≠ lieQPlusMinus Q := lieLipschitz_ne_lieQPlusMinus_of_six_le_finrank Q (by omega)
theorem lieSpinStd_ne_lieSpinQ_of_six_le_finrank (hn : 6 ≤ finrank K V) :
    lieSpinStd Q ≠ lieSpinQ Q := fun heq ↦
  lieLipschitz_ne_lieQPlusMinus_of_six_le_finrank Q hn (LieSubalgebra.toSubmodule_injective (by
    rw [lieLipschitz_toSubmodule, lieQPlusMinus_toSubmodule, ← lieSpinStd_toSubmodule,
      ← lieSpinQ_toSubmodule, heq]))
theorem lieQPlusMinus_le_lieQPrime (hQ : Q.Nondegenerate) : lieQPlusMinus Q ≤ lieQPrime Q hQ :=
  lie_le Q (by rw [lieQPlusMinus_toSubmodule, lieQPrime_toSubmodule_eq_sup]; exact le_sup_left)
theorem lieQPrime_le_liePPlusMinus (hQ : Q.Nondegenerate) (heven : Even (finrank K V)) :
    lieQPrime Q hQ ≤ liePPlusMinus Q := lie_le Q (by
  rw [lieQPrime_toSubmodule_eq_sup, liePPlusMinus_toSubmodule]
  refine sup_le (sup_le (gradeSubmodule_le_evenOdd Q 0) ?_)
    ((ZMod.natCast_eq_zero_iff_even.mpr heven) ▸ gradeSubmodule_le_evenOdd Q (finrank K V))
  rw [← quatSubspace_zero_sup_two Q]; exact le_sup_right)
theorem lieQPlusMinus_eq_lieQPrime (hQ : Q.Nondegenerate) (hmod : (finrank K V : ZMod 4) = 2) :
    lieQPlusMinus Q = lieQPrime Q hQ := LieSubalgebra.toSubmodule_injective
  (by rw [lieQPlusMinus_toSubmodule, lieQPrime_toSubmodule,
    ite_eq_left_iff.mpr fun h ↦ absurd hmod h])
theorem lieQPrime_eq_liePPlusMinus_of_finrank_eq_four (hQ : Q.Nondegenerate)
    (hn : finrank K V = 4) : lieQPrime Q hQ = liePPlusMinus Q :=
  LieSubalgebra.toSubmodule_injective (by
    rw [lieQPrime_toSubmodule_eq_sup, liePPlusMinus_toSubmodule, ← quatSubspace_zero_sup_two Q, hn]
    have hq0 : quatSubspace Q 0 = gradeSubmodule Q 0 ⊔ gradeSubmodule Q 4 :=
      le_antisymm (quatSubspace_le_of_le Q 0 fun j hj hmod ↦ by
        have := mod_four_of_cast_eq (r := 0) (by decide) hmod
        rcases (show j = 0 ∨ j = 4 by omega) with rfl | rfl
        · exact le_sup_left
        · exact le_sup_right)
        (sup_le (gradeSubmodule_le_quatSubspace Q 0)
          ((show ((4 : ℕ) : ZMod 4) = 0 by decide) ▸ gradeSubmodule_le_quatSubspace Q 4))
    rw [hq0]; ac_rfl)
end Relations
end Papers.arxiv_2205_06045
