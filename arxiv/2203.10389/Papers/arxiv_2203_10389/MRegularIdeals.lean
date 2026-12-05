module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susmita Mallick, "On m-quasi-ideals in
   m-regular ordered semigroups", arXiv:2203.10389v1, https://arxiv.org/abs/2203.10389. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10389.MRegularCharacterization

/-!
# Section 4 (Part 3): Two-Sided `m`-Ideals, Structural Corollaries, and Non-Vacuity

Formalization of Lemma 4.16 and Theorem 4.17 of Susmita Mallick, *"On m-quasi-ideals in m-regular
ordered semigroups"* (`arXiv:2203.10389v1`), together with positive intended-domain non-vacuity
checks on `MinSemigroup (Fin 3)`, `Multiplicative ℕ+`, and a non-commutative finite left-zero band:
- `m`-regularity of two-sided `m`-ideals (`IsMTwoSidedIdeal.isMRegular_subsemigroup`,
  `IsMTwoSidedIdeal.isMRegularOrderedSemigroup`, Lemma 4.16 ).
- Structural properties of `m`-regular ordered semigroups (Theorem 4.17):
  - `(1)`: decomposition `Q = R ∩ L = downClosure (R * L)` of every `m`-quasi-ideal
    (`exists_mRightIdeal_inter_mLeftIdeal_eq`);
  - `(2)`: cubic stabilization `downClosure (Q^2) = downClosure (Q^3)`
    (`downClosure_setPow_two_eq_three`);
  - `(3)`: every `m`-bi-ideal is an `m`-quasi-ideal (`isMBiIdeal_isMQuasiIdeal`);
  - `(4)`: every `m`-bi-ideal of a two-sided `m`-ideal (or classical two-sided semigroup ideal)
    is an `m`-quasi-ideal (`isMBiIdeal_subsemigroup_isMQuasiIdeal`,
    `isMBiIdeal_semigroupIdeal_isMQuasiIdeal`).

## Source correspondence

- `main.tex` (`arXiv:2203.10389v1`, Section 4):
  - Lemma 4.16: `IsMTwoSidedIdeal.isMRegular_subsemigroup`,
    `IsMTwoSidedIdeal.isMRegularOrderedSemigroup`.
  - Theorem 4.17(1): `IsMRegularOrderedSemigroup.exists_mRightIdeal_inter_mLeftIdeal_eq`.
  - Theorem 4.17(2): `IsMRegularOrderedSemigroup.downClosure_setPow_two_eq_three`.
  - Theorem 4.17(3): `IsMRegularOrderedSemigroup.isMBiIdeal_isMQuasiIdeal`.
  - Theorem 4.17(4): `IsMRegularOrderedSemigroup.isMBiIdeal_subsemigroup_isMQuasiIdeal`,
    `IsMRegularOrderedSemigroup.isMBiIdeal_semigroupIdeal_isMQuasiIdeal`.
-/

public section

namespace Papers.arxiv_2203_10389

open PaperLib.OrderedSemigroup
open scoped Pointwise PaperLib.OrderedSemigroup

/-! ### Lemma 4.16 and Theorem 4.17 -/

section Lemma416

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A]

/-- Lemma 4.16: every two-sided `m`-ideal `J` (`1 ≤ m`) of an
`m`-regular ordered semigroup `A` is an `m`-regular subsemigroup of `A` (`∀ a ∈ J, ∃ y ∈ J^m,
a ≤ a * y * a`). -/
theorem IsMTwoSidedIdeal.isMRegular_subsemigroup {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) {J : Set A} (hJ : IsMTwoSidedIdeal m J) :
    ∀ a ∈ J, ∃ y ∈ setPow J m, a ≤ a * y * a := by
  intro a ha
  obtain ⟨x, hx, hax⟩ := hreg a
  have hy1 : x * a * x ∈ J := by
    have hxa : x * a ∈ J := hJ.1.mul_subset (Set.mul_mem_mul hx ha)
    exact hJ.2.mul_subset (Set.mul_mem_mul hxa hx)
  have hay1 : a ≤ a * (x * a * x) * a := by
    calc a ≤ (a * x) * a := hax
      _ ≤ (a * x) * (a * x * a) := mul_le_mul_right hax (a * x)
      _ = a * (x * a * x) * a := by simp only [mul_assoc]
  have hiter : ∀ k : ℕ, 1 ≤ k → ∃ y ∈ setPow J k, a ≤ a * y * a := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨x * a * x, hy1, hay1⟩
    | succ r hr ih =>
      obtain ⟨y, hy, hay⟩ := ih
      refine ⟨y * (a * (x * a * x)), ?_, ?_⟩
      · rw [setPow_succ J hr]
        exact Set.mul_mem_mul hy (hJ.isSubsemigroupSet.mul_mem ha hy1)
      · calc a ≤ a * y * a := hay
          _ ≤ a * y * (a * (x * a * x) * a) := mul_le_mul_right hay1 (a * y)
          _ = a * (y * (a * (x * a * x))) * a := by simp only [mul_assoc]
  exact hiter m hm

/-- Lemma 4.16 (bundled subsemigroup form): the subsemigroup `↥hJ.isSubsemigroupSet.toSubsemigroup`
of a two-sided `m`-ideal `J` (`1 ≤ m`) is an `m`-regular ordered semigroup. -/
theorem IsMTwoSidedIdeal.isMRegularOrderedSemigroup {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) {J : Set A} (hJ : IsMTwoSidedIdeal m J) :
    IsMRegularOrderedSemigroup m ↥hJ.isSubsemigroupSet.toSubsemigroup := by
  rintro ⟨a, ha⟩
  obtain ⟨y, hy, hay⟩ := hJ.isMRegular_subsemigroup hm hreg a ha
  have hmem : ∀ k : ℕ, 1 ≤ k → ∀ z ∈ setPow J k,
      ∃ w : ↥hJ.isSubsemigroupSet.toSubsemigroup,
        w ∈ setPow (Set.univ : Set ↥hJ.isSubsemigroupSet.toSubsemigroup) k ∧ (w : A) = z := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro z hz
      exact ⟨⟨z, hz⟩, Set.mem_univ _, rfl⟩
    | succ r hr ih =>
      intro z hz
      rw [setPow_succ J hr] at hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hz
      obtain ⟨wu, hwu, rfl⟩ := ih u hu
      refine ⟨wu * ⟨v, hv⟩, ?_, rfl⟩
      rw [setPow_succ Set.univ hr]
      exact Set.mul_mem_mul hwu (Set.mem_univ _)
  obtain ⟨w, hw, hwval⟩ := hmem m hm y hy
  refine ⟨w, hw, ?_⟩
  change a ≤ a * (w : A) * a
  rwa [hwval]

end Lemma416

section Theorem417

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A] [MulRightMono A]

/-- Theorem 4.17(1): in an `m`-regular ordered semigroup `A` (`1 ≤ m`), every `m`-quasi-ideal `Q`
has the form `Q = R ∩ L = downClosure (R * L)` for an `m`-right ideal `R` and `m`-left ideal `L`
of `A`. -/
theorem IsMRegularOrderedSemigroup.exists_mRightIdeal_inter_mLeftIdeal_eq {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) {Q : Set A} (hQ : IsMQuasiIdeal m Q) :
    ∃ R L : Set A,
      IsMRightIdeal m R ∧ IsMLeftIdeal m L ∧ Q = R ∩ L ∧ Q = downClosure (R * L) := by
  refine ⟨mRightIdealGen m Q, mLeftIdealGen m Q,
    isMRightIdeal_mRightIdealGen hQ.nonempty, isMLeftIdeal_mLeftIdealGen hQ.nonempty, ?_, ?_⟩
  · rw [Set.inter_comm]
    exact (hQ.eq_mLeftIdealGen_inter_mRightIdealGen hm).1
  · rw [mRegular_imp_downClosure_mul_eq_inter hm hreg
      (isMRightIdeal_mRightIdealGen hQ.nonempty) (isMLeftIdeal_mLeftIdealGen hQ.nonempty),
      Set.inter_comm]
    exact (hQ.eq_mLeftIdealGen_inter_mRightIdealGen hm).1

/-- Theorem 4.17(2): in an `m`-regular ordered semigroup `A` (`1 ≤ m`), every `m`-quasi-ideal `Q`
satisfies `downClosure (Q^2) = downClosure (Q^3)`. -/
theorem IsMRegularOrderedSemigroup.downClosure_setPow_two_eq_three {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) {Q : Set A} (hQ : IsMQuasiIdeal m Q) :
    downClosure (setPow Q 2) = downClosure (setPow Q 3) := by
  refine Set.Subset.antisymm ?_ (downClosure_mono (by
    rw [setPow_three, setPow_two, mul_assoc]
    exact Set.mul_subset_mul_left hQ.isSubsemigroupSet.mul_subset))
  have hQ2 : IsMQuasiIdeal m (downClosure (setPow Q 2)) := by
    rw [setPow_two]
    exact mRegular_imp_isClosedUnderLowerMul hm hreg ⟨Q, hQ⟩ ⟨Q, hQ⟩
  have hQ2eq := mRegular_imp_eq_mul_setPow hm hreg hQ2
  rw [← hQ2eq, setPow_two, downClosure_mul_downClosure, mul_assoc, downClosure_downClosure_mul,
    ← mul_assoc]
  refine downClosure_mono ?_
  rintro _ ⟨_, ⟨_, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, u, hu, rfl⟩, _, ⟨q₃, hq₃, q₄, hq₄, rfl⟩, rfl⟩
  dsimp only
  have hassoc : ((q₁ * q₂) * u) * (q₃ * q₄) = (q₁ * (q₂ * u * q₃)) * q₄ := by
    simp only [mul_assoc]
  rw [hassoc, setPow_three]
  have hmid : q₂ * u * q₃ ∈ Q :=
    (hQ.isMBiIdeal hm).mul_subset (Set.mul_mem_mul (Set.mul_mem_mul hq₂ hu) hq₃)
  exact Set.mul_mem_mul (Set.mul_mem_mul hq₁ hmid) hq₄

/-- Theorem 4.17(3): in an `m`-regular ordered semigroup `A` (`1 ≤ m`), every `m`-bi-ideal of `A`
is an `m`-quasi-ideal of `A`. -/
theorem IsMRegularOrderedSemigroup.isMBiIdeal_isMQuasiIdeal {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) {B : Set A} (hB : IsMBiIdeal m B) :
    IsMQuasiIdeal m B := by
  refine ⟨hB.isSubsemigroupSet, hB.isLowerSet, ?_⟩
  let ⟨b0, _⟩ := hB.nonempty
  have hAne : (Set.univ : Set A).Nonempty := ⟨b0, Set.mem_univ b0⟩
  have hR : IsMRightIdeal m (downClosure (B * setPow (Set.univ : Set A) m)) := by
    have hne := (hB.nonempty.mul (setPow_nonempty hAne hm)).mono (subset_downClosure _)
    have hmul : downClosure (B * setPow (Set.univ : Set A) m) *
        downClosure (B * setPow (Set.univ : Set A) m) ⊆
        downClosure (B * setPow (Set.univ : Set A) m) := by
      refine (downClosure_mul_downClosure_subset _ _).trans (downClosure_mono ?_)
      rintro _ ⟨_, ⟨b₁, hb₁, u, hu, rfl⟩, _, ⟨b₂, _, v, hv, rfl⟩, rfl⟩
      dsimp only
      have hassoc : (b₁ * u) * (b₂ * v) = b₁ * ((u * b₂) * v) := by simp only [mul_assoc]
      rw [hassoc]
      have huv : (u * b₂) * v ∈ setPow (Set.univ : Set A) (m + 1 + m) := by
        rw [setPow_add Set.univ (by omega) hm, setPow_succ Set.univ hm]
        exact Set.mul_mem_mul (Set.mul_mem_mul hu (Set.mem_univ b₂)) hv
      exact Set.mul_mem_mul hb₁ (setPow_univ_anti hm (by omega) huv)
    refine ⟨⟨hne, hmul⟩, isLowerSet_downClosure _, ?_⟩
    have h1 : downClosure (B * setPow (Set.univ : Set A) m) *
        setPow (Set.univ : Set A) m ⊆
        downClosure (B * setPow (Set.univ : Set A) m) *
          downClosure (setPow (Set.univ : Set A) m) :=
      Set.mul_subset_mul_left (subset_downClosure _)
    refine h1.trans ((downClosure_mul_downClosure_subset _ _).trans (downClosure_mono ?_))
    rintro _ ⟨_, ⟨b, hb, u, hu, rfl⟩, v, hv, rfl⟩
    dsimp only
    rw [mul_assoc]
    have huv : u * v ∈ setPow (Set.univ : Set A) (m + m) := by
      rw [setPow_add Set.univ hm hm]; exact Set.mul_mem_mul hu hv
    exact Set.mul_mem_mul hb (setPow_univ_anti hm (by omega) huv)
  have hL : IsMLeftIdeal m (downClosure (setPow (Set.univ : Set A) m * B)) := by
    have hne := ((setPow_nonempty hAne hm).mul hB.nonempty).mono (subset_downClosure _)
    have hmul : downClosure (setPow (Set.univ : Set A) m * B) *
        downClosure (setPow (Set.univ : Set A) m * B) ⊆
        downClosure (setPow (Set.univ : Set A) m * B) := by
      refine (downClosure_mul_downClosure_subset _ _).trans (downClosure_mono ?_)
      rintro _ ⟨_, ⟨u, hu, b₁, _, rfl⟩, _, ⟨v, hv, b₂, hb₂, rfl⟩, rfl⟩
      dsimp only
      have hassoc : (u * b₁) * (v * b₂) = ((u * b₁) * v) * b₂ := by simp only [mul_assoc]
      rw [hassoc]
      have huv : (u * b₁) * v ∈ setPow (Set.univ : Set A) (m + 1 + m) := by
        rw [setPow_add Set.univ (by omega) hm, setPow_succ Set.univ hm]
        exact Set.mul_mem_mul (Set.mul_mem_mul hu (Set.mem_univ b₁)) hv
      exact Set.mul_mem_mul (setPow_univ_anti hm (by omega) huv) hb₂
    refine ⟨⟨hne, hmul⟩, isLowerSet_downClosure _, ?_⟩
    have h1 : setPow (Set.univ : Set A) m *
        downClosure (setPow (Set.univ : Set A) m * B) ⊆
        downClosure (setPow (Set.univ : Set A) m) *
          downClosure (setPow (Set.univ : Set A) m * B) :=
      Set.mul_subset_mul_right (subset_downClosure _)
    refine h1.trans ((downClosure_mul_downClosure_subset _ _).trans (downClosure_mono ?_))
    rintro _ ⟨u, hu, _, ⟨v, hv, b, hb, rfl⟩, rfl⟩
    dsimp only
    rw [← mul_assoc]
    have huv : u * v ∈ setPow (Set.univ : Set A) (m + m) := by
      rw [setPow_add Set.univ hm hm]; exact Set.mul_mem_mul hu hv
    exact Set.mul_mem_mul (setPow_univ_anti hm (by omega) huv) hb
  rw [Set.inter_comm, ← mRegular_imp_downClosure_mul_eq_inter hm hreg hR hL,
    downClosure_downClosure_mul_downClosure]
  refine (downClosure_subset_iff hB.isLowerSet).mpr ?_
  rintro _ ⟨_, ⟨b₁, hb₁, u, hu, rfl⟩, _, ⟨v, hv, b₂, hb₂, rfl⟩, rfl⟩
  dsimp only
  have hassoc : (b₁ * u) * (v * b₂) = (b₁ * (u * v)) * b₂ := by simp only [mul_assoc]
  rw [hassoc]
  have huv : u * v ∈ setPow (Set.univ : Set A) (m + m) := by
    rw [setPow_add Set.univ hm hm]; exact Set.mul_mem_mul hu hv
  have huv' : u * v ∈ setPow (Set.univ : Set A) m := setPow_univ_anti hm (by omega) huv
  exact hB.mul_subset (Set.mul_mem_mul (Set.mul_mem_mul hb₁ huv') hb₂)

/-- Theorem 4.17(4) (for any two-sided `m`-ideal `I`): in an `m`-regular ordered semigroup `A`
(`1 ≤ m`), every `m`-bi-ideal `B` of a two-sided `m`-ideal `I` (viewed as a subsemigroup) is an
`m`-quasi-ideal of `A`. -/
theorem IsMRegularOrderedSemigroup.isMBiIdeal_subsemigroup_isMQuasiIdeal {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) {I : Set A} (hI : IsMTwoSidedIdeal m I)
    {B : Set ↥hI.isSubsemigroupSet.toSubsemigroup} (hB : IsMBiIdeal m B) :
    IsMQuasiIdeal m (Subtype.val '' B) := by
  have hIreg : IsMRegularOrderedSemigroup m ↥hI.isSubsemigroupSet.toSubsemigroup :=
    hI.isMRegularOrderedSemigroup hm hreg
  have hBquasiI : IsMQuasiIdeal m B := by
    have : MulLeftMono ↥hI.isSubsemigroupSet.toSubsemigroup :=
      ⟨fun z _ _ h ↦ mul_le_mul_right (by exact h) (z : A)⟩
    have : MulRightMono ↥hI.isSubsemigroupSet.toSubsemigroup :=
      ⟨fun z _ _ h ↦ mul_le_mul_left (by exact h) (z : A)⟩
    exact hIreg.isMBiIdeal_isMQuasiIdeal hm hB
  have hBsub : IsSubsemigroupSet (Subtype.val '' B) := by
    refine ⟨hB.nonempty.image Subtype.val, ?_⟩
    rintro _ ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, rfl⟩
    exact ⟨b₁ * b₂, hB.isSubsemigroupSet.mul_mem hb₁ hb₂, rfl⟩
  have hBlow : IsLowerSet (Subtype.val '' B) := by
    rintro x y hyx ⟨b, hb, rfl⟩
    have hyI : y ∈ I := hI.isLowerSet hyx b.2
    exact ⟨⟨y, hyI⟩, hB.isLowerSet hyx hb, rfl⟩
  have hBbiA : IsMBiIdeal m (Subtype.val '' B) := by
    refine ⟨hBsub, hBlow, ?_⟩
    rintro _ ⟨_, ⟨_, ⟨b₁, hb₁, rfl⟩, u, hu, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, rfl⟩
    dsimp only
    obtain ⟨x₁, hx₁, hb₁x⟩ := hIreg b₁
    obtain ⟨x₂, hx₂, hb₂x⟩ := hIreg b₂
    have hb₁uI : (b₁ : A) * u ∈ I := hI.2.mul_subset (Set.mul_mem_mul b₁.2 hu)
    have hub₂I : u * (b₂ : A) ∈ I := hI.1.mul_subset (Set.mul_mem_mul hu b₂.2)
    let w : ↥hI.isSubsemigroupSet.toSubsemigroup := ⟨(b₁ : A) * u * (b₂ : A),
      hI.isSubsemigroupSet.mul_mem hb₁uI b₂.2⟩
    have hwL : w ∈ downClosure (setPow (Set.univ :
        Set ↥hI.isSubsemigroupSet.toSubsemigroup) m * B) := by
      let mid₁ : ↥hI.isSubsemigroupSet.toSubsemigroup :=
        ⟨(b₁ : A) * (x₁ : A) * ((b₁ : A) * u),
          hI.isSubsemigroupSet.mul_mem (hI.isSubsemigroupSet.mul_mem b₁.2 x₁.2) hb₁uI⟩
      have hmid₁_mem : mid₁ ∈ setPow (Set.univ : Set ↥hI.isSubsemigroupSet.toSubsemigroup) m := by
        have h1 : b₁ * x₁ * ⟨(b₁ : A) * u, hb₁uI⟩ ∈
            setPow (Set.univ : Set ↥hI.isSubsemigroupSet.toSubsemigroup) (1 + m + 1) := by
          rw [setPow_succ Set.univ (by omega), setPow_add Set.univ le_rfl hm]
          exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_univ _) hx₁) (Set.mem_univ _)
        have heq : mid₁ = b₁ * x₁ * ⟨(b₁ : A) * u, hb₁uI⟩ := rfl
        rw [heq]
        exact setPow_univ_anti hm (by omega) h1
      refine ⟨mid₁ * b₂, Set.mul_mem_mul hmid₁_mem hb₂, ?_⟩
      change (b₁ : A) * u * (b₂ : A) ≤ ((b₁ : A) * (x₁ : A) * ((b₁ : A) * u)) * (b₂ : A)
      have hb₁xA : (b₁ : A) ≤ (b₁ : A) * (x₁ : A) * (b₁ : A) := hb₁x
      have hle : (b₁ : A) * u * (b₂ : A) ≤ ((b₁ : A) * (x₁ : A) * (b₁ : A)) * u * (b₂ : A) :=
        mul_le_mul_left (mul_le_mul_left hb₁xA u) (b₂ : A)
      have hassoc : ((b₁ : A) * (x₁ : A) * (b₁ : A)) * u * (b₂ : A) =
          ((b₁ : A) * (x₁ : A) * ((b₁ : A) * u)) * (b₂ : A) := by simp only [mul_assoc]
      rwa [hassoc] at hle
    have hwR : w ∈ downClosure (B * setPow (Set.univ :
        Set ↥hI.isSubsemigroupSet.toSubsemigroup) m) := by
      let mid₂ : ↥hI.isSubsemigroupSet.toSubsemigroup :=
        ⟨(u * (b₂ : A)) * (x₂ : A) * (b₂ : A),
          hI.isSubsemigroupSet.mul_mem (hI.isSubsemigroupSet.mul_mem hub₂I x₂.2) b₂.2⟩
      have hmid₂_mem : mid₂ ∈ setPow (Set.univ : Set ↥hI.isSubsemigroupSet.toSubsemigroup) m := by
        have h1 : (⟨u * (b₂ : A), hub₂I⟩ : ↥hI.isSubsemigroupSet.toSubsemigroup) * x₂ *
            b₂ ∈ setPow (Set.univ : Set ↥hI.isSubsemigroupSet.toSubsemigroup) (1 + m + 1) := by
          rw [setPow_succ Set.univ (by omega), setPow_add Set.univ le_rfl hm]
          exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_univ _) hx₂) (Set.mem_univ _)
        have heq : mid₂ = (⟨u * (b₂ : A), hub₂I⟩ : ↥hI.isSubsemigroupSet.toSubsemigroup) * x₂ *
            b₂ := rfl
        rw [heq]
        exact setPow_univ_anti hm (by omega) h1
      refine ⟨b₁ * mid₂, Set.mul_mem_mul hb₁ hmid₂_mem, ?_⟩
      change (b₁ : A) * u * (b₂ : A) ≤ (b₁ : A) * ((u * (b₂ : A)) * (x₂ : A) * (b₂ : A))
      have hb₂xA : (b₂ : A) ≤ (b₂ : A) * (x₂ : A) * (b₂ : A) := hb₂x
      have hle : (b₁ : A) * u * (b₂ : A) ≤ (b₁ : A) * u * ((b₂ : A) * (x₂ : A) * (b₂ : A)) :=
        mul_le_mul_right hb₂xA ((b₁ : A) * u)
      have hassoc : (b₁ : A) * u * ((b₂ : A) * (x₂ : A) * (b₂ : A)) =
          (b₁ : A) * ((u * (b₂ : A)) * (x₂ : A) * (b₂ : A)) := by simp only [mul_assoc]
      rwa [hassoc] at hle
    exact ⟨w, hBquasiI.inter_subset ⟨hwL, hwR⟩, rfl⟩
  exact hreg.isMBiIdeal_isMQuasiIdeal hm hBbiA

/-- Theorem 4.17(4) (classical two-sided semigroup ideal case): in an `m`-regular ordered
semigroup `A` (`1 ≤ m`), every `m`-bi-ideal of any classical two-sided semigroup ideal `I` of `A`
is an `m`-quasi-ideal of `A`. -/
theorem IsMRegularOrderedSemigroup.isMBiIdeal_semigroupIdeal_isMQuasiIdeal {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) {I : Set A} (hI : IsSemigroupIdeal I)
    {B : Set ↥(isSemigroupIdeal_isMTwoSidedIdeal hI hm).isSubsemigroupSet.toSubsemigroup}
    (hB : IsMBiIdeal m B) :
    IsMQuasiIdeal m (Subtype.val '' B) :=
  hreg.isMBiIdeal_subsemigroup_isMQuasiIdeal hm (isSemigroupIdeal_isMTwoSidedIdeal hI hm) hB

end Theorem417

/-! ### Positive Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Finite `2`-regular non-commutative left-zero ordered semigroup `Fin 2` (`x * y = x`, discrete
order). -/
@[ext] structure LeftZero2 where
  /-- Carrier element in `Fin 2`. -/
  val : Fin 2
  deriving DecidableEq

namespace LeftZero2

instance : Semigroup LeftZero2 where
  mul x _ := x
  mul_assoc _ _ _ := rfl

instance : PartialOrder LeftZero2 where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

instance : MulLeftMono LeftZero2 := ⟨fun _ _ _ h ↦ h ▸ le_rfl⟩

instance : MulRightMono LeftZero2 := ⟨fun _ _ _ h ↦ h ▸ le_rfl⟩

/-- `LeftZero2` is non-commutative and `m`-regular for every `1 ≤ m`. -/
theorem noncomm_and_mRegular {m : ℕ} (hm : 1 ≤ m) :
    (⟨0⟩ : LeftZero2) * ⟨1⟩ ≠ ⟨1⟩ * ⟨0⟩ ∧ IsMRegularOrderedSemigroup m LeftZero2 := by
  refine ⟨by decide,
    forall_isOrderedRegular_imp_isMRegularOrderedSemigroup hm fun a ↦ ⟨a, le_rfl⟩⟩

end LeftZero2

/-- Intended-domain non-vacuity check: `MinSemigroup (Fin 3)` is a non-trivial finite `2`-regular
ordered semigroup with a proper `2`-quasi-ideal `{0, 1}` satisfying all conditions of Theorem 4.15
and Theorem 4.17. -/
theorem minSemigroup_fin3_nonvacuity :
    IsMRegularOrderedSemigroup 2 (MinSemigroup (Fin 3)) ∧
      ∃ Q : Set (MinSemigroup (Fin 3)), Q ≠ Set.univ ∧ IsMQuasiIdeal 2 Q ∧
        downClosure (Q * setPow (Set.univ : Set (MinSemigroup (Fin 3))) 2 * Q) = Q ∧
        downClosure (setPow Q 2) = downClosure (setPow Q 3) := by
  have hreg : IsMRegularOrderedSemigroup 2 (MinSemigroup (Fin 3)) :=
    (isMRegularOrderedSemigroup_iff_isRegularOrderedSemigroup (by decide)).mpr
      isRegularOrderedSemigroup_minSemigroup_fin3
  let Q : Set (MinSemigroup (Fin 3)) := {x | x.val ≠ 2}
  have hQsub : IsSubsemigroupSet Q := by
    refine ⟨⟨⟨0⟩, by decide⟩, ?_⟩
    rintro _ ⟨⟨x⟩, hx, ⟨y⟩, hy, rfl⟩
    change min x y ≠ 2
    rcases min_cases x y with ⟨h, _⟩ | ⟨h, _⟩
    · simpa [h, Q] using hx
    · simpa [h, Q] using hy
  have hQlow : IsLowerSet Q := by
    rintro ⟨x⟩ ⟨y⟩ hyx hx h
    exact hx (le_antisymm (Fin.le_last x) (h ▸ hyx))
  have hQ : IsMQuasiIdeal 2 Q := by
    refine ⟨hQsub, hQlow, ?_⟩
    intro z ⟨_, hzR⟩
    obtain ⟨w, hw, hzw⟩ := hzR
    obtain ⟨⟨q⟩, hq, ⟨u⟩, -, rfl⟩ := Set.mem_mul.mp hw
    have hqu : (⟨q⟩ : MinSemigroup (Fin 3)) * ⟨u⟩ ≤ ⟨q⟩ := min_le_left q u
    exact hQlow hzw (hQlow hqu hq)
  refine ⟨hreg, Q, fun h ↦ ?_, hQ,
    mRegular_imp_eq_mul_setPow (by decide) hreg hQ,
    hreg.downClosure_setPow_two_eq_three (by decide) hQ⟩
  have h2 : (⟨2⟩ : MinSemigroup (Fin 3)) ∈ Q := h ▸ Set.mem_univ _
  exact h2 rfl

/-- Intended-domain non-vacuity check: `Multiplicative ℕ+` is an infinite non-monoid
(`setPow univ 2 ⊂ setPow univ 1`) commutative `2`-regular ordered semigroup. -/
theorem multiplicative_pnat_nonvacuity :
    setPow (Set.univ : Set (Multiplicative ℕ+)) 2 ⊂ Set.univ ∧
      IsMRegularOrderedSemigroup 2 (Multiplicative ℕ+) :=
  ⟨setPow_univ_two_strictSubset_one_multiplicative_pnat,
    (isMRegularOrderedSemigroup_iff_isRegularOrderedSemigroup (by decide)).mpr
      isRegularOrderedSemigroup_multiplicative_pnat⟩

end NonVacuity

end Papers.arxiv_2203_10389
