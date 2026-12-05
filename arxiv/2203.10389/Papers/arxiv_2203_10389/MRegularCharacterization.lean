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

public import Papers.arxiv_2203_10389.MRegularDefs

/-!
# Section 4 (Part 2b): Characterization of `m`-Regular Ordered Semigroups (Theorem 4.15)

Formalization of Theorem 4.15 of Susmita Mallick, *"On m-quasi-ideals in
m-regular ordered semigroups"* (`arXiv:2203.10389v1`).

Every implication of Theorem 4.15 — including `(3) ⇒ (4)` for arbitrary `1 ≤ m` — holds
unconditionally for every ordered semigroup `[Semigroup A] [Preorder A] [MulLeftMono A]
[MulRightMono A]` without assuming a multiplicative identity `{1}`:
- `(1) ⇒ (2)` (`mRegular_imp_downClosure_mul_eq_inter`): `(RL] = R ∩ L` for every `m`-right
  ideal `R` and `m`-left ideal `L`.
- `(2) ⇒ (3)` (`downClosure_mul_eq_inter_imp_idem_and_quasi`): `(R^2] = R`, `(L^2] = L`, and
  `(RL]` is an `m`-quasi-ideal.
- `(1) ⇒ (4)` (`mRegular_imp_isClosedUnderLowerMul`,
  `mRegular_imp_isMRegularSemigroup_mQuasiIdealMul`): `(Q_A, ∘)` is closed and is an `m`-regular
  semigroup.
- `(3) ⇒ (4)` (`idem_and_quasi_imp_isMRegularSemigroup`): unconditional for every `1 ≤ m`
  (deducing `(A^m] = A` from `(A^2] = A` on `Set.univ`), without needing `[Monoid A]`.
- `(4) ⇒ (5)` (`isMRegularOrderedSemigroup_mQuasiIdealMul_imp_eq_mul_setPow`): `(Q * A^m * Q] = Q`
  for every `m`-quasi-ideal `Q`.
- `(5) ⇒ (1)` (`eq_mul_setPow_imp_mRegular`): `A` is `m`-regular.
- Full 5-way equivalence `tfae_mRegularOrderedSemigroup` (for all `1 ≤ m`).

## Source correspondence

- `main.tex` (`arXiv:2203.10389v1`, Section 4):
  - Theorem 4.15: `mRegular_imp_downClosure_mul_eq_inter`,
    `downClosure_mul_eq_inter_imp_idem_and_quasi`, `mRegular_imp_isClosedUnderLowerMul`,
    `mRegular_imp_isMRegularSemigroup_mQuasiIdealMul`, `idem_and_quasi_imp_isMRegularSemigroup`,
    `isMRegularOrderedSemigroup_mQuasiIdealMul_imp_eq_mul_setPow`, `eq_mul_setPow_imp_mRegular`,
    `tfae_mRegularOrderedSemigroup`, `tfae_mRegularOrderedSemigroup_of_one`.
-/

public section

namespace Papers.arxiv_2203_10389

open PaperLib.OrderedSemigroup
open scoped Pointwise

section Theorem415

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A] [MulRightMono A]

/-- Theorem 4.15 `(1) ⇒ (2)`: if `A` is `m`-regular (`1 ≤ m`), then `(RL] = R ∩ L` for every
`m`-right ideal `R` and `m`-left ideal `L` of `A`. -/
theorem mRegular_imp_downClosure_mul_eq_inter {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) {R L : Set A}
    (hR : IsMRightIdeal m R) (hL : IsMLeftIdeal m L) :
    downClosure (R * L) = R ∩ L := by
  refine Set.Subset.antisymm (Set.subset_inter ?_ ?_) fun x ⟨hxR, hxL⟩ ↦ ?_
  · have hLsub : L ⊆ downClosure (setPow (Set.univ : Set A) m) := by
      refine (hreg.subset_downClosure_mul_setPow hm L).trans (downClosure_mono ?_)
      have hLu : L * setPow (Set.univ : Set A) m ⊆ setPow (Set.univ : Set A) (1 + m) := by
        rw [setPow_add Set.univ le_rfl hm]
        exact Set.mul_subset_mul_right (Set.subset_univ L)
      exact hLu.trans (setPow_univ_anti hm (by omega))
    calc downClosure (R * L)
        ⊆ downClosure (R * downClosure (setPow (Set.univ : Set A) m)) :=
          downClosure_mono (Set.mul_subset_mul_left hLsub)
      _ = downClosure (R * setPow (Set.univ : Set A) m) :=
          downClosure_mul_downClosure R (setPow (Set.univ : Set A) m)
      _ ⊆ downClosure R := downClosure_mono hR.mul_subset
      _ = R := hR.downClosure_eq
  · have hRsub : R ⊆ downClosure (setPow (Set.univ : Set A) m) := by
      refine (hreg.subset_downClosure_setPow_mul hm R).trans (downClosure_mono ?_)
      have hRu : setPow (Set.univ : Set A) m * R ⊆ setPow (Set.univ : Set A) (m + 1) := by
        rw [setPow_succ Set.univ hm]
        exact Set.mul_subset_mul_left (Set.subset_univ R)
      exact hRu.trans (setPow_univ_anti hm (Nat.le_succ m))
    calc downClosure (R * L)
        ⊆ downClosure (downClosure (setPow (Set.univ : Set A) m) * L) :=
          downClosure_mono (Set.mul_subset_mul_right hRsub)
      _ = downClosure (setPow (Set.univ : Set A) m * L) :=
          downClosure_downClosure_mul (setPow (Set.univ : Set A) m) L
      _ ⊆ downClosure L := downClosure_mono hL.mul_subset
      _ = L := hL.downClosure_eq
  · obtain ⟨y, hy, hxy⟩ := hreg x
    exact ⟨(x * y) * x, Set.mul_mem_mul (hR.mul_subset (Set.mul_mem_mul hxR hy)) hxL, hxy⟩

/-- Theorem 4.15 `(2) ⇒ (3)`: if `(RL] = R ∩ L` for all `m`-right ideals `R` and `m`-left ideals
`L` (`1 ≤ m`), then `(R^2] = R`, `(L^2] = L`, and `(RL]` is an `m`-quasi-ideal. -/
theorem downClosure_mul_eq_inter_imp_idem_and_quasi {m : ℕ} (hm : 1 ≤ m)
    (hRL : ∀ R L : Set A, IsMRightIdeal m R → IsMLeftIdeal m L →
      downClosure (R * L) = R ∩ L)
    {R L : Set A} (hR : IsMRightIdeal m R) (hL : IsMLeftIdeal m L) :
    downClosure (setPow R 2) = R ∧ downClosure (setPow L 2) = L ∧
      IsMQuasiIdeal m (downClosure (R * L)) := by
  have hR2 : downClosure (setPow R 2) = R := by
    have hL' : IsMLeftIdeal m (mLeftIdealGen m R) := isMLeftIdeal_mLeftIdealGen hR.nonempty
    have heq1 : R = downClosure (R * (R ∪ setPow (Set.univ : Set A) m * R)) := by
      calc R = R ∩ mLeftIdealGen m R :=
            (Set.inter_eq_left.mpr (subset_mLeftIdealGen m R)).symm
        _ = downClosure (R * mLeftIdealGen m R) := (hRL R _ hR hL').symm
        _ = downClosure (R * downClosure (R ∪ setPow (Set.univ : Set A) m * R)) := by
            rw [mLeftIdealGen_eq hm hR.isSubsemigroupSet]
        _ = downClosure (R * (R ∪ setPow (Set.univ : Set A) m * R)) :=
            downClosure_mul_downClosure _ _
    refine Set.Subset.antisymm
      ((downClosure_subset_iff hR.isLowerSet).mpr hR.isSubsemigroupSet.mul_subset) ?_
    intro p hp
    rw [heq1] at hp
    obtain ⟨w, hw, hpw⟩ := hp
    obtain ⟨r₁, hr₁, x, hx, rfl⟩ := Set.mem_mul.mp hw
    rcases hx with hr₂ | ⟨s, hs, r₃, hr₃, rfl⟩
    · exact ⟨r₁ * x, Set.mul_mem_mul hr₁ hr₂, hpw⟩
    · refine ⟨(r₁ * s) * r₃, Set.mul_mem_mul (hR.mul_subset (Set.mul_mem_mul hr₁ hs)) hr₃, ?_⟩
      rw [mul_assoc]; exact hpw
  have hL2 : downClosure (setPow L 2) = L := by
    have hR' : IsMRightIdeal m (mRightIdealGen m L) := isMRightIdeal_mRightIdealGen hL.nonempty
    have heq1 : L = downClosure ((L ∪ L * setPow (Set.univ : Set A) m) * L) := by
      calc L = mRightIdealGen m L ∩ L :=
            (Set.inter_eq_right.mpr (subset_mRightIdealGen m L)).symm
        _ = downClosure (mRightIdealGen m L * L) := (hRL _ L hR' hL).symm
        _ = downClosure (downClosure (L ∪ L * setPow (Set.univ : Set A) m) * L) := by
            rw [mRightIdealGen_eq hm hL.isSubsemigroupSet]
        _ = downClosure ((L ∪ L * setPow (Set.univ : Set A) m) * L) :=
            downClosure_downClosure_mul _ _
    refine Set.Subset.antisymm
      ((downClosure_subset_iff hL.isLowerSet).mpr hL.isSubsemigroupSet.mul_subset) ?_
    intro p hp
    rw [heq1] at hp
    obtain ⟨w, hw, hpw⟩ := hp
    obtain ⟨x, hx, l₂, hl₂, rfl⟩ := Set.mem_mul.mp hw
    rcases hx with hl₁ | ⟨l₁, hl₁, s, hs, rfl⟩
    · exact ⟨x * l₂, Set.mul_mem_mul hl₁ hl₂, hpw⟩
    · refine ⟨l₁ * (s * l₂), Set.mul_mem_mul hl₁ (hL.mul_subset (Set.mul_mem_mul hs hl₂)), ?_⟩
      rw [← mul_assoc]; exact hpw
  refine ⟨hR2, hL2, ?_⟩
  rw [hRL R L hR hL]
  exact hR.inter_isMQuasiIdeal hm hL

/-- Theorem 4.15 `(1) ⇒` closure of `Q_A`: in an `m`-regular ordered semigroup `A` (`1 ≤ m`),
`lowerMul Q₁ Q₂` is an `m`-quasi-ideal for any `m`-quasi-ideals `Q₁, Q₂` of `A`. -/
theorem mRegular_imp_isClosedUnderLowerMul {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) : IsClosedUnderLowerMul m A := by
  intro Q₁ Q₂
  have hQ₁ : IsMQuasiIdeal m (Q₁ : Set A) := Q₁.isMQuasiIdeal
  have hQ₂ : IsMQuasiIdeal m (Q₂ : Set A) := Q₂.isMQuasiIdeal
  have hB₁ : IsMBiIdeal m (Q₁ : Set A) := hQ₁.isMBiIdeal hm
  have hne : (lowerMul (Q₁ : Set A) (Q₂ : Set A)).Nonempty :=
    (hQ₁.nonempty.mul hQ₂.nonempty).mono (subset_downClosure _)
  have hmul : (lowerMul (Q₁ : Set A) (Q₂ : Set A)) * (lowerMul (Q₁ : Set A) (Q₂ : Set A)) ⊆
      lowerMul (Q₁ : Set A) (Q₂ : Set A) := by
    refine (downClosure_mul_downClosure_subset _ _).trans
      ((downClosure_subset_iff (isLowerSet_downClosure _)).mpr ?_)
    rintro _ ⟨_, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, _, ⟨q₁', hq₁', q₂', hq₂', rfl⟩, rfl⟩
    dsimp only
    obtain ⟨x, hx, hq₂x⟩ := hreg q₂
    have hmid : q₂ * x * q₂ ∈ setPow (Set.univ : Set A) (m + 2) := by
      have h1 : q₂ * x ∈ setPow (Set.univ : Set A) (1 + m) := by
        rw [setPow_add Set.univ le_rfl hm]; exact Set.mul_mem_mul (Set.mem_univ q₂) hx
      have h2 : (q₂ * x) * q₂ ∈ setPow (Set.univ : Set A) (1 + m + 1) := by
        rw [setPow_succ Set.univ (by omega)]; exact Set.mul_mem_mul h1 (Set.mem_univ q₂)
      have hidx : 1 + m + 1 = m + 2 := by omega
      rwa [hidx] at h2
    have hq₁mid : q₁ * (q₂ * x * q₂) * q₁' ∈ (Q₁ : Set A) :=
      hB₁.mul_subset (Set.mul_mem_mul
        (Set.mul_mem_mul hq₁ (setPow_univ_anti hm (by omega) hmid)) hq₁')
    have hle : (q₁ * q₂) * (q₁' * q₂') ≤ (q₁ * (q₂ * x * q₂) * q₁') * q₂' := by
      have hle0 : (q₁ * q₂) * (q₁' * q₂') ≤ (q₁ * (q₂ * x * q₂)) * (q₁' * q₂') :=
        mul_le_mul_left (mul_le_mul_right hq₂x q₁) (q₁' * q₂')
      simpa only [mul_assoc] using hle0
    exact ⟨(q₁ * (q₂ * x * q₂) * q₁') * q₂', Set.mul_mem_mul hq₁mid hq₂', hle⟩
  have hinter :
      downClosure (setPow (Set.univ : Set A) m * lowerMul (Q₁ : Set A) (Q₂ : Set A)) ∩
        downClosure (lowerMul (Q₁ : Set A) (Q₂ : Set A) * setPow (Set.univ : Set A) m) ⊆
        lowerMul (Q₁ : Set A) (Q₂ : Set A) := by
    intro z ⟨hzL, hzR⟩
    rw [lowerMul_def, downClosure_mul_downClosure] at hzL
    rw [lowerMul_def, downClosure_downClosure_mul] at hzR
    obtain ⟨w₁, hw₁, hzw₁⟩ := hzL
    obtain ⟨v, hv, _, ⟨q₁', hq₁', q₂', hq₂', rfl⟩, rfl⟩ := Set.mem_mul.mp hw₁
    obtain ⟨w₂, hw₂, hzw₂⟩ := hzR
    obtain ⟨_, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, u, hu, rfl⟩ := Set.mem_mul.mp hw₂
    dsimp only at hzw₁ hzw₂
    obtain ⟨y, hy, hzy⟩ := hreg z
    have hmid : q₂ * u * y * v ∈ setPow (Set.univ : Set A) (1 + m + m + m) := by
      rw [setPow_add Set.univ (by omega) hm, setPow_add Set.univ (by omega) hm,
        setPow_add Set.univ le_rfl hm]
      exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_univ q₂) hu) hy) hv
    have hq₁mid : q₁ * (q₂ * u * y * v) * q₁' ∈ (Q₁ : Set A) :=
      hB₁.mul_subset (Set.mul_mem_mul
        (Set.mul_mem_mul hq₁ (setPow_univ_anti hm (by omega) hmid)) hq₁')
    have hle : z * y * z ≤ (q₁ * (q₂ * u * y * v) * q₁') * q₂' := by
      have hle0 : z * y * z ≤ (q₁ * q₂ * u) * y * (v * (q₁' * q₂')) :=
        mul_le_mul' (mul_le_mul_left hzw₂ y) hzw₁
      simpa only [mul_assoc] using hle0
    rw [mem_lowerMul]
    exact ⟨(q₁ * (q₂ * u * y * v) * q₁') * q₂', Set.mul_mem_mul hq₁mid hq₂', hzy.trans hle⟩
  exact ⟨⟨hne, hmul⟩, isLowerSet_downClosure _, hinter⟩

omit [MulLeftMono A] [MulRightMono A] in
/-- Theorem 4.15 `(1) ⇒ (5)`: in an `m`-regular ordered semigroup `A` (`1 ≤ m`), every
`m`-quasi-ideal `Q` satisfies `(Q * A^m * Q] = Q`. -/
theorem mRegular_imp_eq_mul_setPow {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) {Q : Set A} (hQ : IsMQuasiIdeal m Q) :
    downClosure (Q * setPow (Set.univ : Set A) m * Q) = Q := by
  refine Set.Subset.antisymm
    ((downClosure_subset_iff hQ.isLowerSet).mpr (hQ.isMBiIdeal hm).mul_subset) fun q hq ↦ ?_
  obtain ⟨x, hx, hqx⟩ := hreg q
  exact ⟨q * x * q, Set.mul_mem_mul (Set.mul_mem_mul hq hx) hq, hqx⟩

/-- Theorem 4.15 `(1) ⇒ (4)`: if `A` is `m`-regular (`1 ≤ m`), then `(Q_A, ∘)` is both a plain
`m`-regular semigroup and an `m`-regular ordered semigroup (witnessed by `X = A_{Q_A}^m`). -/
theorem mRegular_imp_isMRegularSemigroup_mQuasiIdealMul {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsMRegularOrderedSemigroup m A) :
    IsMRegularSemigroup m (MQuasiIdealMul (mRegular_imp_isClosedUnderLowerMul hm hreg)) ∧
      IsMRegularOrderedSemigroup m
        (MQuasiIdealMul (mRegular_imp_isClosedUnderLowerMul hm hreg)) := by
  set hclosed := mRegular_imp_isClosedUnderLowerMul hm hreg
  have hplain : IsMRegularSemigroup m (MQuasiIdealMul hclosed) := by
    intro Q
    let ⟨a, _⟩ := Q.val.isMQuasiIdeal.nonempty
    have hne : Nonempty A := ⟨a⟩
    let U : MQuasiIdealMul hclosed := ⟨MQuasiIdealSet.univ⟩
    refine ⟨elemPow U m, elemPow_mem_setPow (Set.mem_univ U) hm, ?_⟩
    apply MQuasiIdealMul.ext
    apply MQuasiIdealSet.ext
    calc (Q.val : Set A)
        = downClosure ((Q.val : Set A) * setPow (Set.univ : Set A) m * (Q.val : Set A)) :=
          (mRegular_imp_eq_mul_setPow hm hreg Q.val.isMQuasiIdeal).symm
      _ = downClosure (downClosure ((Q.val : Set A) *
            downClosure (setPow (Set.univ : Set A) m)) * (Q.val : Set A)) := by
          rw [downClosure_mul_downClosure, downClosure_downClosure_mul]
      _ = ((Q * elemPow U m * Q).val : Set A) := by
          simp only [MQuasiIdealMul.coe_mul, MQuasiIdealMul.coe_elemPow U hm, U,
            MQuasiIdealSet.coe_univ]
  exact ⟨hplain, hplain.isMRegularOrderedSemigroup⟩

private lemma isMLeftIdeal_downClosure_setPow_mul {m : ℕ} (hm : 1 ≤ m) {S : Set A}
    (hS : S.Nonempty) :
    IsMLeftIdeal m (downClosure (setPow (Set.univ : Set A) m * S)) := by
  have hAne : (Set.univ : Set A).Nonempty := let ⟨a, _⟩ := hS; ⟨a, Set.mem_univ a⟩
  have hne : (downClosure (setPow (Set.univ : Set A) m * S)).Nonempty :=
    ((setPow_nonempty hAne hm).mul hS).mono (subset_downClosure _)
  have hmul :
      downClosure (setPow (Set.univ : Set A) m * S) *
        downClosure (setPow (Set.univ : Set A) m * S) ⊆
        downClosure (setPow (Set.univ : Set A) m * S) := by
    refine (downClosure_mul_downClosure_subset _ _).trans (downClosure_mono ?_)
    rintro _ ⟨_, ⟨u, hu, s₁, _, rfl⟩, _, ⟨v, hv, s₂, hs₂, rfl⟩, rfl⟩
    dsimp only
    have hassoc : (u * s₁) * (v * s₂) = ((u * s₁) * v) * s₂ := by simp only [mul_assoc]
    rw [hassoc]
    have huv : (u * s₁) * v ∈ setPow (Set.univ : Set A) (m + 1 + m) := by
      rw [setPow_add Set.univ (by omega) hm, setPow_succ Set.univ hm]
      exact Set.mul_mem_mul (Set.mul_mem_mul hu (Set.mem_univ s₁)) hv
    exact Set.mul_mem_mul (setPow_univ_anti hm (by omega) huv) hs₂
  have hAm : setPow (Set.univ : Set A) m *
      downClosure (setPow (Set.univ : Set A) m * S) ⊆
      downClosure (setPow (Set.univ : Set A) m * S) := by
    have h1 : setPow (Set.univ : Set A) m *
        downClosure (setPow (Set.univ : Set A) m * S) ⊆
        downClosure (setPow (Set.univ : Set A) m) *
          downClosure (setPow (Set.univ : Set A) m * S) :=
      Set.mul_subset_mul_right (subset_downClosure _)
    refine h1.trans ((downClosure_mul_downClosure_subset _ _).trans (downClosure_mono ?_))
    rintro _ ⟨u, hu, _, ⟨v, hv, s, hs, rfl⟩, rfl⟩
    dsimp only
    rw [← mul_assoc]
    have huv : u * v ∈ setPow (Set.univ : Set A) (m + m) := by
      rw [setPow_add Set.univ hm hm]; exact Set.mul_mem_mul hu hv
    exact Set.mul_mem_mul (setPow_univ_anti hm (by omega) huv) hs
  exact ⟨⟨hne, hmul⟩, isLowerSet_downClosure _, hAm⟩

private lemma isMRightIdeal_downClosure_mul_setPow {m : ℕ} (hm : 1 ≤ m) {S : Set A}
    (hS : S.Nonempty) :
    IsMRightIdeal m (downClosure (S * setPow (Set.univ : Set A) m)) := by
  have hAne : (Set.univ : Set A).Nonempty := let ⟨a, _⟩ := hS; ⟨a, Set.mem_univ a⟩
  have hne : (downClosure (S * setPow (Set.univ : Set A) m)).Nonempty :=
    (hS.mul (setPow_nonempty hAne hm)).mono (subset_downClosure _)
  have hmul :
      downClosure (S * setPow (Set.univ : Set A) m) *
        downClosure (S * setPow (Set.univ : Set A) m) ⊆
        downClosure (S * setPow (Set.univ : Set A) m) := by
    refine (downClosure_mul_downClosure_subset _ _).trans (downClosure_mono ?_)
    rintro _ ⟨_, ⟨s₁, hs₁, u, hu, rfl⟩, _, ⟨s₂, _, v, hv, rfl⟩, rfl⟩
    dsimp only
    have hassoc : (s₁ * u) * (s₂ * v) = s₁ * ((u * s₂) * v) := by simp only [mul_assoc]
    rw [hassoc]
    have huv : (u * s₂) * v ∈ setPow (Set.univ : Set A) (m + 1 + m) := by
      rw [setPow_add Set.univ (by omega) hm, setPow_succ Set.univ hm]
      exact Set.mul_mem_mul (Set.mul_mem_mul hu (Set.mem_univ s₂)) hv
    exact Set.mul_mem_mul hs₁ (setPow_univ_anti hm (by omega) huv)
  have hAm : downClosure (S * setPow (Set.univ : Set A) m) *
      setPow (Set.univ : Set A) m ⊆ downClosure (S * setPow (Set.univ : Set A) m) := by
    have h1 : downClosure (S * setPow (Set.univ : Set A) m) *
        setPow (Set.univ : Set A) m ⊆
        downClosure (S * setPow (Set.univ : Set A) m) *
          downClosure (setPow (Set.univ : Set A) m) :=
      Set.mul_subset_mul_left (subset_downClosure _)
    refine h1.trans ((downClosure_mul_downClosure_subset _ _).trans (downClosure_mono ?_))
    rintro _ ⟨_, ⟨s, hs, u, hu, rfl⟩, v, hv, rfl⟩
    dsimp only
    rw [mul_assoc]
    have huv : u * v ∈ setPow (Set.univ : Set A) (m + m) := by
      rw [setPow_add Set.univ hm hm]; exact Set.mul_mem_mul hu hv
    exact Set.mul_mem_mul hs (setPow_univ_anti hm (by omega) huv)
  exact ⟨⟨hne, hmul⟩, isLowerSet_downClosure _, hAm⟩

private lemma downClosure_idem_imp_subset_setPow {W : Set A}
    (hidem : downClosure (setPow (downClosure W) 2) = downClosure W) :
    ∀ k : ℕ, downClosure W ⊆ downClosure (setPow W (k + 1))
  | 0 => by rw [Nat.zero_add, setPow_one]
  | n + 1 => by
    have ih := downClosure_idem_imp_subset_setPow hidem n
    calc downClosure W
        = downClosure (setPow (downClosure W) 2) := hidem.symm
      _ = downClosure (W * W) := by rw [setPow_two, downClosure_downClosure_mul_downClosure]
      _ ⊆ downClosure (W * downClosure (setPow W (n + 1))) :=
          downClosure_mono (Set.mul_subset_mul_left ((subset_downClosure W).trans ih))
      _ = downClosure (setPow W (n + 2)) := by
          rw [downClosure_mul_downClosure, ← setPow_succ' W (Nat.le_add_left 1 n)]

private lemma eq_inter_mul_setPow_of_idem {m : ℕ} (hm : 1 ≤ m) {Q : Set A}
    (hQ : IsMQuasiIdeal m Q)
    (hLidem : downClosure (setPow (downClosure (Q ∪ setPow (Set.univ : Set A) m * Q)) 2) =
      downClosure (Q ∪ setPow (Set.univ : Set A) m * Q))
    (hRidem : downClosure (setPow (downClosure (Q ∪ Q * setPow (Set.univ : Set A) m)) 2) =
      downClosure (Q ∪ Q * setPow (Set.univ : Set A) m))
    (hQ2L : Q * Q ⊆ downClosure (setPow (Set.univ : Set A) m * Q))
    (hQ2R : Q * Q ⊆ downClosure (Q * setPow (Set.univ : Set A) m)) :
    Q = downClosure (setPow (Set.univ : Set A) m * Q) ∩
      downClosure (Q * setPow (Set.univ : Set A) m) := by
  have hsubL : Q ⊆ downClosure (setPow (Set.univ : Set A) m * Q) := by
    have h1 : Q ⊆ downClosure (Q ∪ setPow (Set.univ : Set A) m * Q) :=
      Set.subset_union_left.trans (subset_downClosure _)
    rw [← hLidem, setPow_two, downClosure_downClosure_mul_downClosure] at h1
    refine h1.trans ((downClosure_subset_iff (isLowerSet_downClosure _)).mpr ?_)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rcases hx with hxQ | ⟨u, hu, q₁, hq₁, rfl⟩ <;> rcases hy with hyQ | ⟨v, hv, q₂, hq₂, rfl⟩
    · exact hQ2L (Set.mul_mem_mul hxQ hyQ)
    · rw [← mul_assoc]
      have hxv : x * v ∈ setPow (Set.univ : Set A) (1 + m) := by
        rw [setPow_add Set.univ le_rfl hm]; exact Set.mul_mem_mul (Set.mem_univ x) hv
      exact subset_downClosure _ (Set.mul_mem_mul (setPow_univ_anti hm (by omega) hxv) hq₂)
    · rw [mul_assoc]
      exact subset_downClosure _ (Set.mul_mem_mul hu (hQ.isSubsemigroupSet.mul_mem hq₁ hyQ))
    · have hassoc : (u * q₁) * (v * q₂) = ((u * q₁) * v) * q₂ := by simp only [mul_assoc]
      rw [hassoc]
      have huv : (u * q₁) * v ∈ setPow (Set.univ : Set A) (m + 1 + m) := by
        rw [setPow_add Set.univ (by omega) hm, setPow_succ Set.univ hm]
        exact Set.mul_mem_mul (Set.mul_mem_mul hu (Set.mem_univ q₁)) hv
      exact subset_downClosure _ (Set.mul_mem_mul (setPow_univ_anti hm (by omega) huv) hq₂)
  have hsubR : Q ⊆ downClosure (Q * setPow (Set.univ : Set A) m) := by
    have h1 : Q ⊆ downClosure (Q ∪ Q * setPow (Set.univ : Set A) m) :=
      Set.subset_union_left.trans (subset_downClosure _)
    rw [← hRidem, setPow_two, downClosure_downClosure_mul_downClosure] at h1
    refine h1.trans ((downClosure_subset_iff (isLowerSet_downClosure _)).mpr ?_)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rcases hx with hxQ | ⟨q₁, hq₁, u, hu, rfl⟩ <;> rcases hy with hyQ | ⟨q₂, hq₂, v, hv, rfl⟩
    · exact hQ2R (Set.mul_mem_mul hxQ hyQ)
    · rw [← mul_assoc]
      exact subset_downClosure _ (Set.mul_mem_mul (hQ.isSubsemigroupSet.mul_mem hxQ hq₂) hv)
    · rw [mul_assoc]
      have huy : u * y ∈ setPow (Set.univ : Set A) (m + 1) := by
        rw [setPow_succ Set.univ hm]; exact Set.mul_mem_mul hu (Set.mem_univ y)
      exact subset_downClosure _ (Set.mul_mem_mul hq₁ (setPow_univ_anti hm (Nat.le_succ m) huy))
    · have hassoc : (q₁ * u) * (q₂ * v) = q₁ * ((u * q₂) * v) := by simp only [mul_assoc]
      rw [hassoc]
      have huv : (u * q₂) * v ∈ setPow (Set.univ : Set A) (m + 1 + m) := by
        rw [setPow_add Set.univ (by omega) hm, setPow_succ Set.univ hm]
        exact Set.mul_mem_mul (Set.mul_mem_mul hu (Set.mem_univ q₂)) hv
      exact subset_downClosure _ (Set.mul_mem_mul hq₁ (setPow_univ_anti hm (by omega) huv))
  exact Set.Subset.antisymm (Set.subset_inter hsubL hsubR) hQ.inter_subset

private lemma cubic_left_absorption_to_prod {m : ℕ} (hm : 1 ≤ m) (P : Set A)
    (hLidem : downClosure (setPow (downClosure (setPow (Set.univ : Set A) m * P)) 2) =
      downClosure (setPow (Set.univ : Set A) m * P)) :
    downClosure (setPow (Set.univ : Set A) m * P) ⊆
      downClosure (setPow (Set.univ : Set A) m *
        downClosure (downClosure (P * setPow (Set.univ : Set A) m) *
          downClosure (setPow (Set.univ : Set A) m * P))) := by
  refine (downClosure_idem_imp_subset_setPow hLidem 2).trans ?_
  rw [setPow_three]
  refine downClosure_mono ?_
  rintro _ ⟨_, ⟨_, ⟨u, hu, p₁, hp₁, rfl⟩, _, ⟨v, hv, p₂, _, rfl⟩, rfl⟩, _, ⟨w, hw, p₃, hp₃, rfl⟩,
    rfl⟩
  dsimp only
  have hassoc : ((u * p₁) * (v * p₂)) * (w * p₃) = u * ((p₁ * (v * p₂)) * (w * p₃)) := by
    simp only [mul_assoc]
  rw [hassoc]
  have hvp₂ : v * p₂ ∈ setPow (Set.univ : Set A) (m + 1) := by
    rw [setPow_succ Set.univ hm]; exact Set.mul_mem_mul hv (Set.mem_univ p₂)
  have hp₁vp₂ : p₁ * (v * p₂) ∈ downClosure (P * setPow (Set.univ : Set A) m) :=
    subset_downClosure _ (Set.mul_mem_mul hp₁ (setPow_univ_anti hm (Nat.le_succ m) hvp₂))
  have hwp₃ : w * p₃ ∈ downClosure (setPow (Set.univ : Set A) m * P) :=
    subset_downClosure _ (Set.mul_mem_mul hw hp₃)
  exact Set.mul_mem_mul hu (subset_downClosure _ (Set.mul_mem_mul hp₁vp₂ hwp₃))

private lemma cubic_right_absorption_to_prod {m : ℕ} (hm : 1 ≤ m) (P : Set A)
    (hRidem : downClosure (setPow (downClosure (P * setPow (Set.univ : Set A) m)) 2) =
      downClosure (P * setPow (Set.univ : Set A) m)) :
    downClosure (P * setPow (Set.univ : Set A) m) ⊆
      downClosure (downClosure (downClosure (P * setPow (Set.univ : Set A) m) *
        downClosure (setPow (Set.univ : Set A) m * P)) * setPow (Set.univ : Set A) m) := by
  refine (downClosure_idem_imp_subset_setPow hRidem 2).trans ?_
  rw [setPow_three]
  refine downClosure_mono ?_
  rintro _ ⟨_, ⟨_, ⟨p₁, hp₁, u, hu, rfl⟩, _, ⟨p₂, _, v, hv, rfl⟩, rfl⟩, _, ⟨p₃, hp₃, w, hw, rfl⟩,
    rfl⟩
  dsimp only
  have hassoc : ((p₁ * u) * (p₂ * v)) * (p₃ * w) = ((p₁ * u) * ((p₂ * v) * p₃)) * w := by
    simp only [mul_assoc]
  rw [hassoc]
  have hp₁u : p₁ * u ∈ downClosure (P * setPow (Set.univ : Set A) m) :=
    subset_downClosure _ (Set.mul_mem_mul hp₁ hu)
  have hp₂v : p₂ * v ∈ setPow (Set.univ : Set A) (1 + m) := by
    rw [setPow_add Set.univ le_rfl hm]; exact Set.mul_mem_mul (Set.mem_univ p₂) hv
  have hp₂vp₃ : (p₂ * v) * p₃ ∈ downClosure (setPow (Set.univ : Set A) m * P) :=
    subset_downClosure _ (Set.mul_mem_mul (setPow_univ_anti hm (by omega) hp₂v) hp₃)
  exact Set.mul_mem_mul (subset_downClosure _ (Set.mul_mem_mul hp₁u hp₂vp₃)) hw

private theorem idem_and_quasi_core {m : ℕ} (hm : 1 ≤ m)
    (h3 : ∀ R L : Set A, IsMRightIdeal m R → IsMLeftIdeal m L →
      downClosure (setPow R 2) = R ∧ downClosure (setPow L 2) = L ∧
        IsMQuasiIdeal m (downClosure (R * L)))
    (hQinter : ∀ Q : Set A, IsMQuasiIdeal m Q →
      Q = downClosure (setPow (Set.univ : Set A) m * Q) ∩
        downClosure (Q * setPow (Set.univ : Set A) m)) :
    ∃ hclosed : IsClosedUnderLowerMul m A,
      IsMRegularSemigroup m (MQuasiIdealMul hclosed) ∧
        IsMRegularOrderedSemigroup m (MQuasiIdealMul hclosed) := by
  have hclosed : IsClosedUnderLowerMul m A := by
    intro Q₁ Q₂
    have hQ₁ : IsMQuasiIdeal m (Q₁ : Set A) := Q₁.isMQuasiIdeal
    have hQ₂ : IsMQuasiIdeal m (Q₂ : Set A) := Q₂.isMQuasiIdeal
    have hB₁ : IsMBiIdeal m (Q₁ : Set A) := hQ₁.isMBiIdeal hm
    have hne : (lowerMul (Q₁ : Set A) (Q₂ : Set A)).Nonempty :=
      (hQ₁.nonempty.mul hQ₂.nonempty).mono (subset_downClosure _)
    have hQ₁eq := hQinter (Q₁ : Set A) hQ₁
    have hmul : (lowerMul (Q₁ : Set A) (Q₂ : Set A)) * (lowerMul (Q₁ : Set A) (Q₂ : Set A)) ⊆
        lowerMul (Q₁ : Set A) (Q₂ : Set A) := by
      refine (downClosure_mul_downClosure_subset _ _).trans
        ((downClosure_subset_iff (isLowerSet_downClosure _)).mpr ?_)
      rintro _ ⟨_, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, _, ⟨q₁', hq₁', q₂', hq₂', rfl⟩, rfl⟩
      dsimp only
      obtain ⟨w, hw, hq₁w⟩ := (hQ₁eq ▸ hq₁).2
      obtain ⟨a₁, ha₁, u, hu, rfl⟩ := Set.mem_mul.mp hw
      have hmid : u * q₂ ∈ setPow (Set.univ : Set A) (m + 1) := by
        rw [setPow_succ Set.univ hm]; exact Set.mul_mem_mul hu (Set.mem_univ q₂)
      have ha₁mid : a₁ * (u * q₂) * q₁' ∈ (Q₁ : Set A) :=
        hB₁.mul_subset (Set.mul_mem_mul
          (Set.mul_mem_mul ha₁ (setPow_univ_anti hm (Nat.le_succ m) hmid)) hq₁')
      have hle : (q₁ * q₂) * (q₁' * q₂') ≤ (a₁ * (u * q₂) * q₁') * q₂' := by
        have hle0 : (q₁ * q₂) * (q₁' * q₂') ≤ ((a₁ * u) * q₂) * (q₁' * q₂') :=
          mul_le_mul_left (mul_le_mul_left hq₁w q₂) (q₁' * q₂')
        simpa only [mul_assoc] using hle0
      exact ⟨a₁ * (u * q₂) * q₁' * q₂', Set.mul_mem_mul ha₁mid hq₂', hle⟩
    have hinter :
        downClosure (setPow (Set.univ : Set A) m * lowerMul (Q₁ : Set A) (Q₂ : Set A)) ∩
          downClosure (lowerMul (Q₁ : Set A) (Q₂ : Set A) * setPow (Set.univ : Set A) m) ⊆
          lowerMul (Q₁ : Set A) (Q₂ : Set A) := by
      rw [lowerMul_def, downClosure_mul_downClosure, downClosure_downClosure_mul]
      set P := (Q₁ : Set A) * (Q₂ : Set A)
      have hPne : P.Nonempty := hQ₁.nonempty.mul hQ₂.nonempty
      have hL0 : IsMLeftIdeal m (downClosure (setPow (Set.univ : Set A) m * P)) :=
        isMLeftIdeal_downClosure_setPow_mul hm hPne
      have hR0 : IsMRightIdeal m (downClosure (P * setPow (Set.univ : Set A) m)) :=
        isMRightIdeal_downClosure_mul_setPow hm hPne
      obtain ⟨hR0idem, hL0idem, hMquasi⟩ := h3 _ _ hR0 hL0
      set M := downClosure (downClosure (P * setPow (Set.univ : Set A) m) *
        downClosure (setPow (Set.univ : Set A) m * P))
      have hMeq := hQinter M hMquasi
      have hMsub : M ⊆ downClosure P := by
        dsimp only [M]
        rw [downClosure_downClosure_mul_downClosure]
        refine downClosure_mono ?_
        rintro _ ⟨_, ⟨_, ⟨q₁, hq₁, q₂, _, rfl⟩, u, hu, rfl⟩, _,
          ⟨v, hv, _, ⟨q₁', hq₁', q₂', hq₂', rfl⟩, rfl⟩, rfl⟩
        dsimp only [P]
        have hassoc : ((q₁ * q₂) * u) * (v * (q₁' * q₂')) = (q₁ * (q₂ * u * v) * q₁') * q₂' := by
          simp only [mul_assoc]
        rw [hassoc]
        have hmid : q₂ * u * v ∈ setPow (Set.univ : Set A) (1 + m + m) := by
          rw [setPow_add Set.univ (by omega) hm, setPow_add Set.univ le_rfl hm]
          exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_univ q₂) hu) hv
        exact Set.mul_mem_mul (hB₁.mul_subset
          (Set.mul_mem_mul (Set.mul_mem_mul hq₁ (setPow_univ_anti hm (by omega) hmid)) hq₁')) hq₂'
      have hL0sub := cubic_left_absorption_to_prod hm P hL0idem
      have hR0sub := cubic_right_absorption_to_prod hm P hR0idem
      intro z ⟨hzL, hzR⟩
      have hzM : z ∈ M := by rw [hMeq]; exact ⟨hL0sub hzL, hR0sub hzR⟩
      exact hMsub hzM
    exact ⟨⟨hne, hmul⟩, isLowerSet_downClosure _, hinter⟩
  have hplain : IsMRegularSemigroup m (MQuasiIdealMul hclosed) := by
    intro Q
    have hQ : IsMQuasiIdeal m (Q.val : Set A) := Q.val.isMQuasiIdeal
    let ⟨a, _⟩ := hQ.nonempty
    have hne : Nonempty A := ⟨a⟩
    let U : MQuasiIdealMul hclosed := ⟨MQuasiIdealSet.univ⟩
    refine ⟨elemPow U m, elemPow_mem_setPow (Set.mem_univ U) hm, ?_⟩
    apply MQuasiIdealMul.ext
    apply MQuasiIdealSet.ext
    have hsub1 : ((Q * elemPow U m * Q).val : Set A) ⊆ (Q.val : Set A) := by
      simp only [MQuasiIdealMul.coe_mul, MQuasiIdealMul.coe_elemPow U hm, U,
        MQuasiIdealSet.coe_univ, downClosure_mul_downClosure, downClosure_downClosure_mul]
      exact (downClosure_subset_iff hQ.isLowerSet).mpr (hQ.isMBiIdeal hm).mul_subset
    have hsub2 : (Q.val : Set A) ⊆ ((Q * elemPow U m * Q).val : Set A) := by
      simp only [MQuasiIdealMul.coe_mul, MQuasiIdealMul.coe_elemPow U hm, U,
        MQuasiIdealSet.coe_univ, downClosure_mul_downClosure, downClosure_downClosure_mul]
      have hLQ : IsMLeftIdeal m (downClosure (setPow (Set.univ : Set A) m * (Q.val : Set A))) :=
        isMLeftIdeal_downClosure_setPow_mul hm hQ.nonempty
      have hRQ : IsMRightIdeal m (downClosure ((Q.val : Set A) * setPow (Set.univ : Set A) m)) :=
        isMRightIdeal_downClosure_mul_setPow hm hQ.nonempty
      obtain ⟨hRQidem, hLQidem, hNquasi⟩ := h3 _ _ hRQ hLQ
      set N := downClosure (downClosure ((Q.val : Set A) * setPow (Set.univ : Set A) m) *
        downClosure (setPow (Set.univ : Set A) m * (Q.val : Set A)))
      have hNeq := hQinter N hNquasi
      have hNsub : N ⊆ downClosure ((Q.val : Set A) * setPow (Set.univ : Set A) m *
          (Q.val : Set A)) := by
        dsimp only [N]
        rw [downClosure_downClosure_mul_downClosure]
        refine downClosure_mono ?_
        rintro _ ⟨_, ⟨q₁, hq₁, u, hu, rfl⟩, _, ⟨v, hv, q₂, hq₂, rfl⟩, rfl⟩
        dsimp only
        have hassoc : (q₁ * u) * (v * q₂) = (q₁ * (u * v)) * q₂ := by simp only [mul_assoc]
        rw [hassoc]
        have huv : u * v ∈ setPow (Set.univ : Set A) (m + m) := by
          rw [setPow_add Set.univ hm hm]; exact Set.mul_mem_mul hu hv
        exact Set.mul_mem_mul (Set.mul_mem_mul hq₁ (setPow_univ_anti hm (by omega) huv)) hq₂
      have hLQsub := cubic_left_absorption_to_prod hm (Q.val : Set A) hLQidem
      have hRQsub := cubic_right_absorption_to_prod hm (Q.val : Set A) hRQidem
      intro q hq
      have hqLR := hQinter (Q.val : Set A) hQ ▸ hq
      have hqN : q ∈ N := by rw [hNeq]; exact ⟨hLQsub hqLR.1, hRQsub hqLR.2⟩
      exact hNsub hqN
    exact Set.Subset.antisymm hsub2 hsub1
  exact ⟨hclosed, hplain, hplain.isMRegularOrderedSemigroup⟩

/-- Theorem 4.15 `(3) ⇒ (4)` for every `1 ≤ m` without assuming an identity element `{1}`:
since `Set.univ` is both an `m`-right and `m`-left ideal whenever `Q.Nonempty`, `(A^2] = A` gives
`(A^m] = A` and hence `Q * Q ⊆ (A^m * Q] ∩ (Q * A^m]`. -/
theorem idem_and_quasi_imp_isMRegularSemigroup {m : ℕ} (hm : 1 ≤ m)
    (h3 : ∀ R L : Set A, IsMRightIdeal m R → IsMLeftIdeal m L →
      downClosure (setPow R 2) = R ∧ downClosure (setPow L 2) = L ∧
        IsMQuasiIdeal m (downClosure (R * L))) :
    ∃ hclosed : IsClosedUnderLowerMul m A,
      IsMRegularSemigroup m (MQuasiIdealMul hclosed) ∧
        IsMRegularOrderedSemigroup m (MQuasiIdealMul hclosed) := by
  refine idem_and_quasi_core hm h3 fun Q hQ ↦ ?_
  let ⟨a, _⟩ := hQ.nonempty
  have hAne : Nonempty A := ⟨a⟩
  have hL : IsMLeftIdeal m (mLeftIdealGen m Q) := isMLeftIdeal_mLeftIdealGen hQ.nonempty
  have hR : IsMRightIdeal m (mRightIdealGen m Q) := isMRightIdeal_mRightIdealGen hQ.nonempty
  rw [mLeftIdealGen_eq hm hQ.isSubsemigroupSet] at hL
  rw [mRightIdealGen_eq hm hQ.isSubsemigroupSet] at hR
  obtain ⟨hRidem, hLidem, -⟩ := h3 _ _ hR hL
  obtain ⟨hUid, -, -⟩ := h3 Set.univ Set.univ
    (isMTwoSidedIdeal_univ m).2 (isMTwoSidedIdeal_univ m).1
  have hUidem : downClosure (setPow (downClosure (Set.univ : Set A)) 2) =
      downClosure (Set.univ : Set A) := by
    rw [isLowerSet_univ.downClosure_eq]; exact hUid
  have hAm_univ : (Set.univ : Set A) ⊆ downClosure (setPow (Set.univ : Set A) m) := by
    have hk := downClosure_idem_imp_subset_setPow hUidem (m - 1)
    have hm1 : m - 1 + 1 = m := by omega
    rw [isLowerSet_univ.downClosure_eq, hm1] at hk
    exact hk
  refine eq_inter_mul_setPow_of_idem hm hQ hLidem hRidem ?_ ?_
  · calc Q * Q ⊆ downClosure (setPow (Set.univ : Set A) m) * Q :=
          Set.mul_subset_mul_right ((Set.subset_univ Q).trans hAm_univ)
      _ ⊆ downClosure (downClosure (setPow (Set.univ : Set A) m) * Q) := subset_downClosure _
      _ = downClosure (setPow (Set.univ : Set A) m * Q) := downClosure_downClosure_mul _ _
  · calc Q * Q ⊆ Q * downClosure (setPow (Set.univ : Set A) m) :=
          Set.mul_subset_mul_left ((Set.subset_univ Q).trans hAm_univ)
      _ ⊆ downClosure (Q * downClosure (setPow (Set.univ : Set A) m)) := subset_downClosure _
      _ = downClosure (Q * setPow (Set.univ : Set A) m) := downClosure_mul_downClosure _ _

/-- Theorem 4.15 `(4) ⇒ (5)`: if `(Q_A, ∘)` is closed under `∘` and is an `m`-regular ordered
semigroup (`1 ≤ m`), then every `m`-quasi-ideal `Q` satisfies `(Q * A^m * Q] = Q`. -/
theorem isMRegularOrderedSemigroup_mQuasiIdealMul_imp_eq_mul_setPow {m : ℕ} (hm : 1 ≤ m)
    (hclosed : IsClosedUnderLowerMul m A)
    (hregQ : IsMRegularOrderedSemigroup m (MQuasiIdealMul hclosed))
    {Q : Set A} (hQ : IsMQuasiIdeal m Q) :
    downClosure (Q * setPow (Set.univ : Set A) m * Q) = Q := by
  refine Set.Subset.antisymm
    ((downClosure_subset_iff hQ.isLowerSet).mpr (hQ.isMBiIdeal hm).mul_subset) ?_
  let Q₀ : MQuasiIdealMul hclosed := ⟨⟨Q, hQ⟩⟩
  obtain ⟨P, hP, hQPQ⟩ := hregQ Q₀
  have hPsub : (P.val : Set A) ⊆ downClosure (setPow (Set.univ : Set A) m) :=
    MQuasiIdealMul.setPow_univ_coe_subset hm P hP
  have hsub : Q ⊆ downClosure (Q * downClosure (setPow (Set.univ : Set A) m) * Q) := by
    calc Q = (Q₀.val : Set A) := rfl
      _ ⊆ ((Q₀ * P * Q₀).val : Set A) := hQPQ
      _ = downClosure (downClosure (Q * (P.val : Set A)) * Q) := rfl
      _ = downClosure (Q * (P.val : Set A) * Q) := downClosure_downClosure_mul _ _
      _ ⊆ downClosure (Q * downClosure (setPow (Set.univ : Set A) m) * Q) :=
        downClosure_mono (Set.mul_subset_mul_right (Set.mul_subset_mul_left hPsub))
  have heq : downClosure (Q * downClosure (setPow (Set.univ : Set A) m) * Q) =
      downClosure (Q * setPow (Set.univ : Set A) m * Q) := by
    rw [← downClosure_downClosure_mul (Q * downClosure (setPow (Set.univ : Set A) m)) Q,
      downClosure_mul_downClosure, downClosure_downClosure_mul]
  exact hsub.trans (heq ▸ Set.Subset.rfl)

/-- Theorem 4.15 `(5) ⇒ (1)`: if every `m`-quasi-ideal `Q` satisfies `(Q * A^m * Q] = Q`
(`1 ≤ m`), then `A` is `m`-regular. -/
theorem eq_mul_setPow_imp_mRegular {m : ℕ} (hm : 1 ≤ m)
    (hQ5 : ∀ Q : Set A, IsMQuasiIdeal m Q →
      downClosure (Q * setPow (Set.univ : Set A) m * Q) = Q) :
    IsMRegularOrderedSemigroup m A := by
  intro x
  let R := mRightIdealGen m {x}
  let L := mLeftIdealGen m {x}
  have hR : IsMRightIdeal m R := isMRightIdeal_mRightIdealGen (Set.singleton_nonempty x)
  have hL : IsMLeftIdeal m L := isMLeftIdeal_mLeftIdealGen (Set.singleton_nonempty x)
  have hRL : IsMQuasiIdeal m (R ∩ L) := hR.inter_isMQuasiIdeal hm hL
  have hxRL : x ∈ R ∩ L :=
    ⟨subset_mRightIdealGen m {x} (Set.mem_singleton x),
     subset_mLeftIdealGen m {x} (Set.mem_singleton x)⟩
  rw [← hQ5 (R ∩ L) hRL] at hxRL
  have hsub : downClosure ((R ∩ L) * setPow (Set.univ : Set A) m * (R ∩ L)) ⊆
      downClosure ({x} * setPow (Set.univ : Set A) m * {x}) := by
    refine (downClosure_mono (Set.mul_subset_mul
      (Set.mul_subset_mul_right Set.inter_subset_left) Set.inter_subset_right)).trans ?_
    change downClosure (mRightIdealGen m {x} * setPow (Set.univ : Set A) m *
      mLeftIdealGen m {x}) ⊆ _
    rw [mRightIdealGen_singleton_eq hm x, mLeftIdealGen_singleton_eq hm x]
    set K := (Subsemigroup.closure ({x} : Set A) : Set A)
    have habs :
        downClosure (downClosure (K ∪ K * setPow (Set.univ : Set A) m) *
            setPow (Set.univ : Set A) m *
          downClosure (K ∪ setPow (Set.univ : Set A) m * K)) =
        downClosure ((K ∪ K * setPow (Set.univ : Set A) m) * setPow (Set.univ : Set A) m *
          (K ∪ setPow (Set.univ : Set A) m * K)) := by
      calc downClosure (downClosure (K ∪ K * setPow (Set.univ : Set A) m) *
              setPow (Set.univ : Set A) m *
            downClosure (K ∪ setPow (Set.univ : Set A) m * K))
          = downClosure ((downClosure (K ∪ K * setPow (Set.univ : Set A) m) *
              setPow (Set.univ : Set A) m) * (K ∪ setPow (Set.univ : Set A) m * K)) :=
            downClosure_mul_downClosure _ _
        _ = downClosure (downClosure (K ∪ K * setPow (Set.univ : Set A) m) *
              (setPow (Set.univ : Set A) m * (K ∪ setPow (Set.univ : Set A) m * K))) := by
            simp only [mul_assoc]
        _ = downClosure ((K ∪ K * setPow (Set.univ : Set A) m) *
              (setPow (Set.univ : Set A) m * (K ∪ setPow (Set.univ : Set A) m * K))) :=
            downClosure_downClosure_mul _ _
        _ = downClosure ((K ∪ K * setPow (Set.univ : Set A) m) *
              setPow (Set.univ : Set A) m * (K ∪ setPow (Set.univ : Set A) m * K)) := by
            simp only [mul_assoc]
    rw [habs]
    refine downClosure_mono ?_
    have hKmul : ∀ k ∈ K, ∀ u ∈ setPow (Set.univ : Set A) m,
        k * u ∈ ({x} : Set A) * setPow (Set.univ : Set A) m := by
      intro k hk u hu
      rcases closure_singleton_subset_union_mul_univ x hk with hkx | ⟨_, h1x, a, -, rfl⟩
      · rw [Set.mem_singleton_iff.mp hkx]
        exact Set.mul_mem_mul (Set.mem_singleton x) hu
      · rw [Set.mem_singleton_iff.mp h1x, mul_assoc]
        have hau : a * u ∈ setPow (Set.univ : Set A) (1 + m) := by
          rw [setPow_add Set.univ le_rfl hm]; exact Set.mul_mem_mul (Set.mem_univ a) hu
        exact Set.mul_mem_mul (Set.mem_singleton x) (setPow_univ_anti hm (by omega) hau)
    have hmulK : ∀ v ∈ setPow (Set.univ : Set A) m, ∀ k ∈ K,
        v * k ∈ setPow (Set.univ : Set A) m * ({x} : Set A) := by
      intro v hv k hk
      rcases closure_singleton_subset_union_univ_mul x hk with hkx | ⟨a, -, _, h1x, rfl⟩
      · rw [Set.mem_singleton_iff.mp hkx]
        exact Set.mul_mem_mul hv (Set.mem_singleton x)
      · rw [Set.mem_singleton_iff.mp h1x, ← mul_assoc]
        have hva : v * a ∈ setPow (Set.univ : Set A) (m + 1) := by
          rw [setPow_succ Set.univ hm]; exact Set.mul_mem_mul hv (Set.mem_univ a)
        exact Set.mul_mem_mul (setPow_univ_anti hm (Nat.le_succ m) hva) (Set.mem_singleton x)
    have hRmul : (K ∪ K * setPow (Set.univ : Set A) m) * setPow (Set.univ : Set A) m ⊆
        ({x} : Set A) * setPow (Set.univ : Set A) m := by
      rintro _ ⟨r, hr, u, hu, rfl⟩
      dsimp only
      rcases hr with hk | ⟨k, hk, w, hw, rfl⟩
      · exact hKmul r hk u hu
      · rw [mul_assoc]
        have hwu : w * u ∈ setPow (Set.univ : Set A) (m + m) := by
          rw [setPow_add Set.univ hm hm]; exact Set.mul_mem_mul hw hu
        exact hKmul k hk (w * u) (setPow_univ_anti hm (by omega) hwu)
    have hmulL : setPow (Set.univ : Set A) m * (K ∪ setPow (Set.univ : Set A) m * K) ⊆
        setPow (Set.univ : Set A) m * ({x} : Set A) := by
      rintro _ ⟨v, hv, l, hl, rfl⟩
      dsimp only
      rcases hl with hk | ⟨w, hw, k, hk, rfl⟩
      · exact hmulK v hv l hk
      · rw [← mul_assoc]
        have hvw : v * w ∈ setPow (Set.univ : Set A) (m + m) := by
          rw [setPow_add Set.univ hm hm]; exact Set.mul_mem_mul hv hw
        exact hmulK (v * w) (setPow_univ_anti hm (by omega) hvw) k hk
    rintro _ ⟨_, ⟨r, hr, u, hu, rfl⟩, l, hl, rfl⟩
    dsimp only
    obtain ⟨_, h1x, v₁, hv₁, hru⟩ := Set.mem_mul.mp (hRmul (Set.mul_mem_mul hr hu))
    obtain ⟨v₂, hv₂, _, h2x, hul⟩ := Set.mem_mul.mp (hmulL (Set.mul_mem_mul hv₁ hl))
    rw [Set.mem_singleton_iff.mp h1x] at hru
    rw [Set.mem_singleton_iff.mp h2x] at hul
    have heq : (r * u) * l = (x * v₂) * x := by
      calc (r * u) * l = (x * v₁) * l := by rw [hru]
        _ = x * (v₁ * l) := mul_assoc x v₁ l
        _ = x * (v₂ * x) := by rw [hul]
        _ = (x * v₂) * x := (mul_assoc x v₂ x).symm
    rw [heq]
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_singleton x) hv₂) (Set.mem_singleton x)
  exact isMRegularElem_iff_mem_downClosure.mpr (hsub hxRL)

/-- Theorem 4.15 (full 5-way equivalence for every `1 ≤ m` and every ordered semigroup `A`,
without requiring an identity element `{1}`). -/
theorem tfae_mRegularOrderedSemigroup {m : ℕ} (hm : 1 ≤ m) :
    List.TFAE [
      IsMRegularOrderedSemigroup m A,
      ∀ R L : Set A, IsMRightIdeal m R → IsMLeftIdeal m L → downClosure (R * L) = R ∩ L,
      ∀ R L : Set A, IsMRightIdeal m R → IsMLeftIdeal m L →
        downClosure (setPow R 2) = R ∧ downClosure (setPow L 2) = L ∧
          IsMQuasiIdeal m (downClosure (R * L)),
      ∃ hclosed : IsClosedUnderLowerMul m A, IsMRegularSemigroup m (MQuasiIdealMul hclosed),
      ∀ Q : Set A, IsMQuasiIdeal m Q →
        downClosure (Q * setPow (Set.univ : Set A) m * Q) = Q
    ] := by
  tfae_have 1 → 2 := fun h _ _ hR hL ↦ mRegular_imp_downClosure_mul_eq_inter hm h hR hL
  tfae_have 2 → 3 := fun h _ _ hR hL ↦ downClosure_mul_eq_inter_imp_idem_and_quasi hm h hR hL
  tfae_have 3 → 4 := fun h ↦
    let ⟨hc, hp, _⟩ := idem_and_quasi_imp_isMRegularSemigroup hm h; ⟨hc, hp⟩
  tfae_have 4 → 5 := fun ⟨hc, hp⟩ _ hQ ↦
    isMRegularOrderedSemigroup_mQuasiIdealMul_imp_eq_mul_setPow hm hc
      hp.isMRegularOrderedSemigroup hQ
  tfae_have 5 → 1 := fun h ↦ eq_mul_setPow_imp_mRegular hm h
  tfae_finish

/-- Theorem 4.15 (classical `m = 1` specialization). -/
theorem tfae_mRegularOrderedSemigroup_of_one :
    List.TFAE [
      IsMRegularOrderedSemigroup 1 A,
      ∀ R L : Set A, IsMRightIdeal 1 R → IsMLeftIdeal 1 L → downClosure (R * L) = R ∩ L,
      ∀ R L : Set A, IsMRightIdeal 1 R → IsMLeftIdeal 1 L →
        downClosure (setPow R 2) = R ∧ downClosure (setPow L 2) = L ∧
          IsMQuasiIdeal 1 (downClosure (R * L)),
      ∃ hclosed : IsClosedUnderLowerMul 1 A, IsMRegularSemigroup 1 (MQuasiIdealMul hclosed),
      ∀ Q : Set A, IsMQuasiIdeal 1 Q →
        downClosure (Q * setPow (Set.univ : Set A) 1 * Q) = Q
    ] :=
  tfae_mRegularOrderedSemigroup le_rfl

end Theorem415

end Papers.arxiv_2203_10389
