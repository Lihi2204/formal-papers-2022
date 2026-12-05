module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yee Ern Tan, "Counting rotational subsets
   of the circle $\mathbb{R}/\mathbb{Z}$ under the angle multiplying map $t\mapsto dt$",
   arXiv:2207.03594, https://arxiv.org/abs/2207.03594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03594.Defs

/-!
# Interlaced Orbit Decomposition (Proposition 1.1) and Modular Inverse Characterization (Lemma 2.1)

Formalizes Proposition 1.1 decomposing a $\sigma_d$-rotational set into
$\gcd(p, q)$ disjoint interlaced rotational orbits of rotation number $p / q$, together with
Lemma 2.1 characterizing lowest-terms rotational orbits via the modular inverse
iterate $\sigma_d^{p^*}$ from Yee Ern Tan, *Counting rotational subsets of the circle
$\mathbb{R}/\mathbb{Z}$ under the angle-multiplying map $t \mapsto dt$*, arXiv:2207.03594
(`main.tex`, `\date{June 24, 2023}`).

## Main declarations

- `Papers.arxiv_2207_03594.IsConsecutiveZMod`,
  `Papers.arxiv_2207_03594.rotationalSuborbit`,
  `Papers.arxiv_2207_03594.isRotationalOrbitWith_rotationalSuborbit`,
  `Papers.arxiv_2207_03594.coe_rotationalSuborbit_eq_circleMulOrbitSet`,
  `Papers.arxiv_2207_03594.isRotationalWith_interlaced`,
  `Papers.arxiv_2207_03594.isRotationalWith_interlaced_consecutive`,
  `Papers.arxiv_2207_03594.isRotationalWith_interlaced_consecutive_zmod`,
  `Papers.arxiv_2207_03594.prop_1_1_interlaced_orbits`.
- `Papers.arxiv_2207_03594.lemma_2_1_rotational_orbit_iff`,
  `Papers.arxiv_2207_03594.lemma_2_1_rotational_orbit_iff_circleSortedZMod`,
  `Papers.arxiv_2207_03594.lemma_2_1_rotational_orbit_iff_exists_inv`.

## Source correspondence

- `main.tex`:
  - Section 1, consecutive elements and Proposition 1.1 (`\label{inter}`, lines 59–75):
    `IsConsecutiveZMod`, `rotationalSuborbit`, `isRotationalOrbitWith_rotationalSuborbit`,
    `coe_rotationalSuborbit_eq_circleMulOrbitSet`, `isRotationalWith_interlaced`,
    `isRotationalWith_interlaced_consecutive`, `isRotationalWith_interlaced_consecutive_zmod`,
    `prop_1_1_interlaced_orbits`.
  - Section 2, Lemma 2.1 (`\label{iff}`, lines 89–94):
    `lemma_2_1_rotational_orbit_iff`, `lemma_2_1_rotational_orbit_iff_circleSortedZMod`,
    `lemma_2_1_rotational_orbit_iff_exists_inv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03594

open Dynamics Function Set

/-! ### Consecutive subsets in `ZMod q` and interlaced orbit decomposition (Proposition 1.1) -/

section InterlacedOrbits

/-- A subset `S ⊆ ZMod q` consists of `n` consecutive elements when `S` is the image of
`{0, …, n - 1}` shifted by some `a : ZMod q`. -/
def IsConsecutiveZMod {q : ℕ} (n : ℕ) (S : Finset (ZMod q)) : Prop :=
  ∃ a : ZMod q, S = (Finset.range n).image fun j : ℕ ↦ a + (j : ZMod q)

/-- Definitional equality for `IsConsecutiveZMod`. -/
lemma isConsecutiveZMod_def {q : ℕ} (n : ℕ) (S : Finset (ZMod q)) :
    IsConsecutiveZMod n S =
      (∃ a : ZMod q, S = (Finset.range n).image fun j : ℕ ↦ a + (j : ZMod q)) := by rfl

/-- Characterization of `IsConsecutiveZMod`. -/
@[simp, grind =] lemma isConsecutiveZMod_iff {q : ℕ} {n : ℕ} {S : Finset (ZMod q)} :
    IsConsecutiveZMod n S ↔
      ∃ a : ZMod q, S = (Finset.range n).image fun j : ℕ ↦ a + (j : ZMod q) := by exact Iff.rfl

/-- Any `n` consecutive elements in `ZMod q` with `n ≤ q` have cardinality `n`. -/
theorem IsConsecutiveZMod.card_eq {q n : ℕ} (hnq : n ≤ q)
    {S : Finset (ZMod q)} (hS : IsConsecutiveZMod n S) : S.card = n := by
  obtain ⟨a, rfl⟩ := (isConsecutiveZMod_iff).mp hS
  have hinj : Set.InjOn (fun j : ℕ ↦ a + (j : ZMod q)) (Finset.range n : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hj
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hcast : (j₁ : ZMod q) = (j₂ : ZMod q) := add_left_cancel hj
    have hmod := (ZMod.natCast_eq_natCast_iff j₁ j₂ q).mp hcast
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (hj₁.trans_le hnq),
      Nat.mod_eq_of_lt (hj₂.trans_le hnq)] at hmod
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Arithmetic index bound ensuring `j * Nat.gcd p q + k.val < A.card` for `j < q / Nat.gcd p q`,
`k : Fin (Nat.gcd p q)`, and `A.card = q`. -/
lemma rotationalSuborbit_idx_lt {p q j : ℕ} {A : Finset UnitAddCircle} (hA : A.card = q)
    (k : Fin (Nat.gcd p q)) (hj : j < q / Nat.gcd p q) :
    j * Nat.gcd p q + k.val < A.card := by
  have hmul : (j + 1) * Nat.gcd p q ≤ (q / Nat.gcd p q) * Nat.gcd p q :=
    Nat.mul_le_mul_right _ hj
  calc j * Nat.gcd p q + k.val
      < j * Nat.gcd p q + Nat.gcd p q := Nat.add_lt_add_left k.isLt _
    _ = (j + 1) * Nat.gcd p q := by ring
    _ ≤ (q / Nat.gcd p q) * Nat.gcd p q := hmul
    _ ≤ q := Nat.div_mul_le_self q (Nat.gcd p q)
    _ = A.card := hA.symm

/-- The `k`-th sub-orbit of a finite set `A` of cardinality `q`, formed by taking every
`Nat.gcd p q`-th element starting from `k : Fin (Nat.gcd p q)`. -/
noncomputable def rotationalSuborbit (p q : ℕ) (A : Finset UnitAddCircle) (hA : A.card = q)
    (k : Fin (Nat.gcd p q)) : Finset UnitAddCircle :=
  Finset.univ.image fun j : Fin (q / Nat.gcd p q) ↦
    circleFinsetSorted A ⟨j.val * Nat.gcd p q + k.val, rotationalSuborbit_idx_lt hA k j.isLt⟩

/-- Definitional equality for `rotationalSuborbit`. -/
lemma rotationalSuborbit_def (p q : ℕ) (A : Finset UnitAddCircle) (hA : A.card = q)
    (k : Fin (Nat.gcd p q)) :
    rotationalSuborbit p q A hA k =
      Finset.univ.image fun j : Fin (q / Nat.gcd p q) ↦
        circleFinsetSorted A
          ⟨j.val * Nat.gcd p q + k.val, rotationalSuborbit_idx_lt hA k j.isLt⟩ := by
  rfl

/-- Membership characterization for `rotationalSuborbit`. -/
@[simp, grind =] theorem mem_rotationalSuborbit_iff {p q : ℕ} {A : Finset UnitAddCircle}
    (hA : A.card = q) (k : Fin (Nat.gcd p q)) {x : UnitAddCircle} :
    x ∈ rotationalSuborbit p q A hA k ↔
      ∃ j : Fin (q / Nat.gcd p q),
        circleFinsetSorted A
          ⟨j.val * Nat.gcd p q + k.val, rotationalSuborbit_idx_lt hA k j.isLt⟩ = x := by
  rw [rotationalSuborbit_def, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

/-- Each sub-orbit `rotationalSuborbit p q A hA k` has cardinality `q / Nat.gcd p q`. -/
theorem card_rotationalSuborbit (p q : ℕ) (A : Finset UnitAddCircle) (hA : A.card = q)
    (k : Fin (Nat.gcd p q)) : (rotationalSuborbit p q A hA k).card = q / Nat.gcd p q := by
  rw [rotationalSuborbit_def, Finset.card_image_of_injective]
  · exact Finset.card_fin _
  · intro j₁ j₂ hj
    have hidx := Nat.add_right_cancel (congrArg Fin.val (circleFinsetSorted_injective A hj))
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right k.pos hidx)

/-- Distinct indices `k₁ ≠ k₂` produce disjoint sub-orbits. -/
theorem disjoint_rotationalSuborbit {p q : ℕ} {A : Finset UnitAddCircle} (hA : A.card = q)
    {k₁ k₂ : Fin (Nat.gcd p q)} (hk : k₁ ≠ k₂) :
    Disjoint (rotationalSuborbit p q A hA k₁) (rotationalSuborbit p q A hA k₂) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨j₁, rfl⟩ := (mem_rotationalSuborbit_iff hA k₁).mp hx₁
  obtain ⟨j₂, hj₂⟩ := (mem_rotationalSuborbit_iff hA k₂).mp hx₂
  have hidx := congrArg Fin.val (circleFinsetSorted_injective A hj₂)
  have hmod := congrArg (· % Nat.gcd p q) hidx
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k₁.isLt,
    Nat.mod_eq_of_lt k₂.isLt] at hmod
  exact hk (Fin.ext hmod.symm)

/-- The sub-orbits `rotationalSuborbit p q A hA k` partition `A` whenever `0 < q`. -/
theorem biUnion_rotationalSuborbit_eq {p q : ℕ} (hq : 0 < q) {A : Finset UnitAddCircle}
    (hA : A.card = q) :
    Finset.univ.biUnion (rotationalSuborbit p q A hA) = A := by
  set n := Nat.gcd p q
  have hn_pos : 0 < n := Nat.gcd_pos_of_pos_right p hq
  have hdn_q : n ∣ q := Nat.gcd_dvd_right p q
  ext x
  rw [Finset.mem_biUnion, mem_iff_exists_circleFinsetSorted]
  refine ⟨fun ⟨k, _, hxk⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := (mem_rotationalSuborbit_iff hA k).mp hxk
    exact ⟨_, rfl⟩
  · have hiq : i.val < q := hA ▸ i.isLt
    have hdiv_lt : i.val / n < q / n := by
      have hiq' : i.val < (q / n) * n := by rwa [Nat.div_mul_cancel hdn_q]
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    let k : Fin n := ⟨i.val % n, Nat.mod_lt _ hn_pos⟩
    let j : Fin (q / n) := ⟨i.val / n, hdiv_lt⟩
    refine ⟨k, Finset.mem_univ k, (mem_rotationalSuborbit_iff hA k).mpr ⟨j, ?_⟩⟩
    rw [← hi]
    congr 1
    exact Fin.ext (by dsimp only [j, k]; rw [mul_comm]; exact Nat.div_add_mod i.val n)

/-- Head-index bound: for `hA : IsRotationalWith d p q A` and `k : Fin (Nat.gcd p q)`,
`k.val < A.card`. -/
lemma rotationalSuborbit_head_lt {d p q : ℕ} {A : Finset UnitAddCircle}
    (hA : IsRotationalWith d p q A) (k : Fin (Nat.gcd p q)) : k.val < A.card := by
  have hqn : Nat.gcd p q ≤ q :=
    Nat.le_of_dvd (by have := hA.two_le_q; omega) (Nat.gcd_dvd_right p q)
  rw [hA.card_eq]
  exact k.isLt.trans_le hqn

/-- Each sub-orbit of a `σ_d`-rotational set is a `σ_d`-rotational orbit with reduced parameters
`(p / gcd p q, q / gcd p q)` and the same rotation number `p / q`. -/
theorem isRotationalOrbitWith_rotationalSuborbit {d p q : ℕ} {A : Finset UnitAddCircle}
    (hA : IsRotationalWith d p q A) (k : Fin (Nat.gcd p q)) :
    IsRotationalOrbitWith d (p / Nat.gcd p q) (q / Nat.gcd p q)
        (rotationalSuborbit p q A hA.card_eq k) ∧
      rotationNumber (p / Nat.gcd p q) (q / Nat.gcd p q) = rotationNumber p q ∧
      Nat.Coprime (p / Nat.gcd p q) (q / Nat.gcd p q) := by
  let n := Nat.gcd p q
  have hn_pos : 0 < n := k.pos
  have hdn_p : n ∣ p := Nat.gcd_dvd_left p q
  have hdn_q : n ∣ q := Nat.gcd_dvd_right p q
  let m := q / n
  let m' := p / n
  have hm_eq : m * n = q := Nat.div_mul_cancel hdn_q
  have hm'_eq : m' * n = p := Nat.div_mul_cancel hdn_p
  have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hA.one_le_p hdn_p) hn_pos
  have hm'_lt : m' < m := by
    have hpq := hA.p_lt_q
    rw [← hm'_eq, ← hm_eq] at hpq
    exact Nat.lt_of_mul_lt_mul_right hpq
  let f : Fin m → UnitAddCircle := fun j ↦
    circleFinsetSorted A ⟨j.val * n + k.val, rotationalSuborbit_idx_lt hA.card_eq k j.isLt⟩
  have hf_mono : StrictMono (unitCircleRep ∘ f) := by
    intro j₁ j₂ hj
    refine unitCircleRep_circleFinsetSorted_strictMono A ?_
    change j₁.val * n + k.val < j₂.val * n + k.val
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hj hn_pos) k.val
  have hf_range : Set.range f = (rotationalSuborbit p q A hA.card_eq k : Set UnitAddCircle) := by
    ext x
    rw [Set.mem_range, Finset.mem_coe, mem_rotationalSuborbit_iff]
  have hf_map : ∀ j : Fin m,
      circleMulMap d (f j) = f ⟨(j.val + m') % m, Nat.mod_lt _ (by omega)⟩ := by
    intro j
    dsimp only [f]
    rw [hA.circleMulMap_circleFinsetSorted]
    congr 1
    refine Fin.ext ?_
    simp only
    have hnum : j.val * n + k.val + p =
        ((j.val + m') / m) * q + (((j.val + m') % m) * n + k.val) := by
      have hdm := Nat.div_add_mod (j.val + m') m
      calc j.val * n + k.val + p
          = j.val * n + k.val + m' * n := by rw [hm'_eq]
        _ = (j.val + m') * n + k.val := by ring
        _ = (m * ((j.val + m') / m) + (j.val + m') % m) * n + k.val := by rw [hdm]
        _ = ((j.val + m') / m) * (m * n) + (((j.val + m') % m) * n + k.val) := by ring
        _ = ((j.val + m') / m) * q + (((j.val + m') % m) * n + k.val) := by rw [hm_eq]
    have hrem_lt : ((j.val + m') % m) * n + k.val < q := by
      have hrm : (j.val + m') % m < m := Nat.mod_lt _ (by omega)
      calc ((j.val + m') % m) * n + k.val
          < ((j.val + m') % m) * n + n := Nat.add_lt_add_left k.isLt _
        _ = ((j.val + m') % m + 1) * n := by ring
        _ ≤ m * n := Nat.mul_le_mul_right n hrm
        _ = q := hm_eq
    rw [hA.card_eq, hnum, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  have hrot_sub : IsRotationalWith d m' m (rotationalSuborbit p q A hA.card_eq k) :=
    isRotationalWith_of_finVec hA.two_le_d hm'_pos hm'_lt f hf_mono hf_range hf_map
  have hcop : Nat.Coprime m' m := Nat.coprime_div_gcd_div_gcd hn_pos
  have hrat : rotationNumber m' m = rotationNumber p q :=
    rotationNumber_div_gcd p q (by have := hA.two_le_q; omega)
  exact ⟨(isRotationalOrbitWith_iff_coprime).mpr ⟨hrot_sub, hcop⟩, hrat, hcop⟩

/-- Each sub-orbit `rotationalSuborbit p q A hA.card_eq k` coincides as a set with the forward
`circleMulMap d`-orbit of `circleFinsetSorted A ⟨k.val, rotationalSuborbit_head_lt hA k⟩`. -/
theorem coe_rotationalSuborbit_eq_circleMulOrbitSet {d p q : ℕ} {A : Finset UnitAddCircle}
    (hA : IsRotationalWith d p q A) (k : Fin (Nat.gcd p q)) :
    (rotationalSuborbit p q A hA.card_eq k : Set UnitAddCircle) =
      circleMulOrbitSet d (circleFinsetSorted A ⟨k.val, rotationalSuborbit_head_lt hA k⟩) := by
  obtain ⟨hsub, -, -⟩ := isRotationalOrbitWith_rotationalSuborbit hA k
  obtain ⟨hsub_rot, t, ht, ht_orb⟩ := (isRotationalOrbitWith_iff).mp hsub
  have hm_pos : 0 < q / Nat.gcd p q := by have := hsub_rot.two_le_q; omega
  have h0_mem : circleFinsetSorted A ⟨k.val, rotationalSuborbit_head_lt hA k⟩ ∈
      rotationalSuborbit p q A hA.card_eq k := by
    refine (mem_rotationalSuborbit_iff hA.card_eq k).mpr ⟨⟨0, hm_pos⟩, ?_⟩
    simp
  have h0_in_orb : circleFinsetSorted A ⟨k.val, rotationalSuborbit_head_lt hA k⟩ ∈
      circleMulOrbitSet d t := by
    rw [← ht_orb, Finset.mem_coe]
    exact h0_mem
  rw [ht_orb]
  exact (circleMulOrbitSet_eq_of_mem_of_iterate_eq hm_pos (hsub_rot.iterate_q_eq_self ht)
    h0_in_orb).symm

/-- Interlacing property on `ZMod A.card`: for any `a : ZMod A.card` and distinct
`r₁, r₂ : Fin (Nat.gcd p q)`, `circleSortedZMod A (a + r₁.val)` and
`circleSortedZMod A (a + r₂.val)` generate distinct `circleMulMap d`-orbits. -/
theorem isRotationalWith_interlaced {d p q : ℕ} {A : Finset UnitAddCircle}
    (hA : IsRotationalWith d p q A) [NeZero A.card] (a : ZMod A.card)
    {r₁ r₂ : Fin (Nat.gcd p q)} (hr : r₁ ≠ r₂) :
    circleMulOrbitSet d (circleSortedZMod A (a + (r₁.val : ZMod A.card))) ≠
      circleMulOrbitSet d (circleSortedZMod A (a + (r₂.val : ZMod A.card))) := by
  intro heq
  have hmem : circleSortedZMod A (a + (r₂.val : ZMod A.card)) ∈
      circleMulOrbitSet d (circleSortedZMod A (a + (r₁.val : ZMod A.card))) := by
    rw [heq]
    exact self_mem_circleMulOrbitSet d _
  obtain ⟨k, hk⟩ := (mem_circleMulOrbitSet_iff).mp hmem
  rw [hA.iterate_circleSortedZMod, circleSortedZMod_inj] at hk
  have hdiff : (r₁.val + k * p : ℕ) ≡ r₂.val [MOD A.card] := by
    refine (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_
    push_cast
    exact add_left_cancel (by rw [← add_assoc]; exact hk)
  have hmod_n : (r₁.val + k * p) ≡ r₂.val [MOD Nat.gcd p q] := by
    refine hdiff.of_dvd ?_
    rw [hA.card_eq]
    exact Nat.gcd_dvd_right p q
  have hmod_r : r₁.val ≡ r₂.val [MOD Nat.gcd p q] := by
    have hp_dvd : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
    have hk_zero : k * p ≡ 0 [MOD Nat.gcd p q] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hp_dvd k)
    simpa using (Nat.ModEq.add_left r₁.val hk_zero).symm.trans hmod_n
  rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hmod_r
  exact hr (Fin.ext hmod_r)

/-- Consecutive-subset interlacing on `ZMod A.card`: no two distinct indices in a consecutive
subset of size `Nat.gcd p q` map to the same `circleMulMap d`-orbit. -/
theorem isRotationalWith_interlaced_consecutive {d p q : ℕ} {A : Finset UnitAddCircle}
    (hA : IsRotationalWith d p q A) [NeZero A.card] {S : Finset (ZMod A.card)}
    (hS : IsConsecutiveZMod (Nat.gcd p q) S) {i j : ZMod A.card} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) :
    circleMulOrbitSet d (circleSortedZMod A i) ≠ circleMulOrbitSet d (circleSortedZMod A j) := by
  obtain ⟨a, rfl⟩ := (isConsecutiveZMod_iff).mp hS
  rw [Finset.mem_image] at hi hj
  obtain ⟨r₁, hr₁, hi_eq⟩ := hi
  obtain ⟨r₂, hr₂, hj_eq⟩ := hj
  rw [Finset.mem_range] at hr₁ hr₂
  have hne : (⟨r₁, hr₁⟩ : Fin (Nat.gcd p q)) ≠ ⟨r₂, hr₂⟩ := fun h ↦ by
    have hval : r₁ = r₂ := congrArg Fin.val h
    exact hij (hi_eq.symm.trans (by rw [hval, hj_eq]))
  have hres := isRotationalWith_interlaced hA a hne
  simpa only [Fin.val_mk, hi_eq, hj_eq] using hres

/-- Consecutive-subset interlacing stated directly in `ZMod q`: no two distinct indices in a
consecutive subset of size `Nat.gcd p q` in `ZMod q` map to the same `circleMulMap d`-orbit. -/
theorem isRotationalWith_interlaced_consecutive_zmod {d p q : ℕ} {A : Finset UnitAddCircle}
    (hA : IsRotationalWith d p q A) [NeZero q] {S : Finset (ZMod q)}
    (hS : IsConsecutiveZMod (Nat.gcd p q) S) {i j : ZMod q} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) :
    circleMulOrbitSet d (circleFinsetSorted A ⟨i.val, hA.card_eq ▸ ZMod.val_lt i⟩) ≠
      circleMulOrbitSet d (circleFinsetSorted A ⟨j.val, hA.card_eq ▸ ZMod.val_lt j⟩) := by
  have hne_card : NeZero A.card := hA.neZero_card
  let e : ZMod q → ZMod A.card := fun x ↦ (x.val : ZMod A.card)
  have hx_lt : ∀ x : ZMod q, x.val < A.card := fun x ↦
    lt_of_lt_of_eq (ZMod.val_lt x) hA.card_eq.symm
  have he_inj : Function.Injective e := fun x y hxy ↦ by
    have hx := ZMod.val_natCast_of_lt (hx_lt x)
    have hy := ZMod.val_natCast_of_lt (hx_lt y)
    exact ZMod.val_injective q (hx.symm.trans ((congrArg ZMod.val hxy).trans hy))
  have he_val : ∀ x : ZMod q, (e x).val = x.val := fun x ↦
    ZMod.val_natCast_of_lt (hx_lt x)
  have he_add : ∀ (x : ZMod q) (r : ℕ), e (x + (r : ZMod q)) = e x + (r : ZMod A.card) := by
    intro x r
    dsimp only [e]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    have hmod_eq : ((x.val + r) % q : ℕ) = (x.val + r) % A.card :=
      congrArg ((x.val + r) % ·) hA.card_eq.symm
    rw [hmod_eq, ZMod.natCast_mod]
    push_cast
    rfl
  have hsorted : ∀ x : ZMod q,
      circleFinsetSorted A ⟨x.val, hA.card_eq ▸ ZMod.val_lt x⟩ = circleSortedZMod A (e x) := by
    intro x
    rw [circleSortedZMod_def]
    congr 1
    exact Fin.ext (he_val x).symm
  obtain ⟨a, rfl⟩ := (isConsecutiveZMod_iff).mp hS
  let S' : Finset (ZMod A.card) :=
    (Finset.range (Nat.gcd p q)).image fun r : ℕ ↦ e a + (r : ZMod A.card)
  have hS' : IsConsecutiveZMod (Nat.gcd p q) S' := ⟨e a, rfl⟩
  have hmem : ∀ x ∈ (Finset.range (Nat.gcd p q)).image (fun r : ℕ ↦ a + (r : ZMod q)),
      e x ∈ S' := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨r, hr, rfl⟩ := hx
    exact ⟨r, hr, (he_add a r).symm⟩
  rw [hsorted i, hsorted j]
  exact isRotationalWith_interlaced_consecutive hA hS' (hmem i hi) (hmem j hj) (he_inj.ne hij)

/-- Proposition 1.1: a `σ_d`-rotational set `A` with rotation number `p / q` is
the disjoint union of `n = gcd(p, q)` interlaced `σ_d`-rotational orbits of size `q / n`, each
having rotation number `(p / n) / (q / n) = p / q` in lowest terms. -/
theorem prop_1_1_interlaced_orbits {d p q : ℕ} {A : Finset UnitAddCircle}
    (hA : IsRotationalWith d p q A) :
    (∀ k : Fin (Nat.gcd p q),
      (rotationalSuborbit p q A hA.card_eq k : Set UnitAddCircle) =
        circleMulOrbitSet d (circleFinsetSorted A ⟨k.val, rotationalSuborbit_head_lt hA k⟩) ∧
      (rotationalSuborbit p q A hA.card_eq k).card = q / Nat.gcd p q) ∧
    (∀ k₁ k₂ : Fin (Nat.gcd p q), k₁ ≠ k₂ →
      Disjoint (rotationalSuborbit p q A hA.card_eq k₁)
        (rotationalSuborbit p q A hA.card_eq k₂)) ∧
    Finset.univ.biUnion (rotationalSuborbit p q A hA.card_eq) = A ∧
    (∀ k : Fin (Nat.gcd p q),
      IsRotationalOrbitWith d (p / Nat.gcd p q) (q / Nat.gcd p q)
          (rotationalSuborbit p q A hA.card_eq k) ∧
        rotationNumber (p / Nat.gcd p q) (q / Nat.gcd p q) = rotationNumber p q ∧
        Nat.Coprime (p / Nat.gcd p q) (q / Nat.gcd p q)) ∧
    (∀ [NeZero A.card] (a : ZMod A.card) (r₁ r₂ : Fin (Nat.gcd p q)), r₁ ≠ r₂ →
      circleMulOrbitSet d (circleSortedZMod A (a + (r₁.val : ZMod A.card))) ≠
        circleMulOrbitSet d (circleSortedZMod A (a + (r₂.val : ZMod A.card)))) ∧
    (∀ [NeZero A.card] (S : Finset (ZMod A.card)),
      IsConsecutiveZMod (Nat.gcd p q) S →
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          circleMulOrbitSet d (circleSortedZMod A i) ≠
            circleMulOrbitSet d (circleSortedZMod A j)) := by
  refine ⟨fun k ↦ ⟨coe_rotationalSuborbit_eq_circleMulOrbitSet hA k,
      card_rotationalSuborbit p q A hA.card_eq k⟩,
    fun _ _ hk ↦ disjoint_rotationalSuborbit hA.card_eq hk,
    biUnion_rotationalSuborbit_eq (by have := hA.two_le_q; omega) hA.card_eq,
    fun k ↦ isRotationalOrbitWith_rotationalSuborbit hA k,
    fun {_} a _ _ hr ↦ isRotationalWith_interlaced hA a hr,
    fun {_} _ hS _ hi _ hj hij ↦ isRotationalWith_interlaced_consecutive hA hS hi hj hij⟩

end InterlacedOrbits

/-! ### Modular inverse characterization (Lemma 2.1) -/

section ModularInverseCharacterization

private lemma iterate_mod_eq_of_per {α : Type*} (f : α → α) {t : α} {m : ℕ}
    (hm : f^[m] t = t) (k : ℕ) : f^[k] t = f^[k % m] t := by
  have hmul : ∀ r : ℕ, f^[r * m] t = t := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hm]
  conv_lhs => rw [← Nat.div_add_mod k m, add_comm, mul_comm, Function.iterate_add_apply, hmul]

private lemma coprime_of_mul_zmod_eq_one' {p q k : ℕ} (hq : 2 ≤ q)
    (hk : (k : ZMod q) * (p : ZMod q) = 1) : Nat.Coprime p q := by
  have hmod : (k * p) % q = 1 := by
    have hcast : ((k * p : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      push_cast
      exact hk
    have heq := (ZMod.natCast_eq_natCast_iff (k * p) 1 q).mp hcast
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < q)] at heq
  exact Nat.coprime_iff_gcd_eq_one.mpr (by
    have hd1 : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
    have hd2 : Nat.gcd p q ∣ k * p := dvd_mul_of_dvd_right (Nat.gcd_dvd_left p q) k
    have hdiv : Nat.gcd p q ∣ 1 := by
      have hsub := Nat.mod_add_div (k * p) q
      rw [hmod] at hsub
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hd1 _)).mp (hsub.symm ▸ hd2)
    exact Nat.dvd_one.mp hdiv)

private lemma iterate_card_eq_self_of_orbit_surj {α : Type*} (f : α → α) {O : Finset α}
    {t : α} (hO : (O : Set α) = Set.range fun k : ℕ ↦ f^[k] t)
    (hsurj : ∀ x ∈ O, ∃ y ∈ O, f y = x) :
    ∀ x ∈ O, f^[O.card] x = x := by
  have hmap_mem : ∀ x ∈ O, f x ∈ O := fun x hx ↦ by
    have hx' : x ∈ Set.range fun k : ℕ ↦ f^[k] t := hO ▸ Finset.mem_coe.mpr hx
    obtain ⟨k, rfl⟩ := hx'
    have hmem : f (f^[k] t) ∈ Set.range fun n : ℕ ↦ f^[n] t :=
      ⟨k + 1, Function.iterate_succ_apply' f k t⟩
    rw [← hO, Finset.mem_coe] at hmem
    exact hmem
  let fO : O → O := fun x ↦ ⟨f x.1, hmap_mem x.1 x.2⟩
  have hfO_surj : Function.Surjective fO := fun x ↦ by
    obtain ⟨y, hy, hyx⟩ := hsurj x.1 x.2
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have hfO_inj : Function.Injective fO := (Finite.injective_iff_surjective).mpr hfO_surj
  have hinj : Set.InjOn f (O : Set α) := fun x hx y hy hxy ↦
    congrArg Subtype.val (hfO_inj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext hxy))
  have hit_mem : ∀ k : ℕ, f^[k] t ∈ O := fun k ↦ by
    have hmem : f^[k] t ∈ Set.range fun n : ℕ ↦ f^[n] t := ⟨k, rfl⟩
    rw [← hO, Finset.mem_coe] at hmem
    exact hmem
  let g : Fin (O.card + 1) → O := fun k ↦ ⟨f^[k.val] t, hit_mem k.val⟩
  have hcard : Fintype.card O < Fintype.card (Fin (O.card + 1)) := by simp
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hcancel : ∀ {r m : ℕ}, f^[r + m] t = f^[r] t → f^[m] t = t := by
    intro r m hrm
    induction r with
    | zero => simpa using hrm
    | succ r ih =>
      apply ih
      apply hinj (hit_mem (r + m)) (hit_mem r)
      simpa only [Function.iterate_succ_apply', Nat.succ_add] using hrm
  have hex_per : ∃ m : ℕ, 0 < m ∧ m ≤ O.card ∧ f^[m] t = t := by
    have hne_val : a.val ≠ b.val := fun h ↦ hab_ne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · refine ⟨b.val - a.val, Nat.sub_pos_of_lt hlt, by omega, hcancel (r := a.val) ?_⟩
      rw [Nat.add_sub_cancel' hlt.le]
      exact (congrArg Subtype.val hab_eq).symm
    · refine ⟨a.val - b.val, Nat.sub_pos_of_lt hgt, by omega, hcancel (r := b.val) ?_⟩
      rw [Nat.add_sub_cancel' hgt.le]
      exact congrArg Subtype.val hab_eq
  obtain ⟨m, hm_pos, hm_le, hm_per⟩ := hex_per
  classical
  have hO_sub : O ⊆ (Finset.range m).image fun k ↦ f^[k] t := by
    intro x hx
    have hx' : x ∈ Set.range fun k : ℕ ↦ f^[k] t := hO ▸ Finset.mem_coe.mpr hx
    obtain ⟨k, rfl⟩ := hx'
    rw [Finset.mem_image]
    refine ⟨k % m, Finset.mem_range.mpr (Nat.mod_lt k hm_pos), ?_⟩
    exact (iterate_mod_eq_of_per f hm_per k).symm
  have hO_le_m : O.card ≤ m :=
    (Finset.card_le_card hO_sub).trans ((Finset.card_image_le).trans (by rw [Finset.card_range]))
  have hm_eq : m = O.card := le_antisymm hm_le hO_le_m
  have ht_per : f^[O.card] t = t := hm_eq ▸ hm_per
  intro x hx
  have hx' : x ∈ Set.range fun k : ℕ ↦ f^[k] t := hO ▸ Finset.mem_coe.mpr hx
  obtain ⟨k, rfl⟩ := hx'
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, ht_per]

private lemma zmod_val_add_one {n : ℕ} (hn : 1 < n) (i : ZMod n) :
    (i + 1).val = (i.val + 1) % n := by
  have hne : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt hn]
  rw [ZMod.val_add, h1]

private lemma iterate_inv_circleFinsetSorted_of_isRotationalWith {d p q k : ℕ}
    {O : Finset UnitAddCircle} (hrot : IsRotationalWith d p q O) (hk_mod : (k * p) % q = 1)
    (i : Fin O.card) :
    (circleMulMap d)^[k] (circleFinsetSorted O i) =
      circleFinsetSorted O ⟨(i.val + 1) % O.card, Nat.mod_lt _ i.pos⟩ := by
  have hne : NeZero O.card := hrot.neZero_card
  have hne_q : NeZero q := hrot.neZero_q
  rw [← circleSortedZMod_val O i, hrot.iterate_circleSortedZMod, circleSortedZMod_def]
  congr 1
  refine Fin.ext ?_
  dsimp only
  have hcast : ((k * p : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, hk_mod,
      Nat.mod_eq_of_lt (by have := hrot.two_le_q; omega : 1 < q)]
  have hcast' : (k : ZMod O.card) * (p : ZMod O.card) = 1 := by
    rw [hrot.card_eq]
    simpa only [Nat.cast_mul, Nat.cast_one] using hcast
  have h1lt : 1 < O.card := by have := hrot.two_le_q; rw [hrot.card_eq]; omega
  rw [hcast', zmod_val_add_one h1lt, ZMod.val_natCast_of_lt i.isLt]

private lemma isRotationalOrbitWith_of_orbit_shift {d p q k : ℕ} {O : Finset UnitAddCircle}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hO_card : O.card = q)
    (hO_orbit : ∃ t ∈ O, (O : Set UnitAddCircle) = circleMulOrbitSet d t)
    (hk_pos : 0 < k) (hk_mod : (k * p) % q = 1)
    (hstep : ∀ i : Fin O.card,
      (circleMulMap d)^[k] (circleFinsetSorted O i) =
        circleFinsetSorted O ⟨(i.val + 1) % O.card, Nat.mod_lt _ i.pos⟩) :
    IsRotationalOrbitWith d p q O := by
  have hq2 : 2 ≤ q := by omega
  have hO_pos : 0 < O.card := by omega
  have hstep_iter : ∀ (r : ℕ) (i : Fin O.card),
      (circleMulMap d)^[r * k] (circleFinsetSorted O i) =
        circleFinsetSorted O ⟨(i.val + r) % O.card, Nat.mod_lt _ i.pos⟩ := by
    intro r
    induction r with
    | zero =>
      intro i
      simp only [zero_mul, Function.iterate_zero_apply, add_zero]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
    | succ r ih =>
      intro i
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hstep]
      congr 1
      refine Fin.ext ?_
      simp only [Nat.mod_add_mod, add_assoc]
  obtain ⟨t, ht, ht_orb⟩ := hO_orbit
  have hsurj : ∀ x ∈ O, ∃ y ∈ O, circleMulMap d y = x := by
    intro x hx
    obtain ⟨i, rfl⟩ := (mem_iff_exists_circleFinsetSorted O x).mp hx
    let i_prev : Fin O.card := ⟨(i.val + (O.card - 1)) % O.card, Nat.mod_lt _ hO_pos⟩
    have hi_eq : circleFinsetSorted O i =
        (circleMulMap d)^[k] (circleFinsetSorted O i_prev) := by
      rw [hstep i_prev]
      congr 1
      refine Fin.ext ?_
      dsimp only [i_prev]
      rw [Nat.mod_add_mod, show i.val + (O.card - 1) + 1 = i.val + O.card by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hmap_mem : ∀ z ∈ O, circleMulMap d z ∈ O := fun z hz ↦ by
      have hz' : z ∈ circleMulOrbitSet d t := ht_orb ▸ Finset.mem_coe.mpr hz
      have hmem := circleMulMap_mem_circleMulOrbitSet hz'
      rwa [← ht_orb, Finset.mem_coe] at hmem
    have hiter_mem : ∀ (r : ℕ) {z : UnitAddCircle}, z ∈ O → (circleMulMap d)^[r] z ∈ O := by
      intro r z hz
      induction r with
      | zero => exact hz
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        exact hmap_mem _ ih
    refine ⟨(circleMulMap d)^[k - 1] (circleFinsetSorted O i_prev),
      hiter_mem (k - 1) (circleFinsetSorted_mem O i_prev), ?_⟩
    rw [← Function.iterate_succ_apply' (circleMulMap d) (k - 1), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hk_pos, ← hi_eq]
  have hper_O : ∀ x ∈ O, (circleMulMap d)^[O.card] x = x :=
    iterate_card_eq_self_of_orbit_surj (circleMulMap d)
      (by simpa only [circleMulOrbitSet_def] using ht_orb) hsurj
  have hrot : IsRotationalWith d p q O := by
    refine (isRotationalWith_iff).mpr ⟨hd, hp, hpq_lt, hO_card, fun i ↦ ?_⟩
    have hmul_eq : p * k = ((p * k) / q) * q + 1 := by
      rw [mul_comm p k]
      calc k * p = q * ((k * p) / q) + (k * p) % q := (Nat.div_add_mod (k * p) q).symm
        _ = ((k * p) / q) * q + 1 := by rw [hk_mod, mul_comm]
    have hiter_lhs : (circleMulMap d)^[p * k] (circleFinsetSorted O i) =
        circleMulMap d (circleFinsetSorted O i) := by
      rw [hmul_eq, add_comm, Function.iterate_add_apply, Function.iterate_one]
      congr 1
      have hmul_q : ∀ r : ℕ, (circleMulMap d)^[r * q] (circleFinsetSorted O i) =
          circleFinsetSorted O i := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, ← hO_card]
          exact hper_O _ (circleFinsetSorted_mem O i)
      exact hmul_q ((p * k) / q)
    rw [← hiter_lhs, hstep_iter p i]
  exact (isRotationalOrbitWith_iff).mpr ⟨hrot, t, ht, ht_orb⟩

/-- Lemma 2.1: an orbit `O` of size `q` (`Nat.Coprime p q`, `1 ≤ p < q`,
`2 ≤ d`) is `σ_d`-rotational with rotation number `p / q` if and only if
`(circleMulMap d)^[zmodInvNat p q]` shifts each element of `O` to the next element in
increasing `[0, 1)` order. -/
theorem lemma_2_1_rotational_orbit_iff {d p q : ℕ} {O : Finset UnitAddCircle}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hO_card : O.card = q)
    (hO_orbit : ∃ t ∈ O, (O : Set UnitAddCircle) = circleMulOrbitSet d t) :
    IsRotationalOrbitWith d p q O ↔
      ∀ i : Fin O.card,
        (circleMulMap d)^[zmodInvNat p q] (circleFinsetSorted O i) =
          circleFinsetSorted O ⟨(i.val + 1) % O.card, Nat.mod_lt _ i.pos⟩ := by
  have hq2 : 2 ≤ q := by omega
  have hmod : (zmodInvNat p q * p) % q = 1 := by
    rw [mul_comm]
    exact mul_zmodInvNat_mod_eq_one hpq hq2
  refine ⟨fun h i ↦ iterate_inv_circleFinsetSorted_of_isRotationalWith
      ((isRotationalOrbitWith_iff).mp h).1 hmod i,
    fun hstep ↦ isRotationalOrbitWith_of_orbit_shift hd hp hpq_lt hO_card hO_orbit
      (zmodInvNat_pos hpq hq2) hmod hstep⟩

/-- Modular-indexing form of Lemma 2.1 over `ZMod O.card`. -/
theorem lemma_2_1_rotational_orbit_iff_circleSortedZMod {d p q : ℕ} {O : Finset UnitAddCircle}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hO_card : O.card = q)
    [NeZero O.card]
    (hO_orbit : ∃ t ∈ O, (O : Set UnitAddCircle) = circleMulOrbitSet d t) :
    IsRotationalOrbitWith d p q O ↔
      ∀ i : ZMod O.card,
        (circleMulMap d)^[zmodInvNat p q] (circleSortedZMod O i) = circleSortedZMod O (i + 1) := by
  rw [lemma_2_1_rotational_orbit_iff hd hp hpq_lt hpq hO_card hO_orbit]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h ⟨i.val, ZMod.val_lt i⟩
    rw [circleSortedZMod_def, hi, circleSortedZMod_def]
    congr 1
    refine Fin.ext ?_
    dsimp only
    rw [zmod_val_add_one (by omega : 1 < O.card)]
  · have hi := h (i.val : ZMod O.card)
    rw [circleSortedZMod_natCast_of_lt O i.isLt, circleSortedZMod_def] at hi
    rw [hi]
    congr 1
    refine Fin.ext ?_
    dsimp only
    rw [zmod_val_add_one (by omega : 1 < O.card), ZMod.val_natCast_of_lt i.isLt]

/-- Existential-inverse form of Lemma 2.1: an orbit `O` of size `q` is
`σ_d`-rotational with rotation number `p / q` in lowest terms if and only if there exists a
multiplicative inverse `pStar : ZMod q` of `p` such that `(circleMulMap d)^[pStar.val]` sends
each sorted element of `O` to the next one. -/
theorem lemma_2_1_rotational_orbit_iff_exists_inv {d p q : ℕ} {O : Finset UnitAddCircle}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hO_card : O.card = q)
    (hO_orbit : ∃ t ∈ O, (O : Set UnitAddCircle) = circleMulOrbitSet d t) :
    (IsRotationalOrbitWith d p q O ∧ Nat.Coprime p q) ↔
      ∃ pStar : ZMod q, (p : ZMod q) * pStar = 1 ∧
        ∀ i : Fin O.card,
          (circleMulMap d)^[pStar.val] (circleFinsetSorted O i) =
            circleFinsetSorted O ⟨(i.val + 1) % O.card, Nat.mod_lt _ i.pos⟩ := by
  have hq2 : 2 ≤ q := by omega
  have hne_q : NeZero q := ⟨by omega⟩
  refine ⟨fun ⟨hrot, hpq⟩ ↦ ?_, fun ⟨pStar, hpStar, hstep⟩ ↦ ?_⟩
  · refine ⟨(p : ZMod q)⁻¹, ZMod.coe_mul_inv_eq_one p hpq, ?_⟩
    simpa only [← zmodInvNat_def] using
      (lemma_2_1_rotational_orbit_iff hd hp hpq_lt hpq hO_card hO_orbit).mp hrot
  · have hpq : Nat.Coprime p q := coprime_of_mul_zmod_eq_one' hq2
      (by rw [ZMod.natCast_zmod_val, mul_comm, hpStar])
    have hpos : 0 < pStar.val := by
      by_contra h0
      have hz : pStar.val = 0 := by omega
      have hp0 : pStar = 0 := (ZMod.val_eq_zero pStar).mp hz
      rw [hp0, mul_zero] at hpStar
      have h10 : (1 : ZMod q) = 0 := hpStar.symm
      have hq1 : q = 1 := (ZMod.one_eq_zero_iff).mp h10
      omega
    have hmod : (pStar.val * p) % q = 1 := by
      have hcast : ((pStar.val * p : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
        push_cast
        rw [ZMod.natCast_zmod_val, mul_comm, hpStar]
      have heq := (ZMod.natCast_eq_natCast_iff (pStar.val * p) 1 q).mp hcast
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < q)] at heq
    exact ⟨isRotationalOrbitWith_of_orbit_shift hd hp hpq_lt hO_card hO_orbit hpos hmod hstep, hpq⟩

end ModularInverseCharacterization

end Papers.arxiv_2207_03594
