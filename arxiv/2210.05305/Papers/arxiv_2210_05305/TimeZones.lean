module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linde Frölke, Eléa Prat, Pierre Pinson,
   Richard M. Lusby, Jalal Kazempour, "On the Efficiency of Energy Markets with Non-Merchant
   Storage", arXiv:2210.05305, https://arxiv.org/abs/2210.05305, DOI:
   https://doi.org/10.1007/s12667-024-00660-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05305.DualKKT

import Mathlib.Tactic.Linarith

/-!
# Time Zones, Intertemporal Congestion, and Market Properties

Definition 1 (time zones), interval characterization, boundary-step congestion under KKT, and the
economic market-property definitions (dispatch support, cost recovery, market efficiency, and
revenue adequacy) from `arXiv:2210.05305`, verified in Lean with standard axioms.

## Main declarations

- **Time zones**: `IsTimeZone`, `isTimeZone_iff_exists_Icc`, `timeZoneOf`, `mem_timeZoneOf_self`,
  `price_eq_of_mem_timeZoneOf`, `mem_timeZoneOf_of_mem_of_between`, `isTimeZone_timeZoneOf`,
  `eq_timeZoneOf_of_isTimeZone`, `timeZoneOf_eq_iff`, `mem_timeZoneOf_comm`,
  `exists_prev_price_ne_of_lt_not_mem`, `exists_next_price_ne_of_lt_not_mem`.
- **Intertemporal congestion**: `IsFreeStorageKKT.energy_eq_of_price_ne`,
  `IsConstrainedStorageKKT.energy_eq_of_price_ne`, `IsFreeKKT.energy_eq_of_price_ne`,
  `IsFreeKKT.energy_eq_zero_or_storageCap_of_price_ne`, `IsConstrainedKKT.energy_eq_of_price_ne`,
  `IsConstrainedKKT.energy_eq_zero_or_storageCap_of_price_ne`.
- **Market properties**: `genProfit`, `loadSurplus`, `IsGenDispatchSupporting`,
  `IsLoadDispatchSupporting`, `IsStorageDispatchSupporting`, `IsDispatchSupporting`,
  `HasCostRecovery`, `operatorSurplus`, `IsMarketEfficient`, `IsRevenueAdequate`,
  `IsEnergyBalanced.operatorSurplus_eq_zero`, `IsEnergyBalanced.isRevenueAdequate`.

## Source correspondence

Corresponds to `sections/02_formulation.tex`:
- `\label{sec:dual}` (`Definition 1` and `\label{fig:timezone}`): `IsTimeZone`,
  `isTimeZone_iff_exists_Icc`, `timeZoneOf`, and intertemporal congestion theorems.
- `\label{sec:markprop}`: `genProfit`, `loadSurplus`, `operatorSurplus`,
  `IsGenDispatchSupporting`, `IsLoadDispatchSupporting`, `IsStorageDispatchSupporting`,
  `IsDispatchSupporting`, `HasCostRecovery`, `IsMarketEfficient`, `IsRevenueAdequate`,
  `IsEnergyBalanced.operatorSurplus_eq_zero`, `IsEnergyBalanced.isRevenueAdequate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05305

/-! ### Time zones and intertemporal congestion -/

section TimeZones
variable {H : ℕ}

/-- A set `Z : Set (Fin H)` is a **time zone** for price profile `price : Fin H → ℝ` if it is
nonempty, order-convex, has constant price `c` on `Z`, and `price` differs from `c` immediately
before the minimum of `Z` and immediately after the maximum of `Z` when those steps exist. -/
def IsTimeZone (price : Fin H → ℝ) (Z : Set (Fin H)) : Prop :=
  Z.Nonempty ∧ (∀ t₁ ∈ Z, ∀ t₂ ∈ Z, ∀ t, t₁ ≤ t → t ≤ t₂ → t ∈ Z) ∧
    ∃ c : ℝ, (∀ t ∈ Z, price t = c) ∧
      (∀ z₀ ∈ Z, (∀ s ∈ Z, z₀ ≤ s) → ∀ prev : Fin H, (prev : ℕ) + 1 = (z₀ : ℕ) →
        price prev ≠ c) ∧
      (∀ z₁ ∈ Z, (∀ s ∈ Z, s ≤ z₁) → ∀ next : Fin H, (next : ℕ) = (z₁ : ℕ) + 1 →
        price next ≠ c)

lemma isTimeZone_def (price : Fin H → ℝ) (Z : Set (Fin H)) :
    IsTimeZone price Z =
      (Z.Nonempty ∧ (∀ t₁ ∈ Z, ∀ t₂ ∈ Z, ∀ t, t₁ ≤ t → t ≤ t₂ → t ∈ Z) ∧
        ∃ c : ℝ, (∀ t ∈ Z, price t = c) ∧
          (∀ z₀ ∈ Z, (∀ s ∈ Z, z₀ ≤ s) → ∀ prev : Fin H, (prev : ℕ) + 1 = (z₀ : ℕ) →
            price prev ≠ c) ∧
          (∀ z₁ ∈ Z, (∀ s ∈ Z, s ≤ z₁) → ∀ next : Fin H, (next : ℕ) = (z₁ : ℕ) + 1 →
            price next ≠ c)) := by rfl

section
variable {price : Fin H → ℝ} {Z : Set (Fin H)}

@[simp, grind =] lemma isTimeZone_iff :
    IsTimeZone price Z ↔
      Z.Nonempty ∧ (∀ t₁ ∈ Z, ∀ t₂ ∈ Z, ∀ t, t₁ ≤ t → t ≤ t₂ → t ∈ Z) ∧
        ∃ c : ℝ, (∀ t ∈ Z, price t = c) ∧
          (∀ z₀ ∈ Z, (∀ s ∈ Z, z₀ ≤ s) → ∀ prev : Fin H, (prev : ℕ) + 1 = (z₀ : ℕ) →
            price prev ≠ c) ∧
          (∀ z₁ ∈ Z, (∀ s ∈ Z, s ≤ z₁) → ∀ next : Fin H, (next : ℕ) = (z₁ : ℕ) + 1 →
            price next ≠ c) := by rw [isTimeZone_def]

lemma IsTimeZone.nonempty (hZ : IsTimeZone price Z) : Z.Nonempty := by exact hZ.1
lemma IsTimeZone.mem_of_le_of_le (hZ : IsTimeZone price Z) {t₁ t₂ t : Fin H}
    (ht₁ : t₁ ∈ Z) (ht₂ : t₂ ∈ Z) (hle₁ : t₁ ≤ t) (hle₂ : t ≤ t₂) : t ∈ Z := by
  exact hZ.2.1 t₁ ht₁ t₂ ht₂ t hle₁ hle₂
lemma IsTimeZone.price_eq_on (hZ : IsTimeZone price Z) {t₁ t₂ : Fin H}
    (ht₁ : t₁ ∈ Z) (ht₂ : t₂ ∈ Z) : price t₁ = price t₂ := by
  rcases hZ.2.2 with ⟨c, hc, -, -⟩; rw [hc t₁ ht₁, hc t₂ ht₂]

end

/-- Characterization of time zones as closed intervals `Set.Icc z₀ z₁` of constant price whose
endpoints cannot be extended within `Fin H`. -/
theorem isTimeZone_iff_exists_Icc {price : Fin H → ℝ} {Z : Set (Fin H)} :
    IsTimeZone price Z ↔
      ∃ (z₀ z₁ : Fin H) (c : ℝ), z₀ ≤ z₁ ∧ Z = Set.Icc z₀ z₁ ∧ (∀ t ∈ Z, price t = c) ∧
        (∀ prev : Fin H, (prev : ℕ) + 1 = (z₀ : ℕ) → price prev ≠ c) ∧
        (∀ next : Fin H, (next : ℕ) = (z₁ : ℕ) + 1 → price next ≠ c) := by
  classical
  constructor
  · intro hZ
    have hS : Z.toFinset.Nonempty := Set.toFinset_nonempty.mpr hZ.nonempty
    let z₀ := Z.toFinset.min' hS; let z₁ := Z.toFinset.max' hS
    have hz₀ : z₀ ∈ Z := Set.mem_toFinset.mp (Z.toFinset.min'_mem hS)
    have hz₁ : z₁ ∈ Z := Set.mem_toFinset.mp (Z.toFinset.max'_mem hS)
    have hle₀ : ∀ s ∈ Z, z₀ ≤ s := fun s hs ↦ Z.toFinset.min'_le s (Set.mem_toFinset.mpr hs)
    have hle₁ : ∀ s ∈ Z, s ≤ z₁ := fun s hs ↦ Z.toFinset.le_max' s (Set.mem_toFinset.mpr hs)
    have hIcc : Z = Set.Icc z₀ z₁ := by
      ext t; exact ⟨fun ht ↦ ⟨hle₀ t ht, hle₁ t ht⟩, fun h ↦ hZ.mem_of_le_of_le hz₀ hz₁ h.1 h.2⟩
    rcases hZ.2.2 with ⟨c, hc, hprev, hnext⟩
    exact ⟨z₀, z₁, c, hle₀ z₁ hz₁, hIcc, hc, hprev z₀ hz₀ hle₀, hnext z₁ hz₁ hle₁⟩
  · rintro ⟨z₀, z₁, c, hle, rfl, hc, hprev, hnext⟩
    refine ⟨⟨z₀, le_rfl, hle⟩, fun _ ht₁ _ ht₂ _ h₁ h₂ ↦ ⟨ht₁.1.trans h₁, h₂.trans ht₂.2⟩,
      ⟨c, hc, ?_, ?_⟩⟩
    · intro z₀' hz₀' hmin prev hp
      exact hprev prev ((le_antisymm (hmin z₀ ⟨le_rfl, hle⟩) hz₀'.1) ▸ hp)
    · intro z₁' hz₁' hmax next hn
      exact hnext next ((le_antisymm hz₁'.2 (hmax z₁ ⟨hle, le_rfl⟩)) ▸ hn)

/-- The unique time zone containing time step `t` under price profile `price`: all steps `s`
such that `price` equals `price t` throughout the closed interval between `t` and `s`. -/
def timeZoneOf (price : Fin H → ℝ) (t : Fin H) : Set (Fin H) :=
  {s | ∀ u, min t s ≤ u → u ≤ max t s → price u = price t}

lemma timeZoneOf_def (price : Fin H → ℝ) (t : Fin H) :
    timeZoneOf price t = {s | ∀ u, min t s ≤ u → u ≤ max t s → price u = price t} := by rfl

@[simp, grind =] lemma mem_timeZoneOf_iff {price : Fin H → ℝ} {t s : Fin H} :
    s ∈ timeZoneOf price t ↔ ∀ u, min t s ≤ u → u ≤ max t s → price u = price t := by
  rw [timeZoneOf_def]; rfl

/-- Every time step belongs to its own time zone. -/
lemma mem_timeZoneOf_self (price : Fin H → ℝ) (t : Fin H) : t ∈ timeZoneOf price t := by
  intro u hu₁ hu₂; simp only [min_self, max_self] at hu₁ hu₂; rw [le_antisymm hu₂ hu₁]

/-- Every time step in `timeZoneOf price t` has the same price as `t`. -/
lemma price_eq_of_mem_timeZoneOf {price : Fin H → ℝ} {t s : Fin H}
    (hs : s ∈ timeZoneOf price t) : price s = price t :=
  (mem_timeZoneOf_iff.mp hs) s (min_le_right t s) (le_max_right t s)

/-- Order-convexity of `timeZoneOf price t`. -/
lemma mem_timeZoneOf_of_mem_of_between {price : Fin H → ℝ} {t t₁ t₂ s : Fin H}
    (ht₁ : t₁ ∈ timeZoneOf price t) (ht₂ : t₂ ∈ timeZoneOf price t)
    (hs₁ : t₁ ≤ s) (hs₂ : s ≤ t₂) : s ∈ timeZoneOf price t := by
  intro u hu₁ hu₂
  rcases le_total u t with hut | htu
  · exact ht₁ u ((min_le_min_left t hs₁).trans hu₁) (hut.trans (le_max_left t t₁))
  · exact ht₂ u ((min_le_left t t₂).trans htu) (hu₂.trans (max_le_max_left t hs₂))

/-- For every time step `t`, `timeZoneOf price t` is a time zone. -/
theorem isTimeZone_timeZoneOf (price : Fin H → ℝ) (t : Fin H) :
    IsTimeZone price (timeZoneOf price t) := by
  refine ⟨⟨t, mem_timeZoneOf_self price t⟩, fun _ ht₁ _ ht₂ _ hs₁ hs₂ ↦
    mem_timeZoneOf_of_mem_of_between ht₁ ht₂ hs₁ hs₂,
    ⟨price t, fun _ hs ↦ price_eq_of_mem_timeZoneOf hs, ?_, ?_⟩⟩
  · intro z₀ hz₀ hmin prev hprev hprice
    have hz₀_le : z₀ ≤ t := hmin t (mem_timeZoneOf_self price t)
    have hlt : prev < z₀ := Fin.lt_def.mpr (by omega)
    refine not_lt_of_ge (hmin prev fun u hu₁ hu₂ ↦ ?_) hlt
    rw [min_eq_right (hlt.le.trans hz₀_le)] at hu₁
    rw [max_eq_left (hlt.le.trans hz₀_le)] at hu₂
    rcases eq_or_lt_of_le hu₁ with rfl | hpu
    · exact hprice
    · exact hz₀ u (by simpa [min_eq_right hz₀_le] using Fin.le_def.mpr (by omega))
        (by simpa [max_eq_left hz₀_le] using hu₂)
  · intro z₁ hz₁ hmax next hnext hprice
    have hle_z₁ : t ≤ z₁ := hmax t (mem_timeZoneOf_self price t)
    have hlt : z₁ < next := Fin.lt_def.mpr (by omega)
    refine not_lt_of_ge (hmax next fun u hu₁ hu₂ ↦ ?_) hlt
    rw [min_eq_left (hle_z₁.trans hlt.le)] at hu₁
    rw [max_eq_right (hle_z₁.trans hlt.le)] at hu₂
    rcases eq_or_lt_of_le hu₂ with rfl | hun
    · exact hprice
    · exact hz₁ u (by simpa [min_eq_left hle_z₁] using hu₁)
        (by simpa [max_eq_right hle_z₁] using Fin.le_def.mpr (by omega))

/-- Every time zone `Z` containing `t` equals `timeZoneOf price t`. -/
theorem eq_timeZoneOf_of_isTimeZone {price : Fin H → ℝ} {Z : Set (Fin H)}
    (hZ : IsTimeZone price Z) {t : Fin H} (ht : t ∈ Z) : Z = timeZoneOf price t := by
  ext s; constructor
  · intro hs u hu₁ hu₂
    have hm : min t s ∈ Z := by rcases min_choice t s with h | h <;> simp [h, ht, hs]
    have hM : max t s ∈ Z := by rcases max_choice t s with h | h <;> simp [h, ht, hs]
    exact hZ.price_eq_on (hZ.mem_of_le_of_le hm hM hu₁ hu₂) ht
  · intro hs
    rcases isTimeZone_iff_exists_Icc.mp hZ with ⟨z₀, z₁, c, _, hIcc, hc, hprev, hnext⟩
    have ht_eq : price t = c := hc t ht
    rw [hIcc] at ht ⊢; by_contra hs_not
    simp only [Set.mem_Icc, not_and, not_le] at hs_not
    rcases lt_or_ge s z₀ with hlt | hge
    · let prev : Fin H := ⟨(z₀ : ℕ) - 1, by omega⟩
      have hpe : (prev : ℕ) + 1 = (z₀ : ℕ) := by simp [prev]; omega
      have hs_le : s ≤ prev := Fin.le_def.mpr (by simp [prev]; omega)
      have hz₀_le_t : (z₀ : ℕ) ≤ (t : ℕ) := ht.1
      have hp_le : prev ≤ t := Fin.le_def.mpr (by simp [prev]; omega)
      exact hprev prev hpe ((hs prev (by rw [min_eq_right (hs_le.trans hp_le)]; exact hs_le)
        (by rw [max_eq_left (hs_le.trans hp_le)]; exact hp_le)).trans ht_eq)
    · have hgt : z₁ < s := hs_not hge
      let next : Fin H := ⟨(z₁ : ℕ) + 1, by omega⟩
      have ht_le_z₁ : (t : ℕ) ≤ (z₁ : ℕ) := ht.2
      have hle_n : t ≤ next := Fin.le_def.mpr (by simp [next]; omega)
      have hn_le : next ≤ s := Fin.le_def.mpr (by simp [next]; omega)
      exact hnext next rfl ((hs next (by rw [min_eq_left (hle_n.trans hn_le)]; exact hle_n)
        (by rw [max_eq_right (hle_n.trans hn_le)]; exact hn_le)).trans ht_eq)

/-- Two time steps lie in the same time zone if and only if the second belongs to the time zone
of the first. -/
theorem timeZoneOf_eq_iff {price : Fin H → ℝ} {t s : Fin H} :
    timeZoneOf price t = timeZoneOf price s ↔ s ∈ timeZoneOf price t :=
  ⟨fun h ↦ h ▸ mem_timeZoneOf_self price s,
    fun h ↦ eq_timeZoneOf_of_isTimeZone (isTimeZone_timeZoneOf price t) h⟩

/-- Symmetry of time-zone membership. -/
lemma mem_timeZoneOf_comm {price : Fin H → ℝ} {t s : Fin H} :
    s ∈ timeZoneOf price t ↔ t ∈ timeZoneOf price s := by
  rw [← timeZoneOf_eq_iff, ← timeZoneOf_eq_iff, eq_comm]

/-- If `s < t` and `s` lies outside `timeZoneOf price t`, then the left endpoint `z₀` of
`timeZoneOf price t` satisfies `0 < (z₀ : ℕ)` and `price (z₀ - 1) ≠ price t`. -/
theorem exists_prev_price_ne_of_lt_not_mem {price : Fin H → ℝ} {t s : Fin H} (hst : s < t)
    (hs : s ∉ timeZoneOf price t) :
    ∃ (z₀ prev : Fin H), z₀ ≤ t ∧ (prev : ℕ) + 1 = (z₀ : ℕ) ∧
      z₀ ∈ timeZoneOf price t ∧ price prev ≠ price t := by
  rcases isTimeZone_iff_exists_Icc.mp (isTimeZone_timeZoneOf price t) with
    ⟨z₀, z₁, c, hle, hIcc, hc, hprev, _⟩
  have htmem : t ∈ Set.Icc z₀ z₁ := hIcc ▸ mem_timeZoneOf_self price t
  have hsmem : s ∉ Set.Icc z₀ z₁ := hIcc ▸ hs
  have hz₀_gt : s < z₀ := by
    by_contra hle'
    exact hsmem ⟨not_lt.mp hle', hst.le.trans htmem.2⟩
  let prev : Fin H := ⟨(z₀ : ℕ) - 1, by omega⟩
  have hp : (prev : ℕ) + 1 = (z₀ : ℕ) := by simp [prev]; omega
  have hct : c = price t := (hc t (hIcc ▸ mem_timeZoneOf_self price t)).symm
  refine ⟨z₀, prev, htmem.1, hp, hIcc ▸ ⟨le_rfl, hle⟩, ?_⟩
  rw [← hct]
  exact hprev prev hp

/-- If `t < s` and `s` lies outside `timeZoneOf price t`, then the right endpoint `z₁` of
`timeZoneOf price t` satisfies `(z₁ : ℕ) + 1 < H` and `price z₁ ≠ price (z₁ + 1)`. -/
theorem exists_next_price_ne_of_lt_not_mem {price : Fin H → ℝ} {t s : Fin H} (hts : t < s)
    (hs : s ∉ timeZoneOf price t) :
    ∃ (z₁ next : Fin H), t ≤ z₁ ∧ (next : ℕ) = (z₁ : ℕ) + 1 ∧
      z₁ ∈ timeZoneOf price t ∧ price z₁ ≠ price next := by
  rcases isTimeZone_iff_exists_Icc.mp (isTimeZone_timeZoneOf price t) with
    ⟨z₀, z₁, c, hle, hIcc, hc, _, hnext⟩
  have htmem : t ∈ Set.Icc z₀ z₁ := hIcc ▸ mem_timeZoneOf_self price t
  have hsmem : s ∉ Set.Icc z₀ z₁ := hIcc ▸ hs
  have hz₁_lt : z₁ < s := by
    by_contra hle'
    exact hsmem ⟨htmem.1.trans hts.le, not_lt.mp hle'⟩
  let next : Fin H := ⟨(z₁ : ℕ) + 1, by omega⟩
  have hz₁mem : z₁ ∈ timeZoneOf price t := hIcc ▸ ⟨hle, le_rfl⟩
  have hcz₁ : price z₁ = c := hc z₁ (hIcc ▸ ⟨hle, le_rfl⟩)
  refine ⟨z₁, next, htmem.2, rfl, hz₁mem, ?_⟩
  rw [hcz₁]
  exact (hnext next rfl).symm

private lemma storage_congestion_aux {storageCap e p₁ p₂ nuLo nuHi : ℝ}
    (hlink : -nuLo + nuHi + p₁ - p₂ = 0) (hlo : 0 ≤ nuLo) (hhi : 0 ≤ nuHi)
    (hcsLo : e * nuLo = 0) (hcsHi : (storageCap - e) * nuHi = 0) :
    (p₁ > p₂ → e = 0) ∧ (p₁ < p₂ → e = storageCap) := by
  refine ⟨fun hgt ↦ (mul_eq_zero.mp hcsLo).resolve_right (by linarith : 0 < nuLo).ne',
    fun hlt ↦ ?_⟩
  have hzero : storageCap - e = 0 :=
    (mul_eq_zero.mp hcsHi).resolve_right (by linarith : 0 < nuHi).ne'
  linarith

/-- Intertemporal congestion under free storage KKT conditions. -/
theorem IsFreeStorageKKT.energy_eq_of_price_ne {storageCap initEnergy : ℝ} {price : Fin H → ℝ}
    {s : StorageDispatch H} {ψ : StorageDual H}
    (hkkt : IsFreeStorageKKT storageCap initEnergy price s ψ) {t t' : Fin H}
    (htt' : (t' : ℕ) = (t : ℕ) + 1) :
    (price t > price t' → s.energy t = 0) ∧ (price t < price t' → s.energy t = storageCap) := by
  have hlink := hkkt.to_isFreeStorageDualFeasible.timelink htt'
  rw [hkkt.to_isFreeStorageDualFeasible.rho_eq t,
    hkkt.to_isFreeStorageDualFeasible.rho_eq t'] at hlink
  exact storage_congestion_aux hlink (hkkt.to_isFreeStorageDualFeasible.nuLo_nonneg t)
    (hkkt.to_isFreeStorageDualFeasible.nuHi_nonneg t)
    (hkkt.to_isFreeStorageCompSlack.energy_nuLo t)
    (hkkt.to_isFreeStorageCompSlack.storageCap_sub_energy_nuHi t)

/-- Intertemporal congestion under constrained storage KKT conditions. -/
theorem IsConstrainedStorageKKT.energy_eq_of_price_ne {storageCap initEnergy endEnergy : ℝ}
    {price : Fin H → ℝ} {s : StorageDispatch H} {ψ : ConstrainedStorageDual H}
    (hkkt : IsConstrainedStorageKKT storageCap initEnergy endEnergy price s ψ) {t t' : Fin H}
    (htt' : (t' : ℕ) = (t : ℕ) + 1) :
    (price t > price t' → s.energy t = 0) ∧ (price t < price t' → s.energy t = storageCap) := by
  have hlink := hkkt.to_isConstrainedStorageDualFeasible.timelink htt'
  rw [hkkt.to_isConstrainedStorageDualFeasible.rho_eq t,
    hkkt.to_isConstrainedStorageDualFeasible.rho_eq t'] at hlink
  exact storage_congestion_aux hlink (hkkt.to_isConstrainedStorageDualFeasible.nuLo_nonneg t)
    (hkkt.to_isConstrainedStorageDualFeasible.nuHi_nonneg t)
    (hkkt.to_isConstrainedStorageCompSlack.energy_nuLo t)
    (hkkt.to_isConstrainedStorageCompSlack.storageCap_sub_energy_nuHi t)

section MarketCongestion
variable {G L : Type*} [Fintype G] [Fintype L]

/-- Intertemporal congestion under free market KKT conditions. -/
theorem IsFreeKKT.energy_eq_of_price_ne {M : EnergyMarket G L H} {x : MarketDispatch G L H}
    {ζ : FreeMarketDual G L H} (hkkt : IsFreeKKT M x ζ) {t t' : Fin H}
    (htt' : (t' : ℕ) = (t : ℕ) + 1) :
    (ζ.price t > ζ.price t' → x.energy t = 0) ∧
      (ζ.price t < ζ.price t' → x.energy t = M.storageCap) := by
  simpa using hkkt.toFreeStorageKKT.energy_eq_of_price_ne htt'

/-- Under free market KKT conditions, a price change forces `x.energy t` to a storage bound. -/
theorem IsFreeKKT.energy_eq_zero_or_storageCap_of_price_ne {M : EnergyMarket G L H}
    {x : MarketDispatch G L H} {ζ : FreeMarketDual G L H} (hkkt : IsFreeKKT M x ζ)
    {t t' : Fin H} (htt' : (t' : ℕ) = (t : ℕ) + 1) (hne : ζ.price t ≠ ζ.price t') :
    x.energy t = 0 ∨ x.energy t = M.storageCap := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr ((hkkt.energy_eq_of_price_ne htt').2 hlt)
  · exact Or.inl ((hkkt.energy_eq_of_price_ne htt').1 hgt)

/-- Intertemporal congestion under constrained market KKT conditions. -/
theorem IsConstrainedKKT.energy_eq_of_price_ne {M : EnergyMarket G L H} {endEnergy : ℝ}
    {x : MarketDispatch G L H} {ζ : ConstrainedMarketDual G L H}
    (hkkt : IsConstrainedKKT M endEnergy x ζ) {t t' : Fin H} (htt' : (t' : ℕ) = (t : ℕ) + 1) :
    (ζ.price t > ζ.price t' → x.energy t = 0) ∧
      (ζ.price t < ζ.price t' → x.energy t = M.storageCap) := by
  simpa using hkkt.toConstrainedStorageKKT.energy_eq_of_price_ne htt'

/-- Under constrained market KKT conditions, a price change forces `x.energy t` to a bound. -/
theorem IsConstrainedKKT.energy_eq_zero_or_storageCap_of_price_ne {M : EnergyMarket G L H}
    {endEnergy : ℝ} {x : MarketDispatch G L H} {ζ : ConstrainedMarketDual G L H}
    (hkkt : IsConstrainedKKT M endEnergy x ζ) {t t' : Fin H} (htt' : (t' : ℕ) = (t : ℕ) + 1)
    (hne : ζ.price t ≠ ζ.price t') :
    x.energy t = 0 ∨ x.energy t = M.storageCap := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr ((hkkt.energy_eq_of_price_ne htt').2 hlt)
  · exact Or.inl ((hkkt.energy_eq_of_price_ne htt').1 hgt)

end MarketCongestion

end TimeZones

/-! ### Market properties -/

section MarketProperties
variable {G L : Type*} {H : ℕ}

/-- Net profit of generator `g` under production schedule `p` and market prices `price`. -/
def genProfit (M : EnergyMarket G L H) (price : Fin H → ℝ) (p : Fin H → ℝ) (g : G) : ℝ :=
  ∑ t : Fin H, (price t - M.genCost g t) * p t

lemma genProfit_def (M : EnergyMarket G L H) (price : Fin H → ℝ) (p : Fin H → ℝ) (g : G) :
    genProfit M price p g = ∑ t : Fin H, (price t - M.genCost g t) * p t := by rfl

@[simp] lemma genProfit_zero (M : EnergyMarket G L 0) (price : Fin 0 → ℝ) (p : Fin 0 → ℝ)
    (g : G) : genProfit M price p g = 0 := by rw [genProfit_def]; simp

/-- Net surplus of load `l` under consumption schedule `d` and market prices `price`. -/
def loadSurplus (M : EnergyMarket G L H) (price : Fin H → ℝ) (d : Fin H → ℝ) (l : L) : ℝ :=
  ∑ t : Fin H, (M.loadUtil l t - price t) * d t

lemma loadSurplus_def (M : EnergyMarket G L H) (price : Fin H → ℝ) (d : Fin H → ℝ) (l : L) :
    loadSurplus M price d l = ∑ t : Fin H, (M.loadUtil l t - price t) * d t := by rfl

@[simp] lemma loadSurplus_zero (M : EnergyMarket G L 0) (price : Fin 0 → ℝ) (d : Fin 0 → ℝ)
    (l : L) : loadSurplus M price d l = 0 := by rw [loadSurplus_def]; simp

/-- Prices `price` support generator dispatch `x.prod`. -/
def IsGenDispatchSupporting (M : EnergyMarket G L H) (price : Fin H → ℝ)
    (x : MarketDispatch G L H) : Prop :=
  ∀ g, (∀ t, 0 ≤ x.prod g t ∧ x.prod g t ≤ M.genCap g t) ∧
    ∀ p, (∀ t, 0 ≤ p t ∧ p t ≤ M.genCap g t) →
      genProfit M price p g ≤ genProfit M price (x.prod g) g

lemma isGenDispatchSupporting_def (M : EnergyMarket G L H) (price : Fin H → ℝ)
    (x : MarketDispatch G L H) : IsGenDispatchSupporting M price x =
      (∀ g, (∀ t, 0 ≤ x.prod g t ∧ x.prod g t ≤ M.genCap g t) ∧
        ∀ p, (∀ t, 0 ≤ p t ∧ p t ≤ M.genCap g t) →
          genProfit M price p g ≤ genProfit M price (x.prod g) g) := by rfl

/-- Prices `price` support load dispatch `x.demand`. -/
def IsLoadDispatchSupporting (M : EnergyMarket G L H) (price : Fin H → ℝ)
    (x : MarketDispatch G L H) : Prop :=
  ∀ l, (∀ t, 0 ≤ x.demand l t ∧ x.demand l t ≤ M.loadCap l t) ∧
    ∀ d, (∀ t, 0 ≤ d t ∧ d t ≤ M.loadCap l t) →
      loadSurplus M price d l ≤ loadSurplus M price (x.demand l) l

lemma isLoadDispatchSupporting_def (M : EnergyMarket G L H) (price : Fin H → ℝ)
    (x : MarketDispatch G L H) : IsLoadDispatchSupporting M price x =
      (∀ l, (∀ t, 0 ≤ x.demand l t ∧ x.demand l t ≤ M.loadCap l t) ∧
        ∀ d, (∀ t, 0 ≤ d t ∧ d t ≤ M.loadCap l t) →
          loadSurplus M price d l ≤ loadSurplus M price (x.demand l) l) := by rfl

/-- Prices `price` support storage dispatch `x.toStorageDispatch`. -/
def IsStorageDispatchSupporting (M : EnergyMarket G L H) (price : Fin H → ℝ)
    (x : MarketDispatch G L H) : Prop :=
  IsFreeStorageOptimal M.storageCap M.initEnergy price x.toStorageDispatch

lemma isStorageDispatchSupporting_def (M : EnergyMarket G L H) (price : Fin H → ℝ)
    (x : MarketDispatch G L H) : IsStorageDispatchSupporting M price x =
      IsFreeStorageOptimal M.storageCap M.initEnergy price x.toStorageDispatch := by rfl

/-- Prices `price` are dispatch supporting for `x` when no participant desires to deviate. -/
def IsDispatchSupporting (M : EnergyMarket G L H) (price : Fin H → ℝ)
    (x : MarketDispatch G L H) : Prop :=
  IsGenDispatchSupporting M price x ∧
    IsLoadDispatchSupporting M price x ∧ IsStorageDispatchSupporting M price x

lemma isDispatchSupporting_def (M : EnergyMarket G L H) (price : Fin H → ℝ)
    (x : MarketDispatch G L H) : IsDispatchSupporting M price x =
      (IsGenDispatchSupporting M price x ∧ IsLoadDispatchSupporting M price x ∧
        IsStorageDispatchSupporting M price x) := by rfl

/-- Cost recovery holds when every participant attains nonnegative profit/surplus. -/
def HasCostRecovery (M : EnergyMarket G L H) (price : Fin H → ℝ)
    (x : MarketDispatch G L H) : Prop :=
  (∀ g, 0 ≤ genProfit M price (x.prod g) g) ∧
    (∀ l, 0 ≤ loadSurplus M price (x.demand l) l) ∧
    0 ≤ storageProfit price x.toStorageDispatch

lemma hasCostRecovery_def (M : EnergyMarket G L H) (price : Fin H → ℝ)
    (x : MarketDispatch G L H) : HasCostRecovery M price x =
      ((∀ g, 0 ≤ genProfit M price (x.prod g) g) ∧
        (∀ l, 0 ≤ loadSurplus M price (x.demand l) l) ∧
        0 ≤ storageProfit price x.toStorageDispatch) := by rfl

section
variable {M : EnergyMarket G L H} {price : Fin H → ℝ} {x : MarketDispatch G L H}

@[simp, grind =] lemma isGenDispatchSupporting_iff :
    IsGenDispatchSupporting M price x ↔
      ∀ g, (∀ t, 0 ≤ x.prod g t ∧ x.prod g t ≤ M.genCap g t) ∧
        ∀ p, (∀ t, 0 ≤ p t ∧ p t ≤ M.genCap g t) →
          genProfit M price p g ≤ genProfit M price (x.prod g) g := by
  rw [isGenDispatchSupporting_def]

lemma IsGenDispatchSupporting.prod_bounds (h : IsGenDispatchSupporting M price x) (g : G)
    (t : Fin H) : 0 ≤ x.prod g t ∧ x.prod g t ≤ M.genCap g t := by exact (h g).1 t
lemma IsGenDispatchSupporting.le_genProfit (h : IsGenDispatchSupporting M price x) {g : G}
    {p : Fin H → ℝ} (hp : ∀ t, 0 ≤ p t ∧ p t ≤ M.genCap g t) :
    genProfit M price p g ≤ genProfit M price (x.prod g) g := by exact (h g).2 p hp

@[simp, grind =] lemma isLoadDispatchSupporting_iff :
    IsLoadDispatchSupporting M price x ↔
      ∀ l, (∀ t, 0 ≤ x.demand l t ∧ x.demand l t ≤ M.loadCap l t) ∧
        ∀ d, (∀ t, 0 ≤ d t ∧ d t ≤ M.loadCap l t) →
          loadSurplus M price d l ≤ loadSurplus M price (x.demand l) l := by
  rw [isLoadDispatchSupporting_def]

lemma IsLoadDispatchSupporting.demand_bounds (h : IsLoadDispatchSupporting M price x) (l : L)
    (t : Fin H) : 0 ≤ x.demand l t ∧ x.demand l t ≤ M.loadCap l t := by exact (h l).1 t
lemma IsLoadDispatchSupporting.le_loadSurplus (h : IsLoadDispatchSupporting M price x) {l : L}
    {d : Fin H → ℝ} (hd : ∀ t, 0 ≤ d t ∧ d t ≤ M.loadCap l t) :
    loadSurplus M price d l ≤ loadSurplus M price (x.demand l) l := by exact (h l).2 d hd

@[simp, grind =] lemma isStorageDispatchSupporting_iff :
    IsStorageDispatchSupporting M price x ↔
      IsFreeStorageOptimal M.storageCap M.initEnergy price x.toStorageDispatch := by
  rw [isStorageDispatchSupporting_def]

@[simp, grind =] lemma isDispatchSupporting_iff :
    IsDispatchSupporting M price x ↔ IsGenDispatchSupporting M price x ∧
      IsLoadDispatchSupporting M price x ∧ IsStorageDispatchSupporting M price x := by
  rw [isDispatchSupporting_def]

lemma IsDispatchSupporting.to_isGenDispatchSupporting (h : IsDispatchSupporting M price x) :
    IsGenDispatchSupporting M price x := by exact h.1
lemma IsDispatchSupporting.to_isLoadDispatchSupporting (h : IsDispatchSupporting M price x) :
    IsLoadDispatchSupporting M price x := by exact h.2.1
lemma IsDispatchSupporting.to_isStorageDispatchSupporting (h : IsDispatchSupporting M price x) :
    IsStorageDispatchSupporting M price x := by exact h.2.2

@[simp, grind =] lemma hasCostRecovery_iff :
    HasCostRecovery M price x ↔ (∀ g, 0 ≤ genProfit M price (x.prod g) g) ∧
      (∀ l, 0 ≤ loadSurplus M price (x.demand l) l) ∧
      0 ≤ storageProfit price x.toStorageDispatch := by rw [hasCostRecovery_def]

lemma HasCostRecovery.genProfit_nonneg (h : HasCostRecovery M price x) (g : G) :
    0 ≤ genProfit M price (x.prod g) g := by exact h.1 g
lemma HasCostRecovery.loadSurplus_nonneg (h : HasCostRecovery M price x) (l : L) :
    0 ≤ loadSurplus M price (x.demand l) l := by exact h.2.1 l
lemma HasCostRecovery.storageProfit_nonneg (h : HasCostRecovery M price x) :
    0 ≤ storageProfit price x.toStorageDispatch := by exact h.2.2

end

variable [Fintype G] [Fintype L]

/-- Net revenue (surplus) collected by the market operator under hourly prices `price`. -/
def operatorSurplus (price : Fin H → ℝ) (x : MarketDispatch G L H) : ℝ :=
  ∑ t : Fin H, price t * ((∑ l : L, x.demand l t) + x.charge t - ∑ g : G, x.prod g t)

lemma operatorSurplus_def (price : Fin H → ℝ) (x : MarketDispatch G L H) :
    operatorSurplus price x =
      ∑ t : Fin H, price t * ((∑ l : L, x.demand l t) + x.charge t - ∑ g : G, x.prod g t) := by
  rfl

@[simp] lemma operatorSurplus_zero (price : Fin 0 → ℝ) (x : MarketDispatch G L 0) :
    operatorSurplus price x = 0 := by rw [operatorSurplus_def]; simp

/-- The market outcome `(price, x)` is **efficient** if social welfare is maximized and
the prices are dispatch supporting for all participants. -/
def IsMarketEfficient (M : EnergyMarket G L H) (price : Fin H → ℝ)
    (x : MarketDispatch G L H) : Prop :=
  IsFreePrimalOptimal M x ∧ IsDispatchSupporting M price x

lemma isMarketEfficient_def (M : EnergyMarket G L H) (price : Fin H → ℝ)
    (x : MarketDispatch G L H) : IsMarketEfficient M price x =
      (IsFreePrimalOptimal M x ∧ IsDispatchSupporting M price x) := by rfl

/-- Revenue adequacy holds when the market operator incurs no deficit (`0 ≤ operatorSurplus`). -/
def IsRevenueAdequate (price : Fin H → ℝ) (x : MarketDispatch G L H) : Prop :=
  0 ≤ operatorSurplus price x

lemma isRevenueAdequate_def (price : Fin H → ℝ) (x : MarketDispatch G L H) :
    IsRevenueAdequate price x = (0 ≤ operatorSurplus price x) := by rfl

variable {M : EnergyMarket G L H} {price : Fin H → ℝ} {x : MarketDispatch G L H}

@[simp, grind =] lemma isMarketEfficient_iff :
    IsMarketEfficient M price x ↔ IsFreePrimalOptimal M x ∧ IsDispatchSupporting M price x := by
  rw [isMarketEfficient_def]

lemma IsMarketEfficient.to_isFreePrimalOptimal (h : IsMarketEfficient M price x) :
    IsFreePrimalOptimal M x := by exact h.1
lemma IsMarketEfficient.to_isDispatchSupporting (h : IsMarketEfficient M price x) :
    IsDispatchSupporting M price x := by exact h.2

@[simp, grind =] lemma isRevenueAdequate_iff :
    IsRevenueAdequate price x ↔ 0 ≤ operatorSurplus price x := by rw [isRevenueAdequate_def]

/-- Energy balance implies zero market operator surplus under any hourly prices. -/
theorem IsEnergyBalanced.operatorSurplus_eq_zero {x : MarketDispatch G L H}
    (hx : IsEnergyBalanced x) (price : Fin H → ℝ) : operatorSurplus price x = 0 := by
  rw [operatorSurplus_def]; exact Finset.sum_eq_zero fun t _ ↦ by rw [hx.eq t, mul_zero]

/-- Any energy-balanced dispatch is revenue adequate under any hourly prices. -/
theorem IsEnergyBalanced.isRevenueAdequate {x : MarketDispatch G L H}
    (hx : IsEnergyBalanced x) (price : Fin H → ℝ) : IsRevenueAdequate price x := by
  rw [isRevenueAdequate_iff, hx.operatorSurplus_eq_zero price]

end MarketProperties

end Papers.arxiv_2210_05305
