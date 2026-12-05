module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2212_07232.SecondLabels

/-!
# Second Bijection for D-Permutations and Cycle-Closer Gauge Equivalence

This module formalizes Subsection 7.3 (Step 3 bipartite-digraph history reconstruction bijection)
and Lemma 7.7 of Subsection 7.4 of Deb and Sokal (`arXiv:2212.07232v1`) under standard Lean axioms:
* **Step 3 (§7.3)**: explicit bipartite-digraph history reconstruction (`DigraphState`,
  `stepDigraphState`, `ValidDigraphState`, `prefixDigraphState`, `dpermDigraphState`) yielding
  `dpermEquivSecondLabeledAlmostDyck` and `dpermEquivSecondLabeledSchroder`.
* **Step 4 cycle counting (§7.4, Lemma 7.7)**: `cycCount_eq_maxpeak_add_fix`, the prefix-determined
  open-chain endpoint bijection `openChainEquiv` and rank bijection `peakCloserFinEquiv`, Lemma 7.7
  (`isCyclePeakMax_iff_openChainEquiv`, `isCyclePeakMax_iff_peakCloserFinEquiv`), and the
  cycle-closer gauge self-bijection `secondLabeledCycleGaugeEquiv`.
-/

namespace Papers.arxiv_2212_07232

open Combinatorics Equiv

public section

/-! ### Order-rank and step-label congruence helpers -/

private theorem card_filter_lt_orderEmbOfFin {N k : ℕ} (s : Finset (Fin N)) (h : s.card = k)
    (idx : Fin k) : (s.filter (· < s.orderEmbOfFin h idx)).card = idx.val := by
  let x := s.orderEmbOfFin h idx
  change (s.filter (· < x)).card = idx.val
  rw [← Finset.map_orderEmbOfFin_univ s h, Finset.filter_map, Finset.card_map]
  have heq : Finset.univ.filter ((· < x) ∘ ⇑(s.orderEmbOfFin h).toEmbedding) =
      Finset.Iio idx := by
    ext r; simp [x]
  rw [heq, Fin.card_Iio]

private theorem orderEmbOfFin_of_card_eq {N k m : ℕ} (s : Finset (Fin N)) (h : s.card = k)
    {x : Fin N} (hx : x ∈ s) (hm : (s.filter (· < x)).card = m) :
    ∃ hlt : m < k, s.orderEmbOfFin h ⟨m, hlt⟩ = x := by
  subst hm
  rw [← Finset.map_orderEmbOfFin_univ s h, Finset.mem_map] at hx
  rcases hx with ⟨idx, _, rfl⟩
  have hc := card_filter_lt_orderEmbOfFin s h idx
  exact ⟨hc ▸ idx.isLt, congrArg (s.orderEmbOfFin h) (Fin.ext hc)⟩

private theorem mkSecondStepLabel_congr {h : ℤ} {b : Bool} {p₁ p₂ : ℕ × ℕ} (hh : -1 ≤ h)
    {hp₁ : SecondStepBound h b p₁} {hp₂ : SecondStepBound h b p₂} (heq : p₁ = p₂) :
    mkSecondStepLabel h b p₁ hh hp₁ = mkSecondStepLabel h b p₂ hh hp₂ := by
  subst heq; rfl

private theorem eq_of_path_eq_and_val_eq {n : ℕ}
    {p₁ p₂ : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n} (h1 : p₁.1 = p₂.1)
    (h2 : ∀ i : Fin (2 * n), secondStepLabelVal (p₁.2 i) = secondStepLabelVal (p₂.2 i)) :
    p₁ = p₂ := by
  rcases p₁ with ⟨ω, l₁⟩; rcases p₂ with ⟨ω', l₂⟩; cases h1
  refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
  have hge := ω.2.1 i.castSucc
  have hs := almostDyckHeight_castSucc_succ ω.1 i
  have hf : ω.1 i = false → 0 ≤ almostDyckHeight ω.1 i.castSucc := fun h ↦ by
    have := ω.2.1 i.succ; rw [h] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
  exact (mkSecondStepLabel_secondStepLabelVal hge hf (l₁ i)).symm.trans
    ((mkSecondStepLabel_congr hge (h2 i)).trans
      (mkSecondStepLabel_secondStepLabelVal hge hf (l₂ i)))

/-! ### Section 7.3 Step 3: Bipartite-digraph history reconstruction bijection -/

/-- Partial bipartite-digraph state at stage `m` (`0 ≤ m ≤ 2n`), tracking unconnected top/bottom
vertices and partial forward/backward arrows. -/
structure DigraphState (n : ℕ) where
  /-- Unconnected top-row vertices in `Γ_m`. -/
  topFree : Finset (Fin (2 * n))
  /-- Unconnected bottom-row vertices in `Γ_m`. -/
  botFree : Finset (Fin (2 * n))
  /-- Partial forward map `u ↦ σ(u)` on connected top vertices `< m`. -/
  arr : Fin (2 * n) → Option (Fin (2 * n))
  /-- Partial inverse map `v ↦ σ⁻¹(v)` on connected bottom vertices `< m`. -/
  invArr : Fin (2 * n) → Option (Fin (2 * n))

/-- Empty bipartite-digraph state at stage `0`. -/
def initDigraphState (n : ℕ) : DigraphState n := ⟨∅, ∅, fun _ ↦ none, fun _ ↦ none⟩

private def insertBoth {n : ℕ} (st : DigraphState n) (i : Fin (2 * n)) : DigraphState n :=
  ⟨insert i st.topFree, insert i st.botFree, st.arr, st.invArr⟩

private def connectArrow {n : ℕ} (st : DigraphState n) (u v : Fin (2 * n)) : DigraphState n :=
  ⟨st.topFree.erase u, st.botFree.erase v,
    Function.update st.arr u (some v), Function.update st.invArr v (some u)⟩

/-- One-step transition of the bipartite-digraph reconstruction at step `i` with `(b, ξ₁, ξ₂)`. -/
def stepDigraphState {n : ℕ} (st : DigraphState n) (i : Fin (2 * n)) (b : Bool)
    (ξ₁ ξ₂ : ℕ) : DigraphState n :=
  let st₀ := insertBoth st i
  if b then
    if IsEvenPos i then
      if h : ξ₂ < st₀.botFree.card then connectArrow st₀ i (st₀.botFree.orderEmbOfFin rfl ⟨ξ₂, h⟩)
      else st₀
    else st₀
  else
    if IsEvenPos i then
      if h : ξ₁ < st.topFree.card ∧ ξ₂ < st.botFree.card then
        connectArrow (connectArrow st₀ (st.topFree.orderEmbOfFin rfl ⟨ξ₁, h.1⟩) i)
          i (st.botFree.orderEmbOfFin rfl ⟨ξ₂, h.2⟩)
      else st₀
    else
      if h : ξ₁ < st₀.topFree.card then connectArrow st₀ (st₀.topFree.orderEmbOfFin rfl ⟨ξ₁, h⟩) i
      else st₀

private structure BaseValidState (n m : ℕ) (st : DigraphState n) : Prop where
  top_lt : ∀ u ∈ st.topFree, u.val < m
  bot_lt : ∀ v ∈ st.botFree, v.val < m
  card_eq : st.topFree.card = st.botFree.card
  arr_dom : ∀ u, (st.arr u).isSome ↔ u.val < m ∧ u ∉ st.topFree
  inv_dom : ∀ v, (st.invArr v).isSome ↔ v.val < m ∧ v ∉ st.botFree
  arr_iff_inv : ∀ u v, st.arr u = some v ↔ st.invArr v = some u
  dperm_prop : ∀ u v, st.arr u = some v → (IsOddPos u → u ≤ v) ∧ (IsEvenPos u → v ≤ u)

/-- Full structural invariant of `DigraphState n` after `m` steps (`0 ≤ m ≤ 2n`). -/
structure ValidDigraphState (n m : ℕ) (st : DigraphState n) : Prop where
  /-- Every free top vertex lies strictly below `m`. -/
  top_lt : ∀ u ∈ st.topFree, u.val < m
  /-- Every free bottom vertex lies strictly below `m`. -/
  bot_lt : ∀ v ∈ st.botFree, v.val < m
  /-- Equal numbers of free top and free bottom vertices. -/
  card_eq : st.topFree.card = st.botFree.card
  /-- Domain of connected forward arrows. -/
  arr_dom : ∀ u, (st.arr u).isSome ↔ u.val < m ∧ u ∉ st.topFree
  /-- Domain of connected backward arrows. -/
  inv_dom : ∀ v, (st.invArr v).isSome ↔ v.val < m ∧ v ∉ st.botFree
  /-- Partial bijection duality between `arr` and `invArr`. -/
  arr_iff_inv : ∀ u v, st.arr u = some v ↔ st.invArr v = some u
  /-- D-permutation inequalities on every connected arrow. -/
  dperm_prop : ∀ u v, st.arr u = some v → (IsOddPos u → u ≤ v) ∧ (IsEvenPos u → v ≤ u)
  /-- Every free top vertex is 1-based odd. -/
  top_odd : ∀ u ∈ st.topFree, IsOddPos u

private theorem ValidDigraphState.toBase {n m : ℕ} {st : DigraphState n}
    (h : ValidDigraphState n m st) : BaseValidState n m st :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩

private theorem ValidDigraphState.ofBase {n m : ℕ} {st : DigraphState n}
    (h : BaseValidState n m st) (ho : ∀ u ∈ st.topFree, IsOddPos u) : ValidDigraphState n m st :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, ho⟩

private theorem validDigraphState_init (n : ℕ) : ValidDigraphState n 0 (initDigraphState n) :=
  ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _), rfl,
    fun _ ↦ by simp [initDigraphState], fun _ ↦ by simp [initDigraphState],
    fun _ _ ↦ by simp [initDigraphState], fun _ _ h ↦ absurd h (by simp [initDigraphState]),
    fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

private theorem insertBoth_baseValid {n : ℕ} {st : DigraphState n} {i : Fin (2 * n)}
    (hst : BaseValidState n i.val st) :
    BaseValidState n (i.val + 1) (insertBoth st i) ∧
      (insertBoth st i).topFree.card = st.topFree.card + 1 ∧
      (insertBoth st i).botFree.card = st.botFree.card + 1 := by
  have hni_t : i ∉ st.topFree := fun h ↦ Nat.lt_irrefl _ (hst.top_lt i h)
  have hni_b : i ∉ st.botFree := fun h ↦ Nat.lt_irrefl _ (hst.bot_lt i h)
  refine ⟨{
    top_lt := fun u hu ↦ (Finset.mem_insert.mp hu).elim (by omega) fun h ↦ by
      have := hst.top_lt u h; omega
    bot_lt := fun v hv ↦ (Finset.mem_insert.mp hv).elim (by omega) fun h ↦ by
      have := hst.bot_lt v h; omega
    card_eq := by simp [insertBoth, Finset.card_insert_of_notMem, hni_t, hni_b, hst.card_eq]
    arr_dom := fun u ↦ by
      simp only [insertBoth, Finset.mem_insert, not_or, hst.arr_dom]
      exact ⟨fun ⟨hlt, hnt⟩ ↦ ⟨by omega, Fin.ne_of_lt hlt, hnt⟩,
        fun ⟨hlt, hne, hnt⟩ ↦ ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Fin.val_ne_of_ne hne), hnt⟩⟩
    inv_dom := fun v ↦ by
      simp only [insertBoth, Finset.mem_insert, not_or, hst.inv_dom]
      exact ⟨fun ⟨hlt, hnb⟩ ↦ ⟨by omega, Fin.ne_of_lt hlt, hnb⟩,
        fun ⟨hlt, hne, hnb⟩ ↦ ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Fin.val_ne_of_ne hne), hnb⟩⟩
    arr_iff_inv := hst.arr_iff_inv, dperm_prop := hst.dperm_prop },
    Finset.card_insert_of_notMem hni_t, Finset.card_insert_of_notMem hni_b⟩

private theorem connectArrow_baseValid {n m : ℕ} {st : DigraphState n} {u v : Fin (2 * n)}
    (hst : BaseValidState n m st) (hu : u ∈ st.topFree) (hv : v ∈ st.botFree)
    (hd : (IsOddPos u → u ≤ v) ∧ (IsEvenPos u → v ≤ u)) :
    BaseValidState n m (connectArrow st u v) ∧
      (connectArrow st u v).topFree.card + 1 = st.topFree.card ∧
      (∀ x y, st.arr x = some y → (connectArrow st u v).arr x = some y) ∧
      (∀ x y, st.invArr y = some x → (connectArrow st u v).invArr y = some x) := by
  have hu_none : st.arr u = none := Option.not_isSome_iff_eq_none.mp fun hs ↦
    ((hst.arr_dom u).mp hs).2 hu
  have hv_none : st.invArr v = none := Option.not_isSome_iff_eq_none.mp fun hs ↦
    ((hst.inv_dom v).mp hs).2 hv
  refine ⟨{
    top_lt := fun x hx ↦ hst.top_lt x (Finset.mem_of_mem_erase hx)
    bot_lt := fun y hy ↦ hst.bot_lt y (Finset.mem_of_mem_erase hy)
    card_eq := by
      have := hst.card_eq
      have := Finset.card_erase_add_one hu; have := Finset.card_erase_add_one hv
      simp only [connectArrow]; omega
    arr_dom := fun x ↦ by
      simp only [connectArrow, Finset.mem_erase, not_and_or, not_ne_iff]
      by_cases hxu : x = u
      · subst hxu; simp [hst.top_lt _ hu]
      · simp [hxu, hst.arr_dom]
    inv_dom := fun y ↦ by
      simp only [connectArrow, Finset.mem_erase, not_and_or, not_ne_iff]
      by_cases hyv : y = v
      · subst hyv; simp [hst.bot_lt _ hv]
      · simp [hyv, hst.inv_dom]
    arr_iff_inv := fun x y ↦ by
      simp only [connectArrow]
      by_cases hxu : x = u <;> by_cases hyv : y = v
      · subst hxu hyv; simp
      · subst hxu; simp only [Function.update_self, Option.some.injEq, Function.update_of_ne hyv,
          ← hst.arr_iff_inv, hu_none, reduceCtorEq, iff_false]; exact Ne.symm hyv
      · subst hyv; simp only [Function.update_of_ne hxu, Function.update_self, Option.some.injEq,
          hst.arr_iff_inv, hv_none, reduceCtorEq, false_iff]; exact Ne.symm hxu
      · simp [Function.update_of_ne hxu, Function.update_of_ne hyv, hst.arr_iff_inv]
    dperm_prop := fun x y hxy ↦ by
      simp only [connectArrow] at hxy
      by_cases hxu : x = u
      · subst hxu; simp only [Function.update_self, Option.some.injEq] at hxy; subst hxy; exact hd
      · rw [Function.update_of_ne hxu] at hxy; exact hst.dperm_prop x y hxy },
    Finset.card_erase_add_one hu,
    fun x y hxy ↦ by
      have hxu : x ≠ u := fun h ↦ by subst h; simp [hu_none] at hxy
      simp [connectArrow, Function.update_of_ne hxu, hxy],
    fun x y hxy ↦ by
      have hyv : y ≠ v := fun h ↦ by subst h; simp [hv_none] at hxy
      simp [connectArrow, Function.update_of_ne hyv, hxy]⟩

private theorem stepDigraphState_valid {n : ℕ} {st : DigraphState n} {i : Fin (2 * n)}
    {b : Bool} {ξ₁ ξ₂ : ℕ} (hst : ValidDigraphState n i.val st)
    (hheight : ∀ h : ℤ,
      h = (if Even i.val then 2 * (st.topFree.card : ℤ) else 2 * (st.topFree.card : ℤ) - 1) →
      -1 ≤ h ∧ (b = false → 0 ≤ h) ∧ SecondStepBound h b (ξ₁, ξ₂)) :
    let st' := stepDigraphState st i b ξ₁ ξ₂
    ValidDigraphState n (i.val + 1) st' ∧
      (if Even (i.val + 1) then 2 * (st'.topFree.card : ℤ) else 2 * (st'.topFree.card : ℤ) - 1) =
        (if Even i.val then 2 * (st.topFree.card : ℤ) else 2 * (st.topFree.card : ℤ) - 1) +
          (if b then 1 else -1) ∧
      (∀ x y, st.arr x = some y → st'.arr x = some y) ∧
      (∀ x y, st.invArr y = some x → st'.invArr y = some x) := by
  obtain ⟨hh, hfall, hsb⟩ := hheight _ rfl
  obtain ⟨hb0, hct0, hcb0⟩ := insertBoth_baseValid hst.toBase
  have hpar_i : Even i.val ↔ IsOddPos i := (isOddPos_iff i).symm
  have hpar_s : Even (i.val + 1) ↔ IsEvenPos i := by
    rw [Nat.even_add_one, hpar_i, not_isOddPos_iff_isEvenPos]
  cases b
  · have h0 := hfall rfl
    simp only [secondStepBound_iff, Bool.false_eq_true, ↓reduceIte, ceilHalf_def] at hsb
    by_cases he : IsEvenPos i
    · have hno : ¬ IsOddPos i := (not_isOddPos_iff_isEvenPos i).mpr he
      simp only [hpar_i, hno, ↓reduceIte] at h0 hsb
      have hξ1 : ξ₁ < st.topFree.card := by omega
      have hξ2 : ξ₂ < st.botFree.card := by rw [← hst.card_eq]; omega
      let r := st.topFree.orderEmbOfFin rfl ⟨ξ₁, hξ1⟩
      let j := st.botFree.orderEmbOfFin rfl ⟨ξ₂, hξ2⟩
      have hr_mem : r ∈ st.topFree := Finset.orderEmbOfFin_mem _ _ _
      have hj_mem : j ∈ st.botFree := Finset.orderEmbOfFin_mem _ _ _
      obtain ⟨hb1, hc1, harr1, hinv1⟩ := connectArrow_baseValid hb0
        (Finset.mem_insert_of_mem hr_mem) (Finset.mem_insert_self i _)
        ⟨fun _ ↦ le_of_lt (Fin.lt_def.mpr (hst.top_lt r hr_mem)),
          fun hre ↦ absurd (hst.top_odd r hr_mem) ((not_isOddPos_iff_isEvenPos r).mpr hre)⟩
      have hi1 : i ∈ (connectArrow (insertBoth st i) r i).topFree :=
        Finset.mem_erase.mpr ⟨ne_of_gt (Fin.lt_def.mpr (hst.top_lt r hr_mem)),
          Finset.mem_insert_self i _⟩
      have hj1 : j ∈ (connectArrow (insertBoth st i) r i).botFree :=
        Finset.mem_erase.mpr ⟨ne_of_lt (Fin.lt_def.mpr (hst.bot_lt j hj_mem)),
          Finset.mem_insert_of_mem hj_mem⟩
      obtain ⟨hb2, hc2, harr2, hinv2⟩ := connectArrow_baseValid hb1 hi1 hj1
        ⟨fun hio ↦ absurd hio hno, fun _ ↦ le_of_lt (Fin.lt_def.mpr (hst.bot_lt j hj_mem))⟩
      have hstep : stepDigraphState st i false ξ₁ ξ₂ =
          connectArrow (connectArrow (insertBoth st i) r i) i j := by
        simp only [stepDigraphState, Bool.false_eq_true, he, hξ1, hξ2, and_self, ↓reduceIte,
          ↓reduceDIte, r, j]
      rw [hstep]
      refine ⟨.ofBase hb2 fun u hu ↦ ?_, ?_, fun x y h ↦ harr2 x y (harr1 x y h),
        fun x y h ↦ hinv2 x y (hinv1 x y h)⟩
      · have hu1 := Finset.mem_erase.mp hu
        exact hst.top_odd u
          ((Finset.mem_insert.mp (Finset.mem_erase.mp hu1.2).2).resolve_left hu1.1)
      · simp only [hpar_s, hpar_i, he, hno, ↓reduceIte, Bool.false_eq_true]; omega
    · have ho : IsOddPos i := (not_isEvenPos_iff_isOddPos i).mp he
      simp only [hpar_i, ho, ↓reduceIte] at hsb
      have hξ1 : ξ₁ < (insertBoth st i).topFree.card := by omega
      let r := (insertBoth st i).topFree.orderEmbOfFin rfl ⟨ξ₁, hξ1⟩
      have hr0 : r ∈ (insertBoth st i).topFree := Finset.orderEmbOfFin_mem _ _ _
      have hr_odd : IsOddPos r :=
        (Finset.mem_insert.mp hr0).elim (fun h ↦ h.symm ▸ ho) (hst.top_odd r)
      obtain ⟨hb1, hc1, harr1, hinv1⟩ := connectArrow_baseValid hb0 hr0
        (Finset.mem_insert_self i _)
        ⟨fun _ ↦ Fin.le_def.mpr (Nat.lt_succ_iff.mp (hb0.top_lt r hr0)),
          fun hre ↦ absurd hr_odd ((not_isOddPos_iff_isEvenPos r).mpr hre)⟩
      have hstep : stepDigraphState st i false ξ₁ ξ₂ = connectArrow (insertBoth st i) r i := by
        simp only [stepDigraphState, Bool.false_eq_true, he, hξ1, ↓reduceIte, ↓reduceDIte, r]
      rw [hstep]
      refine ⟨.ofBase hb1 fun u hu ↦ (Finset.mem_insert.mp (Finset.mem_of_mem_erase hu)).elim
        (fun h ↦ h.symm ▸ ho) (hst.top_odd u), ?_, harr1, hinv1⟩
      simp only [hpar_s, hpar_i, he, ho, ↓reduceIte, Bool.false_eq_true]; omega
  · simp only [secondStepBound_iff, ↓reduceIte, ceilHalf_def] at hsb
    by_cases he : IsEvenPos i
    · have hno : ¬ IsOddPos i := (not_isOddPos_iff_isEvenPos i).mpr he
      simp only [hpar_i, hno, ↓reduceIte] at hh hsb
      have hξ2 : ξ₂ < (insertBoth st i).botFree.card := by rw [hcb0, ← hst.card_eq]; omega
      let j := (insertBoth st i).botFree.orderEmbOfFin rfl ⟨ξ₂, hξ2⟩
      have hj0 : j ∈ (insertBoth st i).botFree := Finset.orderEmbOfFin_mem _ _ _
      obtain ⟨hb1, hc1, harr1, hinv1⟩ := connectArrow_baseValid hb0 (Finset.mem_insert_self i _) hj0
        ⟨fun hio ↦ absurd hio hno, fun _ ↦ Fin.le_def.mpr (Nat.lt_succ_iff.mp (hb0.bot_lt j hj0))⟩
      have hstep : stepDigraphState st i true ξ₁ ξ₂ = connectArrow (insertBoth st i) i j := by
        simp only [stepDigraphState, he, hξ2, ↓reduceIte, ↓reduceDIte, j]
      rw [hstep]
      refine ⟨.ofBase hb1 fun u hu ↦ hst.top_odd u
        ((Finset.mem_insert.mp (Finset.mem_erase.mp hu).2).resolve_left (Finset.mem_erase.mp hu).1),
        ?_, harr1, hinv1⟩
      simp only [hpar_s, hpar_i, he, hno, ↓reduceIte]; omega
    · have ho : IsOddPos i := (not_isEvenPos_iff_isOddPos i).mp he
      have hstep : stepDigraphState st i true ξ₁ ξ₂ = insertBoth st i := by
        simp only [stepDigraphState, he, ↓reduceIte]
      rw [hstep]
      refine ⟨.ofBase hb0 fun u hu ↦ (Finset.mem_insert.mp hu).elim (fun h ↦ h.symm ▸ ho)
        (hst.top_odd u), ?_, fun _ _ h ↦ h, fun _ _ h ↦ h⟩
      simp only [hpar_s, hpar_i, he, ho, ↓reduceIte]; omega

/-- Reconstructed bipartite-digraph state after `k` steps of `p`. -/
def prefixDigraphState {n : ℕ}
    (p : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) :
    Fin (2 * n + 1) → DigraphState n :=
  Fin.induction (initDigraphState n) fun i st ↦
    stepDigraphState st i (p.1.1 i) (secondStepLabelVal (p.2 i)).1 (secondStepLabelVal (p.2 i)).2

theorem prefixDigraphState_valid {n : ℕ}
    (p : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) (k : Fin (2 * n + 1)) :
    let st := prefixDigraphState p k
    ValidDigraphState n k.val st ∧
      almostDyckHeight p.1.1 k =
        (if Even k.val then 2 * (st.topFree.card : ℤ) else 2 * (st.topFree.card : ℤ) - 1) := by
  induction k using Fin.induction with
  | zero => exact ⟨validDigraphState_init n, by simp [prefixDigraphState, initDigraphState]⟩
  | succ i ih =>
    obtain ⟨hv, hh⟩ := ih
    have hge1 := p.1.2.1 i.castSucc; have hge2 := p.1.2.1 i.succ
    have hs := almostDyckHeight_castSucc_succ p.1.1 i
    have hfall : p.1.1 i = false → 0 ≤ almostDyckHeight p.1.1 i.castSucc := fun hf ↦ by
      rw [hf] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
    have hh' : almostDyckHeight p.1.1 i.castSucc =
        if Even i.val then 2 * ((prefixDigraphState p i.castSucc).topFree.card : ℤ)
        else 2 * ((prefixDigraphState p i.castSucc).topFree.card : ℤ) - 1 := by
      simpa [Fin.val_castSucc] using hh
    have hstep := stepDigraphState_valid hv fun h heq ↦ by
      rw [← hh'] at heq; subst heq
      exact ⟨hge1, hfall, secondStepLabelVal_bound hge1 hfall (p.2 i)⟩
    refine ⟨hstep.1, ?_⟩
    rw [hs, hh', Fin.val_succ]; exact hstep.2.1.symm

private theorem prefixDigraphState_mono {n : ℕ}
    (p : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) {k₁ k₂ : Fin (2 * n + 1)}
    (hle : k₁ ≤ k₂) :
    (∀ x y, (prefixDigraphState p k₁).arr x = some y → (prefixDigraphState p k₂).arr x = some y) ∧
      (∀ x y, (prefixDigraphState p k₁).invArr y = some x →
        (prefixDigraphState p k₂).invArr y = some x) := by
  induction k₂ using Fin.induction with
  | zero =>
    have hk : k₁ = 0 := Fin.ext (by have := Fin.le_def.mp hle; simp at this; omega)
    subst hk; exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  | succ i ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
    · obtain ⟨ha, hi⟩ := ih (Fin.le_def.mpr (by
        simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hlt ⊢; omega))
      obtain ⟨hv, hh⟩ := prefixDigraphState_valid p i.castSucc
      have hge1 := p.1.2.1 i.castSucc; have hge2 := p.1.2.1 i.succ
      have hs := almostDyckHeight_castSucc_succ p.1.1 i
      have hfall : p.1.1 i = false → 0 ≤ almostDyckHeight p.1.1 i.castSucc := fun hf ↦ by
        rw [hf] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
      have hh' : almostDyckHeight p.1.1 i.castSucc =
          if Even i.val then 2 * ((prefixDigraphState p i.castSucc).topFree.card : ℤ)
          else 2 * ((prefixDigraphState p i.castSucc).topFree.card : ℤ) - 1 := by
        simpa [Fin.val_castSucc] using hh
      have hstep := stepDigraphState_valid hv fun h heq ↦ by
        rw [← hh'] at heq; subst heq
        exact ⟨hge1, hfall, secondStepLabelVal_bound hge1 hfall (p.2 i)⟩
      exact ⟨fun x y h ↦ hstep.2.2.1 x y (ha x y h), fun x y h ↦ hstep.2.2.2 x y (hi x y h)⟩

/-- Prefix invariance: `prefixDigraphState p k` depends only on `(p.1.1 j, p.2 j)` for `j < k`. -/
theorem prefixDigraphState_congr {n : ℕ}
    {p₁ p₂ : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n} {k : Fin (2 * n + 1)}
    (h : ∀ j : Fin (2 * n), j.castSucc < k →
      p₁.1.1 j = p₂.1.1 j ∧ secondStepLabelVal (p₁.2 j) = secondStepLabelVal (p₂.2 j)) :
    prefixDigraphState p₁ k = prefixDigraphState p₂ k := by
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have hi := h i Fin.castSucc_lt_succ
    have hprev := ih fun j hj ↦ h j (lt_trans hj Fin.castSucc_lt_succ)
    let v₁ := secondStepLabelVal (p₁.2 i)
    let v₂ := secondStepLabelVal (p₂.2 i)
    have hv : v₁ = v₂ := hi.2
    change stepDigraphState (prefixDigraphState p₁ i.castSucc) i (p₁.1.1 i) v₁.1 v₁.2 =
      stepDigraphState (prefixDigraphState p₂ i.castSucc) i (p₂.1.1 i) v₂.1 v₂.2
    rw [hprev, hi.1, hv]

private def dpermOfFinalState {n : ℕ} {st : DigraphState n}
    (hv : ValidDigraphState n (2 * n) st) (hc0 : st.topFree.card = 0) : DPerm n :=
  have ht0 : st.topFree = ∅ := Finset.card_eq_zero.mp hc0
  have hb0 : st.botFree = ∅ := Finset.card_eq_zero.mp (hv.card_eq.symm.trans hc0)
  have hdom : ∀ u : Fin (2 * n), (st.arr u).isSome := fun u ↦
    (hv.arr_dom u).mpr ⟨u.isLt, by simp [ht0]⟩
  have hidom : ∀ v : Fin (2 * n), (st.invArr v).isSome := fun v ↦
    (hv.inv_dom v).mpr ⟨v.isLt, by simp [hb0]⟩
  ⟨{ toFun := fun u ↦ (st.arr u).get (hdom u)
     invFun := fun v ↦ (st.invArr v).get (hidom v)
     left_inv := fun u ↦ Option.some_inj.mp
       ((Option.some_get _).trans ((hv.arr_iff_inv _ _).mp (Option.some_get (hdom u)).symm))
     right_inv := fun v ↦ Option.some_inj.mp
       ((Option.some_get _).trans ((hv.arr_iff_inv _ _).mpr (Option.some_get (hidom v)).symm)) },
   (isDPerm_def _).mpr fun u ↦ hv.dperm_prop u _ (Option.some_get (hdom u)).symm⟩

private theorem dpermOfFinalState_arr {n : ℕ} {st : DigraphState n}
    (hv : ValidDigraphState n (2 * n) st) (hc0 : st.topFree.card = 0) {u v : Fin (2 * n)} :
    (st.arr u = some v → (dpermOfFinalState hv hc0).1 u = v) ∧
      (st.invArr v = some u → (dpermOfFinalState hv hc0).1.symm v = u) :=
  ⟨fun h ↦ Option.some_inj.mp ((Option.some_get _).trans h),
    fun h ↦ Option.some_inj.mp ((Option.some_get _).trans h)⟩

private def reconstructDPerm {n : ℕ}
    (p : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) : DPerm n :=
  dpermOfFinalState (prefixDigraphState_valid p (Fin.last (2 * n))).1 (by
    have hh := (prefixDigraphState_valid p (Fin.last (2 * n))).2
    have hev : Even (Fin.last (2 * n)).val := ⟨n, by simp; ring⟩
    rw [p.1.2.2] at hh; simp only [hev, ↓reduceIte] at hh; omega)

private theorem reconstructDPerm_arr {n : ℕ}
    (p : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) {k : Fin (2 * n + 1)}
    {u v : Fin (2 * n)} :
    ((prefixDigraphState p k).arr u = some v → (reconstructDPerm p).1 u = v) ∧
      ((prefixDigraphState p k).invArr v = some u → (reconstructDPerm p).1.symm v = u) := by
  obtain ⟨ha, hi⟩ := prefixDigraphState_mono p (Fin.le_last k)
  exact ⟨fun h ↦ (dpermOfFinalState_arr _ _).1 (ha u v h),
    fun h ↦ (dpermOfFinalState_arr _ _).2 (hi u v h)⟩

/-- Canonical bipartite-digraph state of `σ : DPerm n` after `k` steps. -/
def dpermDigraphState {n : ℕ} (σ : DPerm n) (k : Fin (2 * n + 1)) : DigraphState n where
  topFree := freeTopSet σ.1 k
  botFree := freeBotSet σ.1 k
  arr u := if u.castSucc < k ∧ (σ.1 u).castSucc < k then some (σ.1 u) else none
  invArr v := if v.castSucc < k ∧ (σ.1.symm v).castSucc < k then some (σ.1.symm v) else none

private theorem eq_dpermDigraphState_of_arr {n : ℕ} (σ : DPerm n) (k : Fin (2 * n + 1))
    (st : DigraphState n) (hv : ValidDigraphState n k.val st)
    (hcard : st.topFree.card = freeTopCount σ.1 k)
    (harr : ∀ u v, st.arr u = some v → v = σ.1 u) : st = dpermDigraphState σ k := by
  have htop : st.topFree = freeTopSet σ.1 k := (Finset.eq_of_subset_of_card_le (fun u hu ↦ by
    rw [freeTopSet_def, Finset.mem_filter] at hu
    by_contra hnt
    obtain ⟨v, hv_eq⟩ := Option.isSome_iff_exists.mp
      ((hv.arr_dom u).mpr ⟨Fin.lt_def.mp hu.2.1, hnt⟩)
    have hlt_v := ((hv.inv_dom v).mp (Option.isSome_iff_exists.mpr
      ⟨u, (hv.arr_iff_inv u v).mp hv_eq⟩)).1
    exact not_lt_of_ge hu.2.2 (Fin.lt_def.mpr (harr u v hv_eq ▸ hlt_v)))
    (by rw [hcard, freeTopCount_def, freeTopSet_def])).symm
  have hbot : st.botFree = freeBotSet σ.1 k := (Finset.eq_of_subset_of_card_le (fun v hvb ↦ by
    rw [freeBotSet_def, Finset.mem_filter] at hvb
    by_contra hnb
    obtain ⟨u, hu_eq⟩ := Option.isSome_iff_exists.mp
      ((hv.inv_dom v).mpr ⟨Fin.lt_def.mp hvb.2.1, hnb⟩)
    have ha : st.arr u = some v := (hv.arr_iff_inv u v).mpr hu_eq
    have hlt_u := ((hv.arr_dom u).mp (Option.isSome_iff_exists.mpr ⟨v, ha⟩)).1
    have hsymm : σ.1.symm v = u := σ.1.symm_apply_eq.mpr (harr u v ha)
    exact not_lt_of_ge hvb.2.2 (Fin.lt_def.mpr (hsymm ▸ hlt_u)))
    (by rw [← hv.card_eq, hcard, freeTopCount_eq_freeBotCount, freeBotCount_def,
      freeBotSet_def])).symm
  rcases st with ⟨topFree, botFree, arr, invArr⟩
  simp only [dpermDigraphState, DigraphState.mk.injEq] at htop hbot hv harr ⊢
  refine ⟨htop, hbot, funext fun u ↦ ?_, funext fun v ↦ ?_⟩
  · have hdom : (arr u).isSome ↔ u.castSucc < k ∧ (σ.1 u).castSucc < k := by
      rw [hv.arr_dom u, htop, freeTopSet_def, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, not_and, not_le, Fin.lt_def, Fin.val_castSucc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩
    split_ifs with hc
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hdom.mpr hc)
      exact hw.trans (congrArg some (harr u w hw))
    · exact Option.not_isSome_iff_eq_none.mp (mt hdom.mp hc)
  · have hidom : (invArr v).isSome ↔ v.castSucc < k ∧ (σ.1.symm v).castSucc < k := by
      rw [hv.inv_dom v, hbot, freeBotSet_def, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, not_and, not_le, Fin.lt_def, Fin.val_castSucc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩
    split_ifs with hc
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hidom.mpr hc)
      have ha := (hv.arr_iff_inv u v).mpr hu
      exact hu.trans (congrArg some (σ.1.symm_apply_eq.mpr (harr u v ha)).symm)
    · exact Option.not_isSome_iff_eq_none.mp (mt hidom.mp hc)

private theorem insert_freeTopSet_eq {N : ℕ} (σ : Perm (Fin N)) (i : Fin N) (hni : i ≤ σ i) :
    insert i (freeTopSet σ i.castSucc) = Finset.univ.filter fun u : Fin N ↦ u ≤ i ∧ i ≤ σ u := by
  ext u; simp only [Finset.mem_insert, freeTopSet_def, Finset.mem_filter, Finset.mem_univ,
    true_and, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_le_castSucc_iff]
  exact ⟨fun h ↦ h.elim (fun hu ↦ ⟨hu ▸ le_rfl, hu ▸ hni⟩) fun ⟨hlt, hge⟩ ↦ ⟨le_of_lt hlt, hge⟩,
    fun ⟨hle, hge⟩ ↦ (lt_or_eq_of_le hle).elim (fun hlt ↦ Or.inr ⟨hlt, hge⟩) Or.inl⟩

private theorem connectArrow_arr_imp {n : ℕ} {st : DigraphState n} {u₀ v₀ : Fin (2 * n)}
    {f : Fin (2 * n) → Fin (2 * n)} (h0 : v₀ = f u₀) (hst : ∀ u v, st.arr u = some v → v = f u) :
    ∀ u v, (connectArrow st u₀ v₀).arr u = some v → v = f u := fun u v h ↦ by
  simp only [connectArrow] at h
  by_cases hxu : u = u₀
  · subst hxu; simp only [Function.update_self, Option.some.injEq] at h; exact h.symm.trans h0
  · rw [Function.update_of_ne hxu] at h; exact hst u v h

theorem prefixDigraphState_dperm {n : ℕ} (σ : DPerm n) (k : Fin (2 * n + 1)) :
    prefixDigraphState (dpermToSecondLabeled σ) k = dpermDigraphState σ k := by
  induction k using Fin.induction with
  | zero =>
    obtain ⟨hv, _⟩ := prefixDigraphState_valid (dpermToSecondLabeled σ) 0
    exact eq_dpermDigraphState_of_arr σ 0 _ hv (by simp [prefixDigraphState, initDigraphState])
      fun _ _ h ↦ absurd h (by simp [prefixDigraphState, initDigraphState])
  | succ i ih =>
    obtain ⟨hv, hh⟩ := prefixDigraphState_valid (dpermToSecondLabeled σ) i.succ
    have hdh := dpermHeight_eq_freeTopCount σ i.succ
    have hcard : (prefixDigraphState (dpermToSecondLabeled σ) i.succ).topFree.card =
        freeTopCount σ.1 i.succ := by
      change almostDyckHeight (dpermStep σ) i.succ = _ at hh
      rw [hdh] at hh; split_ifs at hh <;> omega
    refine eq_dpermDigraphState_of_arr σ i.succ _ hv hcard ?_
    let st := dpermDigraphState σ i.castSucc
    have hprev : ∀ u v, (insertBoth st i).arr u = some v → v = σ.1 u := fun u v h ↦ by
      simp only [insertBoth, st, dpermDigraphState] at h
      split_ifs at h; exact (Option.some_inj.mp h).symm
    change ∀ u v, (stepDigraphState (prefixDigraphState (dpermToSecondLabeled σ) i.castSucc) i
      (dpermStep σ i) (secondStepLabelVal (dpermSecondStepLabel σ i)).1
      (secondStepLabelVal (dpermSecondStepLabel σ i)).2).arr u = some v → v = σ.1 u
    rw [ih, secondStepLabelVal_dpermSecondStepLabel, secondLabel_def]
    change ∀ u v, (stepDigraphState st i (dpermStep σ i) (secondLabel1 σ i)
      (secondLabel2 σ i)).arr u = some v → v = σ.1 u
    cases hs : dpermStep σ i
    · have hso := (dpermStep_eq_false_iff σ i).mp hs
      by_cases he : IsEvenPos i
      · have hne : σ.1 i ≠ i := fun hf ↦
          not_isOddPos_and_isEvenPos i ⟨(σ.1.symm_apply_eq.mpr hf.symm) ▸ hso, he⟩
        obtain ⟨hlt1, hemb1⟩ := orderEmbOfFin_of_card_eq st.topFree rfl
          (symm_mem_freeTopSet_of_ne σ hso hne) (secondLabel1_eq_card_freeTop_lt σ hso).symm
        obtain ⟨hlt2, hemb2⟩ := orderEmbOfFin_of_card_eq st.botFree rfl
          (apply_mem_freeBotSet_of_ne σ he hne) (secondLabel2_eq_card_freeBot_lt σ he).symm
        have hst_eq : stepDigraphState st i false (secondLabel1 σ i) (secondLabel2 σ i) =
            connectArrow (connectArrow (insertBoth st i) (σ.1.symm i) i) i (σ.1 i) := by
          simp only [stepDigraphState, Bool.false_eq_true, he, hlt1, hlt2, and_self, ↓reduceIte,
            ↓reduceDIte, hemb1, hemb2]
        rw [hst_eq]
        exact connectArrow_arr_imp rfl (connectArrow_arr_imp (σ.1.apply_symm_apply i).symm hprev)
      · have ho := (not_isEvenPos_iff_isOddPos i).mp he
        have hi_le := ((isDPerm_def σ.1).mp σ.2 i).1 ho
        have hsymm_le : σ.1.symm i ≤ i := by simpa using ((isDPerm_def σ.1).mp σ.2 _).1 hso
        have hr0 : σ.1.symm i ∈ (insertBoth st i).topFree := by
          change σ.1.symm i ∈ insert i (freeTopSet σ.1 i.castSucc)
          rw [insert_freeTopSet_eq σ.1 i hi_le]; simp [hsymm_le]
        have hrank : ((insertBoth st i).topFree.filter (· < σ.1.symm i)).card =
            secondLabel1 σ i := by
          change ((insert i (freeTopSet σ.1 i.castSucc)).filter (· < σ.1.symm i)).card = _
          rw [secondLabel1_eq_card_freeTop_lt σ hso]
          refine congrArg Finset.card (Finset.ext fun u ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left fun hu ↦ not_lt_of_ge hsymm_le (hu ▸ hlt), hlt⟩,
            fun ⟨h, hlt⟩ ↦ ⟨Or.inr h, hlt⟩⟩
        obtain ⟨hlt1, hemb1⟩ := orderEmbOfFin_of_card_eq (insertBoth st i).topFree rfl hr0 hrank
        have hst_eq : stepDigraphState st i false (secondLabel1 σ i) (secondLabel2 σ i) =
            connectArrow (insertBoth st i) (σ.1.symm i) i := by
          simp only [stepDigraphState, Bool.false_eq_true, he, hlt1, ↓reduceIte, ↓reduceDIte, hemb1]
        rw [hst_eq]
        exact connectArrow_arr_imp (σ.1.apply_symm_apply i).symm hprev
    · have hse := (dpermStep_eq_true_iff σ i).mp hs
      by_cases he : IsEvenPos i
      · have hσ_le := ((isDPerm_def σ.1).mp σ.2 i).2 he
        have hi_le_symm : i ≤ σ.1.symm i := by simpa using ((isDPerm_def σ.1).mp σ.2 _).2 hse
        have hbot_eq : freeBotSet σ.1 i.castSucc = freeTopSet σ.1.symm i.castSucc := by
          rw [freeBotSet_def, freeTopSet_def]
        have hj0 : σ.1 i ∈ (insertBoth st i).botFree := by
          change σ.1 i ∈ insert i (freeBotSet σ.1 i.castSucc)
          rw [hbot_eq, insert_freeTopSet_eq σ.1.symm i hi_le_symm]; simp [hσ_le]
        have hrank : ((insertBoth st i).botFree.filter (· < σ.1 i)).card =
            secondLabel2 σ i := by
          change ((insert i (freeBotSet σ.1 i.castSucc)).filter (· < σ.1 i)).card = _
          rw [secondLabel2_eq_card_freeBot_lt σ he]
          refine congrArg Finset.card (Finset.ext fun v ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left fun hv ↦ not_lt_of_ge hσ_le (hv ▸ hlt), hlt⟩,
            fun ⟨h, hlt⟩ ↦ ⟨Or.inr h, hlt⟩⟩
        obtain ⟨hlt2, hemb2⟩ := orderEmbOfFin_of_card_eq (insertBoth st i).botFree rfl hj0 hrank
        have hst_eq : stepDigraphState st i true (secondLabel1 σ i) (secondLabel2 σ i) =
            connectArrow (insertBoth st i) i (σ.1 i) := by
          simp only [stepDigraphState, he, hlt2, ↓reduceIte, ↓reduceDIte, hemb2]
        rw [hst_eq]
        exact connectArrow_arr_imp rfl hprev
      · simp only [stepDigraphState, he, ↓reduceIte]; exact hprev

private theorem dpermToSecondLabeled_reconstruct {n : ℕ}
    (p : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) :
    dpermToSecondLabeled (reconstructDPerm p) = p := by
  let σ := reconstructDPerm p
  have hstep_eq : dpermStep σ = p.1.1 := funext fun i ↦ by
    obtain ⟨hv, hh⟩ := prefixDigraphState_valid p i.castSucc
    have hge1 := p.1.2.1 i.castSucc; have hge2 := p.1.2.1 i.succ
    have hs := almostDyckHeight_castSucc_succ p.1.1 i
    have hfall : p.1.1 i = false → 0 ≤ almostDyckHeight p.1.1 i.castSucc := fun hf ↦ by
      rw [hf] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
    let vp := secondStepLabelVal (p.2 i)
    have hsb : SecondStepBound (almostDyckHeight p.1.1 i.castSucc) (p.1.1 i) vp :=
      secondStepLabelVal_bound hge1 hfall (p.2 i)
    have hsucc : prefixDigraphState p i.succ =
        stepDigraphState (prefixDigraphState p i.castSucc) i (p.1.1 i) vp.1 vp.2 := rfl
    cases hpi : p.1.1 i
    · have h0 := hfall hpi
      simp only [secondStepBound_iff, hpi, Bool.false_eq_true, ↓reduceIte, ceilHalf_def] at hsb
      have hsome : ∃ u, (prefixDigraphState p i.succ).invArr i = some u ∧ IsOddPos u := by
        rw [hsucc, hpi]
        by_cases he : IsEvenPos i
        · have hno : ¬ Even i.val := by
            rw [← isOddPos_iff]; exact (not_isOddPos_iff_isEvenPos i).mpr he
          rw [hh] at h0 hsb; simp only [Fin.val_castSucc, hno, ↓reduceIte] at h0 hsb
          have h1 : vp.1 < (prefixDigraphState p i.castSucc).topFree.card := by omega
          have h2 : vp.2 < (prefixDigraphState p i.castSucc).botFree.card := by
            rw [← hv.card_eq]; omega
          let r := (prefixDigraphState p i.castSucc).topFree.orderEmbOfFin rfl ⟨vp.1, h1⟩
          let j := (prefixDigraphState p i.castSucc).botFree.orderEmbOfFin rfl ⟨vp.2, h2⟩
          have hj_ne : i ≠ j :=
            ne_of_gt (Fin.lt_def.mpr (hv.bot_lt j (Finset.orderEmbOfFin_mem _ _ _)))
          exact ⟨r, by simp only [stepDigraphState, Bool.false_eq_true, he, h1, h2, and_self,
            ↓reduceIte, ↓reduceDIte, connectArrow, Function.update_of_ne hj_ne,
            Function.update_self, r, j],
            hv.top_odd r (Finset.orderEmbOfFin_mem _ _ _)⟩
        · have ho := (not_isEvenPos_iff_isOddPos i).mp he
          rw [hh] at hsb; simp only [Fin.val_castSucc, (isOddPos_iff i).mp ho, ↓reduceIte] at hsb
          obtain ⟨_, hct0, _⟩ := insertBoth_baseValid hv.toBase
          have h3 : vp.1 < (insertBoth (prefixDigraphState p i.castSucc) i).topFree.card := by omega
          let r :=
            (insertBoth (prefixDigraphState p i.castSucc) i).topFree.orderEmbOfFin rfl ⟨_, h3⟩
          have hr_mem : r ∈ (insertBoth (prefixDigraphState p i.castSucc) i).topFree :=
            Finset.orderEmbOfFin_mem _ _ _
          have hr_odd : IsOddPos r :=
            (Finset.mem_insert.mp hr_mem).elim (fun h ↦ h.symm ▸ ho) (hv.top_odd r)
          exact ⟨r, by simp only [stepDigraphState, Bool.false_eq_true, he, h3, ↓reduceIte,
            ↓reduceDIte, connectArrow, Function.update_self, r], hr_odd⟩
      obtain ⟨u, hu, hu_odd⟩ := hsome
      exact (dpermStep_eq_false_iff σ i).mpr (((reconstructDPerm_arr p).2 hu).symm ▸ hu_odd)
    · have hex : ∃ m : ℕ, ∃ hm : m < 2 * n + 1,
          ((prefixDigraphState p ⟨m, hm⟩).invArr i).isSome := by
        refine ⟨2 * n, Nat.lt_succ_self _, ?_⟩
        obtain ⟨hvL, hhL⟩ := prefixDigraphState_valid p (Fin.last (2 * n))
        have hev : Even (Fin.last (2 * n)).val := ⟨n, by simp; ring⟩
        rw [p.1.2.2] at hhL; simp only [hev, ↓reduceIte] at hhL
        have hb0 : (prefixDigraphState p (Fin.last (2 * n))).botFree = ∅ :=
          Finset.card_eq_zero.mp (hvL.card_eq.symm.trans (by omega))
        exact (hvL.inv_dom i).mpr ⟨i.isLt, by simp [hb0]⟩
      classical
      let m₀ := Nat.find hex
      obtain ⟨hm₀_lt, hm₀⟩ := Nat.find_spec hex
      have hm₀' : ((prefixDigraphState p ⟨m₀, hm₀_lt⟩).invArr i).isSome := hm₀
      rcases Nat.eq_zero_or_pos m₀ with hm0 | hm_pos
      · have hz : (⟨m₀, hm₀_lt⟩ : Fin (2 * n + 1)) = 0 := Fin.ext hm0
        rw [hz] at hm₀'; simp [prefixDigraphState, initDigraphState] at hm₀'
      · let t : Fin (2 * n) := ⟨m₀ - 1, by omega⟩
        have ht_succ : t.succ = ⟨m₀, hm₀_lt⟩ := Fin.ext (by simp [t]; omega)
        rw [← ht_succ] at hm₀'
        have hprev_none : (prefixDigraphState p t.castSucc).invArr i = none :=
          Option.not_isSome_iff_eq_none.mp fun hs ↦
            Nat.find_min hex (show t.val < m₀ by simp [t]; omega) ⟨by omega, hs⟩
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hm₀'
        have hσi : σ.1.symm i = u := (reconstructDPerm_arr p).2 hu
        have hit : i ≤ t := by
          by_contra hlt; push Not at hlt
          have hle_ti : t.succ ≤ i.castSucc := Fin.le_def.mpr (by
            have := Fin.lt_def.mp hlt; simp only [Fin.val_succ, Fin.val_castSucc]; omega)
          obtain ⟨_, hi⟩ := prefixDigraphState_mono p hle_ti
          have hdom_i := ((hv.inv_dom i).mp (Option.isSome_iff_exists.mpr ⟨u, hi u i hu⟩)).1
          have := Fin.lt_def.mp hlt; simp only [Fin.val_castSucc] at hdom_i; omega
        let vt := secondStepLabelVal (p.2 t)
        let st_t := prefixDigraphState p t.castSucc
        let st0_t := insertBoth st_t t
        have h0_none : st0_t.invArr i = none := hprev_none
        have hut : (stepDigraphState st_t t (p.1.1 t) vt.1 vt.2).invArr i = some u := hu
        cases hbt : p.1.1 t
        · rw [hbt] at hut
          have hne_it : i ≠ t := fun h ↦ Bool.false_ne_true (hbt.symm.trans (h ▸ hpi))
          by_cases het : IsEvenPos t
          · by_cases h2 : vt.1 < st_t.topFree.card ∧ vt.2 < st_t.botFree.card
            · let r_t := st_t.topFree.orderEmbOfFin rfl ⟨vt.1, h2.1⟩
              let j_t := st_t.botFree.orderEmbOfFin rfl ⟨vt.2, h2.2⟩
              have hst_t : stepDigraphState st_t t false vt.1 vt.2 =
                  connectArrow (connectArrow st0_t r_t t) t j_t := by
                simp only [stepDigraphState, Bool.false_eq_true, het, h2.1, h2.2, and_self,
                  ↓reduceIte, ↓reduceDIte, st0_t, r_t, j_t]
              rw [hst_t] at hut
              rcases eq_or_ne i j_t with hij | hij
              · simp only [connectArrow, hij, Function.update_self, Option.some.injEq] at hut
                exact (dpermStep_eq_true_iff σ i).mpr (hσi ▸ hut ▸ het)
              · simp only [connectArrow, Function.update_of_ne hij,
                  Function.update_of_ne hne_it, h0_none, reduceCtorEq] at hut
            · have hst_t : stepDigraphState st_t t false vt.1 vt.2 = st0_t := by
                simp only [stepDigraphState, Bool.false_eq_true, het, h2, ↓reduceIte, ↓reduceDIte,
                  st0_t]
              rw [hst_t, h0_none] at hut; cases hut
          · by_cases h3 : vt.1 < st0_t.topFree.card
            · let r_t := st0_t.topFree.orderEmbOfFin rfl ⟨vt.1, h3⟩
              have hst_t : stepDigraphState st_t t false vt.1 vt.2 = connectArrow st0_t r_t t := by
                simp only [stepDigraphState, Bool.false_eq_true, het, h3, ↓reduceIte, ↓reduceDIte,
                  st0_t, r_t]
              rw [hst_t] at hut
              simp only [connectArrow, Function.update_of_ne hne_it, h0_none, reduceCtorEq] at hut
            · have hst_t : stepDigraphState st_t t false vt.1 vt.2 = st0_t := by
                simp only [stepDigraphState, Bool.false_eq_true, het, h3, ↓reduceIte, ↓reduceDIte,
                  st0_t]
              rw [hst_t, h0_none] at hut; cases hut
        · rw [hbt] at hut
          by_cases het : IsEvenPos t
          · by_cases h1 : vt.2 < st0_t.botFree.card
            · let j_t := st0_t.botFree.orderEmbOfFin rfl ⟨vt.2, h1⟩
              have hst_t : stepDigraphState st_t t true vt.1 vt.2 = connectArrow st0_t t j_t := by
                simp only [stepDigraphState, het, h1, ↓reduceIte, ↓reduceDIte, st0_t, j_t]
              rw [hst_t] at hut
              rcases eq_or_ne i j_t with hij | hij
              · simp only [connectArrow, hij, Function.update_self, Option.some.injEq] at hut
                exact (dpermStep_eq_true_iff σ i).mpr (hσi ▸ hut ▸ het)
              · simp only [connectArrow, Function.update_of_ne hij, h0_none, reduceCtorEq] at hut
            · have hst_t : stepDigraphState st_t t true vt.1 vt.2 = st0_t := by
                simp only [stepDigraphState, het, h1, ↓reduceIte, ↓reduceDIte, st0_t]
              rw [hst_t, h0_none] at hut; cases hut
          · have hst_t : stepDigraphState st_t t true vt.1 vt.2 = st0_t := by
              simp only [stepDigraphState, het, ↓reduceIte, st0_t]
            rw [hst_t, h0_none] at hut; cases hut
  have hstate : ∀ k : Fin (2 * n + 1), prefixDigraphState p k = dpermDigraphState σ k := fun k ↦ by
    obtain ⟨hv, hh⟩ := prefixDigraphState_valid p k
    have hdh := dpermHeight_eq_freeTopCount σ k
    rw [← hstep_eq, hdh] at hh
    exact eq_dpermDigraphState_of_arr σ k _ hv (by split_ifs at hh <;> omega)
      fun u v h ↦ ((reconstructDPerm_arr p).1 h).symm
  refine eq_of_path_eq_and_val_eq (Subtype.ext hstep_eq) fun i ↦ ?_
  change secondStepLabelVal (dpermSecondStepLabel σ i) = secondStepLabelVal (p.2 i)
  rw [secondStepLabelVal_dpermSecondStepLabel, secondLabel_def]
  obtain ⟨hv, hh⟩ := prefixDigraphState_valid p i.castSucc
  have hge1 := p.1.2.1 i.castSucc; have hs := almostDyckHeight_castSucc_succ p.1.1 i
  have hfall : p.1.1 i = false → 0 ≤ almostDyckHeight p.1.1 i.castSucc := fun hf ↦ by
    have := p.1.2.1 i.succ; rw [hf] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
  let vp := secondStepLabelVal (p.2 i)
  have hsb : SecondStepBound (almostDyckHeight p.1.1 i.castSucc) (p.1.1 i) vp :=
    secondStepLabelVal_bound hge1 hfall (p.2 i)
  have hsucc : prefixDigraphState p i.succ =
      stepDigraphState (prefixDigraphState p i.castSucc) i (p.1.1 i) vp.1 vp.2 := rfl
  have htop_eq : (prefixDigraphState p i.castSucc).topFree = freeTopSet σ.1 i.castSucc :=
    congrArg DigraphState.topFree (hstate i.castSucc)
  have hbot_eq : (prefixDigraphState p i.castSucc).botFree = freeBotSet σ.1 i.castSucc :=
    congrArg DigraphState.botFree (hstate i.castSucc)
  change (secondLabel1 σ i, secondLabel2 σ i) = vp
  ext
  · cases hbi : p.1.1 i
    · have h0 := hfall hbi
      have hso : IsOddPos (σ.1.symm i) :=
        (dpermStep_eq_false_iff σ i).mp ((congrFun hstep_eq i).trans hbi)
      simp only [secondStepBound_iff, hbi, Bool.false_eq_true, ↓reduceIte, ceilHalf_def] at hsb
      by_cases he : IsEvenPos i
      · have hno : ¬ Even i.val := by
          rw [← isOddPos_iff]; exact (not_isOddPos_iff_isEvenPos i).mpr he
        rw [hh] at h0 hsb; simp only [Fin.val_castSucc, hno, ↓reduceIte] at h0 hsb
        have h1 : vp.1 < (prefixDigraphState p i.castSucc).topFree.card := by omega
        have h2 : vp.2 < (prefixDigraphState p i.castSucc).botFree.card := by
          rw [← hv.card_eq]; omega
        let r := (prefixDigraphState p i.castSucc).topFree.orderEmbOfFin rfl ⟨vp.1, h1⟩
        let j := (prefixDigraphState p i.castSucc).botFree.orderEmbOfFin rfl ⟨vp.2, h2⟩
        have hj_ne : i ≠ j :=
          ne_of_gt (Fin.lt_def.mpr (hv.bot_lt j (Finset.orderEmbOfFin_mem _ _ _)))
        have hinv_i : (prefixDigraphState p i.succ).invArr i = some r := by
          rw [hsucc, hbi]
          simp only [stepDigraphState, Bool.false_eq_true, he, h1, h2, and_self, ↓reduceIte,
            ↓reduceDIte, connectArrow, Function.update_of_ne hj_ne, Function.update_self, r, j]
        rw [secondLabel1_eq_card_freeTop_lt σ hso, ← htop_eq, (reconstructDPerm_arr p).2 hinv_i]
        exact card_filter_lt_orderEmbOfFin _ rfl ⟨vp.1, h1⟩
      · have ho := (not_isEvenPos_iff_isOddPos i).mp he
        rw [hh] at hsb; simp only [Fin.val_castSucc, (isOddPos_iff i).mp ho, ↓reduceIte] at hsb
        obtain ⟨_, hct0, _⟩ := insertBoth_baseValid hv.toBase
        have h3 : vp.1 < (insertBoth (prefixDigraphState p i.castSucc) i).topFree.card := by omega
        let r := (insertBoth (prefixDigraphState p i.castSucc) i).topFree.orderEmbOfFin rfl ⟨_, h3⟩
        have hinv_i : (prefixDigraphState p i.succ).invArr i = some r := by
          rw [hsucc, hbi]
          simp only [stepDigraphState, Bool.false_eq_true, he, h3, ↓reduceIte, ↓reduceDIte,
            connectArrow, Function.update_self, r]
        have hsymm_r : σ.1.symm i = r := (reconstructDPerm_arr p).2 hinv_i
        have hsymm_le : σ.1.symm i ≤ i := by simpa using ((isDPerm_def σ.1).mp σ.2 _).1 hso
        rw [secondLabel1_eq_card_freeTop_lt σ hso, ← htop_eq, show
          (prefixDigraphState p i.castSucc).topFree.filter (· < σ.1.symm i) =
            (insertBoth (prefixDigraphState p i.castSucc) i).topFree.filter (· < r) from
          Finset.ext fun u ↦ by
            simp only [insertBoth, Finset.mem_filter, Finset.mem_insert, ← hsymm_r]
            exact ⟨fun ⟨h, hlt⟩ ↦ ⟨Or.inr h, hlt⟩,
              fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left fun hu ↦ not_lt_of_ge hsymm_le (hu ▸ hlt), hlt⟩⟩]
        exact card_filter_lt_orderEmbOfFin _ rfl ⟨vp.1, h3⟩
    · have hse : IsEvenPos (σ.1.symm i) :=
        (dpermStep_eq_true_iff σ i).mp ((congrFun hstep_eq i).trans hbi)
      simp only [secondStepBound_iff, hbi, ↓reduceIte] at hsb
      rw [secondLabel1_eq_if, hsb.1]
      simp only [(not_isOddPos_iff_isEvenPos _).mpr hse, ↓reduceIte]
  · by_cases he : IsEvenPos i
    · have hno : ¬ Even i.val := by
        rw [← isOddPos_iff]; exact (not_isOddPos_iff_isEvenPos i).mpr he
      cases hbi : p.1.1 i
      · have h0 := hfall hbi
        simp only [secondStepBound_iff, hbi, Bool.false_eq_true, ↓reduceIte, ceilHalf_def] at hsb
        rw [hh] at h0 hsb; simp only [Fin.val_castSucc, hno, ↓reduceIte] at h0 hsb
        have h1 : vp.1 < (prefixDigraphState p i.castSucc).topFree.card := by omega
        have h2 : vp.2 < (prefixDigraphState p i.castSucc).botFree.card := by
          rw [← hv.card_eq]; omega
        let j := (prefixDigraphState p i.castSucc).botFree.orderEmbOfFin rfl ⟨vp.2, h2⟩
        have harr_i : (prefixDigraphState p i.succ).arr i = some j := by
          rw [hsucc, hbi]
          simp only [stepDigraphState, Bool.false_eq_true, he, h1, h2, and_self, ↓reduceIte,
            ↓reduceDIte, connectArrow, Function.update_self, j]
        rw [secondLabel2_eq_card_freeBot_lt σ he, ← hbot_eq, (reconstructDPerm_arr p).1 harr_i]
        exact card_filter_lt_orderEmbOfFin _ rfl ⟨vp.2, h2⟩
      · simp only [secondStepBound_iff, hbi, ↓reduceIte, ceilHalf_def] at hsb
        rw [hh] at hge1 hsb; simp only [Fin.val_castSucc, hno, ↓reduceIte] at hge1 hsb
        obtain ⟨_, _, hcb0⟩ := insertBoth_baseValid hv.toBase
        have h1 : vp.2 < (insertBoth (prefixDigraphState p i.castSucc) i).botFree.card := by
          rw [hcb0, ← hv.card_eq]; omega
        let j := (insertBoth (prefixDigraphState p i.castSucc) i).botFree.orderEmbOfFin rfl ⟨_, h1⟩
        have harr_i : (prefixDigraphState p i.succ).arr i = some j := by
          rw [hsucc, hbi]
          simp only [stepDigraphState, he, h1, ↓reduceIte, ↓reduceDIte, connectArrow,
            Function.update_self, j]
        have hσ_j : σ.1 i = j := (reconstructDPerm_arr p).1 harr_i
        have hσ_le : σ.1 i ≤ i := ((isDPerm_def σ.1).mp σ.2 i).2 he
        rw [secondLabel2_eq_card_freeBot_lt σ he, ← hbot_eq, show
          (prefixDigraphState p i.castSucc).botFree.filter (· < σ.1 i) =
            (insertBoth (prefixDigraphState p i.castSucc) i).botFree.filter (· < j) from
          Finset.ext fun w ↦ by
            simp only [insertBoth, Finset.mem_filter, Finset.mem_insert, ← hσ_j]
            exact ⟨fun ⟨h, hlt⟩ ↦ ⟨Or.inr h, hlt⟩,
              fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left fun hw ↦ not_lt_of_ge hσ_le (hw ▸ hlt), hlt⟩⟩]
        exact card_filter_lt_orderEmbOfFin _ rfl ⟨vp.2, h1⟩
    · have ho := (not_isEvenPos_iff_isOddPos i).mp he
      have hev_h : Even (almostDyckHeight p.1.1 i.castSucc) := by
        rw [even_almostDyckHeight_iff, Fin.val_castSucc, ← isOddPos_iff]; exact ho
      simp only [secondStepBound_iff, hev_h, ↓reduceIte] at hsb
      have hv2 : vp.2 = 0 := by omega
      rw [secondLabel2_eq_if, hv2]; simp only [he, ↓reduceIte]

/-- Second bijection between `DPerm n` and `(SecondRiseLabel, SecondFallLabel)`-labeled almost-Dyck
paths of length `2n`. -/
def dpermEquivSecondLabeledAlmostDyck (n : ℕ) :
    DPerm n ≃ LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n where
  toFun := dpermToSecondLabeled
  invFun := reconstructDPerm
  left_inv σ := Subtype.ext (Perm.ext fun u ↦ by
    have harr : (prefixDigraphState (dpermToSecondLabeled σ) (Fin.last (2 * n))).arr u =
        some (σ.1 u) := by
      rw [prefixDigraphState_dperm]; simp [dpermDigraphState, Fin.castSucc_lt_last]
    exact (reconstructDPerm_arr (dpermToSecondLabeled σ)).1 harr)
  right_inv := dpermToSecondLabeled_reconstruct

@[simp] theorem dpermEquivSecondLabeledAlmostDyck_apply {n : ℕ} (σ : DPerm n) :
    dpermEquivSecondLabeledAlmostDyck n σ = dpermToSecondLabeled σ := by rfl

/-- Second bijection between `DPerm n` and `(SecondRiseLabel, SecondFallLabel, ZeroLevelLabel)`-
labeled 0-Schröder paths of length `2n`. -/
def dpermEquivSecondLabeledSchroder (n : ℕ) :
    DPerm n ≃ LabeledSchroderPath SecondRiseLabel SecondFallLabel ZeroLevelLabel (2 * n) 0 0 :=
  (dpermEquivSecondLabeledAlmostDyck n).trans
    (labeledAlmostDyckEquivLabeledSchroder SecondRiseLabel SecondFallLabel n)

/-! ### Section 7.4 Step 4: Cycle counting (Lemma 7.7) and cycle-closer gauge equivalence -/

private theorem pow_eq_of_agree_on_support {N : ℕ} {c σ : Perm (Fin N)}
    (hag : ∀ a ∈ c.support, c a = σ a) :
    ∀ (m : ℕ) {a : Fin N}, a ∈ c.support → (c ^ m) a ∈ c.support ∧ (σ ^ m) a = (c ^ m) a
  | 0, _, ha => ⟨ha, rfl⟩
  | m + 1, a, ha => by
      obtain ⟨hs, heq⟩ := pow_eq_of_agree_on_support hag m ha
      have hs' : c ((c ^ m) a) ∈ c.support :=
        Perm.mem_support.mpr fun h ↦ Perm.mem_support.mp hs (c.injective h)
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, heq, ← hag _ hs]
      exact ⟨hs', rfl⟩

private theorem zpow_eq_of_agree_on_support {N : ℕ} {c σ : Perm (Fin N)}
    (hag : ∀ a ∈ c.support, c a = σ a) (k : ℤ) {a : Fin N} (ha : a ∈ c.support) :
    (c ^ k) a ∈ c.support ∧ (σ ^ k) a = (c ^ k) a := by
  cases k with
  | ofNat m => simpa using pow_eq_of_agree_on_support hag m ha
  | negSucc m =>
    have hsupp_inv : (c⁻¹).support = c.support := Finset.ext fun x ↦ by
      simp only [Perm.mem_support, Perm.inv_def, ne_eq, Equiv.symm_apply_eq]
      exact ⟨Ne.symm, Ne.symm⟩
    have hag_inv : ∀ x ∈ (c⁻¹).support, (c⁻¹) x = (σ⁻¹) x := fun x hx ↦ by
      have hsymm_s : c.symm x ∈ c.support := Perm.mem_support.mpr fun h ↦
        Perm.mem_support.mp hx (by simpa [Perm.inv_def] using (congrArg c.symm h).symm)
      exact (σ.symm_apply_eq.mpr ((c.apply_symm_apply x).symm.trans (hag _ hsymm_s))).symm
    obtain ⟨hs, heq⟩ := pow_eq_of_agree_on_support hag_inv (m + 1) (hsupp_inv.symm ▸ ha)
    simpa [zpow_negSucc, hsupp_inv] using And.intro hs heq

/-- Decomposition `cyc(σ) = maxpeak(σ) + evenfix(σ) + oddfix(σ)` on `Perm (Fin N)`. -/
theorem cycCount_eq_maxpeak_add_fix {N : ℕ} (σ : Perm (Fin N)) :
    cycCount σ = maxpeak σ + evenfix σ + oddfix σ := by
  have hfix : fixCount σ = evenfix σ + oddfix σ := by
    rw [fixCount_def, evenfix_def, oddfix_def,
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
        not_isOddPos_and_isEvenPos i ⟨((mem_oddFixSet σ i).mp h2).2,
          ((mem_evenFixSet σ i).mp h1).2⟩)]
    refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
    simp only [Finset.mem_union, mem_fixSet, mem_evenFixSet, mem_oddFixSet]
    exact ⟨fun h ↦ (isOddPos_or_isEvenPos i).elim (fun ho ↦ Or.inr ⟨h, ho⟩)
      fun he ↦ Or.inl ⟨h, he⟩, fun h ↦ h.elim And.left And.left⟩
  suffices hcyc : σ.cycleType.card = maxpeak σ by rw [cycCount_def, hcyc, hfix]; omega
  classical
  rw [Perm.cycleType_def, Multiset.card_map, ← Finset.card_def, maxpeak_def]
  have hne : ∀ c ∈ σ.cycleFactorsFinset, c.support.Nonempty := fun c hc ↦
    (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  refine Finset.card_bij (fun c hc ↦ c.support.max' (hne c hc)) (fun c hc ↦ ?_)
    (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_) fun i hi ↦ ?_
  · obtain ⟨_, hag⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
    let m := c.support.max' (hne c hc)
    have hm : m ∈ c.support := Finset.max'_mem _ _
    have hcm : c m ∈ c.support := by simpa using (pow_eq_of_agree_on_support hag 1 hm).1
    have hcsymm : c.symm m ∈ c.support := by
      simpa [Perm.inv_def] using (zpow_eq_of_agree_on_support hag (-1) hm).1
    have hσm : σ m = c m := (hag m hm).symm
    have hσsymm : σ.symm m = c.symm m :=
      σ.symm_apply_eq.mpr ((c.apply_symm_apply m).symm.trans (hag _ hcsymm))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCyclePeakMax_iff, isCyclePeak_iff]
    refine ⟨⟨lt_of_le_of_ne (hσsymm ▸ Finset.le_max' _ _ hcsymm) fun h ↦ ?_,
      lt_of_le_of_ne (hσm ▸ Finset.le_max' _ _ hcm) (hσm ▸ Perm.mem_support.mp hm)⟩,
      fun j ⟨k, hk⟩ ↦ Finset.le_max' _ _ (hk ▸ (zpow_eq_of_agree_on_support hag k hm).2 ▸
        (zpow_eq_of_agree_on_support hag k hm).1)⟩
    have hc_eq := congrArg c (hσsymm.symm.trans h)
    rw [c.apply_symm_apply] at hc_eq
    exact Perm.mem_support.mp hm hc_eq.symm
  · by_contra hne_c
    have hm1 : c₁.support.max' (hne c₁ hc₁) ∈ c₁.support := Finset.max'_mem _ _
    have hm2 : c₁.support.max' (hne c₁ hc₁) ∈ c₂.support := heq ▸ Finset.max'_mem _ _
    exact Perm.mem_support.mp hm2 ((σ.cycleFactorsFinset_pairwise_disjoint hc₁ hc₂ hne_c
      (c₁.support.max' (hne c₁ hc₁))).resolve_left (Perm.mem_support.mp hm1))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCyclePeakMax_iff,
      isCyclePeak_iff] at hi
    obtain ⟨c, hc, hic⟩ := Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
      (Perm.mem_support.mpr (ne_of_lt hi.1.2))
    refine ⟨c, hc, le_antisymm ?_ (Finset.le_max' _ _ hic)⟩
    obtain ⟨hcyc_c, hag⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
    obtain ⟨k, hk⟩ := hcyc_c.sameCycle (Perm.mem_support.mp hic)
      (Perm.mem_support.mp (Finset.max'_mem c.support (hne c hc)))
    exact hi.2 _ ⟨k, (zpow_eq_of_agree_on_support hag k hic).2.trans hk⟩

/-- One step along connected forward arrows of `st`, fixing unconnected top vertices. -/
def chainStepFwd {n : ℕ} (st : DigraphState n) (x : Fin (2 * n)) : Fin (2 * n) :=
  (st.arr x).getD x

/-- Endpoint reached by iterating `chainStepFwd st` `2n` times from `v`. -/
def chainFwd {n : ℕ} (st : DigraphState n) (v : Fin (2 * n)) : Fin (2 * n) :=
  (chainStepFwd st)^[2 * n] v

private def chainStepBwd {n : ℕ} (st : DigraphState n) (x : Fin (2 * n)) : Fin (2 * n) :=
  (st.invArr x).getD x

private theorem chainFwd_spec {n m : ℕ} {st : DigraphState n} (hst : ValidDigraphState n m st)
    {v : Fin (2 * n)} (hv : v ∈ st.botFree) :
    chainFwd st v ∈ st.topFree ∧ (chainStepBwd st)^[2 * n] (chainFwd st v) = v ∧
      ∃ t ≤ 2 * n, (chainStepFwd st)^[t] v = chainFwd st v ∧
        ∀ s < t, (chainStepFwd st)^[s] v ∉ st.topFree := by
  let f := chainStepFwd st
  let g := chainStepBwd st
  have hf_top : ∀ u ∈ st.topFree, f u = u := fun u hu ↦ by
    have : st.arr u = none := Option.not_isSome_iff_eq_none.mp fun hs ↦ ((hst.arr_dom u).mp hs).2 hu
    simp [f, chainStepFwd, this]
  have hf_step : ∀ x, x.val < m → x ∉ st.topFree →
      (f x).val < m ∧ f x ∉ st.botFree ∧ g (f x) = x := fun x hxm hnt ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((hst.arr_dom x).mpr ⟨hxm, hnt⟩)
    have hiy : st.invArr y = some x := (hst.arr_iff_inv x y).mp hy
    obtain ⟨hym, hnb⟩ := (hst.inv_dom y).mp (Option.isSome_iff_exists.mpr ⟨x, hiy⟩)
    simp [f, g, chainStepFwd, chainStepBwd, hy, hiy, hym, hnb]
  have hlt_m : ∀ k : ℕ, ((f^[k]) v).val < m := fun k ↦ by
    induction k with
    | zero => exact hst.bot_lt v hv
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases ht : (f^[k]) v ∈ st.topFree
      · rwa [hf_top _ ht]
      · exact (hf_step _ ih ht).1
  have hex : ∃ t : ℕ, t ≤ 2 * n ∧ (f^[t]) v ∈ st.topFree := by
    by_contra hnot; push Not at hnot
    have hcancel : ∀ a d : ℕ, a + d ≤ 2 * n → (f^[a]) v = (f^[a + d]) v → d = 0 := by
      intro a; induction a with
      | zero =>
        intro d hd heq
        rcases Nat.eq_zero_or_pos d with rfl | hpos; · rfl
        have hstep := hf_step ((f^[d - 1]) v) (hlt_m _) (hnot _ (by omega))
        have hv_eq : v = f ((f^[d - 1]) v) := by
          rw [← Function.iterate_succ_apply' f (d - 1) v, show (d - 1).succ = d by omega]
          simpa using heq
        exact absurd (hv_eq ▸ hv) hstep.2.1
      | succ a ih =>
        intro d hd heq
        have hs1 := hf_step _ (hlt_m a) (hnot a (by omega))
        have hs2 := hf_step _ (hlt_m (a + d)) (hnot (a + d) (by omega))
        have hfeq : f ((f^[a]) v) = f ((f^[a + d]) v) := by
          simpa [Function.iterate_succ_apply', Nat.succ_add] using heq
        exact ih d (by omega) (hs1.2.2.symm.trans ((congrArg g hfeq).trans hs2.2.2))
    have hinj : Function.Injective (fun k : Fin (2 * n + 1) ↦ (f^[k.val]) v) := fun k₁ k₂ h ↦ by
      rcases le_total k₁.val k₂.val with hle | hle
      · have hd := hcancel k₁.val (k₂.val - k₁.val) (by omega)
          (by rw [Nat.add_sub_of_le hle]; exact h)
        exact Fin.ext (by omega)
      · have hd := hcancel k₂.val (k₁.val - k₂.val) (by omega)
          (by rw [Nat.add_sub_of_le hle]; exact h.symm)
        exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard; omega
  classical
  let t := Nat.find hex
  obtain ⟨ht_le, ht_mem⟩ := Nat.find_spec hex
  have hmin : ∀ s < t, (f^[s]) v ∉ st.topFree := fun s hs hmem ↦
    Nat.find_min hex hs ⟨by omega, hmem⟩
  have h2n : 2 * n = (2 * n - t) + t := by omega
  have hfwd_eq : chainFwd st v = (f^[t]) v :=
    (congrArg (fun k ↦ (f^[k]) v) h2n).trans
      ((Function.iterate_add_apply f (2 * n - t) t v).trans
        (Function.iterate_fixed (hf_top _ ht_mem) (2 * n - t)))
  have hbwd_t : (g^[t]) ((f^[t]) v) = v := by
    have hback : ∀ s ≤ t, (g^[s]) ((f^[t]) v) = (f^[t - s]) v := fun s hs ↦ by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Function.iterate_succ_apply', ih (by omega),
          show t - s = (t - (s + 1)) + 1 by omega, Function.iterate_succ_apply']
        exact (hf_step _ (hlt_m _) (hmin _ (by omega))).2.2
    simpa using hback t le_rfl
  have hg_bot : g v = v := by
    have : st.invArr v = none :=
      Option.not_isSome_iff_eq_none.mp fun hs ↦ ((hst.inv_dom v).mp hs).2 hv
    simp [g, chainStepBwd, this]
  refine ⟨hfwd_eq ▸ ht_mem, ?_, t, ht_le, hfwd_eq.symm, hmin⟩
  rw [hfwd_eq]
  exact (congrArg (fun k ↦ (g^[k]) ((f^[t]) v)) h2n).trans
    ((Function.iterate_add_apply g (2 * n - t) t ((f^[t]) v)).trans
      (hbwd_t.symm ▸ Function.iterate_fixed hg_bot (2 * n - t)))

/-- Bijection between unconnected bottom vertices and unconnected top vertices of `st` mapping each
`v ∈ st.botFree` to the top endpoint `chainFwd st v ∈ st.topFree` of its directed open chain. -/
noncomputable def openChainEquiv {n m : ℕ} (st : DigraphState n)
    (hst : ValidDigraphState n m st) : st.botFree ≃ st.topFree :=
  let φ : st.botFree → st.topFree := fun v ↦ ⟨chainFwd st v.1, (chainFwd_spec hst v.2).1⟩
  have hinj : Function.Injective φ := fun v₁ v₂ h ↦ Subtype.ext (by
    have h1 := (chainFwd_spec hst v₁.2).2.1
    have h2 := (chainFwd_spec hst v₂.2).2.1
    exact h1.symm.trans ((congrArg ((chainStepBwd st)^[2 * n]) (congrArg Subtype.val h)).trans h2))
  Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, by simp [hst.card_eq]⟩)

@[simp] theorem openChainEquiv_apply_coe {n m : ℕ} (st : DigraphState n)
    (hst : ValidDigraphState n m st) (v : st.botFree) :
    (openChainEquiv st hst v : Fin (2 * n)) = chainFwd st v.1 := by rfl

/-- Prefix-determined bijection on `Fin st.topFree.card` sending the rank `ξ''` of an unconnected
bottom vertex to the rank `ξ'` of the top endpoint of its open chain in `st`. -/
noncomputable def peakCloserFinEquiv {n m : ℕ} (st : DigraphState n)
    (hst : ValidDigraphState n m st) : Fin st.topFree.card ≃ Fin st.topFree.card :=
  (st.botFree.orderIsoOfFin hst.card_eq.symm).toEquiv.trans
    ((openChainEquiv st hst).trans (st.topFree.orderIsoOfFin rfl).symm.toEquiv)

/-- Cycle-closer characterization via `openChainEquiv`: at a cycle peak `i`, `IsCyclePeakMax σ.1 i`
holds iff the open chain starting at `σ(i)` in `Γ_{i-1}` ends at `σ⁻¹(i)`. -/
theorem isCyclePeakMax_iff_openChainEquiv {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hp : IsCyclePeak σ.1 i) :
    let st := prefixDigraphState (dpermToSecondLabeled σ) i.castSucc
    let hst := (prefixDigraphState_valid (dpermToSecondLabeled σ) i.castSucc).1
    ∃ (hj : σ.1 i ∈ st.botFree) (hr : σ.1.symm i ∈ st.topFree),
      (IsCyclePeakMax σ.1 i ↔ openChainEquiv st hst ⟨σ.1 i, hj⟩ = ⟨σ.1.symm i, hr⟩) := by
  obtain ⟨hne, hso, he⟩ := ((dperm_parities_of_cycle_type σ.2 i).1).mp hp
  have hd := prefixDigraphState_dperm σ i.castSucc
  have hj_mem : σ.1 i ∈ (prefixDigraphState (dpermToSecondLabeled σ) i.castSucc).botFree := by
    rw [hd]; exact apply_mem_freeBotSet_of_ne σ he hne
  have hr_mem : σ.1.symm i ∈ (prefixDigraphState (dpermToSecondLabeled σ) i.castSucc).topFree := by
    rw [hd]; exact symm_mem_freeTopSet_of_ne σ hso hne
  refine ⟨hj_mem, hr_mem, ?_⟩
  rw [Subtype.ext_iff, openChainEquiv_apply_coe]
  dsimp only
  have hst := (prefixDigraphState_valid (dpermToSecondLabeled σ) i.castSucc).1
  obtain ⟨htop_u, _, t, _, ht_eq, hmin⟩ := chainFwd_spec hst hj_mem
  rw [hd] at htop_u ht_eq hmin ⊢
  let u := chainFwd (dpermDigraphState σ i.castSucc) (σ.1 i)
  have hpow : ∀ s ≤ t, (chainStepFwd (dpermDigraphState σ i.castSucc))^[s] (σ.1 i) =
      (σ.1 ^ s) (σ.1 i) ∧ (σ.1 ^ s) (σ.1 i) < i := by
    intro s hs; induction s with
    | zero => simp [(isCyclePeak_iff σ.1 i).mp hp]
    | succ s ih =>
      obtain ⟨heq_s, hlt_s⟩ := ih (by omega)
      have hnf : (σ.1 ^ s) (σ.1 i) ∉ freeTopSet σ.1 i.castSucc := heq_s ▸ hmin s (by omega)
      have hσ_lt : σ.1 ((σ.1 ^ s) (σ.1 i)) < i := by
        by_contra hge; push Not at hge
        rw [freeTopSet_def] at hnf
        exact hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.castSucc_lt_castSucc_iff.mpr hlt_s, Fin.castSucc_le_castSucc_iff.mpr hge⟩)
      rw [Function.iterate_succ_apply', heq_s, pow_succ', Perm.mul_apply]
      simp [chainStepFwd, dpermDigraphState, Fin.castSucc_lt_castSucc_iff, hlt_s, hσ_lt]
  obtain ⟨hu_pow, hu_lt⟩ := hpow t le_rfl
  have hu_eq : u = (σ.1 ^ t) (σ.1 i) := ht_eq.symm.trans hu_pow
  change u ∈ (dpermDigraphState σ i.castSucc).topFree at htop_u
  rw [dpermDigraphState, freeTopSet_def] at htop_u
  have hi_le_σu : i ≤ σ.1 u :=
    Fin.castSucc_le_castSucc_iff.mp (Finset.mem_filter.mp htop_u).2.2
  constructor
  · intro hmax
    have hsc : σ.1.SameCycle i (σ.1 u) := ⟨((t + 2 : ℕ) : ℤ), by
      rw [zpow_natCast, show t + 2 = (t + 1) + 1 by omega, pow_succ, Perm.mul_apply,
        pow_succ', Perm.mul_apply, ← hu_eq]⟩
    exact σ.1.eq_symm_apply.mpr
      (le_antisymm hi_le_σu (((isCyclePeakMax_iff σ.1 i).mp hmax).2 _ hsc)).symm
  · intro hu_symm
    change u = σ.1.symm i at hu_symm
    refine (isCyclePeakMax_iff σ.1 i).mpr ⟨hp, fun w ⟨k, hkw⟩ ↦ ?_⟩
    subst hkw
    have hper : (σ.1 ^ (t + 2)) i = i := by
      rw [show t + 2 = (t + 1) + 1 by omega, pow_succ, Perm.mul_apply, pow_succ', Perm.mul_apply,
        ← hu_eq, hu_symm, σ.1.apply_symm_apply]
    let M : ℕ := t + 2
    have hM : (0 : ℤ) < M := by omega
    have hmod_eq : (σ.1 ^ k) i = (σ.1 ^ (k % M).toNat) i := by
      have hk_div : k = k % (M : ℤ) + (M : ℤ) * (k / (M : ℤ)) :=
        (Int.emod_add_mul_ediv k (M : ℤ)).symm
      conv_lhs => rw [hk_div, zpow_add, Perm.mul_apply, zpow_mul, zpow_natCast]
      rw [Perm.zpow_apply_eq_self_of_apply_eq_self hper (k / M),
        ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))]
    rw [hmod_eq]
    have hrem_lt : (k % M).toNat < t + 2 := by
      have := Int.emod_lt_of_pos k hM; omega
    rcases Nat.eq_zero_or_pos (k % M).toNat with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨s, hs_eq⟩ : ∃ s, (k % M).toNat = s + 1 := ⟨(k % M).toNat - 1, by omega⟩
      rw [hs_eq, pow_succ, Perm.mul_apply]
      exact le_of_lt (hpow s (by omega)).2

/-- Counting of cycles (Lemma 7.7(a)--(b)): for fixed prefix `(s_1..s_{i-1}, ξ_1..ξ_{i-1})` and a
cycle peak `i`, `IsCyclePeakMax σ.1 i` holds iff `ξ'_i = peakCloserFinEquiv st hst ξ''_i`. -/
theorem isCyclePeakMax_iff_peakCloserFinEquiv {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hp : IsCyclePeak σ.1 i) :
    let st := prefixDigraphState (dpermToSecondLabeled σ) i.castSucc
    let hst := (prefixDigraphState_valid (dpermToSecondLabeled σ) i.castSucc).1
    ∃ (h1 : secondLabel1 σ i < st.topFree.card) (h2 : secondLabel2 σ i < st.topFree.card),
      (IsCyclePeakMax σ.1 i ↔
        ⟨secondLabel1 σ i, h1⟩ = peakCloserFinEquiv st hst ⟨secondLabel2 σ i, h2⟩) := by
  obtain ⟨hne, hso, he⟩ := ((dperm_parities_of_cycle_type σ.2 i).1).mp hp
  obtain ⟨hj, hr, hiff⟩ := isCyclePeakMax_iff_openChainEquiv σ hp
  let st := prefixDigraphState (dpermToSecondLabeled σ) i.castSucc
  let hst := (prefixDigraphState_valid (dpermToSecondLabeled σ) i.castSucc).1
  have hd := prefixDigraphState_dperm σ i.castSucc
  have htop_eq : st.topFree = freeTopSet σ.1 i.castSucc := congrArg DigraphState.topFree hd
  have hbot_eq : st.botFree = freeBotSet σ.1 i.castSucc := congrArg DigraphState.botFree hd
  obtain ⟨h1, hemb1⟩ := orderEmbOfFin_of_card_eq st.topFree rfl hr
    (htop_eq ▸ (secondLabel1_eq_card_freeTop_lt σ hso).symm)
  obtain ⟨h2_bot, hemb2⟩ := orderEmbOfFin_of_card_eq st.botFree hst.card_eq.symm hj
    (hbot_eq ▸ (secondLabel2_eq_card_freeBot_lt σ he).symm)
  refine ⟨h1, h2_bot, hiff.trans ?_⟩
  have hiso1 : st.topFree.orderIsoOfFin rfl ⟨secondLabel1 σ i, h1⟩ = ⟨σ.1.symm i, hr⟩ :=
    Subtype.ext hemb1
  have hiso2 : st.botFree.orderIsoOfFin hst.card_eq.symm ⟨secondLabel2 σ i, h2_bot⟩ =
      ⟨σ.1 i, hj⟩ := Subtype.ext hemb2
  rw [← hiso1, ← hiso2, eq_comm]
  exact ((st.topFree.orderIsoOfFin rfl).toEquiv.eq_symm_apply).symm

private noncomputable def gaugeSwapPair {n : ℕ} (st : DigraphState n) (i : Fin (2 * n))
    (hst : ValidDigraphState n i.val st) (b : Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if b = false ∧ IsEvenPos i then
    if h : p.1 < st.topFree.card ∧ p.2 < st.topFree.card then
      ((Equiv.swap (peakCloserFinEquiv st hst ⟨p.2, h.2⟩) ⟨0, Nat.zero_lt_of_lt h.1⟩
        ⟨p.1, h.1⟩).val, p.2)
    else p
  else p

private theorem gaugeSwapPair_congr {n : ℕ} {st₁ st₂ : DigraphState n} (i : Fin (2 * n))
    (h₁ : ValidDigraphState n i.val st₁) (h₂ : ValidDigraphState n i.val st₂) (heq : st₁ = st₂)
    (b : Bool) (p : ℕ × ℕ) :
    gaugeSwapPair st₁ i h₁ b p = gaugeSwapPair st₂ i h₂ b p := by
  subst heq; rfl

private theorem gaugeSwapPair_involutive {n : ℕ} (st : DigraphState n) (i : Fin (2 * n))
    (hst : ValidDigraphState n i.val st) (b : Bool) (p : ℕ × ℕ) :
    gaugeSwapPair st i hst b (gaugeSwapPair st i hst b p) = p := by
  simp only [gaugeSwapPair]
  by_cases hc : b = false ∧ IsEvenPos i
  · simp only [hc, and_self, ↓reduceIte]
    by_cases h : p.1 < st.topFree.card ∧ p.2 < st.topFree.card
    · simp only [h, and_self, ↓reduceDIte]
      have h' : (Equiv.swap (peakCloserFinEquiv st hst ⟨p.2, h.2⟩) ⟨0, Nat.zero_lt_of_lt h.1⟩
          ⟨p.1, h.1⟩).val < st.topFree.card ∧ p.2 < st.topFree.card := ⟨Fin.is_lt _, h.2⟩
      simp only [h', and_self, ↓reduceDIte, Fin.eta, Equiv.swap_apply_self, Prod.mk.eta]
    · simp only [h, ↓reduceDIte]
  · simp only [hc, ↓reduceIte]

private theorem gaugeSwapPair_bound {n : ℕ} {st : DigraphState n} {i : Fin (2 * n)} {b : Bool}
    {h : ℤ} {p : ℕ × ℕ} (hst : ValidDigraphState n i.val st)
    (hh : h = if Even i.val then 2 * (st.topFree.card : ℤ) else 2 * (st.topFree.card : ℤ) - 1)
    (hfall : b = false → 0 ≤ h) (hp : SecondStepBound h b p) :
    SecondStepBound h b (gaugeSwapPair st i hst b p) := by
  simp only [gaugeSwapPair]
  by_cases hc : b = false ∧ IsEvenPos i
  · rcases hc with ⟨rfl, he⟩
    have hno : ¬ Even i.val := by
      rw [← isOddPos_iff]; exact (not_isOddPos_iff_isEvenPos i).mpr he
    have h0 := hfall rfl
    simp only [secondStepBound_iff, Bool.false_eq_true, ↓reduceIte, ceilHalf_def, hh, hno]
      at h0 hp ⊢
    have hbnd : p.1 < st.topFree.card ∧ p.2 < st.topFree.card := by omega
    simp only [he, and_self, ↓reduceIte, hbnd, ↓reduceDIte]
    have hlt1 := (Equiv.swap (peakCloserFinEquiv st hst ⟨p.2, hbnd.2⟩)
      ⟨0, Nat.zero_lt_of_lt hbnd.1⟩ ⟨p.1, hbnd.1⟩).isLt
    omega
  · simp only [hc, ↓reduceIte]; exact hp

private noncomputable def gaugeFwd {n : ℕ}
    (p : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) :
    LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n :=
  ⟨p.1, fun i ↦
    let hv := prefixDigraphState_valid p i.castSucc
    have hge1 := p.1.2.1 i.castSucc; have hs := almostDyckHeight_castSucc_succ p.1.1 i
    have hfall : p.1.1 i = false → 0 ≤ almostDyckHeight p.1.1 i.castSucc := fun hf ↦ by
      have := p.1.2.1 i.succ; rw [hf] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
    mkSecondStepLabel _ _
      (gaugeSwapPair _ i hv.1 (p.1.1 i) (secondStepLabelVal (p.2 i))) hge1
      (gaugeSwapPair_bound hv.1 (by simpa [Fin.val_castSucc] using hv.2) hfall
        (secondStepLabelVal_bound hge1 hfall (p.2 i)))⟩

private theorem secondStepLabelVal_gaugeFwd {n : ℕ}
    (p : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) (i : Fin (2 * n)) :
    secondStepLabelVal ((gaugeFwd p).2 i) =
      gaugeSwapPair (prefixDigraphState p i.castSucc) i
        (prefixDigraphState_valid p i.castSucc).1 (p.1.1 i) (secondStepLabelVal (p.2 i)) := by
  dsimp only [gaugeFwd]
  exact secondStepLabelVal_mkSecondStepLabel _ _ _ _ _

private noncomputable def gaugeInvState {n : ℕ}
    (q : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) :
    ∀ k : Fin (2 * n + 1), {st : DigraphState n // ValidDigraphState n k.val st ∧
      almostDyckHeight q.1.1 k =
        if Even k.val then 2 * (st.topFree.card : ℤ) else 2 * (st.topFree.card : ℤ) - 1} :=
  Fin.induction ⟨initDigraphState n, validDigraphState_init n, by simp [initDigraphState]⟩
    fun i cur ↦
      have hge1 := q.1.2.1 i.castSucc; have hs := almostDyckHeight_castSucc_succ q.1.1 i
      have hfall : q.1.1 i = false → 0 ≤ almostDyckHeight q.1.1 i.castSucc := fun hf ↦ by
        have := q.1.2.1 i.succ; rw [hf] at hs
        simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
      have hcur_h : almostDyckHeight q.1.1 i.castSucc =
          if Even i.val then 2 * (cur.1.topFree.card : ℤ)
          else 2 * (cur.1.topFree.card : ℤ) - 1 := by
        simpa [Fin.val_castSucc] using cur.2.2
      let orig := gaugeSwapPair cur.1 i cur.2.1 (q.1.1 i) (secondStepLabelVal (q.2 i))
      have hbnd := gaugeSwapPair_bound cur.2.1 hcur_h hfall
        (secondStepLabelVal_bound hge1 hfall (q.2 i))
      have hstep := stepDigraphState_valid cur.2.1 (ξ₁ := orig.1) (ξ₂ := orig.2) fun h heq ↦ by
        rw [← hcur_h] at heq; subst heq; exact ⟨hge1, hfall, hbnd⟩
      ⟨stepDigraphState cur.1 i (q.1.1 i) orig.1 orig.2, hstep.1,
        hs.trans ((congrArg (· + _) hcur_h).trans (by rw [Fin.val_succ]; exact hstep.2.1.symm))⟩

private noncomputable def gaugeBwd {n : ℕ}
    (q : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) :
    LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n :=
  ⟨q.1, fun i ↦
    let cur := gaugeInvState q i.castSucc
    have hge1 := q.1.2.1 i.castSucc; have hs := almostDyckHeight_castSucc_succ q.1.1 i
    have hfall : q.1.1 i = false → 0 ≤ almostDyckHeight q.1.1 i.castSucc := fun hf ↦ by
      have := q.1.2.1 i.succ; rw [hf] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
    mkSecondStepLabel _ _
      (gaugeSwapPair cur.1 i cur.2.1 (q.1.1 i) (secondStepLabelVal (q.2 i))) hge1
      (gaugeSwapPair_bound cur.2.1 (by simpa [Fin.val_castSucc] using cur.2.2) hfall
        (secondStepLabelVal_bound hge1 hfall (q.2 i)))⟩

private theorem secondStepLabelVal_gaugeBwd {n : ℕ}
    (q : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) (i : Fin (2 * n)) :
    secondStepLabelVal ((gaugeBwd q).2 i) =
      gaugeSwapPair (gaugeInvState q i.castSucc).1 i
        (gaugeInvState q i.castSucc).2.1 (q.1.1 i) (secondStepLabelVal (q.2 i)) := by
  dsimp only [gaugeBwd]
  exact secondStepLabelVal_mkSecondStepLabel _ _ _ _ _

/-- Self-bijection on `(SecondRiseLabel, SecondFallLabel)`-labeled almost-Dyck paths swapping the
unique cycle-closer rank `peakCloserFinEquiv st hst ξ''_i` with `0` at every cycle-peak step. -/
noncomputable def secondLabeledCycleGaugeEquiv (n : ℕ) :
    LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n ≃
      LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n where
  toFun := gaugeFwd
  invFun := gaugeBwd
  left_inv p := by
    have hst_eq : ∀ k : Fin (2 * n + 1),
        (gaugeInvState (gaugeFwd p) k).1 = prefixDigraphState p k := by
      intro k; induction k using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have hpair : gaugeSwapPair (gaugeInvState (gaugeFwd p) i.castSucc).1 i
            (gaugeInvState (gaugeFwd p) i.castSucc).2.1 (p.1.1 i)
            (secondStepLabelVal ((gaugeFwd p).2 i)) = secondStepLabelVal (p.2 i) := by
          rw [secondStepLabelVal_gaugeFwd,
            gaugeSwapPair_congr i _ (prefixDigraphState_valid p i.castSucc).1 ih,
            gaugeSwapPair_involutive]
        change stepDigraphState (gaugeInvState (gaugeFwd p) i.castSucc).1 i (p.1.1 i)
          (gaugeSwapPair (gaugeInvState (gaugeFwd p) i.castSucc).1 i
            (gaugeInvState (gaugeFwd p) i.castSucc).2.1 (p.1.1 i)
            (secondStepLabelVal ((gaugeFwd p).2 i))).1
          (gaugeSwapPair (gaugeInvState (gaugeFwd p) i.castSucc).1 i
            (gaugeInvState (gaugeFwd p) i.castSucc).2.1 (p.1.1 i)
            (secondStepLabelVal ((gaugeFwd p).2 i))).2 =
          stepDigraphState (prefixDigraphState p i.castSucc) i (p.1.1 i)
            (secondStepLabelVal (p.2 i)).1 (secondStepLabelVal (p.2 i)).2
        rw [hpair, ih]
    refine eq_of_path_eq_and_val_eq rfl fun i ↦ ?_
    rw [secondStepLabelVal_gaugeBwd, secondStepLabelVal_gaugeFwd]
    change gaugeSwapPair (gaugeInvState (gaugeFwd p) i.castSucc).1 i
      (gaugeInvState (gaugeFwd p) i.castSucc).2.1 (p.1.1 i) _ = _
    rw [gaugeSwapPair_congr i _ (prefixDigraphState_valid p i.castSucc).1 (hst_eq i.castSucc),
      gaugeSwapPair_involutive]
  right_inv q := by
    have hst_eq : ∀ k : Fin (2 * n + 1),
        prefixDigraphState (gaugeBwd q) k = (gaugeInvState q k).1 := by
      intro k; induction k using Fin.induction with
      | zero => rfl
      | succ i ih =>
        change stepDigraphState (prefixDigraphState (gaugeBwd q) i.castSucc) i (q.1.1 i)
          (secondStepLabelVal ((gaugeBwd q).2 i)).1 (secondStepLabelVal ((gaugeBwd q).2 i)).2 = _
        rw [secondStepLabelVal_gaugeBwd, ih]; rfl
    refine eq_of_path_eq_and_val_eq rfl fun i ↦ ?_
    rw [secondStepLabelVal_gaugeFwd, secondStepLabelVal_gaugeBwd]
    change gaugeSwapPair (prefixDigraphState (gaugeBwd q) i.castSucc) i
      (prefixDigraphState_valid (gaugeBwd q) i.castSucc).1 (q.1.1 i) _ = _
    rw [gaugeSwapPair_congr i _ (gaugeInvState q i.castSucc).2.1 (hst_eq i.castSucc),
      gaugeSwapPair_involutive]

@[simp] theorem secondLabeledCycleGaugeEquiv_fst {n : ℕ}
    (p : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) :
    (secondLabeledCycleGaugeEquiv n p).1 = p.1 := by rfl

theorem secondLabeledCycleGaugeEquiv_val_of_not_peak {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hnp : ¬ IsCyclePeak σ.1 i) :
    secondStepLabelVal ((secondLabeledCycleGaugeEquiv n (dpermToSecondLabeled σ)).2 i) =
      secondLabel σ i := by
  have hnc : ¬ (dpermStep σ i = false ∧ IsEvenPos i) := fun ⟨hf, he⟩ ↦ hnp (by
    rw [(dperm_parities_of_cycle_type σ.2 i).1]
    have hso := (dpermStep_eq_false_iff σ i).mp hf
    exact ⟨fun hfix ↦ not_isOddPos_and_isEvenPos i ⟨(σ.1.symm_apply_eq.mpr hfix.symm) ▸ hso, he⟩,
      hso, he⟩)
  change secondStepLabelVal ((gaugeFwd (dpermToSecondLabeled σ)).2 i) = secondLabel σ i
  rw [secondStepLabelVal_gaugeFwd]
  simp only [dpermToSecondLabeled_fst_val, dpermToSecondLabeled_snd, gaugeSwapPair, hnc, ↓reduceIte]
  exact secondStepLabelVal_dpermSecondStepLabel σ i

theorem secondLabeledCycleGaugeEquiv_apply_of_not_peak {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hnp : ¬ IsCyclePeak σ.1 i) :
    HEq ((secondLabeledCycleGaugeEquiv n (dpermToSecondLabeled σ)).2 i)
      ((dpermToSecondLabeled σ).2 i) := by
  have hge := (isAlmostDyck_dpermStep σ).1 i.castSucc
  have hs := almostDyckHeight_castSucc_succ (dpermStep σ) i
  have hf : dpermStep σ i = false → 0 ≤ almostDyckHeight (dpermStep σ) i.castSucc := fun h ↦ by
    have := (isAlmostDyck_dpermStep σ).1 i.succ
    rw [h] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
  refine heq_of_eq ((mkSecondStepLabel_secondStepLabelVal hge hf _).symm.trans
    ((mkSecondStepLabel_congr hge ?_).trans (mkSecondStepLabel_secondStepLabelVal hge hf _)))
  exact (secondLabeledCycleGaugeEquiv_val_of_not_peak σ hnp).trans
    (secondStepLabelVal_dpermSecondStepLabel σ i).symm

theorem secondLabeledCycleGaugeEquiv_apply_peak {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hp : IsCyclePeak σ.1 i) :
    let q := secondLabeledCycleGaugeEquiv n (dpermToSecondLabeled σ)
    (secondStepLabelVal (q.2 i)).2 = secondLabel2 σ i ∧
      ((secondStepLabelVal (q.2 i)).1 = 0 ↔ IsCyclePeakMax σ.1 i) := by
  dsimp only
  obtain ⟨_, hso, he⟩ := ((dperm_parities_of_cycle_type σ.2 i).1).mp hp
  have hf : dpermStep σ i = false := (dpermStep_eq_false_iff σ i).mpr hso
  obtain ⟨h1, h2, hiff⟩ := isCyclePeakMax_iff_peakCloserFinEquiv σ hp
  have hval : secondStepLabelVal ((secondLabeledCycleGaugeEquiv n (dpermToSecondLabeled σ)).2 i) =
      gaugeSwapPair (prefixDigraphState (dpermToSecondLabeled σ) i.castSucc) i
        (prefixDigraphState_valid (dpermToSecondLabeled σ) i.castSucc).1 (dpermStep σ i)
        (secondLabel σ i) := by
    change secondStepLabelVal ((gaugeFwd (dpermToSecondLabeled σ)).2 i) = _
    rw [secondStepLabelVal_gaugeFwd]
    exact congrArg _ (secondStepLabelVal_dpermSecondStepLabel σ i)
  rw [hval]; simp only [gaugeSwapPair, hf, he, secondLabel_def, and_self, ↓reduceIte, h1, h2,
    ↓reduceDIte, true_and]
  change (Equiv.swap (peakCloserFinEquiv _ _ ⟨secondLabel2 σ i, h2⟩)
      ⟨0, Nat.zero_lt_of_lt h1⟩ ⟨secondLabel1 σ i, h1⟩).val =
    (⟨0, Nat.zero_lt_of_lt h1⟩ : Fin _).val ↔ IsCyclePeakMax σ.1 i
  rw [← Fin.ext_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, hiff]

end

end Papers.arxiv_2212_07232
