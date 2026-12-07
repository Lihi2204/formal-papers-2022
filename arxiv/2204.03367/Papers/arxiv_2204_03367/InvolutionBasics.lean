module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v2), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.Defs
public import Papers.arxiv_2204_03367.LinearSubdigraph
public import Papers.arxiv_2204_03367.Singularity

import Mathlib.Tactic

/-!
# Singularity Selection and Swap Vertices for Complex Linear Subdigraphs

Cycle-indexing and swap helpers, minimum singular cycle `LinearSubdigraph.minSingularInitial`,
minimum point of singularity `LinearSubdigraph.minSingularityPoint`, and Case 1 / Case 2 swap
vertices `LinearSubdigraph.case1SwapVertex` and `LinearSubdigraph.case2SwapVertex` for Section 3
of Sudip Bera, *A matrix for counting paths in acyclic colored digraphs* (`arXiv:2204.03367`).
-/

namespace Papers.arxiv_2204_03367

namespace LinearSubdigraph

public section

/-! ### Cycle indexing and permutation swap helpers -/

section BasicHelpers

/-- If `τ` agrees with `σ` on the first `k` iterates of `x`, then `(τ ^ k) x = (σ ^ k) x`. -/
theorem pow_eq_of_eq_on_orbit {V : Type*} {σ τ : Equiv.Perm V} {x : V} :
    ∀ k : ℕ, (∀ r < k, τ ((σ ^ r) x) = σ ((σ ^ r) x)) → (τ ^ k) x = (σ ^ k) x
  | 0, _ => by simp
  | k + 1, h => by
    rw [pow_succ', Equiv.Perm.mul_apply,
      pow_eq_of_eq_on_orbit k (fun r hr ↦ h r (Nat.lt_succ_of_lt hr)),
      h k (Nat.lt_succ_self k), ← Equiv.Perm.mul_apply, ← pow_succ']

private lemma sameCycle_imp_of_equivalence {V : Type*} {τ : Equiv.Perm V} {R : V → V → Prop}
    (hR : Equivalence R) (hstep : ∀ x, R x (τ x)) {u v : V} (h : τ.SameCycle u v) : R u v := by
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => simpa using hR.refl u
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact hR.trans ih (hstep _)
  | pred n ih =>
    have hinv : ∀ y, R (τ⁻¹ y) y := fun y ↦ by simpa using hstep (τ⁻¹ y)
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    exact hR.trans ih (hR.symm (hinv _))

private lemma exists_downStep_between {V : Type*} [LinearOrder V] {f : ℕ → V} {w : V} :
    ∀ {d a : ℕ}, 0 < d → w ≤ f a → f (a + d) < w →
      ∃ j, a ≤ j ∧ j < a + d ∧ w ≤ f j ∧ f (j + 1) < w
  | 1, a, _, ha, had => ⟨a, le_rfl, Nat.lt_succ_self a, ha, had⟩
  | d + 2, a, _, ha, had => by
    by_cases h : f (a + 1) < w
    · exact ⟨a, le_rfl, by omega, ha, h⟩
    · obtain ⟨j, haj, hjb, hj, hj1⟩ := exists_downStep_between (d := d + 1) (a := a + 1)
        (Nat.succ_pos d) (not_lt.mp h) (by rwa [show a + 1 + (d + 1) = a + (d + 2) by omega])
      exact ⟨j, by omega, by omega, hj, hj1⟩

/-- Non-fixed points of `σ * Equiv.swap a b` and `σ` coincide when `a, b` are moved by both. -/
theorem fixed_iff_of_mul_swap {V : Type*} [DecidableEq V] {σ : Equiv.Perm V} {a b : V}
    (ha_ne : (σ * Equiv.swap a b) a ≠ a) (hb_ne : (σ * Equiv.swap a b) b ≠ b)
    (hσa : σ a ≠ a) (hσb : σ b ≠ b) (x : V) :
    (σ * Equiv.swap a b) x ≠ x ↔ σ x ≠ x := by
  by_cases hxa : x = a; · subst hxa; exact ⟨fun _ ↦ hσa, fun _ ↦ ha_ne⟩
  · by_cases hxb : x = b; · subst hxb; exact ⟨fun _ ↦ hσb, fun _ ↦ hb_ne⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]

end BasicHelpers

section FiniteSwapHelpers

variable {V : Type*} [Finite V] [DecidableEq V]

/-- Multiplying `σ` by `Equiv.swap a b` merges the cycles of `a` and `b` when they are distinct. -/
theorem sameCycle_mul_swap_iff_of_not_sameCycle {σ : Equiv.Perm V} {a b : V}
    (hnab : ¬ σ.SameCycle a b) (u v : V) :
    (σ * Equiv.swap a b).SameCycle u v ↔
      σ.SameCycle u v ∨
        ((σ.SameCycle u a ∨ σ.SameCycle u b) ∧ (σ.SameCycle v a ∨ σ.SameCycle v b)) := by
  set τ := σ * Equiv.swap a b
  have hτ_ne : ∀ x, x ≠ a → x ≠ b → τ x = σ x :=
    fun x hxa hxb ↦ by simp [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have ⟨hτa, hτb⟩ : τ a = σ b ∧ τ b = σ a := ⟨by simp [τ], by simp [τ]⟩
  have hτ_self_of_not : ∀ {p q : V}, ¬ σ.SameCycle p q →
      (∀ x, x ≠ p → x ≠ q → τ x = σ x) → τ.SameCycle p (σ p) := by
    intro p q hnpq hrest; classical
    have hex : ∃ k : ℕ, (σ ^ k) (σ p) = p :=
      (Equiv.Perm.sameCycle_apply_left.mpr (.refl σ p)).exists_nat_pow_eq
    have hpow : (τ ^ Nat.find hex) (σ p) = p :=
      (pow_eq_of_eq_on_orbit (Nat.find hex) fun r hr ↦ hrest _
        (fun heq ↦ Nat.find_min hex hr heq) (fun heq ↦ hnpq (heq ▸
          (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans ⟨(r : ℤ), rfl⟩))).trans
        (Nat.find_spec hex)
    refine ⟨-(Nat.find hex : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq]; exact hpow.symm
  have hτa_same : τ.SameCycle a (σ a) := hτ_self_of_not hnab hτ_ne
  have hτb_same : τ.SameCycle b (σ b) :=
    hτ_self_of_not (fun h ↦ hnab h.symm) (fun x hxb hxa ↦ hτ_ne x hxa hxb)
  have hstep_σ : ∀ x, τ.SameCycle x (σ x) := fun x ↦ by
    by_cases hxa : x = a; · exact hxa ▸ hτa_same
    · by_cases hxb : x = b; · exact hxb ▸ hτb_same
      · exact ⟨1, by simpa using hτ_ne x hxa hxb⟩
  have hτ_ab : τ.SameCycle a b := Equiv.Perm.SameCycle.trans ⟨1, by simpa using hτa⟩ hτb_same.symm
  let R : V → V → Prop := fun x y ↦ σ.SameCycle x y ∨
    ((σ.SameCycle x a ∨ σ.SameCycle x b) ∧ (σ.SameCycle y a ∨ σ.SameCycle y b))
  have hR_equiv : Equivalence R := ⟨fun _ ↦ Or.inl .rfl,
    by rintro _ _ (h | ⟨hx, hy⟩); exacts [Or.inl h.symm, Or.inr ⟨hy, hx⟩],
    by rintro x y z (h1 | ⟨hx, hy⟩) (h2 | ⟨hy', hz⟩)
       · exact Or.inl (h1.trans h2)
       · exact Or.inr ⟨hy'.elim (fun h ↦ Or.inl (h1.trans h)) (fun h ↦ Or.inr (h1.trans h)), hz⟩
       · exact Or.inr ⟨hx, hy.elim (fun h ↦ Or.inl (h2.symm.trans h))
           (fun h ↦ Or.inr (h2.symm.trans h))⟩
       · exact Or.inr ⟨hx, hz⟩⟩
  have hR_step : ∀ x, R x (τ x) := fun x ↦ by
    by_cases hxa : x = a
    · subst hxa; rw [hτa]; exact Or.inr ⟨Or.inl .rfl, Or.inr ⟨-1, by simp⟩⟩
    · by_cases hxb : x = b
      · subst hxb; rw [hτb]; exact Or.inr ⟨Or.inr .rfl, Or.inl ⟨-1, by simp⟩⟩
      · rw [hτ_ne x hxa hxb]; exact Or.inl ⟨1, rfl⟩
  refine ⟨sameCycle_imp_of_equivalence hR_equiv hR_step, ?_⟩
  rintro (huv | ⟨hu, hv⟩)
  · exact Equiv.Perm.SameCycle.of_forall_sameCycle_apply hstep_σ huv
  · have to_a : ∀ z, σ.SameCycle z a ∨ σ.SameCycle z b → τ.SameCycle z a := fun z h ↦
      h.elim (Equiv.Perm.SameCycle.of_forall_sameCycle_apply hstep_σ) fun hz ↦
        (Equiv.Perm.SameCycle.of_forall_sameCycle_apply hstep_σ hz).trans hτ_ab.symm
    exact (to_a u hu).trans (to_a v hv).symm

/-- Multiplying `σ` by `Equiv.swap a b` decreases `TauCeti.orbitCount` by `1` when
`¬ σ.SameCycle a b`. -/
theorem orbitCount_mul_swap_add_one_of_not_sameCycle {σ : Equiv.Perm V} {a b : V}
    (hnab : ¬ σ.SameCycle a b) :
    TauCeti.orbitCount (σ * Equiv.swap a b) + 1 = TauCeti.orbitCount σ :=
  TauCeti.orbitCount_add_one_of_merge (σ := σ) (τ := σ * Equiv.swap a b) (a := a) (b := b)
    (fun h ↦ (sameCycle_mul_swap_iff_of_not_sameCycle hnab _ _).mpr (Or.inl h))
    (fun h ↦ (sameCycle_mul_swap_iff_of_not_sameCycle hnab _ _).mp h)
    ((sameCycle_mul_swap_iff_of_not_sameCycle hnab a b).mpr (Or.inr ⟨Or.inl .rfl, Or.inr .rfl⟩))
    hnab

end FiniteSwapHelpers

section CycleHelpers

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The cycle vertex list `permCycleVertices σ v` has strictly positive length. -/
theorem length_permCycleVertices_pos (σ : Equiv.Perm V) (v : V) :
    0 < (permCycleVertices σ v).length :=
  length_permCycleVertices σ v ▸ card_sameCycleFinset_pos σ v

/-- Element `i` of `permCycleVertices σ v` is `(σ ^ i) (cycleMin σ v)`. -/
theorem getElem_permCycleVertices (σ : Equiv.Perm V) (v : V) {i : ℕ}
    (hi : i < (permCycleVertices σ v).length) :
    (permCycleVertices σ v)[i] = (σ ^ i) (cycleMin σ v) := by
  simp only [permCycleVertices_def, List.getElem_ofFn]

/-- Element `0` of `permCycleVertices σ v` is `cycleMin σ v`. -/
theorem getElem_permCycleVertices_zero (σ : Equiv.Perm V) (v : V) :
    (permCycleVertices σ v)[0]'(length_permCycleVertices_pos σ v) = cycleMin σ v := by
  rw [getElem_permCycleVertices]; simp

/-- Successive elements of `permCycleVertices σ v` are related by `σ`. -/
theorem getElem_permCycleVertices_succ (σ : Equiv.Perm V) (v : V) {i : ℕ}
    (hi : i + 1 < (permCycleVertices σ v).length) :
    (permCycleVertices σ v)[i + 1] = σ ((permCycleVertices σ v)[i]) := by
  rw [getElem_permCycleVertices, getElem_permCycleVertices, pow_succ', Equiv.Perm.mul_apply]

/-- For `0 < i`, `σ⁻¹ ((permCycleVertices σ v)[i]) = (permCycleVertices σ v)[i - 1]`. -/
theorem inv_apply_getElem_permCycleVertices (σ : Equiv.Perm V) (v : V) {i : ℕ}
    (hi0 : 0 < i) (hi : i < (permCycleVertices σ v).length) :
    σ⁻¹ ((permCycleVertices σ v)[i]) = (permCycleVertices σ v)[i - 1] := by
  have heq : (i - 1) + 1 = i := Nat.sub_add_cancel hi0
  have hsucc : (permCycleVertices σ v)[i] = σ ((permCycleVertices σ v)[i - 1]) := by
    simpa [heq] using getElem_permCycleVertices_succ σ v (i := i - 1) (heq.symm ▸ hi)
  rw [hsucc]; simp

/-- For `i < (permCycleVertices σ v).length`,
`(permCycleStd σ v)[i] = (permCycleVertices σ v)[i]`. -/
theorem getElem_permCycleStd_of_lt (σ : Equiv.Perm V) (v : V) {i : ℕ}
    (hi : i < (permCycleVertices σ v).length) :
    (permCycleStd σ v)[i]'(by rw [length_permCycleStd, ← length_permCycleVertices]; omega) =
      (permCycleVertices σ v)[i] := by simp only [permCycleStd_def, List.getElem_append_left hi]

/-- The final element of `permCycleStd σ v` is `cycleMin σ v`. -/
theorem getElem_permCycleStd_last (σ : Equiv.Perm V) (v : V) :
    (permCycleStd σ v)[(permCycleVertices σ v).length]'(by
      rw [length_permCycleStd, ← length_permCycleVertices]; omega) = cycleMin σ v := by
  simp only [permCycleStd_def, List.getElem_append_right (le_refl _), Nat.sub_self,
    List.getElem_singleton]

/-- Applying `σ` to `(permCycleVertices σ v)[i]` yields `(permCycleStd σ v)[i + 1]`. -/
theorem apply_getElem_permCycleVertices (σ : Equiv.Perm V) (v : V) {i : ℕ}
    (hi : i < (permCycleVertices σ v).length) :
    σ ((permCycleVertices σ v)[i]) = (permCycleStd σ v)[i + 1]'(by
      rw [length_permCycleStd, ← length_permCycleVertices]; omega) := by
  have hchain := List.isChain_iff_getElem.mp (isChain_permCycleStd σ v) i
    (by rw [length_permCycleStd, ← length_permCycleVertices]; omega)
  rw [getElem_permCycleStd_of_lt σ v hi] at hchain; exact hchain.symm

private lemma pow_length_permCycleVertices_cycleMin (σ : Equiv.Perm V) (v : V) :
    (σ ^ (permCycleVertices σ v).length) (cycleMin σ v) = cycleMin σ v := by
  have hpos := length_permCycleVertices_pos σ v
  have hstep := apply_getElem_permCycleVertices σ v (Nat.sub_lt hpos Nat.one_pos)
  simp_rw [Nat.sub_add_cancel hpos, getElem_permCycleStd_last, getElem_permCycleVertices] at hstep
  simpa [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos] using hstep

private lemma exists_isIDICorner_le_of_valley {σ : Equiv.Perm V} {v₁ : V}
    (hmin : cycleMin σ v₁ = v₁) {a b : ℕ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb : b < (permCycleVertices σ v₁).length)
    (hleft : (permCycleVertices σ v₁)[a] < σ⁻¹ ((permCycleVertices σ v₁)[a]))
    (hright : (permCycleVertices σ v₁)[a] < (permCycleVertices σ v₁)[b] ∨
      (permCycleVertices σ v₁)[b] < σ ((permCycleVertices σ v₁)[b])) :
    ∃ z : V, σ.SameCycle v₁ z ∧ IsIDICorner σ z ∧ z ≤ (permCycleVertices σ v₁)[a] := by
  set L := permCycleVertices σ v₁
  let f : ℕ → V := fun k ↦ L[k]?.getD v₁
  have hf_eq : ∀ {k : ℕ} (hk : k < L.length), f k = L[k] :=
    fun hk ↦ by simp [f, List.getElem?_eq_getElem hk]
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ :=
    (Finset.Icc a b).exists_min_image f ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  obtain ⟨hak₀, hk₀b⟩ := Finset.mem_Icc.mp hk₀_mem
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le ha0 hak₀
  have hk₀_lt : k₀ < L.length := lt_of_le_of_lt hk₀b hb
  set z := L[k₀]
  have hz_le_a : z ≤ L[a] := by
    simpa [z, hf_eq hk₀_lt, hf_eq (lt_of_le_of_lt hab hb)] using
      hk₀_min a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
  have hz_same : σ.SameCycle v₁ z := mem_permCycleVertices_iff.mp (List.getElem_mem hk₀_lt)
  have hnodup := permCycleVertices_nodup σ v₁
  have hz_ne_min : z ≠ cycleMin σ z := by
    rw [cycleMin_congr hz_same.symm, hmin]
    conv_rhs => rw [← hmin, ← getElem_permCycleVertices_zero σ v₁]
    intro heq; have := hnodup.getElem_inj_iff.mp heq; omega
  have hz_lt_inv : z < σ⁻¹ z := by
    rcases eq_or_lt_of_le hak₀ with rfl | hak₀_lt; · exact hleft
    · rw [inv_apply_getElem_permCycleVertices σ v₁ hk₀_pos hk₀_lt]
      refine lt_of_le_of_ne ?_ fun heq ↦ by have := hnodup.getElem_inj_iff.mp heq; omega
      simpa [z, hf_eq hk₀_lt, hf_eq (by omega : k₀ - 1 < L.length)] using
        hk₀_min (k₀ - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hz_lt_apply : z < σ z := by
    rcases lt_or_eq_of_le hk₀b with hk₀b_lt | rfl
    · dsimp only [z]; rw [← getElem_permCycleVertices_succ σ v₁ (by omega)]
      refine lt_of_le_of_ne ?_ fun heq ↦ by have := hnodup.getElem_inj_iff.mp heq; omega
      simpa [z, hf_eq hk₀_lt, hf_eq (by omega : k₀ + 1 < L.length)] using
        hk₀_min (k₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · exact hright.resolve_left (not_lt_of_ge hz_le_a)
  exact ⟨z, hz_same, (isIDICorner_iff σ z).mpr ⟨hz_ne_min, hz_lt_inv, hz_lt_apply⟩, hz_le_a⟩

/-- Order of `w` and `u` along `permCycleVertices σ v₁` via iterates not hitting `v₁`. -/
theorem exists_idx_lt_idx_permCycleVertices_iff_exists_pow {σ : Equiv.Perm V} {v₁ w u : V}
    (hmin : cycleMin σ v₁ = v₁) (hw : σ.SameCycle v₁ w) :
    (∃ i j : Fin (permCycleVertices σ v₁).length,
      i < j ∧ (permCycleVertices σ v₁)[i] = w ∧ (permCycleVertices σ v₁)[j] = u) ↔
      (∃ k : ℕ, 0 < k ∧ (σ ^ k) w = u ∧ ∀ r : ℕ, 0 < r → r ≤ k → (σ ^ r) w ≠ v₁) := by
  have hnodup := permCycleVertices_nodup σ v₁
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, hi_eq, hj_eq⟩
    have hij' : i < j := hij; have hi_eq' : (permCycleVertices σ v₁)[i] = w := hi_eq
    have hj_eq' : (permCycleVertices σ v₁)[j] = u := hj_eq
    refine ⟨j - i, Nat.sub_pos_of_lt hij', ?_, fun r hr0 hrle heq ↦ ?_⟩
    · rw [← hi_eq', ← hj_eq', getElem_permCycleVertices, getElem_permCycleVertices, hmin,
        ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hij'.le]
    · have h0_lt := length_permCycleVertices_pos σ v₁
      have heq0 : (permCycleVertices σ v₁)[i + r]'(by omega) = (permCycleVertices σ v₁)[0] := by
        rw [getElem_permCycleVertices, add_comm i r, pow_add, Equiv.Perm.mul_apply,
          ← getElem_permCycleVertices σ v₁ hi, hi_eq', heq, getElem_permCycleVertices_zero, hmin]
      have := hnodup.getElem_inj_iff.mp heq0; omega
  · rintro ⟨k, hk_pos, hkw, hne⟩
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp (mem_permCycleVertices_iff.mpr hw)
    have hik_lt : i + k < (permCycleVertices σ v₁).length := by
      by_contra hge
      have hpow : (σ ^ ((permCycleVertices σ v₁).length - i)) w = v₁ := by
        rw [← hi_eq, getElem_permCycleVertices, hmin, ← Equiv.Perm.mul_apply, ← pow_add,
          show (permCycleVertices σ v₁).length - i + i = (permCycleVertices σ v₁).length by omega]
        have hcyc := pow_length_permCycleVertices_cycleMin σ v₁; rwa [hmin] at hcyc
      exact hne ((permCycleVertices σ v₁).length - i) (Nat.sub_pos_of_lt hi) (by omega) hpow
    refine ⟨⟨i, hi⟩, ⟨i + k, hik_lt⟩, Fin.mk_lt_mk.mpr (by omega), hi_eq, ?_⟩
    change (permCycleVertices σ v₁)[i + k] = u
    rw [getElem_permCycleVertices, hmin, add_comm i k, pow_add, Equiv.Perm.mul_apply,
      ← hmin, ← getElem_permCycleVertices σ v₁ hi, hi_eq, hkw]

end CycleHelpers

/-! ### Minimum singular cycle and minimum point of singularity -/

section MinSingularity

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The minimum initial vertex among all singular cycles of a complex linear subdigraph `σ`. -/
@[expose] def minSingularInitial (σ : Equiv.Perm V) (hσ : IsComplex σ) : V :=
  (Finset.univ.filter (IsSingularCycle σ)).min'
    (by obtain ⟨v, hv⟩ := (isComplex_iff_exists_isSingularCycle σ).mp hσ
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩)

/-- Defining formula for `minSingularInitial`. -/
theorem minSingularInitial_def (σ : Equiv.Perm V) (hσ : IsComplex σ) :
    minSingularInitial σ hσ = (Finset.univ.filter (IsSingularCycle σ)).min'
      (by obtain ⟨v, hv⟩ := (isComplex_iff_exists_isSingularCycle σ).mp hσ
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩) := rfl

/-- `minSingularInitial σ hσ` lies in a singular cycle of `σ`. -/
theorem isSingularCycle_minSingularInitial (σ : Equiv.Perm V) (hσ : IsComplex σ) :
    IsSingularCycle σ (minSingularInitial σ hσ) := (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

/-- Any vertex belonging to a singular cycle of `σ` is at least `minSingularInitial σ hσ`. -/
theorem minSingularInitial_le_of_isSingularCycle {σ : Equiv.Perm V} (hσ : IsComplex σ)
    {u : V} (hu : IsSingularCycle σ u) : minSingularInitial σ hσ ≤ u :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

/-- `minSingularInitial σ hσ` is the minimum vertex of its cycle in `σ`. -/
theorem cycleMin_minSingularInitial (σ : Equiv.Perm V) (hσ : IsComplex σ) :
    cycleMin σ (minSingularInitial σ hσ) = minSingularInitial σ hσ :=
  le_antisymm (cycleMin_le .rfl) (minSingularInitial_le_of_isSingularCycle hσ
    ((isSingularCycle_minSingularInitial σ hσ).congr (sameCycle_cycleMin σ _)))

/-- Characterization of `minSingularInitial σ hσ = v`. -/
theorem minSingularInitial_eq_iff {σ : Equiv.Perm V} (hσ : IsComplex σ) {v : V} :
    minSingularInitial σ hσ = v ↔ IsSingularCycle σ v ∧ ∀ u : V, IsSingularCycle σ u → v ≤ u :=
  ⟨fun h ↦ h ▸ ⟨isSingularCycle_minSingularInitial σ hσ,
      fun _ hu ↦ minSingularInitial_le_of_isSingularCycle hσ hu⟩,
   fun ⟨hv, hmin⟩ ↦ le_antisymm (minSingularInitial_le_of_isSingularCycle hσ hv)
      (hmin _ (isSingularCycle_minSingularInitial σ hσ))⟩

/-- The minimum point of singularity of the singular cycle `minSingularInitial σ hσ` in `σ`. -/
@[expose] def minSingularityPoint (σ : Equiv.Perm V) (hσ : IsComplex σ) : V :=
  (Finset.univ.filter (IsPointOfSingularity σ (minSingularInitial σ hσ))).min'
    (by obtain ⟨w, hw⟩ := (isSingularCycle_def σ _).mp (isSingularCycle_minSingularInitial σ hσ)
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩)

/-- Defining formula for `minSingularityPoint`. -/
theorem minSingularityPoint_def (σ : Equiv.Perm V) (hσ : IsComplex σ) :
    minSingularityPoint σ hσ =
      (Finset.univ.filter (IsPointOfSingularity σ (minSingularInitial σ hσ))).min'
        (by obtain ⟨w, hw⟩ := (isSingularCycle_def σ _).mp (isSingularCycle_minSingularInitial σ hσ)
            exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩) := rfl

/-- `minSingularityPoint σ hσ` is a point of singularity of `minSingularInitial σ hσ`. -/
theorem isPointOfSingularity_minSingularityPoint (σ : Equiv.Perm V) (hσ : IsComplex σ) :
    IsPointOfSingularity σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

/-- Every point of singularity of `minSingularInitial σ hσ` is at least
`minSingularityPoint σ hσ`. -/
theorem minSingularityPoint_le {σ : Equiv.Perm V} (hσ : IsComplex σ) {u : V}
    (hu : IsPointOfSingularity σ (minSingularInitial σ hσ) u) : minSingularityPoint σ hσ ≤ u :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

/-- Characterization of `minSingularityPoint σ hσ = w`. -/
theorem minSingularityPoint_eq_iff {σ : Equiv.Perm V} (hσ : IsComplex σ) {w : V} :
    minSingularityPoint σ hσ = w ↔ IsPointOfSingularity σ (minSingularInitial σ hσ) w ∧
      ∀ u : V, IsPointOfSingularity σ (minSingularInitial σ hσ) u → w ≤ u :=
  ⟨fun h ↦ h ▸ ⟨isPointOfSingularity_minSingularityPoint σ hσ,
      fun _ hu ↦ minSingularityPoint_le hσ hu⟩,
   fun ⟨hw, hmin⟩ ↦ le_antisymm (minSingularityPoint_le hσ hw)
      (hmin _ (isPointOfSingularity_minSingularityPoint σ hσ))⟩

/-- The minimum point of singularity is strictly greater than `minSingularInitial σ hσ`. -/
theorem minSingularInitial_lt_minSingularityPoint (σ : Equiv.Perm V) (hσ : IsComplex σ) :
    minSingularInitial σ hσ < minSingularityPoint σ hσ := by
  rcases (isPointOfSingularity_def σ _ _).mp
      (isPointOfSingularity_minSingularityPoint σ hσ) with henc | ⟨hsame, hidi⟩
  · rw [isEnclosedBy_def, cycleMin_minSingularInitial] at henc; exact henc.2.2.1
  · have hmin : cycleMin σ (minSingularityPoint σ hσ) = minSingularInitial σ hσ :=
      (cycleMin_congr hsame.symm).trans (cycleMin_minSingularInitial σ hσ)
    exact hmin ▸ cycleMin_lt_of_ne .rfl (hmin ▸ hidi.ne_cycleMin)

private lemma no_two_downSteps_of_minSingularityPoint {σ : Equiv.Perm V} (hσ : IsComplex σ)
    {a b : ℕ} (hab : a < b) (hb : b < (permCycleVertices σ (minSingularInitial σ hσ)).length)
    (hσa : σ ((permCycleVertices σ (minSingularInitial σ hσ))[a]) < minSingularityPoint σ hσ)
    (ha : minSingularityPoint σ hσ < (permCycleVertices σ (minSingularInitial σ hσ))[a])
    (hright : (permCycleVertices σ (minSingularInitial σ hσ))[a + 1]'(by omega) <
        (permCycleVertices σ (minSingularInitial σ hσ))[b] ∨
      (permCycleVertices σ (minSingularInitial σ hσ))[b] <
        σ ((permCycleVertices σ (minSingularInitial σ hσ))[b])) : False := by
  have hsucc : (permCycleVertices σ (minSingularInitial σ hσ))[a + 1]'(by omega) =
      σ ((permCycleVertices σ (minSingularInitial σ hσ))[a]) :=
    getElem_permCycleVertices_succ σ _ (by omega)
  have hleft : (permCycleVertices σ (minSingularInitial σ hσ))[a + 1] <
      σ⁻¹ ((permCycleVertices σ (minSingularInitial σ hσ))[a + 1]) := by
    rw [hsucc]; simpa using hσa.trans ha
  obtain ⟨z, hz_same, hz_idi, hz_le⟩ := exists_isIDICorner_le_of_valley
    (cycleMin_minSingularInitial σ hσ) (Nat.succ_pos _) hab hb hleft hright
  exact (not_lt_of_ge (minSingularityPoint_le hσ ((isPointOfSingularity_def σ _ z).mpr
    (Or.inr ⟨hz_same, hz_idi⟩)))) (lt_of_le_of_lt hz_le (hsucc ▸ hσa))

/-- Intermediate value / down-step existence along `permCycleStd σ (minSingularInitial σ hσ)`. -/
theorem exists_downStep_in_permCycleStd {σ : Equiv.Perm V} (hσ : IsComplex σ)
    {i₀ a k : ℕ} (hi₀ : i₀ < (permCycleVertices σ (minSingularInitial σ hσ)).length)
    (hi₀_eq : (permCycleVertices σ (minSingularInitial σ hσ))[i₀] = minSingularityPoint σ hσ)
    (ha : i₀ < a) (hak : a < k)
    (hk : k ≤ (permCycleVertices σ (minSingularInitial σ hσ)).length)
    (hfa : minSingularityPoint σ hσ ≤
      (permCycleVertices σ (minSingularInitial σ hσ))[a]'(by omega))
    (hfk : (permCycleStd σ (minSingularInitial σ hσ))[k]'(by
      rw [length_permCycleStd, ← length_permCycleVertices]; omega) < minSingularityPoint σ hσ) :
    ∃ s : ℕ, ∃ hs : s < (permCycleVertices σ (minSingularInitial σ hσ)).length,
      a ≤ s ∧ s < k ∧
      σ ((permCycleVertices σ (minSingularInitial σ hσ))[s]'hs) < minSingularityPoint σ hσ ∧
      minSingularityPoint σ hσ < (permCycleVertices σ (minSingularInitial σ hσ))[s]'hs := by
  have hnodup := permCycleVertices_nodup σ (minSingularInitial σ hσ)
  have hlen_S : (permCycleStd σ (minSingularInitial σ hσ)).length =
      (permCycleVertices σ (minSingularInitial σ hσ)).length + 1 := by
    rw [length_permCycleStd, length_permCycleVertices]
  let f : ℕ → V := fun t ↦
    (permCycleStd σ (minSingularInitial σ hσ))[t]?.getD (minSingularInitial σ hσ)
  have hf_lt : ∀ {t : ℕ} (ht : t < (permCycleStd σ (minSingularInitial σ hσ)).length),
      f t = (permCycleStd σ (minSingularInitial σ hσ))[t] :=
    fun ht ↦ by simp [f, List.getElem?_eq_getElem ht]
  have hf_std : ∀ {t : ℕ} (ht : t < (permCycleVertices σ (minSingularInitial σ hσ)).length),
      f t = (permCycleVertices σ (minSingularInitial σ hσ))[t] :=
    fun ht ↦ by rw [hf_lt (by omega), getElem_permCycleStd_of_lt σ _ ht]
  have hfa' : minSingularityPoint σ hσ ≤ f a := by rw [hf_std (by omega)]; exact hfa
  have hfk' : f (a + (k - a)) < minSingularityPoint σ hσ := by
    rw [show a + (k - a) = k by omega, hf_lt (by omega)]; exact hfk
  obtain ⟨s, has, _, hws, hs1_lt_w⟩ := exists_downStep_between (Nat.sub_pos_of_lt hak) hfa' hfk'
  have hs_lt : s < (permCycleVertices σ (minSingularInitial σ hσ)).length := by omega
  have hs_ne : (permCycleVertices σ (minSingularInitial σ hσ))[s] ≠ minSingularityPoint σ hσ :=
    fun heq ↦ by have := hnodup.getElem_inj_iff.mp (heq.trans hi₀_eq.symm); omega
  refine ⟨s, hs_lt, has, by omega, ?_, lt_of_le_of_ne (hf_std hs_lt ▸ hws) hs_ne.symm⟩
  rw [apply_getElem_permCycleVertices σ _ hs_lt, ← hf_lt (by omega)]; exact hs1_lt_w

end MinSingularity

/-! ### Case 1: enclosed minimum singularity point -/

section Case1

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- In Case 1, `w = minSingularityPoint σ hσ` is the minimum vertex of its own cycle. -/
theorem cycleMin_eq_of_isEnclosedBy_minSingularityPoint {σ : Equiv.Perm V} {hσ : IsComplex σ}
    (henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    cycleMin σ (minSingularityPoint σ hσ) = minSingularityPoint σ hσ := by
  set v₁ := minSingularInitial σ hσ; set w := minSingularityPoint σ hσ
  by_contra hne; set w' := cycleMin σ w
  have hw'_lt : w' < w := lt_of_le_of_ne (cycleMin_le .rfl) hne
  have hsame : σ.SameCycle w w' := sameCycle_cycleMin σ w
  rcases lt_or_gt_of_ne (fun heq ↦ henc.not_sameCycle (heq ▸ hsame).symm : w' ≠ v₁) with h | h
  · have henc_v₁ : IsEnclosedBy σ w' v₁ := (isEnclosedBy_def σ w' v₁).mpr
      ⟨fun h ↦ henc.not_sameCycle (h.symm.trans hsame.symm), henc.nontrivial_left,
        cycleMin_congr hsame.symm ▸ h,
          lt_of_lt_of_le (minSingularInitial_lt_minSingularityPoint σ hσ)
          (by simpa [w', cycleMax_congr hsame] using (le_cycleMax (.rfl : σ.SameCycle w w)))⟩
    exact (not_lt_of_ge (minSingularInitial_le_of_isSingularCycle hσ ((isSingularCycle_def σ w').mpr
      ⟨v₁, (isPointOfSingularity_def σ w' v₁).mpr (Or.inl henc_v₁)⟩))) h
  · have henc' : IsEnclosedBy σ v₁ w' := by
      rw [isEnclosedBy_def] at henc ⊢
      exact ⟨fun h ↦ henc.1 (h.trans hsame.symm), fun h ↦ henc.2.1 (hsame.apply_eq_self_iff.mpr h),
        (cycleMin_minSingularInitial σ hσ).symm ▸ h, hw'_lt.trans henc.2.2.2⟩
    exact (not_lt_of_ge (minSingularityPoint_le hσ
      ((isPointOfSingularity_def σ v₁ w').mpr (Or.inl henc')))) hw'_lt

/-- In Case 1, the predecessor `σ⁻¹ w` of `w = minSingularityPoint σ hσ` exceeds `w`. -/
theorem lt_inv_apply_of_isEnclosedBy_minSingularityPoint {σ : Equiv.Perm V} {hσ : IsComplex σ}
    (henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    minSingularityPoint σ hσ < σ⁻¹ (minSingularityPoint σ hσ) :=
  lt_inv_apply_of_cycleMin_eq henc.nontrivial_right
    (cycleMin_eq_of_isEnclosedBy_minSingularityPoint henc)

/-- In Case 1, there is a unique `v_j` in the cycle of `v₁` with `σ v_j < w < v_j`. -/
theorem existsUnique_downStep_case1 {σ : Equiv.Perm V} {hσ : IsComplex σ}
    (henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    ∃! vj : V, σ.SameCycle (minSingularInitial σ hσ) vj ∧
      σ vj < minSingularityPoint σ hσ ∧ minSingularityPoint σ hσ < vj := by
  set v₁ := minSingularInitial σ hσ; set w := minSingularityPoint σ hσ
  obtain ⟨_, _, u₀, hu₀_same, hσu₀, hu₀⟩ := (isEnclosedBy_iff_exists_down_step σ v₁ w).mp henc
  refine ⟨u₀, ⟨hu₀_same, hσu₀, hu₀⟩, fun u ⟨hu_same, hσu, hu⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp (mem_permCycleVertices_iff.mpr hu_same)
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (mem_permCycleVertices_iff.mpr hu₀_same)
  rcases lt_or_gt_of_ne (fun h ↦ hne (by subst h; rw [← hi_eq, ← hj_eq]) : i ≠ j) with h | h
  · exact no_two_downSteps_of_minSingularityPoint hσ h hj (hi_eq ▸ hσu) (hi_eq ▸ hu) (Or.inl
      (by rw [getElem_permCycleVertices_succ σ v₁ (by omega), hi_eq, hj_eq]; exact hσu.trans hu₀))
  · exact no_two_downSteps_of_minSingularityPoint hσ h hi (hj_eq ▸ hσu₀) (hj_eq ▸ hu₀) (Or.inl
      (by rw [getElem_permCycleVertices_succ σ v₁ (by omega), hj_eq, hi_eq]; exact hσu₀.trans hu))

/-- The unique vertex `v_j` on the cycle of `minSingularInitial σ hσ` with `σ v_j < w < v_j` in
Case 1. -/
noncomputable def case1SwapVertex (σ : Equiv.Perm V) (hσ : IsComplex σ)
    (henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) : V :=
  (@existsUnique_downStep_case1 V _ _ σ hσ henc).exists.choose

/-- Specification of `case1SwapVertex`. -/
theorem case1SwapVertex_spec {σ : Equiv.Perm V} {hσ : IsComplex σ}
    (henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    σ.SameCycle (minSingularInitial σ hσ) (case1SwapVertex σ hσ henc) ∧
      σ (case1SwapVertex σ hσ henc) < minSingularityPoint σ hσ ∧
      minSingularityPoint σ hσ < case1SwapVertex σ hσ henc :=
  (@existsUnique_downStep_case1 V _ _ σ hσ henc).exists.choose_spec

/-- Any vertex satisfying the Case 1 down-step predicate equals `case1SwapVertex`. -/
theorem case1SwapVertex_eq {σ : Equiv.Perm V} {hσ : IsComplex σ}
    (henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ))
    {u : V} (hu : σ.SameCycle (minSingularInitial σ hσ) u ∧
      σ u < minSingularityPoint σ hσ ∧ minSingularityPoint σ hσ < u) :
    u = case1SwapVertex σ hσ henc :=
  (existsUnique_downStep_case1 henc).unique hu (case1SwapVertex_spec henc)

end Case1

/-! ### Case 2: IDI-corner minimum singularity point -/

section Case2

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- When `w = minSingularityPoint σ hσ` is not enclosed by `v₁`, it is an IDI corner in `v₁`'s
cycle. -/
theorem sameCycle_and_isIDICorner_of_not_isEnclosedBy {σ : Equiv.Perm V} {hσ : IsComplex σ}
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    σ.SameCycle (minSingularInitial σ hσ) (minSingularityPoint σ hσ) ∧
      IsIDICorner σ (minSingularityPoint σ hσ) :=
  ((isPointOfSingularity_def σ _ _).mp (isPointOfSingularity_minSingularityPoint σ hσ)).resolve_left
    hnot

/-- In Case 2, there is a unique `u_q` along `v₁`'s cycle strictly after `w` with
`σ u_q < w < u_q`. -/
theorem existsUnique_downStep_case2 {σ : Equiv.Perm V} {hσ : IsComplex σ}
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    ∃! uq : V,
      (∃ i j : Fin (permCycleVertices σ (minSingularInitial σ hσ)).length,
        i < j ∧
        (permCycleVertices σ (minSingularInitial σ hσ))[i] = minSingularityPoint σ hσ ∧
        (permCycleVertices σ (minSingularInitial σ hσ))[j] = uq) ∧
      σ uq < minSingularityPoint σ hσ ∧ minSingularityPoint σ hσ < uq := by
  obtain ⟨hsame, hidi⟩ := sameCycle_and_isIDICorner_of_not_isEnclosedBy hnot
  have hmin := cycleMin_minSingularInitial σ hσ
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp (mem_permCycleVertices_iff.mpr hsame)
  have hnodup := permCycleVertices_nodup σ (minSingularInitial σ hσ)
  have hv₁_lt_w := minSingularInitial_lt_minSingularityPoint σ hσ
  have hi₀1_lt : i₀ + 1 < (permCycleVertices σ (minSingularInitial σ hσ)).length := by
    by_contra hge
    have h1 := apply_getElem_permCycleVertices σ (minSingularInitial σ hσ) hi₀_lt
    simp_rw [hi₀_eq, show i₀ + 1 = (permCycleVertices σ (minSingularInitial σ hσ)).length by omega,
      getElem_permCycleStd_last, hmin] at h1
    exact (not_lt_of_gt hv₁_lt_w) (h1 ▸ hidi.lt_apply)
  have hfa : minSingularityPoint σ hσ ≤
      (permCycleVertices σ (minSingularInitial σ hσ))[i₀ + 1] := by
    rw [getElem_permCycleVertices_succ σ _ hi₀1_lt, hi₀_eq]; exact hidi.lt_apply.le
  have hfk : (permCycleStd σ (minSingularInitial σ hσ))[
      (permCycleVertices σ (minSingularInitial σ hσ)).length]'(by
      rw [length_permCycleStd, ← length_permCycleVertices]; omega) <
      minSingularityPoint σ hσ := by rw [getElem_permCycleStd_last, hmin]; exact hv₁_lt_w
  obtain ⟨k, hk_lt, hika, _, hσuq_lt_w, hw_lt_uq⟩ := exists_downStep_in_permCycleStd hσ hi₀_lt
    hi₀_eq (Nat.lt_succ_self i₀) hi₀1_lt le_rfl hfa hfk
  refine ⟨(permCycleVertices σ (minSingularInitial σ hσ))[k],
    ⟨⟨⟨i₀, hi₀_lt⟩, ⟨k, hk_lt⟩, Fin.mk_lt_mk.mpr (by omega), hi₀_eq, rfl⟩,
      hσuq_lt_w, hw_lt_uq⟩, fun u ⟨⟨⟨i₁, hi₁_lt⟩, ⟨j₁, hj₁_lt⟩, hi₁j₁, hi₁_eq, hj₁_eq⟩,
        hσu, hu⟩ ↦ ?_⟩
  have hi₁_eq' : (permCycleVertices σ (minSingularInitial σ hσ))[i₁] =
      minSingularityPoint σ hσ := hi₁_eq
  have hj₁_eq' : (permCycleVertices σ (minSingularInitial σ hσ))[j₁] = u := hj₁_eq
  have hj₁_gt : i₀ < j₁ :=
    (hnodup.getElem_inj_iff.mp (hi₁_eq'.trans hi₀_eq.symm)) ▸ (hi₁j₁ : i₁ < j₁)
  by_contra hne
  rcases lt_or_gt_of_ne (fun h ↦ hne (by rw [← hj₁_eq']; congr 1) : j₁ ≠ k) with hlt | hgt
  · exact no_two_downSteps_of_minSingularityPoint hσ hlt hk_lt (hj₁_eq' ▸ hσu) (hj₁_eq' ▸ hu)
      (Or.inl (by
        rw [getElem_permCycleVertices_succ σ _ (by omega), hj₁_eq']; exact hσu.trans hw_lt_uq))
  · exact no_two_downSteps_of_minSingularityPoint hσ hgt hj₁_lt hσuq_lt_w hw_lt_uq (Or.inl (by
      rw [getElem_permCycleVertices_succ σ _ (by omega), hj₁_eq']; exact hσuq_lt_w.trans hu))

/-- The unique vertex `u_q` along `v₁`'s cycle after `w` satisfying `σ u_q < w < u_q` in Case 2. -/
noncomputable def case2SwapVertex (σ : Equiv.Perm V) (hσ : IsComplex σ)
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) : V :=
  (@existsUnique_downStep_case2 V _ _ σ hσ hnot).exists.choose

/-- Specification of `case2SwapVertex`. -/
theorem case2SwapVertex_spec {σ : Equiv.Perm V} {hσ : IsComplex σ}
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    (∃ i j : Fin (permCycleVertices σ (minSingularInitial σ hσ)).length,
      i < j ∧
      (permCycleVertices σ (minSingularInitial σ hσ))[i] = minSingularityPoint σ hσ ∧
      (permCycleVertices σ (minSingularInitial σ hσ))[j] = case2SwapVertex σ hσ hnot) ∧
    σ (case2SwapVertex σ hσ hnot) < minSingularityPoint σ hσ ∧
    minSingularityPoint σ hσ < case2SwapVertex σ hσ hnot :=
  (@existsUnique_downStep_case2 V _ _ σ hσ hnot).exists.choose_spec

/-- Any vertex satisfying the Case 2 down-step predicate equals `case2SwapVertex`. -/
theorem case2SwapVertex_eq {σ : Equiv.Perm V} {hσ : IsComplex σ}
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ))
    {u : V} (hu :
      (∃ i j : Fin (permCycleVertices σ (minSingularInitial σ hσ)).length,
        i < j ∧
        (permCycleVertices σ (minSingularInitial σ hσ))[i] = minSingularityPoint σ hσ ∧
        (permCycleVertices σ (minSingularInitial σ hσ))[j] = u) ∧
      σ u < minSingularityPoint σ hσ ∧ minSingularityPoint σ hσ < u) :
    u = case2SwapVertex σ hσ hnot :=
  (existsUnique_downStep_case2 hnot).unique hu (case2SwapVertex_spec hnot)

/-- In Case 2, `case2SwapVertex σ hσ hnot` lies in the same cycle of `σ` as
`minSingularInitial σ hσ`. -/
theorem case2SwapVertex_sameCycle {σ : Equiv.Perm V} {hσ : IsComplex σ}
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    σ.SameCycle (minSingularInitial σ hσ) (case2SwapVertex σ hσ hnot) := by
  obtain ⟨⟨_, j, _, _, hj_eq⟩, _⟩ := case2SwapVertex_spec hnot
  rw [← hj_eq]; exact mem_permCycleVertices_iff.mp (List.getElem_mem j.isLt)

/-- In Case 2, the suffix of `permCycleStd σ (minSingularInitial σ hσ)` starting at
`case2SwapVertex σ hσ hnot` is a strictly decreasing path. -/
theorem case2SwapVertex_isDecreasingPath_drop {σ : Equiv.Perm V} {hσ : IsComplex σ}
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    ∃ j : Fin (permCycleVertices σ (minSingularInitial σ hσ)).length,
      (permCycleVertices σ (minSingularInitial σ hσ))[j] = case2SwapVertex σ hσ hnot ∧
      IsDecreasingPath ((permCycleStd σ (minSingularInitial σ hσ)).drop (j : ℕ)) := by
  let L := permCycleVertices σ (minSingularInitial σ hσ)
  let S := permCycleStd σ (minSingularInitial σ hσ)
  have hL_len : L.length = (permCycleVertices σ (minSingularInitial σ hσ)).length := rfl
  have hS_len : S.length = (permCycleStd σ (minSingularInitial σ hσ)).length := rfl
  obtain ⟨⟨⟨i₀, hi₀_lt⟩, ⟨j, hj_lt⟩, hij, hi₀_eq, hj_eq⟩, hσuq, huq⟩ := case2SwapVertex_spec hnot
  have hi₀_lt' : i₀ < L.length := hi₀_lt; have hj_lt' : j < L.length := hj_lt
  have hi₀_eq' : L[i₀] = minSingularityPoint σ hσ := hi₀_eq
  have hj_eq' : L[j] = case2SwapVertex σ hσ hnot := hj_eq
  have hij' : i₀ < j := hij; have hmin := cycleMin_minSingularInitial σ hσ
  have hnodup := permCycleVertices_nodup σ (minSingularInitial σ hσ)
  have hlen_S : S.length = L.length + 1 := by
    rw [hS_len, length_permCycleStd, length_permCycleVertices]
  have hlt_w_after : ∀ {r : ℕ} (hjr : j < r) (hr : r < L.length),
      L[r] < minSingularityPoint σ hσ := by
    intro r hjr hr; by_contra hnot_lt
    obtain ⟨s, hs_lt, _, _, hσs_lt_w, hw_lt_s⟩ := exists_downStep_in_permCycleStd hσ hi₀_lt'
      hi₀_eq' (lt_trans hij' hjr) hr le_rfl (not_lt.mp hnot_lt)
      (by rw [getElem_permCycleStd_last, hmin]
          exact minSingularInitial_lt_minSingularityPoint σ hσ)
    have hu_eq : L[s] = case2SwapVertex σ hσ hnot := case2SwapVertex_eq hnot
      ⟨⟨⟨i₀, hi₀_lt'⟩, ⟨s, hs_lt⟩, Fin.mk_lt_mk.mpr (by omega), hi₀_eq', rfl⟩, hσs_lt_w, hw_lt_s⟩
    have := hnodup.getElem_inj_iff.mp (hu_eq.trans hj_eq'.symm); omega
  have hdec_step : ∀ {r : ℕ} (hjr : j ≤ r) (hr : r + 1 < S.length),
      (S[r + 1]'hr) < (S[r]'(Nat.lt_of_succ_lt hr)) := by
    intro r hjr hr; have hr_lt_L : r < L.length := by omega
    rw [getElem_permCycleStd_of_lt σ (minSingularInitial σ hσ) hr_lt_L]
    rcases eq_or_lt_of_le hjr with rfl | hjr_lt
    · rw [← apply_getElem_permCycleVertices σ _ hj_lt', hj_eq']; exact hσuq.trans huq
    · rcases eq_or_lt_of_le (show r + 1 ≤ L.length by omega) with hr1_eq | hr1_lt
      · simp_rw [hr1_eq]; rw [getElem_permCycleStd_last, hmin]
        have h0_lt := length_permCycleVertices_pos σ (minSingularInitial σ hσ)
        have hne_0 : L[r] ≠ minSingularInitial σ hσ := fun heq ↦ by
          have := hnodup.getElem_inj_iff.mp
            (heq.trans (by rw [getElem_permCycleVertices_zero, hmin])); omega
        exact lt_of_le_of_ne (hmin.symm.trans_le (cycleMin_le
          (mem_permCycleVertices_iff.mp (List.getElem_mem hr_lt_L)))) hne_0.symm
      · have hr_lt_w := hlt_w_after hjr_lt hr_lt_L
        by_contra hge
        have hr_lt_σr : L[r] < σ (L[r]) := by
          rw [← getElem_permCycleVertices_succ σ _ hr1_lt]
          exact lt_of_le_of_ne ((getElem_permCycleStd_of_lt σ _ hr1_lt) ▸ not_lt.mp hge)
            fun heq ↦ by have := hnodup.getElem_inj_iff.mp heq; omega
        exact no_two_downSteps_of_minSingularityPoint hσ hjr_lt hr_lt_L (hj_eq' ▸ hσuq)
          (hj_eq' ▸ huq) (Or.inr hr_lt_σr)
  refine ⟨⟨j, hj_lt'⟩, hj_eq', (isDecreasingPath_iff).mpr ⟨by simp; omega, ?_⟩⟩
  rw [List.isChain_iff_getElem]; intro r hr
  dsimp only at hr; rw [List.length_drop] at hr
  simpa [S, List.length_drop, List.getElem_drop, Nat.add_assoc] using
    hdec_step (r := j + r) (by omega) (by omega)

/-- In Case 2, `case2SwapVertex σ hσ hnot` belongs to every maximal decreasing suffix. -/
theorem case2SwapVertex_mem_maximalDecreasingSuffix {σ : Equiv.Perm V} {hσ : IsComplex σ}
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ))
    {p : List V} (hp_suf : p <:+ permCycleStd σ (minSingularInitial σ hσ))
    (hp_max : ∀ q : List V,
      q <:+ permCycleStd σ (minSingularInitial σ hσ) → IsDecreasingPath q → q.length ≤ p.length) :
    case2SwapVertex σ hσ hnot ∈ p := by
  set S := permCycleStd σ (minSingularInitial σ hσ)
  obtain ⟨⟨j, hj_lt⟩, hj_eq, hdec⟩ := case2SwapVertex_isDecreasingPath_drop hnot
  have hlen_drop : (S.drop j).length ≤ p.length := hp_max (S.drop j) (List.drop_suffix _ _) hdec
  rcases hp_suf with ⟨t, ht⟩
  have hdrop_p : S.drop t.length = p := by rw [← ht, List.drop_left]
  have hlen_S : S.length = t.length + p.length := by rw [← ht, List.length_append]
  have hj_lt_S : j < S.length := by rw [length_permCycleStd, ← length_permCycleVertices]; omega
  have hlen_drop_eq : (S.drop j).length = S.length - j := List.length_drop
  have ht_le_j : t.length ≤ j := by omega
  have hget_mem : S[j]'hj_lt_S ∈ S.drop t.length :=
    List.mem_iff_getElem.mpr ⟨j - t.length, by rw [List.length_drop]; omega,
      by rw [List.getElem_drop]; congr 1; omega⟩
  rw [hdrop_p] at hget_mem
  exact (by rw [getElem_permCycleStd_of_lt σ _ hj_lt]; exact hj_eq :
    S[j]'hj_lt_S = case2SwapVertex σ hσ hnot) ▸ hget_mem

end Case2

end

end LinearSubdigraph

end Papers.arxiv_2204_03367
