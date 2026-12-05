module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Properties of symbolic powers of edge ideals of weighted oriented graphs", arXiv:2205.03765,
   https://arxiv.org/abs/2205.03765v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03765.NaturallyOrientedPaths

import Mathlib.Data.Fin.VecNotation

/-!
# Single-Common-Sink Oriented Paths: Sound Lemmas and Refutations

Formalizes arm symmetry, the arm-restriction maximal strong vertex cover lemma (`\label{pathD1}`,
Lemma 5.2), the weight-drop obstruction (`\label{path5r}`, Lemma 5.4), and Remark 5.6 (trivial-arm
edge-flip equivalence) for `commonSinkPathOne m n`, together with a standard-Lean-axioms refutation
on `commonSinkPathOne 3 3` with weights `![1, 2, 3, 1, 2, 2, 1]` at `s = 9` disproving Theorems
`\label{path5}` (5.3), `\label{path6}` (5.5), `\label{path6.}` (5.11 (3)), and `\label{path6r}`
(5.12 (3)).

## Main declarations

- **Symmetry and arm subsets**: `commonSinkPathOneSwapIso`, `rightArmOneSet`, `leftArmOneSet`.
- **Maximal strong vertex cover restriction**:
  `sinkVertexOne_mem_of_isMaximalStrongVertexCover`,
  `isMaximalStrongVertexCover_rightArm_of_commonSinkPathOne`,
  `isMaximalStrongVertexCover_leftArm_of_commonSinkPathOne`.
- **Weight-drop obstruction**:
  `assocSymbolicPow_ne_pow_of_commonSinkPathOne_drop`.
- **Trivial-arm edge-flip equivalence**:
  `assocSymbolicPow_commonSinkPathOne_eq_pow_iff_of_trivialRightArm`,
  `assocSymbolicPow_commonSinkPathOne_eq_pow_iff_of_trivialLeftArm`.
- **Counterexample and refutations**: `refutePathOneWeight`,
  `commonSinkPathOne_three_three_satisfies_path5_hypotheses`,
  `assocSymbolicPow_nine_ne_pow_refutePathOne`, `not_theorem_path5`, `not_theorem_path6`,
  `not_theorem_path6_dot_part3`, `not_theorem_path6r_part3`.

## Source correspondence

Formalizes Lemma 5.2, Lemma 5.4, and Remark 5.6 (trivial-arm
edge-flip equivalence), and disproves Theorem 5.3, Theorem 5.5,
Theorem 5.11 (3), and Theorem 5.12 (3) of Mousumi Mandal and
Dipak Kumar Pradhan, *Properties of symbolic powers of edge ideals of weighted oriented graphs*,
`arXiv:2205.03765v1`.

## Source formalization notes

- Theorem 5.3, Theorem 5.5, Theorem 5.11 (3),
  and Theorem 5.12 (3) in `arXiv:2205.03765v1` are false on
  `commonSinkPathOne 3 3` with weights `refutePathOneWeight = ![1, 2, 3, 1, 2, 2, 1]`, where the
  monomial with exponent `(0, 2, 6, 6, 6, 2, 0)` belongs to `I(D)^{(9)} \ I(D)^9`.
-/

public section

namespace Papers.arxiv_2205_03765

/-! ### 1. Symmetry and arm vertex subsets of `commonSinkPathOne` -/

section ArmSymmetry

/-- Digraph isomorphism swapping the left and right arms of `commonSinkPathOne m n` while fixing
the common sink `sinkVertexOne`. -/
def commonSinkPathOneSwapIso (m n : ℕ) :
    (commonSinkPathOne m n).Iso (commonSinkPathOne n m) where
  toFun u := ⟨m + n - u.val, by omega⟩
  invFun v := ⟨m + n - v.val, by omega⟩
  left_inv u := Fin.ext (by dsimp; omega)
  right_inv v := Fin.ext (by dsimp; omega)
  map_rel_iff' := by
    intro u v; simp only [commonSinkPathOne_adj]; dsimp; constructor <;> intro h <;> omega

@[simp] theorem val_commonSinkPathOneSwapIso (m n : ℕ) (u : Fin (m + 1 + n)) :
    (commonSinkPathOneSwapIso m n u).val = m + n - u.val := Eq.refl _

@[simp] theorem commonSinkPathOneSwapIso_symm_apply (m n : ℕ) (v : Fin (n + 1 + m)) :
    (commonSinkPathOneSwapIso m n).symm v = commonSinkPathOneSwapIso n m v :=
  Fin.ext (by dsimp [commonSinkPathOneSwapIso]; omega)

@[simp] theorem commonSinkPathOneSwapIso_self (m n : ℕ) (v : Fin (n + 1 + m)) :
    commonSinkPathOneSwapIso m n (commonSinkPathOneSwapIso n m v) = v :=
  Fin.ext (by simp; omega)

@[simp] theorem commonSinkPathOneSwapIso_yVertexOne (m n : ℕ) (i : Fin m) :
    commonSinkPathOneSwapIso m n (yVertexOne m n i) = xVertexOne n m i :=
  Fin.ext (by simp; omega)

@[simp] theorem commonSinkPathOneSwapIso_xVertexOne (m n : ℕ) (j : Fin n) :
    commonSinkPathOneSwapIso m n (xVertexOne m n j) = yVertexOne n m j :=
  Fin.ext (by simp; omega)

@[simp] theorem commonSinkPathOneSwapIso_sinkVertexOne (m n : ℕ) :
    commonSinkPathOneSwapIso m n (sinkVertexOne m n) = sinkVertexOne n m :=
  Fin.ext (by simp)

/-- Vertex set `{x_1, …, x_n}` of the right arm of `commonSinkPathOne m n`. -/
def rightArmOneSet (m n : ℕ) : Set (Fin (m + 1 + n)) := Set.range (xVertexOne m n)

lemma rightArmOneSet_def (m n : ℕ) :
    rightArmOneSet m n = Set.range (xVertexOne m n) := Eq.refl _

@[simp, grind =] theorem mem_rightArmOneSet_iff (m n : ℕ) (v : Fin (m + 1 + n)) :
    v ∈ rightArmOneSet m n ↔ m < v.val := by
  rw [rightArmOneSet_def, Set.mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ by rw [← hj, val_xVertexOne]; omega,
    fun hv ↦ ⟨⟨m + n - v.val, by omega⟩, Fin.ext (by simp; omega)⟩⟩

/-- Vertex set `{y_1, …, y_m}` of the left arm of `commonSinkPathOne m n`. -/
def leftArmOneSet (m n : ℕ) : Set (Fin (m + 1 + n)) := Set.range (yVertexOne m n)

lemma leftArmOneSet_def (m n : ℕ) :
    leftArmOneSet m n = Set.range (yVertexOne m n) := Eq.refl _

@[simp, grind =] theorem mem_leftArmOneSet_iff (m n : ℕ) (v : Fin (m + 1 + n)) :
    v ∈ leftArmOneSet m n ↔ v.val < m := by
  rw [leftArmOneSet_def, Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, val_yVertexOne]; exact i.isLt,
    fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext (val_yVertexOne m n ⟨v.val, hv⟩)⟩⟩

private lemma isWeightedOrientedGraph_swap {m n : ℕ} {w : Fin (m + 1 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathOne m n) w) :
    IsWeightedOrientedGraph (commonSinkPathOne n m)
      (fun v ↦ w (commonSinkPathOneSwapIso n m v)) := by
  rw [isWeightedOrientedGraph_iff]
  refine ⟨isOriented_commonSinkPathOne n m, fun _ ↦ hD.one_le_weight _, fun v hv ↦
    hD.weight_eq_one_of_isSource ?_⟩
  rw [← commonSinkPathOneSwapIso_symm_apply]
  exact (Digraph.Iso.isSource_iff (commonSinkPathOneSwapIso m n).symm).mpr hv

private lemma isStrongVertexCover_preimage_iso {V₁ V₂ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} (φ : D₁.Iso D₂) {w₁ : V₁ → ℕ} {w₂ : V₂ → ℕ}
    (hw : ∀ u : V₁, w₁ u = w₂ (φ u)) {C : Set V₂} :
    IsStrongVertexCover D₁ w₁ (φ ⁻¹' C) ↔ IsStrongVertexCover D₂ w₂ C := by
  have hvc : IsVertexCover D₁ (φ ⁻¹' C) ↔ IsVertexCover D₂ C := by
    simp only [isVertexCover_iff]
    exact ⟨fun h _ _ huv ↦ by simpa using h (φ.symm.map_rel_iff.mpr huv),
      fun h _ _ huv ↦ h (φ.map_rel_iff.mpr huv)⟩
  have hL1 : ∀ u : V₁, u ∈ coverL1 D₁ (φ ⁻¹' C) ↔ φ u ∈ coverL1 D₂ C := fun u ↦ by
    simp only [mem_coverL1_iff, Set.mem_preimage]
    exact ⟨fun ⟨hu, y, huy, hy⟩ ↦ ⟨hu, φ y, φ.map_rel_iff.mpr huy, hy⟩,
      fun ⟨hu, y, huy, hy⟩ ↦ ⟨hu, φ.symm y, φ.map_rel_iff.mp (by simpa using huy),
        by simpa using hy⟩⟩
  have hL3 : ∀ u : V₁, u ∈ coverL3 D₁ (φ ⁻¹' C) ↔ φ u ∈ coverL3 D₂ C := fun u ↦ by
    simp only [mem_coverL3_iff, Set.mem_preimage]
    refine and_congr_right fun _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦
        ⟨fun y hy ↦ by simpa using h₁ (φ.symm y) (φ.map_rel_iff.mp (by simpa using hy)),
          fun y hy ↦ by simpa using h₂ (φ.symm y) (φ.map_rel_iff.mp (by simpa using hy))⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨fun y hy ↦ h₁ (φ y) (φ.map_rel_iff.mpr hy),
        fun y hy ↦ h₂ (φ y) (φ.map_rel_iff.mpr hy)⟩⟩
  have hsvc : ∀ u : V₁, IsSVCSupported D₁ w₁ (φ ⁻¹' C) u ↔ IsSVCSupported D₂ w₂ C (φ u) :=
    fun u ↦ by
    simp only [isSVCSupported_iff, coverL2_union_coverL3_eq, Set.mem_sdiff, Set.mem_preimage]
    exact ⟨fun ⟨y, hyu, ⟨hyC, hy1⟩, hwy⟩ ↦ ⟨φ y, φ.map_rel_iff.mpr hyu, ⟨hyC, mt (hL1 y).mpr hy1⟩,
        hw y ▸ hwy⟩,
      fun ⟨y, hyu, ⟨hyC, hy1⟩, hwy⟩ ↦ ⟨φ.symm y, φ.map_rel_iff.mp (by simpa using hyu),
        ⟨by simpa using hyC, fun h ↦ hy1 (by simpa using (hL1 (φ.symm y)).mp h)⟩,
        by rw [hw (φ.symm y)]; simpa using hwy⟩⟩
  simp only [isStrongVertexCover_iff, hvc]
  exact and_congr_right fun _ ↦ ⟨fun h x hx ↦ by
      simpa using (hsvc (φ.symm x)).mp (h ((hL3 (φ.symm x)).mpr (by simpa using hx))),
    fun h u hu ↦ (hsvc u).mpr (h ((hL3 u).mp hu))⟩

private lemma isMaximalStrongVertexCover_preimage_iso {V₁ V₂ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} (φ : D₁.Iso D₂) {w₁ : V₁ → ℕ} {w₂ : V₂ → ℕ}
    (hw : ∀ u : V₁, w₁ u = w₂ (φ u)) {C : Set V₂} :
    IsMaximalStrongVertexCover D₁ w₁ (φ ⁻¹' C) ↔ IsMaximalStrongVertexCover D₂ w₂ C := by
  refine ⟨fun h ↦ isMaximalStrongVertexCover_iff.mpr ⟨(isStrongVertexCover_preimage_iso φ hw).mp
      h.isStrongVertexCover, fun C' hC' hsub x hx ↦ by
        simpa using h.subset_of_subset ((isStrongVertexCover_preimage_iso φ hw).mpr hC')
          (fun _ hu ↦ hsub hu) (a := φ.symm x) (by simpa using hx)⟩,
    fun h ↦ isMaximalStrongVertexCover_iff.mpr ⟨(isStrongVertexCover_preimage_iso φ hw).mpr
      h.isStrongVertexCover, fun C' hC' hsub u hu ↦ ?_⟩⟩
  have hpre : φ ⁻¹' (φ.symm ⁻¹' C') = C' := by ext z; simp
  exact h.subset_of_subset ((isStrongVertexCover_preimage_iso φ hw).mp (hpre.symm ▸ hC'))
    (fun y hy ↦ by simpa using hsub (a := φ.symm y) (by simpa using hy)) (by simpa using hu)

end ArmSymmetry

/-! ### 2. Lemma 5.2: common sink membership and arm restriction -/

section LemmaPathD1

private lemma inducedWeight_rightArm_eq {m n : ℕ} {w : Fin (m + 1 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathOne m n) w) (u : rightArmOneSet m n) :
    inducedWeight (commonSinkPathOne m n) w (rightArmOneSet m n) u = w u.1 := by
  by_cases hsrc : ((commonSinkPathOne m n).induce (rightArmOneSet m n)).IsSource u
  · rw [inducedWeight_of_isSource hsrc]
    symm; refine hD.weight_eq_one_of_isSource (Digraph.isSource_iff.mpr fun z hzu ↦ ?_)
    have hu : m < u.1.val := (mem_rightArmOneSet_iff m n u.1).mp u.2
    exact hsrc.not_adj ⟨z,
      (mem_rightArmOneSet_iff m n z).mpr (by rw [commonSinkPathOne_adj] at hzu; omega)⟩
      (Digraph.induce_adj.mpr hzu)
  · exact inducedWeight_of_not_isSource hsrc

/-- First half of Lemma 5.2: under the nontrivial-weight suffix condition on both
arms of `commonSinkPathOne m n`, every maximal strong vertex cover `C` contains `sinkVertexOne m n`.
-/
theorem sinkVertexOne_mem_of_isMaximalStrongVertexCover {m n : ℕ} {w : Fin (m + 1 + n) → ℕ}
    (_hD : IsWeightedOrientedGraph (commonSinkPathOne m n) w)
    (_hwz : w (sinkVertexOne m n) = 1)
    {l : Fin m} (_hl₀ : 0 < l.val) (hl₁ : l.val + 1 < m)
    {k : Fin n} (_hk₀ : 0 < k.val) (hk₁ : k.val + 1 < n)
    (hnt : nontrivialWeightVertices w =
      {v | (∃ i : Fin m, l ≤ i ∧ v = yVertexOne m n i) ∨
        (∃ j : Fin n, k ≤ j ∧ v = xVertexOne m n j)})
    {C : Set (Fin (m + 1 + n))} (hC : IsMaximalStrongVertexCover (commonSinkPathOne m n) w C) :
    sinkVertexOne m n ∈ C := by
  by_contra hz
  let D := commonSinkPathOne m n; let z₁ := sinkVertexOne m n
  let ym := yVertexOne m n ⟨m - 1, by omega⟩; let ym1 := yVertexOne m n ⟨m - 2, by omega⟩
  let xn := xVertexOne m n ⟨n - 1, by omega⟩; let xn1 := xVertexOne m n ⟨n - 2, by omega⟩
  have hymz : D.Adj ym z₁ := by simp [D, ym, z₁]; omega
  have hxnz : D.Adj xn z₁ := by simp [D, xn, z₁]; omega
  have hym1m : D.Adj ym1 ym := by simp [D, ym1, ym]; omega
  have hxn1n : D.Adj xn1 xn := by simp [D, xn1, xn]; omega
  have hymC : ym ∈ C := (hC.isVertexCover.mem_or_mem hymz).resolve_right hz
  have hxnC : xn ∈ C := (hC.isVertexCover.mem_or_mem hxnz).resolve_right hz
  have hw_ym : 2 ≤ w ym := by
    rw [← mem_nontrivialWeightVertices_iff, hnt]
    exact .inl ⟨⟨m - 1, by omega⟩, by change l.val ≤ m - 1; omega, rfl⟩
  have hw_ym1 : 2 ≤ w ym1 := by
    rw [← mem_nontrivialWeightVertices_iff, hnt]
    exact .inl ⟨⟨m - 2, by omega⟩, by change l.val ≤ m - 2; omega, rfl⟩
  have hw_xn1 : 2 ≤ w xn1 := by
    rw [← mem_nontrivialWeightVertices_iff, hnt]
    exact .inr ⟨⟨n - 2, by omega⟩, by change k.val ≤ n - 2; omega, rfl⟩
  let C' : Set (Fin (m + 1 + n)) := C ∪ {z₁}
  have hC'_str : IsStrongVertexCover D w C' := isStrongVertexCover_iff.mpr
    ⟨isVertexCover_iff.mpr fun _ _ huv ↦ (hC.isVertexCover.mem_or_mem huv).imp .inl .inl,
      fun v hv ↦ by
      by_cases hvz : v = z₁
      · subst hvz
        refine isSVCSupported_iff.mpr ⟨ym, hymz, (coverL2_union_coverL3_eq D C').symm ▸
          ⟨.inl hymC, fun h1 ↦ ?_⟩, hw_ym⟩
        obtain ⟨_, u, hymu, hu⟩ := mem_coverL1_iff.mp h1
        exact hu ((Fin.ext (by simp [D, ym, z₁] at hymu ⊢; omega) : u = z₁) ▸ .inr rfl)
      · by_cases hvym : v = ym
        · subst hvym
          refine isSVCSupported_iff.mpr ⟨ym1, hym1m, (coverL2_union_coverL3_eq D C').symm ▸
            ⟨(mem_coverL3_iff.mp hv).2.2 ym1 hym1m, fun h1 ↦ ?_⟩, hw_ym1⟩
          obtain ⟨_, u, hym1u, hu⟩ := mem_coverL1_iff.mp h1
          exact hu ((Fin.ext (by simp [D, ym1, ym] at hym1u ⊢; omega) : u = ym) ▸ .inl hymC)
        · by_cases hvxn : v = xn
          · subst hvxn
            refine isSVCSupported_iff.mpr ⟨xn1, hxn1n, (coverL2_union_coverL3_eq D C').symm ▸
              ⟨(mem_coverL3_iff.mp hv).2.2 xn1 hxn1n, fun h1 ↦ ?_⟩, hw_xn1⟩
            obtain ⟨_, u, hxn1u, hu⟩ := mem_coverL1_iff.mp h1
            exact hu ((Fin.ext (by simp [D, xn1, xn] at hxn1u ⊢; omega) : u = xn) ▸ .inl hxnC)
          · have hne_adj : ∀ u : Fin (m + 1 + n), (D.Adj v u ∨ D.Adj u v) → u ≠ z₁ := by
              intro u hadj rfl
              rcases hadj with hvu | huv
              · simp only [D, commonSinkPathOne_adj, z₁, val_sinkVertexOne] at hvu
                rcases hvu with ⟨_, _⟩ | ⟨_, _⟩
                · exact hvym (Fin.ext (by simp [ym]; omega))
                · exact hvxn (Fin.ext (by simp [xn]; omega))
              · exact isSink_sinkVertexOne m n v huv
            have hv₃ : v ∈ coverL3 D C := mem_coverL3_iff.mpr
              ⟨(mem_coverL3_iff.mp hv).1.resolve_right hvz,
                fun u hvu ↦
                  ((mem_coverL3_iff.mp hv).2.1 u hvu).resolve_right (hne_adj u (.inl hvu)),
                fun u huv ↦
                  ((mem_coverL3_iff.mp hv).2.2 u huv).resolve_right (hne_adj u (.inr huv))⟩
            exact (IsSVCSupported.mono_cover Set.subset_union_left hv₃
              (hC.isStrongVertexCover.isSVCSupported hv₃)).2⟩
  exact hz (hC.subset_of_subset hC'_str Set.subset_union_left (.inr rfl))

/-- **Lemma 5.2**: under the nontrivial-weight suffix condition on both arms of
`commonSinkPathOne m n`, restricting any maximal strong vertex cover `C` to the right arm
`rightArmOneSet m n` yields a maximal strong vertex cover of the induced right-arm path. -/
theorem isMaximalStrongVertexCover_rightArm_of_commonSinkPathOne {m n : ℕ}
    {w : Fin (m + 1 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathOne m n) w)
    (hwz : w (sinkVertexOne m n) = 1)
    {l : Fin m} (hl₀ : 0 < l.val) (hl₁ : l.val + 1 < m)
    {k : Fin n} (hk₀ : 0 < k.val) (hk₁ : k.val + 1 < n)
    (hnt : nontrivialWeightVertices w =
      {v | (∃ i : Fin m, l ≤ i ∧ v = yVertexOne m n i) ∨
        (∃ j : Fin n, k ≤ j ∧ v = xVertexOne m n j)})
    {C : Set (Fin (m + 1 + n))} (hC : IsMaximalStrongVertexCover (commonSinkPathOne m n) w C) :
    IsMaximalStrongVertexCover ((commonSinkPathOne m n).induce (rightArmOneSet m n))
      (inducedWeight (commonSinkPathOne m n) w (rightArmOneSet m n))
      {u : rightArmOneSet m n | u.1 ∈ C} := by
  let D := commonSinkPathOne m n; let T := rightArmOneSet m n
  let D₁ := D.induce T; let w₁ := inducedWeight D w T; let C₁ : Set T := {u : T | u.1 ∈ C}
  have hzC : sinkVertexOne m n ∈ C :=
    sinkVertexOne_mem_of_isMaximalStrongVertexCover hD hwz hl₀ hl₁ hk₀ hk₁ hnt hC
  have hC₁_str : IsStrongVertexCover D₁ w₁ C₁ := isStrongVertexCover_iff.mpr
    ⟨hC.isVertexCover.induce T, fun u hu₃ ↦ by
      have huT : m < u.1.val := (mem_rightArmOneSet_iff m n u.1).mp u.2
      have hu₃_D : u.1 ∈ coverL3 D C := mem_coverL3_iff.mpr ⟨(mem_coverL3_iff.mp hu₃).1,
        fun v huv ↦ by
          by_cases hvT : v ∈ T
          · exact (mem_coverL3_iff.mp hu₃).2.1 ⟨v, hvT⟩ (Digraph.induce_adj.mpr huv)
          · exact (Fin.ext (by
              rw [mem_rightArmOneSet_iff] at hvT; rw [commonSinkPathOne_adj] at huv
              simp; omega) : v = sinkVertexOne m n) ▸ hzC,
        fun v hvu ↦ (mem_coverL3_iff.mp hu₃).2.2
          ⟨v, (mem_rightArmOneSet_iff m n v).mpr (by rw [commonSinkPathOne_adj] at hvu; omega)⟩
          (Digraph.induce_adj.mpr hvu)⟩
      obtain ⟨y, hyu, hy23, hwy⟩ :=
        isSVCSupported_iff.mp (hC.isStrongVertexCover.isSVCSupported hu₃_D)
      let y' : T := ⟨y,
        (mem_rightArmOneSet_iff m n y).mpr (by rw [commonSinkPathOne_adj] at hyu; omega)⟩
      rw [coverL2_union_coverL3_eq] at hy23
      refine isSVCSupported_iff.mpr ⟨y', Digraph.induce_adj.mpr hyu,
        (coverL2_union_coverL3_eq D₁ C₁).symm ▸ ⟨hy23.1, fun h1 ↦ hy23.2 ?_⟩,
        by dsimp [w₁]; rw [inducedWeight_rightArm_eq hD y']; exact hwy⟩
      obtain ⟨_, v', hyv', hv'⟩ := mem_coverL1_iff.mp h1
      exact mem_coverL1_iff.mpr ⟨hy23.1, v'.1, Digraph.induce_adj.mp hyv', hv'⟩⟩
  refine isMaximalStrongVertexCover_iff.mpr ⟨hC₁_str, fun C₂ hC₂ hsub u hu₂ ↦ ?_⟩
  let C'' : Set (Fin (m + 1 + n)) := C ∪ Subtype.val '' C₂
  have hmem_T : ∀ v : T, v.1 ∈ C'' ↔ v ∈ C₂ := fun v ↦
    ⟨fun h ↦ h.elim (fun hvC ↦ hsub hvC) (fun ⟨w, hw, heq⟩ ↦ Subtype.ext heq ▸ hw),
      fun hv ↦ .inr ⟨v, hv, rfl⟩⟩
  have hmem_notT : ∀ v : Fin (m + 1 + n), v ∉ T → (v ∈ C'' ↔ v ∈ C) := fun v hvT ↦
    ⟨fun h ↦ h.elim id fun ⟨w, _, heq⟩ ↦ (hvT (heq ▸ w.2)).elim, .inl⟩
  have hC''_str : IsStrongVertexCover D w C'' := isStrongVertexCover_iff.mpr
    ⟨isVertexCover_iff.mpr fun _ _ hab ↦ (hC.isVertexCover.mem_or_mem hab).imp .inl .inl,
      fun v hv₃ ↦ by
      by_cases hvT : v ∈ T
      · let v' : T := ⟨v, hvT⟩
        have hv'₃ : v' ∈ coverL3 D₁ C₂ := mem_coverL3_iff.mpr
          ⟨(hmem_T v').mp (mem_coverL3_iff.mp hv₃).1,
            fun a hva ↦
              (hmem_T a).mp ((mem_coverL3_iff.mp hv₃).2.1 a.1 (Digraph.induce_adj.mp hva)),
            fun a hav ↦
              (hmem_T a).mp ((mem_coverL3_iff.mp hv₃).2.2 a.1 (Digraph.induce_adj.mp hav))⟩
        obtain ⟨y', hy'v', hy'23, hwy'⟩ := isSVCSupported_iff.mp (hC₂.isSVCSupported hv'₃)
        rw [inducedWeight_rightArm_eq hD y'] at hwy'; rw [coverL2_union_coverL3_eq] at hy'23
        refine isSVCSupported_iff.mpr ⟨y'.1, Digraph.induce_adj.mp hy'v',
          (coverL2_union_coverL3_eq D C'').symm ▸ ⟨(hmem_T y').mpr hy'23.1, fun h1 ↦ hy'23.2 ?_⟩,
          hwy'⟩
        obtain ⟨_, a, hy'a, haC''⟩ := mem_coverL1_iff.mp h1
        by_cases haT : a ∈ T
        · exact mem_coverL1_iff.mpr ⟨hy'23.1, ⟨a, haT⟩, Digraph.induce_adj.mpr hy'a,
            mt (hmem_T ⟨a, haT⟩).mpr haC''⟩
        · have hy_gt : m < y'.1.val := (mem_rightArmOneSet_iff m n y'.1).mp y'.2
          exact (haC'' (.inl ((Fin.ext (by
            rw [mem_rightArmOneSet_iff] at haT; rw [commonSinkPathOne_adj] at hy'a
            simp; omega) : a = sinkVertexOne m n) ▸ hzC))).elim
      · by_cases hvz : v = sinkVertexOne m n
        · subst hvz
          let ym := yVertexOne m n ⟨m - 1, by omega⟩
          have hymz : D.Adj ym (sinkVertexOne m n) := by simp [D, ym]; omega
          have hw_ym : 2 ≤ w ym := by
            rw [← mem_nontrivialWeightVertices_iff, hnt]
            exact .inl ⟨⟨m - 1, by omega⟩, by change l.val ≤ m - 1; omega, rfl⟩
          refine isSVCSupported_iff.mpr ⟨ym, hymz, (coverL2_union_coverL3_eq D C'').symm ▸
            ⟨(mem_coverL3_iff.mp hv₃).2.2 ym hymz, fun h1 ↦ ?_⟩, hw_ym⟩
          obtain ⟨_, a, hyma, haC''⟩ := mem_coverL1_iff.mp h1
          exact haC'' (.inl ((Fin.ext (by simp [D, ym] at hyma ⊢; omega) : a =
            sinkVertexOne m n) ▸ hzC))
        · have hv_lt : v.val < m := by
            rw [mem_rightArmOneSet_iff] at hvT
            have : v.val ≠ m := fun h ↦ hvz (Fin.ext (h.trans (val_sinkVertexOne m n).symm)); omega
          have hv₃_D : v ∈ coverL3 D C := mem_coverL3_iff.mpr
            ⟨(hmem_notT v hvT).mp (mem_coverL3_iff.mp hv₃).1,
              fun a hva ↦ (hmem_notT a (by
                rw [mem_rightArmOneSet_iff]; rw [commonSinkPathOne_adj] at hva; omega)).mp
                ((mem_coverL3_iff.mp hv₃).2.1 a hva),
              fun a hav ↦ (hmem_notT a (by
                rw [mem_rightArmOneSet_iff]; rw [commonSinkPathOne_adj] at hav; omega)).mp
                ((mem_coverL3_iff.mp hv₃).2.2 a hav)⟩
          exact (IsSVCSupported.mono_cover Set.subset_union_left hv₃_D
            (hC.isStrongVertexCover.isSVCSupported hv₃_D)).2⟩
  exact hC.subset_of_subset hC''_str Set.subset_union_left (.inr ⟨u, hu₂, rfl⟩)

/-- Symmetric counterpart of Lemma 5.2 for the left arm `leftArmOneSet m n`. -/
theorem isMaximalStrongVertexCover_leftArm_of_commonSinkPathOne {m n : ℕ}
    {w : Fin (m + 1 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathOne m n) w)
    (hwz : w (sinkVertexOne m n) = 1)
    {l : Fin m} (hl₀ : 0 < l.val) (hl₁ : l.val + 1 < m)
    {k : Fin n} (hk₀ : 0 < k.val) (hk₁ : k.val + 1 < n)
    (hnt : nontrivialWeightVertices w =
      {v | (∃ i : Fin m, l ≤ i ∧ v = yVertexOne m n i) ∨
        (∃ j : Fin n, k ≤ j ∧ v = xVertexOne m n j)})
    {C : Set (Fin (m + 1 + n))} (hC : IsMaximalStrongVertexCover (commonSinkPathOne m n) w C) :
    IsMaximalStrongVertexCover ((commonSinkPathOne m n).induce (leftArmOneSet m n))
      (inducedWeight (commonSinkPathOne m n) w (leftArmOneSet m n))
      {u : leftArmOneSet m n | u.1 ∈ C} := by
  let φ := commonSinkPathOneSwapIso m n
  let w' : Fin (n + 1 + m) → ℕ := fun v ↦ w (commonSinkPathOneSwapIso n m v)
  have hwφ : ∀ u : Fin (m + 1 + n), w u = w' (φ u) := fun u ↦ by dsimp [w', φ]; simp
  have hD' : IsWeightedOrientedGraph (commonSinkPathOne n m) w' := isWeightedOrientedGraph_swap hD
  have hwz' : w' (sinkVertexOne n m) = 1 := by
    dsimp [w']; rw [commonSinkPathOneSwapIso_sinkVertexOne]; exact hwz
  have hnt' : nontrivialWeightVertices w' =
      {v | (∃ i : Fin n, k ≤ i ∧ v = yVertexOne n m i) ∨
        (∃ j : Fin m, l ≤ j ∧ v = xVertexOne n m j)} := by
    ext v; simp only [mem_nontrivialWeightVertices_iff, Set.mem_ofPred_eq, w']
    rw [← mem_nontrivialWeightVertices_iff, hnt]
    exact ⟨fun h ↦ h.elim
        (fun ⟨i, hi, heq⟩ ↦ .inr ⟨i, hi, by
          rw [← commonSinkPathOneSwapIso_self m n v, heq]
          exact commonSinkPathOneSwapIso_yVertexOne m n i⟩)
        (fun ⟨j, hj, heq⟩ ↦ .inl ⟨j, hj, by
          rw [← commonSinkPathOneSwapIso_self m n v, heq]
          exact commonSinkPathOneSwapIso_xVertexOne m n j⟩),
      fun h ↦ h.elim (fun ⟨i, hi, h⟩ ↦ .inr ⟨i, hi, by subst h; simp⟩)
        (fun ⟨j, hj, h⟩ ↦ .inl ⟨j, hj, by subst h; simp⟩)⟩
  let C' : Set (Fin (n + 1 + m)) := φ.symm ⁻¹' C
  have hC' : IsMaximalStrongVertexCover (commonSinkPathOne n m) w' C' :=
    (isMaximalStrongVertexCover_preimage_iso φ hwφ).mp (by
      have hpre : φ ⁻¹' C' = C := by ext u; simp [C']
      rwa [hpre])
  have hmax := isMaximalStrongVertexCover_rightArm_of_commonSinkPathOne hD' hwz' hk₀ hk₁ hl₀ hl₁
    hnt' hC'
  let ψ : ((commonSinkPathOne m n).induce (leftArmOneSet m n)).Iso
      ((commonSinkPathOne n m).induce (rightArmOneSet n m)) :=
    { toFun := fun u ↦ ⟨φ u.1, (mem_rightArmOneSet_iff n m (φ u.1)).mpr (by
        have hu := (mem_leftArmOneSet_iff m n u.1).mp u.2; simp [φ]; omega)⟩
      invFun := fun v ↦ ⟨φ.symm v.1, (mem_leftArmOneSet_iff m n (φ.symm v.1)).mpr (by
        have hv := (mem_rightArmOneSet_iff n m v.1).mp v.2; simp [φ]; omega)⟩
      left_inv := fun u ↦ Subtype.ext (φ.left_inv u.1)
      right_inv := fun v ↦ Subtype.ext (φ.right_inv v.1)
      map_rel_iff' := by intro a b; simp only [Digraph.induce_adj]; exact φ.map_rel_iff }
  have hwψ : ∀ u : leftArmOneSet m n,
      inducedWeight (commonSinkPathOne m n) w (leftArmOneSet m n) u =
        inducedWeight (commonSinkPathOne n m) w' (rightArmOneSet n m) (ψ u) := fun u ↦ by
    by_cases hs : ((commonSinkPathOne n m).induce (rightArmOneSet n m)).IsSource (ψ u)
    · rw [inducedWeight_of_isSource ((Digraph.Iso.isSource_iff ψ).mp hs),
        inducedWeight_of_isSource hs]
    · rw [inducedWeight_of_not_isSource (mt (Digraph.Iso.isSource_iff ψ).mpr hs),
        inducedWeight_of_not_isSource hs]; exact hwφ u.1
  have hpre_C : ψ ⁻¹' {v : rightArmOneSet n m | v.1 ∈ C'} = {u : leftArmOneSet m n | u.1 ∈ C} := by
    ext u; simp [ψ, C']
  exact hpre_C ▸ (isMaximalStrongVertexCover_preimage_iso ψ hwψ).mpr hmax

end LemmaPathD1

/-! ### 3. Lemma 5.4: weight-drop obstruction -/

section LemmaPath5r

private lemma assocSymbolicPow_ne_pow_of_commonSinkPathOne_left_drop (R : Type*) [CommRing R]
    [IsDomain R] {m n : ℕ} {w : Fin (m + 1 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathOne m n) w)
    {l : Fin m} (hl₀ : 0 < l.val) (hl₂ : l.val + 2 < m)
    (hwl : 2 ≤ w (yVertexOne m n l)) (hwl1 : w (yVertexOne m n ⟨l.val + 1, by omega⟩) = 1) :
    ∃ s : ℕ, 2 ≤ s ∧
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w) s ≠
        MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w ^ s := by
  let p : ℕ := l.val + 4; let T : Set (Fin (m + 1 + n)) := {i | i.val < p}
  let φ : ((commonSinkPathOne m n).induce T).Iso (Digraph.orientedPath p) :=
    { toFun := fun u ↦ ⟨u.1.val, u.2⟩, invFun := fun i ↦ ⟨⟨i.val, by omega⟩, i.isLt⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl), right_inv := fun _ ↦ Fin.ext rfl
      map_rel_iff' := by
        intro a b; simp only [Digraph.induce_adj, commonSinkPathOne_adj, Digraph.orientedPath_adj]
        have ha : a.1.val < p := a.2; have hb : b.1.val < p := b.2; dsimp; omega }
  let w' : Fin p → ℕ := fun i ↦ w ⟨i.val, by omega⟩
  have hD' : IsWeightedOrientedGraph (Digraph.orientedPath p) w' := by
    rw [isWeightedOrientedGraph_iff]
    refine ⟨Digraph.isOriented_orientedPath p, fun _ ↦ hD.one_le_weight _, fun i hi ↦ ?_⟩
    have hi0 : i.val = 0 := by_contra fun hne ↦ hi.not_adj ⟨i.val - 1, by omega⟩
      (by rw [Digraph.orientedPath_adj]; dsimp; omega)
    exact hD.weight_eq_one_of_isSource (Digraph.isSource_iff.mpr fun u hu ↦ by
      rw [commonSinkPathOne_adj] at hu; dsimp at hu; omega)
  have hwφ : ∀ u : T, inducedWeight (commonSinkPathOne m n) w T u = w' (φ u) := fun u ↦ by
    by_cases hsrc : ((commonSinkPathOne m n).induce T).IsSource u
    · rw [inducedWeight_of_isSource hsrc]
      exact (hD'.weight_eq_one_of_isSource ((Digraph.Iso.isSource_iff φ).mpr hsrc)).symm
    · rw [inducedWeight_of_not_isSource hsrc]; rfl
  have hnot_suf : ¬ IsNaturallyOrientedPathSuffixWeight w' := fun hsuf ↦ by
    have h2 := isNaturallyOrientedPathSuffixWeight_iff.mp hsuf
      ⟨l.val, by omega⟩ ⟨l.val + 1, by omega⟩ hl₀ (by dsimp; omega) (by dsimp [p]; omega)
      (by convert hwl using 2; exact Fin.ext (by simp))
    have h1 : w' ⟨l.val + 1, by omega⟩ = 1 := by convert hwl1 using 2; exact Fin.ext (by simp)
    omega
  have hnot_all := mt (assocSymbolicPow_orientedPath_eq_pow_iff R hD').mp hnot_suf
  push Not at hnot_all; obtain ⟨s, hs₂, hne'⟩ := hnot_all
  have hin : (commonSinkPathOne m n).inNeighborSet ⟨p - 2, by omega⟩ ∩
      nontrivialWeightVertices w = ∅ := by
    ext u; simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff, commonSinkPathOne_adj,
      mem_nontrivialWeightVertices_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hu hwu
    have hu_eq : u = yVertexOne m n ⟨l.val + 1, by omega⟩ := Fin.ext (by simp [p] at hu ⊢; omega)
    rw [hu_eq, hwl1] at hwu; omega
  exact ⟨s, hs₂, assocSymbolicPow_ne_pow_of_prefix_path R (n := p) (by omega) (by omega) hD
    (isOrientationOf_commonSinkPathOne m n) hin
    (mt (assocSymbolicPow_eq_pow_iff_of_iso R φ (hD.induce T) hD' hwφ s).mp hne')⟩

/-- **Lemma 5.4**: on `commonSinkPathOne m n` with `w(z₁) = 1`, `w(y_m) ≥ 2`,
and `w(x_n) ≥ 2`, if either arm has an interior weight drop `w ≥ 2` followed by `w = 1`, then
`I(D)^{(s)} ≠ I(D)^s` for some `s ≥ 2`. -/
theorem assocSymbolicPow_ne_pow_of_commonSinkPathOne_drop (R : Type*) [CommRing R] [IsDomain R]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {w : Fin (m + 1 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathOne m n) w)
    (_hwz : w (sinkVertexOne m n) = 1)
    (_hwym : 2 ≤ w (yVertexOne m n ⟨m - 1, by omega⟩))
    (_hwxn : 2 ≤ w (xVertexOne m n ⟨n - 1, by omega⟩))
    (hdrop :
      (∃ (l : Fin m) (_ : 0 < l.val) (hl₂ : l.val + 2 < m),
        2 ≤ w (yVertexOne m n l) ∧ w (yVertexOne m n ⟨l.val + 1, by omega⟩) = 1) ∨
      (∃ (k : Fin n) (_ : 0 < k.val) (hk₂ : k.val + 2 < n),
        2 ≤ w (xVertexOne m n k) ∧ w (xVertexOne m n ⟨k.val + 1, by omega⟩) = 1)) :
    ∃ s : ℕ, 2 ≤ s ∧
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w) s ≠
        MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w ^ s := by
  rcases hdrop with ⟨l, hl₀, hl₂, hwl, hwl1⟩ | ⟨k, hk₀, hk₂, hwk, hwk1⟩
  · exact assocSymbolicPow_ne_pow_of_commonSinkPathOne_left_drop R hD hl₀ hl₂ hwl hwl1
  · let φ := commonSinkPathOneSwapIso m n
    let w' : Fin (n + 1 + m) → ℕ := fun v ↦ w (commonSinkPathOneSwapIso n m v)
    have hwφ : ∀ u : Fin (m + 1 + n), w u = w' (φ u) := fun u ↦ by dsimp [w', φ]; simp
    have hD' : IsWeightedOrientedGraph (commonSinkPathOne n m) w' :=
      isWeightedOrientedGraph_swap hD
    obtain ⟨s, hs₂, hne⟩ := assocSymbolicPow_ne_pow_of_commonSinkPathOne_left_drop R hD' hk₀ hk₂
      (by dsimp [w']; rwa [commonSinkPathOneSwapIso_yVertexOne])
      (by dsimp [w']; rwa [commonSinkPathOneSwapIso_yVertexOne])
    exact ⟨s, hs₂, mt (assocSymbolicPow_eq_pow_iff_of_iso R φ hD hD' hwφ s).mp hne⟩

end LemmaPath5r

/-! ### 4. Remark 5.6: edge-flip equivalence for trivial arms -/

section TrivialArmRemark

/-- **Remark 5.6** (right arm): if `w(z₁) = 1` and all right-arm vertices have weight `1`, reversing
the right-arm edges identifies the weighted edge ideal of `commonSinkPathOne m n` with that of
`Digraph.orientedPath (m + 1 + n)`, preserving symbolic-ordinary power equality for every `s`. -/
theorem assocSymbolicPow_commonSinkPathOne_eq_pow_iff_of_trivialRightArm (R : Type*) [CommRing R]
    {m n : ℕ} {w : Fin (m + 1 + n) → ℕ}
    (_hD : IsWeightedOrientedGraph (commonSinkPathOne m n) w)
    (hwz : w (sinkVertexOne m n) = 1) (hwx : ∀ j : Fin n, w (xVertexOne m n j) = 1) (s : ℕ) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w) s =
        MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w ^ s ↔
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (Digraph.orientedPath (m + 1 + n)) w) s =
        MvPolynomial.weightedEdgeIdeal R (Digraph.orientedPath (m + 1 + n)) w ^ s := by
  have hw_ge : ∀ v : Fin (m + 1 + n), m ≤ v.val → w v = 1 := fun v hv ↦ by
    rcases eq_or_lt_of_le hv with hveq | hvlt
    · exact (Fin.ext (by simp [hveq]) : v = sinkVertexOne m n) ▸ hwz
    · exact (Fin.ext (by simp; omega) : v = xVertexOne m n ⟨m + n - v.val, by omega⟩) ▸
        hwx ⟨m + n - v.val, by omega⟩
  refine assocSymbolicPow_eq_pow_iff_of_edge_flip_trivial R (fun u v huv ↦ ?_) (fun u v huv ↦ ?_) s
  · simp only [commonSinkPathOne_adj, Digraph.orientedPath_adj] at huv ⊢
    exact huv.elim (fun ⟨_, h⟩ ↦ .inl h) (fun ⟨hv, h⟩ ↦ .inr ⟨h, hw_ge u (by omega), hw_ge v hv⟩)
  · simp only [commonSinkPathOne_adj, Digraph.orientedPath_adj] at huv ⊢
    by_cases hu : u.val < m
    · exact .inl (.inl ⟨hu, huv⟩)
    · exact .inr ⟨.inr ⟨by omega, huv⟩, hw_ge u (by omega), hw_ge v (by omega)⟩

/-- **Remark 5.6** (left arm): symmetric reduction when `w(z₁) = 1` and all left-arm vertices
have weight `1`, via `commonSinkPathOneSwapIso`. -/
theorem assocSymbolicPow_commonSinkPathOne_eq_pow_iff_of_trivialLeftArm (R : Type*) [CommRing R]
    [IsDomain R] {m n : ℕ} {w : Fin (m + 1 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathOne m n) w)
    (hwz : w (sinkVertexOne m n) = 1) (hwy : ∀ i : Fin m, w (yVertexOne m n i) = 1) (s : ℕ) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w) s =
        MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w ^ s ↔
      assocSymbolicPow
          (MvPolynomial.weightedEdgeIdeal R (Digraph.orientedPath (n + 1 + m))
            (fun v ↦ w (commonSinkPathOneSwapIso n m v))) s =
        MvPolynomial.weightedEdgeIdeal R (Digraph.orientedPath (n + 1 + m))
          (fun v ↦ w (commonSinkPathOneSwapIso n m v)) ^ s := by
  let φ := commonSinkPathOneSwapIso m n
  let w' : Fin (n + 1 + m) → ℕ := fun v ↦ w (commonSinkPathOneSwapIso n m v)
  have hwφ : ∀ u : Fin (m + 1 + n), w u = w' (φ u) := fun u ↦ by dsimp [w', φ]; simp
  have hD' : IsWeightedOrientedGraph (commonSinkPathOne n m) w' := isWeightedOrientedGraph_swap hD
  exact (assocSymbolicPow_eq_pow_iff_of_iso R φ hD hD' hwφ s).trans
    (assocSymbolicPow_commonSinkPathOne_eq_pow_iff_of_trivialRightArm R hD'
      (by dsimp [w']; rwa [commonSinkPathOneSwapIso_sinkVertexOne])
      (fun i ↦ by dsimp [w']; rw [commonSinkPathOneSwapIso_xVertexOne]; exact hwy i) s)

end TrivialArmRemark

/-! ### 5. Counterexample and Case-2 refutations of Theorems 5.3, 5.5, 5.11 (3), and 5.12 (3) -/

section CounterexampleAndRefutations

/-- Explicit vertex weights `![1, 2, 3, 1, 2, 2, 1]` on `commonSinkPathOne 3 3` refuting Theorems
5.3, 5.5, 5.11 (3), and
5.12 (3) at symbolic power `s = 9`. -/
def refutePathOneWeight : Fin 7 → ℕ := ![1, 2, 3, 1, 2, 2, 1]

lemma refutePathOneWeight_def : refutePathOneWeight = ![1, 2, 3, 1, 2, 2, 1] := Eq.refl _

@[simp] theorem refutePathOneWeight_apply (i : Fin 7) :
    refutePathOneWeight i = (![1, 2, 3, 1, 2, 2, 1] : Fin 7 → ℕ) i := Eq.refl _

private lemma refute_yVertexOne (i : Fin 3) :
    refutePathOneWeight (yVertexOne 3 3 i) = refutePathOneWeight ⟨i.val, by omega⟩ :=
  congrArg refutePathOneWeight (Fin.ext (val_yVertexOne 3 3 i))

private lemma refute_xVertexOne (j : Fin 3) :
    refutePathOneWeight (xVertexOne 3 3 j) = refutePathOneWeight ⟨6 - j.val, by omega⟩ :=
  congrArg refutePathOneWeight (Fin.ext (val_xVertexOne 3 3 j))

private lemma refute_sinkVertexOne : sinkVertexOne 3 3 = (3 : Fin 7) :=
  Fin.ext (val_sinkVertexOne 3 3)

/-- Public non-vacuity witness showing that `(commonSinkPathOne 3 3, refutePathOneWeight)` jointly
satisfies all standing and local hypotheses of Theorem 5.3. -/
theorem commonSinkPathOne_three_three_satisfies_path5_hypotheses :
    IsWeightedOrientedGraph (commonSinkPathOne 3 3) refutePathOneWeight ∧
    (commonSinkPathOne 3 3).IsOrientationOf (SimpleGraph.pathGraph 7) ∧
    (commonSinkPathOne 3 3).toSimpleGraphInclusive.Connected ∧
    refutePathOneWeight (sinkVertexOne 3 3) = 1 ∧
    ∃ (l : Fin 3) (k : Fin 3), 0 < l.val ∧ l.val + 1 < 3 ∧ 0 < k.val ∧ k.val + 1 < 3 ∧
      nontrivialWeightVertices refutePathOneWeight =
        {v | (∃ i : Fin 3, l ≤ i ∧ v = yVertexOne 3 3 i) ∨
          (∃ j : Fin 3, k ≤ j ∧ v = xVertexOne 3 3 j)} := by
  have hD : IsWeightedOrientedGraph (commonSinkPathOne 3 3) refutePathOneWeight := by
    rw [isWeightedOrientedGraph_iff]
    refine ⟨isOriented_commonSinkPathOne 3 3, fun v ↦ by fin_cases v <;> decide, fun v hv ↦ ?_⟩
    fin_cases v
    · rfl
    · exact (hv.not_adj 0 (by simp)).elim
    · exact (hv.not_adj 1 (by simp)).elim
    · exact (hv.not_adj 2 (by simp)).elim
    · exact (hv.not_adj 5 (by simp)).elim
    · exact (hv.not_adj 6 (by simp)).elim
    · rfl
  have hor := isOrientationOf_commonSinkPathOne 3 3
  have hconn : (commonSinkPathOne 3 3).toSimpleGraphInclusive.Connected := by
    rw [hor.toSimpleGraphInclusive_eq]
    have hreach0 : ∀ k : ℕ, (hk : k < 7) → (SimpleGraph.pathGraph 7).Reachable 0 ⟨k, hk⟩ := by
      intro k; induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl 0
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans
          (SimpleGraph.Adj.reachable (by rw [SimpleGraph.pathGraph_adj]; dsimp; omega))
    exact SimpleGraph.Connected.mk fun u v ↦
      (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)
  refine ⟨hD, hor, hconn, by rw [refute_sinkVertexOne]; rfl,
    ⟨1, by omega⟩, ⟨1, by omega⟩, by decide, by decide, by decide, by decide, ?_⟩
  ext v; simp only [mem_nontrivialWeightVertices_iff, Set.mem_ofPred_eq]
  constructor
  · intro hv
    by_cases h1 : v.val = 1
    · exact .inl ⟨1, le_rfl, Fin.ext (by simp; omega)⟩
    · by_cases h2 : v.val = 2
      · exact .inl ⟨2, by decide, Fin.ext (by simp; omega)⟩
      · by_cases h4 : v.val = 4
        · exact .inr ⟨2, by decide, Fin.ext (by simp; omega)⟩
        · by_cases h5 : v.val = 5
          · exact .inr ⟨1, le_rfl, Fin.ext (by simp; omega)⟩
          · fin_cases v <;> simp_all [refutePathOneWeight]
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · rw [refute_yVertexOne]; fin_cases i <;> simp_all [refutePathOneWeight]
    · rw [refute_xVertexOne]; fin_cases j <;> simp_all [refutePathOneWeight]

/-- Public non-vacuity witness showing that `(commonSinkPathOne 3 3, refutePathOneWeight)` jointly
satisfies all standing and local hypotheses of Theorem 5.11 part (3). -/
theorem commonSinkPathOne_three_three_satisfies_path6_dot_part3_hypotheses :
    IsWeightedOrientedGraph (commonSinkPathOne 3 3) refutePathOneWeight ∧
    refutePathOneWeight (sinkVertexOne 3 3) = 1 ∧
    (∃ i : Fin 3, 2 ≤ refutePathOneWeight (xVertexOne 3 3 i)) ∧
    (∃ j : Fin 3, 2 ≤ refutePathOneWeight (yVertexOne 3 3 j)) ∧
    refutePathOneWeight (yVertexOne 3 3 ⟨3 - 1, by omega⟩) ≠ 1 ∧
    refutePathOneWeight (xVertexOne 3 3 ⟨3 - 1, by omega⟩) ≠ 1 := by
  obtain ⟨hD, _, _, hwz, _⟩ := commonSinkPathOne_three_three_satisfies_path5_hypotheses
  exact ⟨hD, hwz, ⟨⟨1, by omega⟩, by rw [refute_xVertexOne]; simp [refutePathOneWeight]⟩,
    ⟨⟨1, by omega⟩, by rw [refute_yVertexOne]; simp [refutePathOneWeight]⟩,
    by rw [refute_yVertexOne]; simp [refutePathOneWeight],
    by rw [refute_xVertexOne]; simp [refutePathOneWeight]⟩

private def refuteLinearWeight (α : Fin 7 →₀ ℕ) : ℕ :=
  3 * α 0 + α 2 + 2 * α 3 + α 4 + α 5 + α 6

private lemma refuteLinearWeight_add (α₁ α₂ : Fin 7 →₀ ℕ) :
    refuteLinearWeight (α₁ + α₂) = refuteLinearWeight α₁ + refuteLinearWeight α₂ := by
  simp only [refuteLinearWeight, Finsupp.add_apply]; omega

private lemma refuteLinearWeight_edge {u v : Fin 7} (huv : (commonSinkPathOne 3 3).Adj u v) :
    3 ≤ refuteLinearWeight (MvPolynomial.weightedEdgeExponent refutePathOneWeight u v) := by
  rw [commonSinkPathOne_adj] at huv
  fin_cases u <;> fin_cases v <;>
    simp_all [refuteLinearWeight, MvPolynomial.weightedEdgeExponent_def]

private lemma refuteLinearWeight_le_of_mem_pow {R : Type*} [CommRing R] (s : ℕ)
    {p : MvPolynomial (Fin 7) R}
    (hp : p ∈ MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne 3 3) refutePathOneWeight ^ s)
    {α : Fin 7 →₀ ℕ} (hα : α ∈ p.support) : 3 * s ≤ refuteLinearWeight α := by
  have h1 : ∀ {q : MvPolynomial (Fin 7) R},
      q ∈ MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne 3 3) refutePathOneWeight →
      ∀ γ : Fin 7 →₀ ℕ, γ ∈ q.support → 3 ≤ refuteLinearWeight γ := by
    intro q hq; rw [MvPolynomial.weightedEdgeIdeal_def] at hq
    refine Submodule.span_induction
      (p := fun q _ ↦ ∀ γ : Fin 7 →₀ ℕ, γ ∈ q.support → 3 ≤ refuteLinearWeight γ)
      ?_ (fun _ h ↦ by simp at h)
      (fun _ _ _ _ hx hy γ h ↦ (Finset.mem_union.mp (MvPolynomial.support_add h)).elim
        (hx γ) (hy γ))
      (fun r x _ hx γ h ↦ by
        obtain ⟨_, _, δ₂, hδ₂, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul r x h)
        rw [← hadd, refuteLinearWeight_add]; have := hx δ₂ hδ₂; omega) hq
    rintro _ ⟨u, v, huv, rfl⟩ γ hγ
    rw [MvPolynomial.weightedEdgeMonomial_eq_monomial] at hγ
    exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)) ▸
      refuteLinearWeight_edge huv
  induction s generalizing p α with
  | zero => simp
  | succ s ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp (fun a ha b hb hγ ↦ ?_)
      (fun _ _ hx hy hγ ↦ (Finset.mem_union.mp (MvPolynomial.support_add hγ)).elim hx hy) hα
    obtain ⟨_, hδ₁, δ₂, hδ₂, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hγ)
    rw [← hadd, refuteLinearWeight_add]; have := ih ha hδ₁; have := h1 hb δ₂ hδ₂; omega

private lemma not_mem_zero_of_mem_one {C : Set (Fin 7)}
    (hC : IsStrongVertexCover (commonSinkPathOne 3 3) refutePathOneWeight C)
    (h1 : (1 : Fin 7) ∈ C) : (0 : Fin 7) ∉ C := fun h0 ↦ by
  have h0L3 : (0 : Fin 7) ∈ coverL3 (commonSinkPathOne 3 3) C := mem_coverL3_iff.mpr ⟨h0,
    fun y hy ↦ by rw [commonSinkPathOne_adj] at hy; exact (Fin.ext (by simp at hy ⊢; omega) : y =
      1) ▸ h1,
    fun y hy ↦ by rw [commonSinkPathOne_adj] at hy; simp at hy⟩
  obtain ⟨y, hy0, _⟩ := isSVCSupported_iff.mp (hC.isSVCSupported h0L3)
  rw [commonSinkPathOne_adj] at hy0; simp at hy0

private lemma not_mem_six_of_mem_five {C : Set (Fin 7)}
    (hC : IsStrongVertexCover (commonSinkPathOne 3 3) refutePathOneWeight C)
    (h5 : (5 : Fin 7) ∈ C) : (6 : Fin 7) ∉ C := fun h6 ↦ by
  have h6L3 : (6 : Fin 7) ∈ coverL3 (commonSinkPathOne 3 3) C := mem_coverL3_iff.mpr ⟨h6,
    fun y hy ↦ by rw [commonSinkPathOne_adj] at hy; exact (Fin.ext (by simp at hy ⊢; omega) : y =
      5) ▸ h5,
    fun y hy ↦ by rw [commonSinkPathOne_adj] at hy; simp at hy; omega⟩
  obtain ⟨y, hy6, _⟩ := isSVCSupported_iff.mp (hC.isSVCSupported h6L3)
  rw [commonSinkPathOne_adj] at hy6; simp at hy6; omega

private lemma mem_two_of_isMaximalStrongVertexCover_refute {C : Set (Fin 7)}
    (hC : IsMaximalStrongVertexCover (commonSinkPathOne 3 3) refutePathOneWeight C)
    (h3 : (3 : Fin 7) ∈ C) : (2 : Fin 7) ∈ C := by
  by_contra h2
  have h1 : (1 : Fin 7) ∈ C :=
    (hC.isVertexCover.mem_or_mem (by simp : (commonSinkPathOne 3 3).Adj 1 2)).resolve_right h2
  have h0 : (0 : Fin 7) ∉ C := not_mem_zero_of_mem_one hC.isStrongVertexCover h1
  let C' : Set (Fin 7) := C ∪ {2}
  have hC'_str : IsStrongVertexCover (commonSinkPathOne 3 3) refutePathOneWeight C' :=
    isStrongVertexCover_iff.mpr ⟨isVertexCover_iff.mpr fun _ _ huv ↦
      (hC.isVertexCover.mem_or_mem huv).imp .inl .inl, fun v hv ↦ by
      have hv_ne0 : v ≠ 0 := fun h ↦ by subst h; exact (mem_coverL3_iff.mp hv).1.elim h0 (by decide)
      have hv_ne1 : v ≠ 1 := fun h ↦ by
        subst h; exact ((mem_coverL3_iff.mp hv).2.2 0 (by simp)).elim h0 (by decide)
      by_cases hv2 : v = 2
      · subst hv2; refine isSVCSupported_iff.mpr ⟨1, by simp, (coverL2_union_coverL3_eq _ C').symm ▸
          ⟨.inl h1, fun hL1 ↦ ?_⟩, by decide⟩
        obtain ⟨_, y, h1y, hy⟩ := mem_coverL1_iff.mp hL1; rw [commonSinkPathOne_adj] at h1y
        exact hy ((Fin.ext (by simp at h1y ⊢; omega) : y = 2) ▸ .inr rfl)
      · by_cases hv3 : v = 3
        · subst hv3; refine isSVCSupported_iff.mpr ⟨2, by simp,
          (coverL2_union_coverL3_eq _ C').symm ▸
            ⟨.inr rfl, fun hL1 ↦ ?_⟩, by decide⟩
          obtain ⟨_, y, h2y, hy⟩ := mem_coverL1_iff.mp hL1; rw [commonSinkPathOne_adj] at h2y
          exact hy ((Fin.ext (by simp at h2y ⊢; omega) : y = 3) ▸ .inl h3)
        · have hv_ge4 : 4 ≤ v.val := by
            have : v.val ≠ 0 := fun h ↦ hv_ne0 (Fin.ext h)
            have : v.val ≠ 1 := fun h ↦ hv_ne1 (Fin.ext h)
            have : v.val ≠ 2 := fun h ↦ hv2 (Fin.ext h)
            have : v.val ≠ 3 := fun h ↦ hv3 (Fin.ext h); omega
          have hv₃ : v ∈ coverL3 (commonSinkPathOne 3 3) C := mem_coverL3_iff.mpr
            ⟨(mem_coverL3_iff.mp hv).1.resolve_right hv2,
              fun y hy ↦ ((mem_coverL3_iff.mp hv).2.1 y hy).resolve_right (fun h ↦ by
                subst h; rw [commonSinkPathOne_adj] at hy; simp at hy; omega),
              fun y hy ↦ ((mem_coverL3_iff.mp hv).2.2 y hy).resolve_right (fun h ↦ by
                subst h; rw [commonSinkPathOne_adj] at hy; simp at hy; omega)⟩
          exact (IsSVCSupported.mono_cover Set.subset_union_left hv₃
            (hC.isStrongVertexCover.isSVCSupported hv₃)).2⟩
  exact h2 (hC.subset_of_subset hC'_str Set.subset_union_left (.inr rfl))

private lemma mem_four_of_isMaximalStrongVertexCover_refute {C : Set (Fin 7)}
    (hC : IsMaximalStrongVertexCover (commonSinkPathOne 3 3) refutePathOneWeight C)
    (h3 : (3 : Fin 7) ∈ C) : (4 : Fin 7) ∈ C := by
  by_contra h4
  have h5 : (5 : Fin 7) ∈ C :=
    (hC.isVertexCover.mem_or_mem (by simp : (commonSinkPathOne 3 3).Adj 5 4)).resolve_right h4
  have h6 : (6 : Fin 7) ∉ C := not_mem_six_of_mem_five hC.isStrongVertexCover h5
  let C' : Set (Fin 7) := C ∪ {4}
  have hC'_str : IsStrongVertexCover (commonSinkPathOne 3 3) refutePathOneWeight C' :=
    isStrongVertexCover_iff.mpr ⟨isVertexCover_iff.mpr fun _ _ huv ↦
      (hC.isVertexCover.mem_or_mem huv).imp .inl .inl, fun v hv ↦ by
      have hv_ne6 : v ≠ 6 := fun h ↦ by subst h; exact (mem_coverL3_iff.mp hv).1.elim h6 (by decide)
      have hv_ne5 : v ≠ 5 := fun h ↦ by
        subst h; exact ((mem_coverL3_iff.mp hv).2.2 6 (by simp)).elim h6 (by decide)
      by_cases hv4 : v = 4
      · subst hv4; refine isSVCSupported_iff.mpr ⟨5, by simp, (coverL2_union_coverL3_eq _ C').symm ▸
          ⟨.inl h5, fun hL1 ↦ ?_⟩, by decide⟩
        obtain ⟨_, y, h5y, hy⟩ := mem_coverL1_iff.mp hL1; rw [commonSinkPathOne_adj] at h5y
        exact hy ((Fin.ext (by simp at h5y ⊢; omega) : y = 4) ▸ .inr rfl)
      · by_cases hv3 : v = 3
        · subst hv3; refine isSVCSupported_iff.mpr ⟨4, by simp,
          (coverL2_union_coverL3_eq _ C').symm ▸
            ⟨.inr rfl, fun hL1 ↦ ?_⟩, by decide⟩
          obtain ⟨_, y, h4y, hy⟩ := mem_coverL1_iff.mp hL1; rw [commonSinkPathOne_adj] at h4y
          exact hy ((Fin.ext (by simp at h4y ⊢; omega) : y = 3) ▸ .inl h3)
        · have hv_le2 : v.val ≤ 2 := by
            have : v.val ≠ 3 := fun h ↦ hv3 (Fin.ext h)
            have : v.val ≠ 4 := fun h ↦ hv4 (Fin.ext h)
            have : v.val ≠ 5 := fun h ↦ hv_ne5 (Fin.ext h)
            have : v.val ≠ 6 := fun h ↦ hv_ne6 (Fin.ext h); omega
          have hv₃ : v ∈ coverL3 (commonSinkPathOne 3 3) C := mem_coverL3_iff.mpr
            ⟨(mem_coverL3_iff.mp hv).1.resolve_right hv4,
              fun y hy ↦ ((mem_coverL3_iff.mp hv).2.1 y hy).resolve_right (fun h ↦ by
                subst h; rw [commonSinkPathOne_adj] at hy; simp at hy; omega),
              fun y hy ↦ ((mem_coverL3_iff.mp hv).2.2 y hy).resolve_right (fun h ↦ by
                subst h; rw [commonSinkPathOne_adj] at hy; simp at hy; omega)⟩
          exact (IsSVCSupported.mono_cover Set.subset_union_left hv₃
            (hC.isStrongVertexCover.isSVCSupported hv₃)).2⟩
  exact h4 (hC.subset_of_subset hC'_str Set.subset_union_left (.inr rfl))

private lemma mem_coverSubIdeal_pow_nine_refute (R : Type*) [CommRing R]
    {C : Set (Fin 7)}
    (hC : IsMaximalStrongVertexCover (commonSinkPathOne 3 3) refutePathOneWeight C) :
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 2, 6, 6, 6, 2, 0]) (1 : R) ∈
      coverSubIdeal R (commonSinkPathOne 3 3) refutePathOneWeight C ^ 9 := by
  obtain ⟨hD, _, _, hwz, l, k, hl₀, hl₁, hk₀, hk₁, hnt⟩ :=
    commonSinkPathOne_three_three_satisfies_path5_hypotheses
  have h3 : (3 : Fin 7) ∈ C :=
    refute_sinkVertexOne ▸
      sinkVertexOne_mem_of_isMaximalStrongVertexCover hD hwz hl₀ hl₁ hk₀ hk₁ hnt hC
  have h2 : (2 : Fin 7) ∈ C := mem_two_of_isMaximalStrongVertexCover_refute hC h3
  have h4 : (4 : Fin 7) ∈ C := mem_four_of_isMaximalStrongVertexCover_refute hC h3
  let J := coverSubIdeal R (commonSinkPathOne 3 3) refutePathOneWeight C
  have hJ_eq : J =
      Ideal.span (MvPolynomial.X '' coverL1 (commonSinkPathOne 3 3) C) ⊔
      Ideal.span {m | ∃ x ∈ coverL2 (commonSinkPathOne 3 3) C,
        m = MvPolynomial.X x ^ refutePathOneWeight x} ⊔
      Ideal.span {m | ∃ x y, (commonSinkPathOne 3 3).Adj x y ∧
        x ∈ coverL2 (commonSinkPathOne 3 3) C ∪ coverL3 (commonSinkPathOne 3 3) C ∧
        y ∈ coverL3 (commonSinkPathOne 3 3) C ∧
        m = MvPolynomial.X x * MvPolynomial.X y ^ refutePathOneWeight y} :=
    coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hC.isVertexCover
  have hL2_mem : ∀ x : Fin 7, x ∈ coverL2 (commonSinkPathOne 3 3) C →
      MvPolynomial.X x ^ refutePathOneWeight x ∈ J := fun x hx ↦
    hJ_eq.symm ▸ Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨x, hx, rfl⟩))
  have hedge_mem : ∀ x y : Fin 7, (commonSinkPathOne 3 3).Adj x y →
      x ∈ coverL2 (commonSinkPathOne 3 3) C ∪ coverL3 (commonSinkPathOne 3 3) C →
      y ∈ coverL3 (commonSinkPathOne 3 3) C →
      MvPolynomial.X x * MvPolynomial.X y ^ refutePathOneWeight y ∈ J := fun x y hxy hx hy ↦
    hJ_eq.symm ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨x, y, hxy, hx, hy, rfl⟩)
  have h3L3 : (3 : Fin 7) ∈ coverL3 (commonSinkPathOne 3 3) C := mem_coverL3_iff.mpr ⟨h3,
    fun y hy ↦ by rw [commonSinkPathOne_adj] at hy; simp at hy; omega,
    fun y hy ↦ by
      rw [commonSinkPathOne_adj] at hy
      rcases hy with ⟨_, h⟩ | ⟨_, h⟩
      · exact (Fin.ext (by simp at h ⊢; omega) : y = 2) ▸ h2
      · exact (Fin.ext (by simp at h ⊢; omega) : y = 4) ▸ h4⟩
  have h2_23 : (2 : Fin 7) ∈
      coverL2 (commonSinkPathOne 3 3) C ∪ coverL3 (commonSinkPathOne 3 3) C :=
    (coverL2_union_coverL3_eq _ C).symm ▸ ⟨h2, fun hL1 ↦ by
      obtain ⟨_, y, h2y, hyC⟩ := mem_coverL1_iff.mp hL1; rw [commonSinkPathOne_adj] at h2y
      exact hyC ((Fin.ext (by simp at h2y ⊢; omega) : y = 3) ▸ h3)⟩
  have h4_23 : (4 : Fin 7) ∈
      coverL2 (commonSinkPathOne 3 3) C ∪ coverL3 (commonSinkPathOne 3 3) C :=
    (coverL2_union_coverL3_eq _ C).symm ▸ ⟨h4, fun hL1 ↦ by
      obtain ⟨_, y, h4y, hyC⟩ := mem_coverL1_iff.mp hL1; rw [commonSinkPathOne_adj] at h4y
      exact hyC ((Fin.ext (by simp at h4y ⊢; omega) : y = 3) ▸ h3)⟩
  have hX23 : MvPolynomial.X (2 : Fin 7) * MvPolynomial.X (3 : Fin 7) ∈ J := by
    simpa [refutePathOneWeight] using hedge_mem 2 3 (by simp) h2_23 h3L3
  have hX43 : MvPolynomial.X (4 : Fin 7) * MvPolynomial.X (3 : Fin 7) ∈ J := by
    simpa [refutePathOneWeight] using hedge_mem 4 3 (by simp) h4_23 h3L3
  let β : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 2, 6, 6, 6, 2, 0]
  have hβ_eq : MvPolynomial.monomial β (1 : R) =
      (MvPolynomial.X (1 : Fin 7) ^ 2) * (MvPolynomial.X (2 : Fin 7) ^ 6) *
      (MvPolynomial.X (3 : Fin 7) ^ 6) * (MvPolynomial.X (4 : Fin 7) ^ 6) *
      (MvPolynomial.X (5 : Fin 7) ^ 2) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun e ↦ MvPolynomial.monomial e (1 : R)) ?_
    ext i; fin_cases i <;> simp [β]
  by_cases h5 : (5 : Fin 7) ∈ C
  · have h6 : (6 : Fin 7) ∉ C := not_mem_six_of_mem_five hC.isStrongVertexCover h5
    by_cases h1 : (1 : Fin 7) ∈ C
    · have h0 : (0 : Fin 7) ∉ C := not_mem_zero_of_mem_one hC.isStrongVertexCover h1
      have hX1 : MvPolynomial.X (1 : Fin 7) ^ 2 ∈ J := hL2_mem 1 (mem_coverL2_iff.mpr ⟨h1,
        fun y hy ↦ by
          rw [commonSinkPathOne_adj] at hy
          exact (Fin.ext (by simp at hy ⊢; omega) : y = 2) ▸ h2,
        0, by simp, h0⟩)
      have h5_23 : (5 : Fin 7) ∈
          coverL2 (commonSinkPathOne 3 3) C ∪ coverL3 (commonSinkPathOne 3 3) C :=
        (coverL2_union_coverL3_eq _ C).symm ▸ ⟨h5, fun hL1 ↦ by
          obtain ⟨_, y, h5y, hyC⟩ := mem_coverL1_iff.mp hL1; rw [commonSinkPathOne_adj] at h5y
          exact hyC ((Fin.ext (by simp at h5y ⊢; omega) : y = 4) ▸ h4)⟩
      have h4L3 : (4 : Fin 7) ∈ coverL3 (commonSinkPathOne 3 3) C := mem_coverL3_iff.mpr ⟨h4,
        fun y hy ↦ by
          rw [commonSinkPathOne_adj] at hy
          exact (Fin.ext (by simp at hy ⊢; omega) : y = 3) ▸ h3,
        fun y hy ↦ by
          rw [commonSinkPathOne_adj] at hy
          exact (Fin.ext (by simp at hy ⊢; omega) : y = 5) ▸ h5⟩
      have hX54 : MvPolynomial.X (5 : Fin 7) * MvPolynomial.X (4 : Fin 7) ^ 2 ∈ J :=
        hedge_mem 5 4 (by simp) h5_23 h4L3
      have hprod : (MvPolynomial.X (1 : Fin 7) ^ 2) *
          (MvPolynomial.X (2 : Fin 7) * MvPolynomial.X (3 : Fin 7)) ^ 6 *
          (MvPolynomial.X (5 : Fin 7) * MvPolynomial.X (4 : Fin 7) ^ 2) ^ 2 ∈ J ^ 9 := by
        have hm := Ideal.mul_mem_mul (Ideal.mul_mem_mul (show MvPolynomial.X (1 : Fin 7) ^ 2 ∈ J ^ 1
          by simpa using hX1) (Ideal.pow_mem_pow hX23 6)) (Ideal.pow_mem_pow hX54 2)
        rwa [← pow_add, ← pow_add] at hm
      convert Ideal.mul_mem_left (J ^ 9) (MvPolynomial.X (4 : Fin 7) ^ 2) hprod using 1
      rw [hβ_eq]; ring
    · have hX2 : MvPolynomial.X (2 : Fin 7) ^ 3 ∈ J := hL2_mem 2 (mem_coverL2_iff.mpr ⟨h2,
        fun y hy ↦ by
          rw [commonSinkPathOne_adj] at hy
          exact (Fin.ext (by simp at hy ⊢; omega) : y = 3) ▸ h3,
        1, by simp, h1⟩)
      have hX5 : MvPolynomial.X (5 : Fin 7) ^ 2 ∈ J := hL2_mem 5 (mem_coverL2_iff.mpr ⟨h5,
        fun y hy ↦ by
          rw [commonSinkPathOne_adj] at hy
          exact (Fin.ext (by simp at hy ⊢; omega) : y = 4) ▸ h4,
        6, by simp, h6⟩)
      have hprod : (MvPolynomial.X (2 : Fin 7) ^ 3) ^ 2 *
          (MvPolynomial.X (4 : Fin 7) * MvPolynomial.X (3 : Fin 7)) ^ 6 *
          (MvPolynomial.X (5 : Fin 7) ^ 2) ∈ J ^ 9 := by
        have hm := Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow hX2 2)
          (Ideal.pow_mem_pow hX43 6))
            (show MvPolynomial.X (5 : Fin 7) ^ 2 ∈ J ^ 1 by simpa using hX5)
        rwa [← pow_add, ← pow_add] at hm
      convert Ideal.mul_mem_left (J ^ 9) (MvPolynomial.X (1 : Fin 7) ^ 2) hprod using 1
      rw [hβ_eq]; ring
  · have hX4 : MvPolynomial.X (4 : Fin 7) ^ 2 ∈ J := hL2_mem 4 (mem_coverL2_iff.mpr ⟨h4,
      fun y hy ↦ by rw [commonSinkPathOne_adj] at hy; exact (Fin.ext (by simp at hy ⊢; omega) : y =
        3) ▸ h3,
      5, by simp, h5⟩)
    have hprod : (MvPolynomial.X (2 : Fin 7) * MvPolynomial.X (3 : Fin 7)) ^ 6 *
        (MvPolynomial.X (4 : Fin 7) ^ 2) ^ 3 ∈ J ^ 9 := by
      have hm := Ideal.mul_mem_mul (Ideal.pow_mem_pow hX23 6) (Ideal.pow_mem_pow hX4 3)
      rwa [← pow_add] at hm
    convert Ideal.mul_mem_left (J ^ 9)
      (MvPolynomial.X (1 : Fin 7) ^ 2 * MvPolynomial.X (5 : Fin 7) ^ 2) hprod using 1
    rw [hβ_eq]; ring

/-- Core counterexample theorem: over every integral domain `R`, the weighted single-common-sink
path `(commonSinkPathOne 3 3, refutePathOneWeight)` satisfies `I(D)^{(9)} ≠ I(D)^9`. -/
theorem assocSymbolicPow_nine_ne_pow_refutePathOne (R : Type*) [CommRing R] [IsDomain R] :
    assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne 3 3) refutePathOneWeight) 9 ≠
      MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne 3 3) refutePathOneWeight ^ 9 := by
  intro heq
  have hD := commonSinkPathOne_three_three_satisfies_path5_hypotheses.1
  let β : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 2, 6, 6, 6, 2, 0]
  have hmem_sym : MvPolynomial.monomial β (1 : R) ∈
      assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne 3 3) refutePathOneWeight) 9 := by
    rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD 9,
      Ideal.mem_iInf]
    intro C; rw [Ideal.mem_iInf]; intro hC; exact mem_coverSubIdeal_pow_nine_refute R hC
  rw [heq] at hmem_sym
  have hsupp : β ∈ (MvPolynomial.monomial β (1 : R)).support := by
    classical simp [MvPolynomial.support_monomial]
  have hle := refuteLinearWeight_le_of_mem_pow 9 hmem_sym hsupp
  have hval : refuteLinearWeight β = 26 := by decide
  omega

/-- Disproof of Theorem 5.3 over every integral domain `R`. -/
theorem not_theorem_path5 (R : Type*) [CommRing R] [IsDomain R] :
    ¬ ∀ (m n : ℕ) (w : Fin (m + 1 + n) → ℕ),
      IsWeightedOrientedGraph (commonSinkPathOne m n) w →
      w (sinkVertexOne m n) = 1 →
      (∃ (l : Fin m) (k : Fin n), 0 < l.val ∧ l.val + 1 < m ∧ 0 < k.val ∧ k.val + 1 < n ∧
        nontrivialWeightVertices w =
          {v | (∃ i : Fin m, l ≤ i ∧ v = yVertexOne m n i) ∨
            (∃ j : Fin n, k ≤ j ∧ v = xVertexOne m n j)}) →
      ∀ s : ℕ, 2 ≤ s →
        assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w) s =
          MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w ^ s := by
  intro h
  obtain ⟨hD, _, _, hwz, hnt⟩ := commonSinkPathOne_three_three_satisfies_path5_hypotheses
  exact assocSymbolicPow_nine_ne_pow_refutePathOne R
    (h 3 3 refutePathOneWeight hD hwz hnt 9 (by omega))

/-- Disproof of Theorem 5.5 over every integral domain `R`. -/
theorem not_theorem_path6 (R : Type*) [CommRing R] [IsDomain R] :
    ¬ ∀ (m n : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n) (w : Fin (m + 1 + n) → ℕ),
      IsWeightedOrientedGraph (commonSinkPathOne m n) w →
      w (sinkVertexOne m n) = 1 →
      2 ≤ w (yVertexOne m n ⟨m - 1, by omega⟩) →
      2 ≤ w (xVertexOne m n ⟨n - 1, by omega⟩) →
      ((∀ s : ℕ, 2 ≤ s →
          assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w) s =
            MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w ^ s) ↔
        ∃ (l : Fin m) (k : Fin n), 0 < l.val ∧ l.val + 1 < m ∧ 0 < k.val ∧ k.val + 1 < n ∧
          nontrivialWeightVertices w =
            {v | (∃ i : Fin m, l ≤ i ∧ v = yVertexOne m n i) ∨
              (∃ j : Fin n, k ≤ j ∧ v = xVertexOne m n j)}) := by
  intro h
  obtain ⟨hD, _, _, hwz, hnt⟩ := commonSinkPathOne_three_three_satisfies_path5_hypotheses
  have hiff := h 3 3 (by omega) (by omega) refutePathOneWeight hD hwz
    (by rw [refute_yVertexOne]; simp [refutePathOneWeight])
    (by rw [refute_xVertexOne]; simp [refutePathOneWeight])
  exact assocSymbolicPow_nine_ne_pow_refutePathOne R (hiff.mpr hnt 9 (by omega))

/-- Disproof of Theorem 5.11 part (3) over every integral domain `R`. -/
theorem not_theorem_path6_dot_part3 (R : Type*) [CommRing R] [IsDomain R] :
    ¬ ∀ (m n : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n) (w : Fin (m + 1 + n) → ℕ),
      IsWeightedOrientedGraph (commonSinkPathOne m n) w →
      w (sinkVertexOne m n) = 1 →
      (∃ i : Fin n, 2 ≤ w (xVertexOne m n i)) →
      (∃ j : Fin m, 2 ≤ w (yVertexOne m n j)) →
      w (yVertexOne m n ⟨m - 1, by omega⟩) ≠ 1 →
      w (xVertexOne m n ⟨n - 1, by omega⟩) ≠ 1 →
      ((∀ s : ℕ, 2 ≤ s →
          assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w) s =
            MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w ^ s) ↔
        ∃ (l : Fin m) (k : Fin n), 0 < l.val ∧ l.val + 1 < m ∧ 0 < k.val ∧ k.val + 1 < n ∧
          nontrivialWeightVertices w =
            {v | (∃ i : Fin m, l ≤ i ∧ v = yVertexOne m n i) ∨
              (∃ j : Fin n, k ≤ j ∧ v = xVertexOne m n j)}) := by
  intro h
  obtain ⟨hD, _, _, hwz, hnt⟩ := commonSinkPathOne_three_three_satisfies_path5_hypotheses
  have hiff := h 3 3 (by omega) (by omega) refutePathOneWeight hD hwz
    ⟨⟨1, by omega⟩, by rw [refute_xVertexOne]; simp [refutePathOneWeight]⟩
    ⟨⟨1, by omega⟩, by rw [refute_yVertexOne]; simp [refutePathOneWeight]⟩
    (by rw [refute_yVertexOne]; simp [refutePathOneWeight])
    (by rw [refute_xVertexOne]; simp [refutePathOneWeight])
  exact assocSymbolicPow_nine_ne_pow_refutePathOne R (hiff.mpr hnt 9 (by omega))

/-- Disproof of Theorem 5.12 part (3) over every integral domain `R`. -/
theorem not_theorem_path6r_part3 (R : Type*) [CommRing R] [IsDomain R] :
    ¬ ∀ (m n : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n) (w : Fin (m + 1 + n) → ℕ),
      IsWeightedOrientedGraph (commonSinkPathOne m n) w →
      (∃ i : Fin n, 2 ≤ w (xVertexOne m n i)) →
      (∃ j : Fin m, 2 ≤ w (yVertexOne m n j)) →
      w (yVertexOne m n ⟨m - 1, by omega⟩) ≠ 1 →
      w (xVertexOne m n ⟨n - 1, by omega⟩) ≠ 1 →
      ((∀ s : ℕ, 2 ≤ s →
          assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w) s =
            MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w ^ s) ↔
        ∃ (l : Fin m) (k : Fin n), 0 < l.val ∧ l.val + 1 < m ∧ 0 < k.val ∧ k.val + 1 < n ∧
          nontrivialWeightVertices w \ {sinkVertexOne m n} =
            {v | (∃ i : Fin m, l ≤ i ∧ v = yVertexOne m n i) ∨
              (∃ j : Fin n, k ≤ j ∧ v = xVertexOne m n j)}) := by
  intro h
  obtain ⟨hD, _, _, hwz, l, k, hl₀, hl₁, hk₀, hk₁, hnt⟩ :=
    commonSinkPathOne_three_three_satisfies_path5_hypotheses
  have hiff := h 3 3 (by omega) (by omega) refutePathOneWeight hD
    ⟨⟨1, by omega⟩, by rw [refute_xVertexOne]; simp [refutePathOneWeight]⟩
    ⟨⟨1, by omega⟩, by rw [refute_yVertexOne]; simp [refutePathOneWeight]⟩
    (by rw [refute_yVertexOne]; simp [refutePathOneWeight])
    (by rw [refute_xVertexOne]; simp [refutePathOneWeight])
  have hnt_sdiff : nontrivialWeightVertices refutePathOneWeight \ {sinkVertexOne 3 3} =
      {v | (∃ i : Fin 3, l ≤ i ∧ v = yVertexOne 3 3 i) ∨
        (∃ j : Fin 3, k ≤ j ∧ v = xVertexOne 3 3 j)} := by
    rw [← hnt, Set.sdiff_singleton_eq_self]; rw [mem_nontrivialWeightVertices_iff, hwz]; omega
  exact assocSymbolicPow_nine_ne_pow_refutePathOne R
    (hiff.mpr ⟨l, k, hl₀, hl₁, hk₀, hk₁, hnt_sdiff⟩ 9 (by omega))

end CounterexampleAndRefutations

end Papers.arxiv_2205_03765
