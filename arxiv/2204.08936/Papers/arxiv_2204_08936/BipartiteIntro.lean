module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On
   Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs",
   arXiv:2204.08936, https://arxiv.org/abs/2204.08936, DOI: https://doi.org/10.37236/11199.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.PosetDeletion
public import Papers.arxiv_2204_08936.DisjointChainsDefs

import Mathlib.Tactic.FinCases

/-!
# Introductory Bipartite POPs, Trivial Symmetries, and p-Equivalence

Foundational examples, trivial complement/dual symmetries, and `p`-equivalence deletion criteria for
Sections 1 and 2 of Sergey Kitaev and
Artem Pyatkin, *On permutations avoiding partially ordered patterns defined by bipartite graphs*
(`arXiv:2204.08936`, `main.tex`, lines 52–218), formalized under
standard Lean axioms.

## Main declarations

- `introExamplePop`, `perm41253`, `occurrenceCount_introExamplePop_perm41253`,
  `avoidsPosetPattern_introExamplePop_iff_three_patterns`: introductory `3`-element bipartite POP,
  its `4` occurrences in `41253` counted via `DisjointChainsDefs.occurrenceCount`, and equivalence
  with avoiding `312`, `321`, and `231`.
- `avoidCount_eq_complement_eq_dual`, `isWilfEquivalent_trivial_symmetries`: Wilf-equivalence of
  any POP with its label-complement and order-dual.
- `IsPEquivalentVal`, `IsPEquivalentValues`, `isPEquivalentVal_iff_contains_imp`,
  `isPEquivalentVal_completeBipartite_zero`: `p`-equivalence under value deletion and first-entry
  deletion criterion for complete bipartite POPs, plus order-embedding deletion utilities
  (`fin_orderEmb_val_ge`, `fin_orderEmb_val_le`,
  `containsPosetPattern_deletePos_of_forall_ne`,
  `containsPosetPattern_eraseValues_of_forall_notMem`).

## Source correspondence (`main.tex`, `arXiv:2204.08936`)

- Intro example (lines 57–72): `introExamplePop`, `occurrenceCount_introExamplePop_perm41253`,
  `avoidsPosetPattern_introExamplePop_iff_three_patterns`.
- Theorem 1.3 (, line 205): `avoidCount_eq_complement_eq_dual`,
  `isWilfEquivalent_trivial_symmetries`.
- Section 2 `p`-equivalence (lines 215–218): `IsPEquivalentVal`, `IsPEquivalentValues`,
  `isPEquivalentVal_iff_contains_imp`, `isPEquivalentVal_completeBipartite_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section IntroExampleAndSymmetries

/-- The `3`-element bipartite partially ordered pattern on `Fin 3` in which position `2` is
strictly below position `0` and position `1` is incomparable with both. -/
def introExamplePop : PosetPattern :=
  ofStrictRel (n := 3) (by decide) (fun a b ↦ a = 2 ∧ b = 0)
    (fun _ ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) (by decide))
    (fun _ _ _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ absurd (h1.symm.trans h2) (by decide))

/-- Explicit constructor characterization of `introExamplePop`. -/
theorem introExamplePop_def :
    introExamplePop =
      ofStrictRel (n := 3) (by decide) (fun a b ↦ a = 2 ∧ b = 0)
        (fun _ ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) (by decide))
        (fun _ _ _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ absurd (h1.symm.trans h2) (by decide)) := by rfl

/-- `introExamplePop` has length `3`. -/
@[simp, grind =] theorem size_introExamplePop : introExamplePop.size = 3 := by
  exact size_ofStrictRel (by decide) _ _ _

/-- Strict order characterization of `introExamplePop`: only `2 <_P 0`. -/
@[simp, grind =] theorem lt_introExamplePop_iff (a b : Fin introExamplePop.size) :
    introExamplePop.lt a b ↔
      a.cast size_introExamplePop = 2 ∧ b.cast size_introExamplePop = 0 := by
  exact lt_ofStrictRel_iff (by decide) _ _ _ a b

/-- `introExamplePop` is a bipartite POP. -/
theorem isBipartite_introExamplePop : introExamplePop.IsBipartite := by
  rw [isBipartite_iff_not_exists_chain_three]
  rintro ⟨a, b, c, hab, hbc⟩
  rw [lt_introExamplePop_iff] at hab hbc
  exact absurd (hab.2.symm.trans hbc.1) (by decide)

private def orderEmbThree {n : ℕ} {i₀ i₁ i₂ : Fin n} (h01 : i₀ < i₁) (h12 : i₁ < i₂) :
    Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun a ↦ match a with | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂)
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> assumption)

/-- Explicit containment characterization for `introExamplePop`. -/
theorem containsPosetPattern_introExamplePop_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPosetPattern introExamplePop ↔
      ∃ i j k : Fin n, i < j ∧ j < k ∧ ω k < ω i := by
  rw [Equiv.Perm.containsPosetPattern_iff]
  constructor
  · rintro ⟨e, he⟩
    rw [isEmbedding_def] at he
    let a0 : Fin introExamplePop.size := (0 : Fin 3).cast size_introExamplePop.symm
    let a1 : Fin introExamplePop.size := (1 : Fin 3).cast size_introExamplePop.symm
    let a2 : Fin introExamplePop.size := (2 : Fin 3).cast size_introExamplePop.symm
    exact ⟨e a0, e a1, e a2, e.lt_iff_lt.mpr (by decide), e.lt_iff_lt.mpr (by decide),
      he a2 a0 (by simp [a2, a0])⟩
  · rintro ⟨i, j, k, hij, hjk, hki⟩
    let e3 : Fin 3 ↪o Fin n := orderEmbThree hij hjk
    refine ⟨(Fin.castOrderIso size_introExamplePop).toOrderEmbedding.trans e3, ?_⟩
    rw [isEmbedding_def]
    intro a b hab
    rcases (lt_introExamplePop_iff a b).mp hab with ⟨ha, hb⟩
    change ω (e3 (a.cast size_introExamplePop)) < ω (e3 (b.cast size_introExamplePop))
    rwa [ha, hb]

/-- Explicit avoidance characterization for `introExamplePop`. -/
theorem avoidsPosetPattern_introExamplePop_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPosetPattern introExamplePop ↔
      ∀ i j k : Fin n, i < j → j < k → ¬ (ω k < ω i) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_introExamplePop_iff]
  push Not; rfl

/-- Avoiding `introExamplePop` is equivalent to simultaneously avoiding the classical patterns
`312`, `321`, and `231`. -/
theorem avoidsPosetPattern_introExamplePop_iff_three_patterns {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPosetPattern introExamplePop ↔
      ω.AvoidsPattern PatternPerm.perm312 ∧
        ω.AvoidsPattern PatternPerm.perm321 ∧
        ω.AvoidsPattern PatternPerm.perm231 := by
  rw [avoidsPosetPattern_introExamplePop_iff, Equiv.Perm.avoidsPattern_perm312_iff,
    Equiv.Perm.avoidsPattern_perm321_iff, Equiv.Perm.avoidsPattern_perm231_iff]
  refine ⟨fun h ↦ ⟨fun i j k hij hjk ⟨_, hki⟩ ↦ h i j k hij hjk hki,
    fun i j k hij hjk ⟨hkj, hji⟩ ↦ h i j k hij hjk (lt_trans hkj hji),
    fun i j k hij hjk ⟨hki, _⟩ ↦ h i j k hij hjk hki⟩, ?_⟩
  rintro ⟨h312, h321, h231⟩ i j k hij hjk hki
  rcases lt_trichotomy (ω j) (ω k) with hjk_val | hjk_eq | hkj_val
  · exact h312 i j k hij hjk ⟨hjk_val, hki⟩
  · exact absurd (ω.injective hjk_eq) (ne_of_lt hjk)
  · rcases lt_trichotomy (ω j) (ω i) with hji_val | hji_eq | hij_val
    · exact h321 i j k hij hjk ⟨hkj_val, hji_val⟩
    · exact absurd (ω.injective hji_eq) (ne_of_gt hij)
    · exact h231 i j k hij hjk ⟨hki, hij_val⟩

/-- The `5`-permutation `41253` (in `0`-indexed one-line notation `![3, 0, 1, 4, 2]`). -/
def perm41253 : Equiv.Perm (Fin 5) where
  toFun := ![3, 0, 1, 4, 2]
  invFun := ![1, 2, 4, 0, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit function characterization of `perm41253`. -/
theorem perm41253_def : (perm41253 : Fin 5 → Fin 5) = ![3, 0, 1, 4, 2] := by rfl

/-- Applied evaluation of `perm41253`. -/
@[simp, grind =] theorem perm41253_apply (i : Fin 5) : perm41253 i = ![3, 0, 1, 4, 2] i := by rfl

private def introExampleOccurrenceEquiv {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    {e : Fin introExamplePop.size ↪o Fin n // introExamplePop.IsEmbedding ω e} ≃
      {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ω t.2.2 < ω t.1} where
  toFun x :=
    let a0 : Fin introExamplePop.size := (0 : Fin 3).cast size_introExamplePop.symm
    let a1 : Fin introExamplePop.size := (1 : Fin 3).cast size_introExamplePop.symm
    let a2 : Fin introExamplePop.size := (2 : Fin 3).cast size_introExamplePop.symm
    ⟨(x.1 a0, x.1 a1, x.1 a2), x.1.lt_iff_lt.mpr (by decide), x.1.lt_iff_lt.mpr (by decide),
      (isEmbedding_def introExamplePop ω x.1).mp x.2 a2 a0 (by simp [a2, a0])⟩
  invFun t :=
    let e3 : Fin 3 ↪o Fin n := orderEmbThree t.2.1 t.2.2.1
    let e : Fin introExamplePop.size ↪o Fin n :=
      (Fin.castOrderIso size_introExamplePop).toOrderEmbedding.trans e3
    ⟨e, (isEmbedding_def introExamplePop ω e).mpr fun a b hab ↦ by
      rcases (lt_introExamplePop_iff a b).mp hab with ⟨ha, hb⟩
      change ω (e3 (a.cast size_introExamplePop)) < ω (e3 (b.cast size_introExamplePop))
      rw [ha, hb]; exact t.2.2.2⟩
  left_inv x := by
    apply Subtype.ext; ext m
    obtain ⟨m3, rfl⟩ : ∃ m3 : Fin 3, m = m3.cast size_introExamplePop.symm :=
      ⟨m.cast size_introExamplePop, by simp⟩
    fin_cases m3 <;> simp [orderEmbThree]
  right_inv t := by rcases t with ⟨⟨_, _, _⟩, _⟩; rfl

/-- `introExamplePop` has exact occurrence count `4` in `perm41253` (corresponding to subsequences
`412`, `413`, `423`, and `453`). -/
theorem occurrenceCount_introExamplePop_perm41253 :
    occurrenceCount introExamplePop perm41253 = 4 := by
  rw [occurrenceCount_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_occurrenceFinset),
    Nat.card_congr (introExampleOccurrenceEquiv perm41253), Nat.card_eq_fintype_card]
  decide

/-- Any POP `p` has the same avoidance count at every length `n` as its label-complement
`p.complement` and its order-dual `p.dual`. -/
theorem avoidCount_eq_complement_eq_dual (p : PosetPattern) (n : ℕ) :
    p.avoidCount n = p.complement.avoidCount n ∧ p.avoidCount n = p.dual.avoidCount n :=
  ⟨(p.avoidCount_complement n).symm, (p.avoidCount_dual n).symm⟩

/-- Any POP `p` is Wilf-equivalent to both its label-complement `p.complement` and its order-dual
`p.dual`. -/
theorem isWilfEquivalent_trivial_symmetries (p : PosetPattern) :
    p.IsWilfEquivalent p.complement ∧ p.IsWilfEquivalent p.dual :=
  ⟨p.isWilfEquivalent_complement, p.isWilfEquivalent_dual⟩

end IntroExampleAndSymmetries

section PEquivalence

/-- A `(n + 1)`-permutation `ω` and its single-value deletion `ω.deleteVal t` are `p`-equivalent
when either both avoid `p` or both contain `p`. -/
def IsPEquivalentVal {n : ℕ} (p : PosetPattern) (ω : Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 1)) : Prop :=
  ω.AvoidsPosetPattern p ↔ (ω.deleteVal t).AvoidsPosetPattern p

/-- Unfolded definition of `IsPEquivalentVal`. -/
theorem isPEquivalentVal_def {n : ℕ} (p : PosetPattern) (ω : Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 1)) :
    IsPEquivalentVal p ω t = (ω.AvoidsPosetPattern p ↔ (ω.deleteVal t).AvoidsPosetPattern p) := by
  rfl

/-- Logical equivalence characterization of `IsPEquivalentVal`. -/
@[simp, grind =] theorem isPEquivalentVal_iff {n : ℕ} (p : PosetPattern)
    (ω : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    IsPEquivalentVal p ω t ↔ (ω.AvoidsPosetPattern p ↔ (ω.deleteVal t).AvoidsPosetPattern p) := by
  rfl

/-- `IsPEquivalentVal p ω t` holds iff either both `ω` and `ω.deleteVal t` contain `p`, or both
avoid `p`. -/
theorem isPEquivalentVal_iff_both_or_neither {n : ℕ} (p : PosetPattern)
    (ω : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    IsPEquivalentVal p ω t ↔
      (ω.ContainsPosetPattern p ∧ (ω.deleteVal t).ContainsPosetPattern p) ∨
        (ω.AvoidsPosetPattern p ∧ (ω.deleteVal t).AvoidsPosetPattern p) := by
  rw [isPEquivalentVal_iff, Equiv.Perm.avoidsPosetPattern_iff, Equiv.Perm.avoidsPosetPattern_iff]
  by_cases h1 : ω.ContainsPosetPattern p <;>
    by_cases h2 : (ω.deleteVal t).ContainsPosetPattern p <;> simp [h1, h2]

/-- Because POP containment is hereditary under value deletion, `IsPEquivalentVal p ω t` holds iff
containment in `ω` implies containment in `ω.deleteVal t`. -/
theorem isPEquivalentVal_iff_contains_imp {n : ℕ} (p : PosetPattern)
    (ω : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    IsPEquivalentVal p ω t ↔
      (ω.ContainsPosetPattern p → (ω.deleteVal t).ContainsPosetPattern p) := by
  rw [isPEquivalentVal_iff, Equiv.Perm.avoidsPosetPattern_iff, Equiv.Perm.avoidsPosetPattern_iff]
  exact ⟨fun h hc ↦ Classical.byContradiction fun hnc ↦ h.mpr hnc hc,
    fun h ↦ ⟨fun hna hc ↦ hna (hc.of_deleteVal t), fun hnd hc ↦ hnd (h hc)⟩⟩

/-- Multi-element extension of `p`-equivalence for erasing a subset `V` of values from `ω`. -/
def IsPEquivalentValues {n : ℕ} (p : PosetPattern) (ω : Equiv.Perm (Fin n))
    (V : Finset (Fin n)) : Prop :=
  ω.AvoidsPosetPattern p ↔ (ω.eraseValues V).AvoidsPosetPattern p

/-- Unfolded definition of `IsPEquivalentValues`. -/
theorem isPEquivalentValues_def {n : ℕ} (p : PosetPattern) (ω : Equiv.Perm (Fin n))
    (V : Finset (Fin n)) :
    IsPEquivalentValues p ω V =
      (ω.AvoidsPosetPattern p ↔ (ω.eraseValues V).AvoidsPosetPattern p) := by rfl

/-- Logical equivalence characterization of `IsPEquivalentValues`. -/
@[simp, grind =] theorem isPEquivalentValues_iff {n : ℕ} (p : PosetPattern)
    (ω : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    IsPEquivalentValues p ω V ↔
      (ω.AvoidsPosetPattern p ↔ (ω.eraseValues V).AvoidsPosetPattern p) := by rfl

/-- One-way containment criterion for `IsPEquivalentValues`. -/
theorem isPEquivalentValues_iff_contains_imp {n : ℕ} (p : PosetPattern) (ω : Equiv.Perm (Fin n))
    (V : Finset (Fin n)) :
    IsPEquivalentValues p ω V ↔
      (ω.ContainsPosetPattern p → (ω.eraseValues V).ContainsPosetPattern p) := by
  rw [isPEquivalentValues_iff, Equiv.Perm.avoidsPosetPattern_iff,
    Equiv.Perm.avoidsPosetPattern_iff]
  exact ⟨fun h hc ↦ Classical.byContradiction fun hnc ↦ h.mpr hnc hc,
    fun h ↦ ⟨fun hna hc ↦ hna hc.of_eraseValues, fun hnd hc ↦ hnd (h hc)⟩⟩

/-- Any order-embedding `e : Fin k ↪o Fin n` satisfies `x.val ≤ (e x).val`. -/
theorem fin_orderEmb_val_ge {k n : ℕ} (e : Fin k ↪o Fin n) (x : Fin k) :
    x.val ≤ (e x).val := by
  rcases x with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    exact Nat.succ_le_of_lt
      (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm)) (e.lt_iff_lt.mpr (Nat.lt_succ_self m)))

/-- Any order-embedding `e : Fin k ↪o Fin n` satisfies `(e x).val + (k - 1 - x.val) ≤ n - 1`. -/
theorem fin_orderEmb_val_le {k n : ℕ} (e : Fin k ↪o Fin n) (x : Fin k) :
    (e x).val + (k - 1 - x.val) ≤ n - 1 := by
  have hk_le : k ≤ n := Fintype.card_fin k ▸ Fintype.card_fin n ▸
    Fintype.card_le_of_injective e e.injective
  have haux : ∀ d : ℕ, ∀ y : Fin k, k - 1 - y.val = d → (e y).val + d ≤ n - 1 := fun d ↦ by
    induction d with
    | zero => intro y _; have := (e y).isLt; omega
    | succ d ih =>
      intro y hy
      have hy_lt : y.val + 1 < k := by omega
      have hlt : (e y).val < (e ⟨y.val + 1, hy_lt⟩).val :=
        e.lt_iff_lt.mpr (Nat.lt_succ_self y.val)
      have hstep := ih ⟨y.val + 1, hy_lt⟩ (by dsimp; omega)
      omega
  exact haux (k - 1 - x.val) x rfl

/-- If an occurrence `e` of `p` in `ω` avoids position `i`, then `ω.deletePos i` still
contains `p`. -/
theorem containsPosetPattern_deletePos_of_forall_ne {n : ℕ}
    {ω : Equiv.Perm (Fin (n + 1))} {i : Fin (n + 1)} {p : PosetPattern}
    {e : Fin p.size ↪o Fin (n + 1)} (he : p.IsEmbedding ω e)
    (hi : ∀ x : Fin p.size, e x ≠ i) :
    (ω.deletePos i).ContainsPosetPattern p := by
  let g : Fin p.size → Fin n := fun x ↦ (Fin.exists_succAbove_eq (hi x)).choose
  have hg : ∀ x : Fin p.size, i.succAbove (g x) = e x := fun x ↦
    (Fin.exists_succAbove_eq (hi x)).choose_spec
  let e' : Fin p.size ↪o Fin n := OrderEmbedding.ofStrictMono g fun a b hab ↦ by
    rw [← (Fin.succAboveOrderEmb i).lt_iff_lt]
    change i.succAbove (g a) < i.succAbove (g b)
    rw [hg a, hg b]; exact e.lt_iff_lt.mpr hab
  rw [Equiv.Perm.containsPosetPattern_iff]
  refine ⟨e', (isEmbedding_def _ _ _).mpr fun a b hab ↦ ?_⟩
  rw [Equiv.Perm.deletePos_lt_iff]
  change ω (i.succAbove (g a)) < ω (i.succAbove (g b))
  rw [hg a, hg b]; exact (isEmbedding_def _ _ _).mp he a b hab

/-- If an occurrence `e` of `p` in `ω` uses no value from `V`, then `ω.eraseValues V` still
contains `p`. -/
theorem containsPosetPattern_eraseValues_of_forall_notMem {n : ℕ}
    {ω : Equiv.Perm (Fin n)} {V : Finset (Fin n)} {p : PosetPattern}
    {e : Fin p.size ↪o Fin n} (he : p.IsEmbedding ω e)
    (hV : ∀ x : Fin p.size, ω (e x) ∉ V) :
    (ω.eraseValues V).ContainsPosetPattern p := by
  let posIso := (ω.eraseValuesPosSet V).orderIsoOfFin (ω.card_eraseValuesPosSet V)
  have hmem : ∀ x : Fin p.size, e x ∈ ω.eraseValuesPosSet V := fun x ↦
    (ω.mem_eraseValuesPosSet V (e x)).mpr (hV x)
  let e' : Fin p.size ↪o Fin (n - V.card) :=
    OrderEmbedding.ofStrictMono (fun x ↦ posIso.symm ⟨e x, hmem x⟩) fun a b hab ↦
      posIso.symm.lt_iff_lt.mpr (e.lt_iff_lt.mpr hab)
  have he' : ∀ x : Fin p.size, ω.eraseValuesPos V (e' x) = e x := fun x ↦ by
    rw [Equiv.Perm.eraseValuesPos_apply]
    change (posIso (posIso.symm ⟨e x, hmem x⟩) : Fin n) = e x
    rw [OrderIso.apply_symm_apply]
  rw [Equiv.Perm.containsPosetPattern_iff]
  refine ⟨e', (isEmbedding_def _ _ _).mpr fun a b hab ↦ ?_⟩
  rw [Equiv.Perm.eraseValues_lt_iff, he' a, he' b]
  exact (isEmbedding_def _ _ _).mp he a b hab

/-- Deleting the first entry `ω 0` of `ω` yields a `p`-equivalent permutation for
`p = completeBipartite k hk A` whenever `0 ∈ A` and `(ω 0).val < k - A.card`. -/
theorem isPEquivalentVal_completeBipartite_zero {k n : ℕ} (hk : 0 < k) (A : Finset (Fin k))
    (h0 : ⟨0, hk⟩ ∈ A) (ω : Equiv.Perm (Fin (n + 1))) (hω0 : (ω 0).val < k - A.card) :
    IsPEquivalentVal (completeBipartite k hk A) ω (ω 0) := by
  rw [isPEquivalentVal_iff_contains_imp, Equiv.Perm.deleteVal_def, Equiv.symm_apply_apply]
  intro hc; rcases (Equiv.Perm.containsPosetPattern_iff ω _).mp hc with ⟨e, he⟩
  refine containsPosetPattern_deletePos_of_forall_ne he fun x hx0 ↦ ?_
  let x' : Fin k := x.cast (size_completeBipartite k hk A)
  have hx'_zero : x' = ⟨0, hk⟩ := by
    by_contra hne
    have hpos : 0 < x'.val := Nat.pos_of_ne_zero fun hz ↦ hne (Fin.ext hz)
    let z0 : Fin (completeBipartite k hk A).size :=
      (⟨0, hk⟩ : Fin k).cast (size_completeBipartite k hk A).symm
    have he_lt : e z0 < e x := e.lt_iff_lt.mpr (Fin.val_fin_lt.mp hpos)
    rw [hx0] at he_lt; exact Nat.not_lt_zero _ he_lt
  have hsub : ∀ b ∈ Finset.univ \ A,
      ω (e (b.cast (size_completeBipartite k hk A).symm)) ∈ Finset.Iio (ω 0) := fun b hb ↦ by
    rw [Finset.mem_Iio, ← hx0]
    refine (isEmbedding_def _ _ _).mp he (b.cast (size_completeBipartite k hk A).symm) x ?_
    rw [lt_completeBipartite_iff]
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    exact ⟨(Finset.mem_sdiff.mp hb).2, by change x' ∈ A; rw [hx'_zero]; exact h0⟩
  have hinj : Function.Injective
      (fun b : Fin k ↦ ω (e (b.cast (size_completeBipartite k hk A).symm))) :=
    ω.injective.comp (e.injective.comp (Fin.cast_injective _))
  have hcard := Finset.card_le_card_of_injOn _ hsub hinj.injOn
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
    Fin.card_Iio] at hcard
  omega

end PEquivalence

end Papers.arxiv_2204_08936
