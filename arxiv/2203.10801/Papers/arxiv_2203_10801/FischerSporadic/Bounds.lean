module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.FischerSporadic.Fi22

import Mathlib.Tactic.FinCases

/-!
# Maximal Symmetric Subgroup Bounds for $Fi_{23}$ and $Fi_{24}$

This module proves Propositions 10 and 11 together with the `main.tex:264` subgroup erratum witness
of `arXiv:2203.10801v1`, and re-exports Proposition 9 and the repaired Lemma 5 via
`Papers.arxiv_2203_10801.FischerSporadic.Fi22`:

1. **Proposition 10 (`symEmbedBound_fi23`, `main.tex:250–260`)**: $\varphi(Fi_{23}) = 12$.
2. **Proposition 11 (`symEmbedBound_fi24`, `not_exists_transpositionHom_fi23_to_fi24_erratum`,
   `main.tex:261–265`)**: $\varphi(Fi_{24}) = 12$, alongside the formal proof that no
   3-transposition homomorphism $Fi_{23} \to Fi_{24}$ exists.

## Main declarations

- `Papers.arxiv_2203_10801.symEmbedBound_fi23`
- `Papers.arxiv_2203_10801.not_exists_transpositionHom_fi23_to_fi24_erratum`
- `Papers.arxiv_2203_10801.symEmbedBound_fi24`

## Source correspondence

- `main.tex`:
  - Proposition 10 (lines 250–260): `symEmbedBound_fi23`.
  - Proposition 11 (lines 261–265): `not_exists_transpositionHom_fi23_to_fi24_erratum`,
    `symEmbedBound_fi24`.

## Implementation notes

- `main.tex:254–258` (Lemma 5 / Proposition 10): Proposition 10 uses the repaired Lemma 5
  (`fi22_eightChain_unique_extend_of_tail_extends` from `FischerSporadic.Fi22`) together with an
  explicit pair of 8-chains in $PO_7^{-,+}(3)$ whose 5-tails cannot both be
  $\mathbb{F}_3$-linearly dependent in $PO_6^{+,+}(3)$.
- `main.tex:264` (Proposition 11): no 3-transposition homomorphism $Fi_{23} \to Fi_{24}$ exists
  (`not_exists_transpositionHom_fi23_to_fi24_erratum`); instead chain lifting from
  $C_{Fi_{24}}(d)/\langle d \rangle \cong Fi_{23}$ yields the 11-chain in $Fi_{24}$.
-/

public section

namespace Papers.arxiv_2203_10801

section Fi23AndFi24

private lemma snoc_eight {α : Type*} (f : Fin 8 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) f x 8 = x :=
  Fin.snoc_last (α := fun _ ↦ α) x f

private lemma finite_projOrthGroupF3 {n : ℕ} (Q : QuadraticForm (ZMod 3) (Fin n → ZMod 3)) :
    Finite (projOrthGroupF3 Q 1) := by
  let _ : Finite (orthReflectionGroupF3 Q 1) :=
    Finite.of_injective (fun g ↦ (g.1.1 : (Fin n → ZMod 3) → (Fin n → ZMod 3)))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (LinearEquiv.ext (congrFun h))))
  exact Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective

private lemma chain_bounds_of_symEmbedBound {G : Type*} [Group G] [Finite G] {D : Set G}
    (hG : IsThreeTranspositionGroup G D) {k : ℕ} (hb : PaperLib.Group.symEmbedBound G D = k + 1) :
    (∃ c : Fin k → G, IsTranspositionChain D c) ∧
    (∀ c : Fin (k + 1) → G, ¬ IsTranspositionChain D c) := by
  have hB := PaperLib.Group.hasBoundedChainLength_of_finite D
  rw [PaperLib.Group.symEmbedBound_eq_maxChainLength_add_one hG hB] at hb
  have hmax : PaperLib.Group.maxChainLength D = k := by omega
  obtain ⟨cmax, hcmax⟩ := PaperLib.Group.exists_maxChain hB
  exact ⟨⟨fun i ↦ cmax (Fin.cast hmax.symm i),
      ⟨fun i ↦ hcmax.1 _, fun i j h ↦ Fin.cast_injective hmax.symm (hcmax.2.1 h),
       fun i j hij ↦ hcmax.2.2 _ _ ((Fin.cast_injective hmax.symm).ne hij)⟩⟩,
    fun c hc ↦ by have := PaperLib.Group.le_maxChainLength hB hc; omega⟩

private lemma po7_minus_has_eight_and_no_nine :
    (∃ c : Fin 8 → projOrthGroupF3 (orthFormMinusF3 7) 1,
      IsTranspositionChain (projOrthReflectionSetF3 (orthFormMinusF3 7) 1) c) ∧
    (∀ c : Fin 9 → projOrthGroupF3 (orthFormMinusF3 7) 1,
      ¬ IsTranspositionChain (projOrthReflectionSetF3 (orthFormMinusF3 7) 1) c) :=
  let _ := finite_projOrthGroupF3 (orthFormMinusF3 7)
  chain_bounds_of_symEmbedBound (isThreeTranspositionGroup_projOrthGroupF3_minus (n := 7)
    (by decide)) (by rw [symEmbedBound_projOrthMinusPlusF3 (by decide)]; decide)

private lemma po8_plus_no_nine (c : Fin 9 → projOrthGroupF3 (orthFormPlusF3 8) 1) :
    ¬ IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 8) 1) c :=
  let _ := finite_projOrthGroupF3 (orthFormPlusF3 8)
  (chain_bounds_of_symEmbedBound (isThreeTranspositionGroup_projOrthGroupF3_plus (n := 8)
    (by decide)) (by rw [symEmbedBound_projOrthPlusPlusF3 (by decide)]; decide)).2 c

private lemma fi22_has_nine_and_no_ten :
    (∃ c : Fin 9 → Group.Fi22Group, IsTranspositionChain Group.fi22TranspositionSet c) ∧
    (∀ c : Fin 10 → Group.Fi22Group, ¬ IsTranspositionChain Group.fi22TranspositionSet c) :=
  let _ := PaperLib.Group.finite_fi22Group
  chain_bounds_of_symEmbedBound isThreeTranspositionGroup_fi22 symEmbedBound_fi22

private lemma doubleToSingleCentralizerQuot_injective {G : Type*} [Group G] {D : Set G}
    (hG : IsThreeTranspositionGroup G D) {d₁ d₂ : G} (hd₁ : d₁ ∈ D) (hnc : ¬ Commute d₁ d₂) :
    Function.Injective (Group.doubleToSingleCentralizerQuot D d₁ d₂) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff _).mp ha)
  have hval : d₁ ^ n = (a : G) := by
    simpa only [Subgroup.coe_zpow, MonoidHom.coe_mk, OneHom.coe_mk] using congrArg Subtype.val hn
  have hpow : d₁ ^ n = d₁ ^ (n % 2) := by
    calc d₁ ^ n = d₁ ^ (2 * (n / 2) + n % 2) := by rw [Int.mul_ediv_add_emod]
      _ = (d₁ ^ 2) ^ (n / 2) * d₁ ^ (n % 2) := by rw [zpow_add, zpow_mul, zpow_ofNat]
      _ = d₁ ^ (n % 2) := by rw [hG.sq_eq_one hd₁, one_zpow, one_mul]
  rcases Int.emod_two_eq n with h0 | h1
  · rw [hpow, h0, zpow_zero] at hval; exact Subtype.ext hval.symm
  · rw [hpow, h1, zpow_one] at hval
    have hcomm : Commute d₂ (a : G) := Subgroup.mem_centralizer_iff.mp
      (Group.generatedDoubleCentralizer_le_centralizer D d₁ d₂ a.2) d₂ (Or.inr rfl)
    exact absurd (hval ▸ hcomm.symm) hnc

private lemma orthReflectionChainOfVecs_fi23 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {Q : QuadraticForm (ZMod 3) V}
    (hinj : Set.InjOn (QuotientGroup.mk : orthReflectionGroupF3 Q 1 → projOrthGroupF3 Q 1)
      (orthReflectionGenSetF3 Q 1))
    {m : ℕ} (v : Fin m → V) (hv : ∀ i, Q (v i) = 1)
    (hne : ∀ i j : Fin m, i ≠ j → v i ≠ v j ∧ v i ≠ -v j)
    (hchain : ∀ i j : Fin m, i ≠ j →
      (Q.polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) :
    IsTranspositionChain (projOrthReflectionSetF3 Q 1)
      (fun i ↦ QuotientGroup.mk (orthReflectionGenF3 Q (v i) (hv i))) := by
  change PaperLib.Group.IsTranspositionChain _ _
  rw [projOrthReflectionSetF3_def, show (fun i ↦ QuotientGroup.mk
    (orthReflectionGenF3 Q (π := 1) (v i) (hv i))) = QuotientGroup.mk ∘ fun i ↦
    orthReflectionGenF3 Q (π := 1) (v i) (hv i) from rfl,
    isTranspositionChain_quotient_iff_of_injOn (conj_mem_orthReflectionGenSetF3 Q 1) _ hinj
    (fun i ↦ orthReflectionGenF3_mem Q (π := 1) (v i) (hv i)),
    PaperLib.Group.isTranspositionChain_iff]
  refine ⟨fun i ↦ orthReflectionGenF3_mem Q (π := 1) (v i) (hv i), fun i j hij ↦ ?_,
    fun i j hij ↦ ?_⟩
  · rcases (orthReflectionF3_eq_iff Q (π := 1) (hv i) (hv j)).mp
        (congrArg Subtype.val hij) with h | h <;>
      [by_contra hij'; by_contra hij']
    · exact (hne i j hij').1 h
    · exact (hne i j hij').2 h
  · have hne' : orthReflectionF3 Q (π := 1) (v i) (hv i) ≠
        orthReflectionF3 Q (π := 1) (v j) (hv j) := fun h ↦ by
      rcases (orthReflectionF3_eq_iff Q (π := 1) (hv i) (hv j)).mp h with h0 | h0
      · exact (hne i j hij).1 h0
      · exact (hne i j hij).2 h0
    have hiff : Commute (orthReflectionGenF3 Q (π := 1) (v i) (hv i))
        (orthReflectionGenF3 Q (π := 1) (v j) (hv j)) ↔
        Commute (orthReflectionF3 Q (π := 1) (v i) (hv i))
          (orthReflectionF3 Q (π := 1) (v j) (hv j)) :=
      ⟨fun hc ↦ Subtype.ext_iff.mp hc.eq, fun hc ↦ Subtype.ext hc.eq⟩
    rw [hiff, commute_orthReflectionF3_iff_of_ne Q (hv i) (hv j) hne', hchain i j hij]

private def dotMinus7 (x y : Fin 7 → ZMod 3) : ZMod 3 :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 - x 6 * y 6

private def allFin8 (p : Fin 8 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7

private lemma of_allFin8 {p : Fin 8 → Bool} (h : allFin8 p = true) (i : Fin 8) : p i = true := by
  simp only [allFin8, Bool.and_eq_true] at h
  fin_cases i <;> tauto

private def vecEq7 (x y : Fin 7 → ZMod 3) : Bool :=
  (x 0 == y 0) && (x 1 == y 1) && (x 2 == y 2) && (x 3 == y 3) &&
  (x 4 == y 4) && (x 5 == y 5) && (x 6 == y 6)

private lemma ne_of_vecEq7_false {x y : Fin 7 → ZMod 3} (h : vecEq7 x y = false) : x ≠ y := by
  intro heq; subst heq; simp [vecEq7] at h

private def vecs7A : Fin 8 → Fin 7 → ZMod 3
  | 0 => ![1, 2, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 2, 0, 0, 0, 0]
  | 2 => ![0, 0, 1, 2, 0, 0, 0]
  | 3 => ![0, 0, 0, 1, 2, 0, 0]
  | 4 => ![0, 0, 0, 0, 1, 2, 0]
  | 5 => ![1, 1, 1, 1, 1, 2, 1]
  | 6 => ![1, 1, 1, 1, 1, 1, 2]
  | 7 => ![1, 1, 1, 1, 1, 1, 1]

private def vecs7B : Fin 8 → Fin 7 → ZMod 3
  | 4 => ![2, 2, 2, 2, 0, 1, 0]
  | i => vecs7A i

private lemma orthFormMinusF3_seven_polar (x y : Fin 7 → ZMod 3) :
    (orthFormMinusF3 7).polarBilin x y = dotMinus7 x y := by
  rw [orthFormMinusF3_polarBilin_apply, Fin.sum_univ_seven]; simp [dotMinus7]; ring

private lemma orthFormMinusF3_seven_apply (x : Fin 7 → ZMod 3) :
    orthFormMinusF3 7 x = -dotMinus7 x x := by
  rw [orthFormMinusF3_apply, Fin.sum_univ_seven]; simp [dotMinus7]; ring

private lemma po7_minus_chain_of_bool (v : Fin 8 → Fin 7 → ZMod 3)
    (h1 : allFin8 (fun k ↦ -dotMinus7 (v k) (v k) == (1 : ZMod 3)) = true)
    (h2 : allFin8 (fun a ↦ allFin8 fun b ↦
      (a == b) || (!vecEq7 (v a) (v b) && !vecEq7 (v a) (-v b))) = true)
    (h3 : allFin8 (fun a ↦ allFin8 fun b ↦
      (a == b) || ((dotMinus7 (v a) (v b) == 0) ==
        (a.1 + 1 != b.1 && b.1 + 1 != a.1))) = true) :
    (∀ i, orthFormMinusF3 7 (v i) = 1) ∧
    (∀ i j : Fin 8, i ≠ j → v i ≠ v j ∧ v i ≠ -v j) ∧
    (∀ i j : Fin 8, i ≠ j →
      ((orthFormMinusF3 7).polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) := by
  refine ⟨fun i ↦ by rw [orthFormMinusF3_seven_apply]; exact beq_iff_eq.mp (of_allFin8 h1 i),
    fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have h := of_allFin8 (of_allFin8 h2 i) j
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    rcases h with rfl | ⟨ha, hb⟩
    · exact absurd rfl hij
    · exact ⟨ne_of_vecEq7_false ha, ne_of_vecEq7_false hb⟩
  · rw [orthFormMinusF3_seven_polar]
    have h := of_allFin8 (of_allFin8 h3 i) j
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact absurd rfl hij
    · rw [← beq_iff_eq, h, Bool.and_eq_true, bne_iff_ne, bne_iff_ne]

private lemma po7_minus_two_eightChains :
    ∃ (poA poB : Fin 8 → projOrthGroupF3 (orthFormMinusF3 7) 1),
      IsTranspositionChain (projOrthReflectionSetF3 (orthFormMinusF3 7) 1) poA ∧
      IsTranspositionChain (projOrthReflectionSetF3 (orthFormMinusF3 7) 1) poB ∧
      (∀ i : Fin 8, i ≠ 4 → poA i = poB i) ∧ poA 4 ≠ poB 4 := by
  obtain ⟨hvA, hneA, hchA⟩ := po7_minus_chain_of_bool vecs7A rfl rfl rfl
  obtain ⟨hvB, hneB, hchB⟩ := po7_minus_chain_of_bool vecs7B rfl rfl rfl
  obtain ⟨hinj, _⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simp) (orthFormMinusF3 7)
    (fun _ hz ↦ center_orthReflectionGroupF3_minus_eq_scalar (by omega) hz)
  refine ⟨fun i ↦ QuotientGroup.mk (orthReflectionGenF3 (orthFormMinusF3 7) (vecs7A i) (hvA i)),
    fun i ↦ QuotientGroup.mk (orthReflectionGenF3 (orthFormMinusF3 7) (vecs7B i) (hvB i)),
    orthReflectionChainOfVecs_fi23 hinj vecs7A hvA hneA hchA,
    orthReflectionChainOfVecs_fi23 hinj vecs7B hvB hneB hchB, ?_, ?_⟩
  · intro i hi; fin_cases i <;> first | exact absurd rfl hi | rfl
  · intro heq
    have hgen := hinj (orthReflectionGenF3_mem (orthFormMinusF3 7) (vecs7A 4) (hvA 4))
      (orthReflectionGenF3_mem (orthFormMinusF3 7) (vecs7B 4) (hvB 4)) heq
    rcases (orthReflectionF3_eq_iff (orthFormMinusF3 7) (π := 1) (hvA 4) (hvB 4)).mp
        (congrArg Subtype.val hgen) with h | h
    · exact ne_of_vecEq7_false (x := vecs7A 4) (y := vecs7B 4) rfl h
    · exact ne_of_vecEq7_false (x := vecs7A 4) (y := -vecs7B 4) rfl h

private lemma polarBilin_chain_of_projOrthChain
    {t : Fin 5 → projOrthGroupF3 (orthFormPlusF3 6) 1}
    (ht : IsTranspositionChain (projOrthReflectionSetF3 (orthFormPlusF3 6) 1) t)
    {w : Fin 5 → (Fin 6 → ZMod 3)} (hw : ∀ i, orthFormPlusF3 6 (w i) = 1)
    (hmk : ∀ i, t i = QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 6) (w i) (hw i))) :
    ∀ i j : Fin 5, i ≠ j →
      ((orthFormPlusF3 6).polarBilin (w i) (w j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := by
  obtain ⟨hinj, _⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simp) (orthFormPlusF3 6)
    (fun _ hz ↦ center_orthReflectionGroupF3_plus_eq_scalar (by omega) hz)
  have hd : IsTranspositionChain (orthReflectionGenSetF3 (orthFormPlusF3 6) 1)
      (fun i ↦ orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (w i) (hw i)) := by
    rw [projOrthReflectionSetF3_def, show t = QuotientGroup.mk ∘ fun i ↦
      orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (w i) (hw i) from funext hmk] at ht
    exact (isTranspositionChain_quotient_iff_of_injOn
      (conj_mem_orthReflectionGenSetF3 (orthFormPlusF3 6) 1) _ hinj
      (fun i ↦ orthReflectionGenF3_mem (orthFormPlusF3 6) (w i) (hw i))).mp ht
  intro i j hij
  have hne : orthReflectionF3 (orthFormPlusF3 6) (π := 1) (w i) (hw i) ≠
      orthReflectionF3 (orthFormPlusF3 6) (π := 1) (w j) (hw j) :=
    fun h ↦ hij (hd.2.1 (Subtype.ext h))
  rw [← commute_orthReflectionF3_iff_of_ne (orthFormPlusF3 6) (π := 1) (hw i) (hw j) hne]
  exact (⟨fun hc ↦ Subtype.ext hc.eq, fun hc ↦ Subtype.ext_iff.mp hc.eq⟩ :
    Commute (orthReflectionF3 (orthFormPlusF3 6) (π := 1) (w i) (hw i))
      (orthReflectionF3 (orthFormPlusF3 6) (π := 1) (w j) (hw j)) ↔
    Commute (orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (w i) (hw i))
      (orthReflectionGenF3 (orthFormPlusF3 6) (π := 1) (w j) (hw j))).trans (hd.2.2 i j hij)

private lemma linearIndependent_or_of_two_f3_fiveChains {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] (Q : QuadraticForm (ZMod 3) V) {wA wB : Fin 5 → V}
    (hQA : ∀ i, Q (wA i) = 1) (hQB : ∀ i, Q (wB i) = 1)
    (hagree : ∀ i : Fin 4, wB i.succ = wA i.succ) (hdiff : wA 0 ≠ wB 0 ∧ wA 0 ≠ -wB 0)
    (hchainA : ∀ i j : Fin 5, i ≠ j →
      (Q.polarBilin (wA i) (wA j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1))
    (hchainB : ∀ i j : Fin 5, i ≠ j →
      (Q.polarBilin (wB i) (wB j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) :
    LinearIndependent (ZMod 3) wA ∨ LinearIndependent (ZMod 3) wB := by
  set B := Q.polarBilin
  have hdiag : ∀ v : V, Q v = 1 → B v v = -1 := fun v hv ↦ by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
      Nat.cast_ofNat, hv]; decide
  have hsym : ∀ x y : V, B x y = B y x := fun x y ↦ QuadraticMap.polar_comm Q x y
  have hli_rev : LinearIndependent (ZMod 3) (fun i : Fin 4 ↦ wA i.castSucc.rev) :=
    linearIndependent_of_bilinChain B (fun i : Fin 5 ↦ wA i.rev)
      (fun i j hij ↦ (hchainA i.rev j.rev (Fin.rev_injective.ne (Fin.ne_of_val_ne (by omega)))).mpr
        (by simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega))
      (fun i h0 ↦ by
        have h := (hchainA i.castSucc.rev i.succ.rev
          (Fin.rev_injective.ne (Fin.ne_of_val_ne (by simp)))).mp h0
        simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ] at h; have := i.isLt; omega)
  have hu_eq : (fun i : Fin 4 ↦ wA i.rev.castSucc.rev) = (fun i : Fin 4 ↦ wA i.succ) :=
    funext fun i ↦ congrArg wA (Fin.ext (by
      simp only [Fin.val_succ, Fin.val_rev, Fin.val_castSucc]; have := i.isLt; omega))
  have hu : LinearIndependent (ZMod 3) (fun i : Fin 4 ↦ wA i.succ) :=
    hu_eq ▸ hli_rev.comp Fin.rev Fin.rev_injective
  let b12 : ZMod 3 := B (wA 1) (wA 2)
  let b23 : ZMod 3 := B (wA 2) (wA 3)
  let b34 : ZMod 3 := B (wA 3) (wA 4)
  have hb23_ne : b23 ≠ 0 := fun h0 ↦ ((hchainA 2 3 (by decide)).mp h0).1 rfl
  have hb34_ne : b34 ≠ 0 := fun h0 ↦ ((hchainA 3 4 (by decide)).mp h0).1 rfl
  have hsq_of_ne : ∀ z : ZMod 3, z ≠ 0 → z * z = 1 := fun z hz ↦ by
    rcases zmod3_cases z with rfl | rfl | rfl <;> first | exact absurd rfl hz | decide
  have hspan : ∀ y : V, Q y = 1 →
      ¬ LinearIndependent (ZMod 3) (Fin.cases y (fun i : Fin 4 ↦ wA i.succ)) →
      B y (wA 2) = 0 → B y (wA 3) = 0 → B y (wA 4) = 0 →
      ∃ a : ZMod 3, a ≠ 0 ∧
        y = a • (wA 1 - (b12 * b23) • wA 3 - (b12 * b23 * b34) • wA 4) := by
    intro y hQy hnotli hy2 hy3 hy4
    rw [Fintype.linearIndependent_iff] at hnotli; push Not at hnotli
    obtain ⟨c, hcsum, j0, hj0⟩ := hnotli
    rw [Fin.sum_univ_succ] at hcsum
    simp only [Fin.cases_zero, Fin.cases_succ] at hcsum
    have hc0 : c 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, zero_add] at hcsum
      exact hj0 (Fin.cases h0 (Fintype.linearIndependent_iff.mp hu _ hcsum) j0)
    let a : Fin 4 → ZMod 3 := fun i ↦ -(c 0)⁻¹ * c i.succ
    have hy_lin : y = a 0 • wA 1 + a 1 • wA 2 + a 2 • wA 3 + a 3 • wA 4 := by
      have h2 : y = (c 0)⁻¹ • (-∑ i : Fin 4, c i.succ • wA i.succ) := by
        rw [← eq_neg_of_add_eq_zero_left hcsum, inv_smul_smul₀ hc0]
      rw [h2, ← Finset.sum_neg_distrib, Finset.smul_sum, Fin.sum_univ_four]
      simp only [a, neg_mul, neg_smul, smul_neg, smul_smul]; rfl
    have ha3 : a 3 = a 2 * b34 := by
      rw [hy_lin, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul] at hy4
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        (hchainA 1 4 (by decide)).mpr (by decide), (hchainA 2 4 (by decide)).mpr (by decide),
        hdiag (wA 4) (hQA 4), mul_zero, zero_add] at hy4
      exact (sub_eq_zero.mp (by simpa [b34, sub_eq_add_neg] using hy4)).symm
    have ha1 : a 1 = 0 := by
      rw [hy_lin, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul] at hy3
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        (hchainA 1 3 (by decide)).mpr (by decide), hdiag (wA 3) (hQA 3),
        hsym (wA 4) (wA 3), mul_zero, zero_add] at hy3
      have hBy3 : a 1 * b23 - a 2 + a 3 * b34 = 0 := by simpa [b23, b34, sub_eq_add_neg] using hy3
      rw [ha3, mul_assoc (a 2) b34 b34, hsq_of_ne b34 hb34_ne, mul_one, sub_add_cancel] at hBy3
      exact (mul_eq_zero.mp hBy3).resolve_right hb23_ne
    have ha2 : a 2 = -(a 0 * b12 * b23) := by
      rw [hy_lin, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul] at hy2
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ha1,
        (hchainA 4 2 (by decide)).mpr (by decide), hsym (wA 3) (wA 2),
        zero_mul, mul_zero, add_zero] at hy2
      have h := congrArg (· * b23) (by simpa [b12, b23] using hy2 : a 0 * b12 + a 2 * b23 = 0)
      simp only [add_mul, zero_mul, mul_assoc, hsq_of_ne b23 hb23_ne, mul_one] at h
      exact eq_neg_of_add_eq_zero_right (by rwa [← mul_assoc] at h)
    have hy_form : y = a 0 • (wA 1 - (b12 * b23) • wA 3 - (b12 * b23 * b34) • wA 4) := by
      have ha3' : a 3 = -(a 0 * b12 * b23 * b34) := by rw [ha3, ha2]; ring
      rw [hy_lin, ha1, zero_smul, add_zero, ha2, ha3']; module
    refine ⟨a 0, fun h0 ↦ ?_, hy_form⟩
    rw [h0, zero_smul] at hy_form; rw [hy_form, map_zero] at hQy
    exact (by decide : (0 : ZMod 3) ≠ 1) hQy
  by_contra h; push Not at h; obtain ⟨hnotA, hnotB⟩ := h
  have hwA_eq : Fin.cases (wA 0) (fun i : Fin 4 ↦ wA i.succ) = wA :=
    funext <| Fin.cases rfl fun _ ↦ rfl
  have hwB_eq : Fin.cases (wB 0) (fun i : Fin 4 ↦ wA i.succ) = wB :=
    funext <| Fin.cases rfl fun i ↦ (hagree i).symm
  have hag2 : wB 2 = wA 2 := hagree 1
  have hag3 : wB 3 = wA 3 := hagree 2
  have hag4 : wB 4 = wA 4 := hagree 3
  obtain ⟨aA, haA, hformA⟩ := hspan (wA 0) (hQA 0) (hwA_eq.symm ▸ hnotA)
    ((hchainA 0 2 (by decide)).mpr (by decide)) ((hchainA 0 3 (by decide)).mpr (by decide))
    ((hchainA 0 4 (by decide)).mpr (by decide))
  obtain ⟨aB, haB, hformB⟩ := hspan (wB 0) (hQB 0) (hwB_eq.symm ▸ hnotB)
    (by rw [← hag2]; exact (hchainB 0 2 (by decide)).mpr (by decide))
    (by rw [← hag3]; exact (hchainB 0 3 (by decide)).mpr (by decide))
    (by rw [← hag4]; exact (hchainB 0 4 (by decide)).mpr (by decide))
  rcases (by rcases zmod3_cases aA with rfl | rfl | rfl <;>
      rcases zmod3_cases aB with rfl | rfl | rfl <;>
      first | exact absurd rfl haA | exact absurd rfl haB | decide :
      aA = aB ∨ aA = -aB) with heq | hneg
  · exact hdiff.1 (hformA.trans (heq ▸ hformB.symm))
  · exact hdiff.2 (by rw [hformA, hformB, hneg, neg_smul])

private lemma exists_fi23_eightChain_tail_extends {d1 d2 : Group.Fi23Group}
    (hd1 : d1 ∈ Group.fi23TranspositionSet) (hd2 : d2 ∈ Group.fi23TranspositionSet)
    (hnc : ¬ Commute d1 d2)
    (eFi22 : PaperLib.Group.TranspositionMulEquiv
      (Group.transpositionCentralizerQuot Group.Fi23Group d1)
      (Group.transpositionCentralizerQuotSet Group.fi23TranspositionSet d1)
      Group.Fi22Group Group.fi22TranspositionSet) :
    ∃ c : Fin 8 → Group.generatedDoubleCentralizer Group.Fi23Group
        Group.fi23TranspositionSet d1 d2,
      IsTranspositionChain
        (Group.generatedDoubleCentralizerSet Group.fi23TranspositionSet d1 d2) c ∧
      let r : Fin 8 → Group.Fi22Group :=
        fun j ↦ eFi22 (Group.doubleToSingleCentralizerQuot Group.fi23TranspositionSet d1 d2
          (c (Fin.rev j)))
      ∃ g6 ∈ Group.generatedDoubleCentralizer Group.Fi22Group
          Group.fi22TranspositionSet (r 0) (r 1),
        g6 ∈ Group.fi22TranspositionSet ∧
        IsTranspositionChain Group.fi22TranspositionSet
          (Fin.snoc (α := fun _ ↦ Group.Fi22Group) (fun i : Fin 5 ↦ r i.succ.succ.succ) g6) := by
  have hG23 := PaperLib.Group.isThreeTranspositionGroup_fi23Group
  obtain ⟨poA, poB, hpoA, hpoB, hpo_agree, hpo_diff⟩ := po7_minus_two_eightChains
  obtain ⟨eO7_0⟩ := PaperLib.Group.fi23_doubleCentralizer_equiv hd1 hd2 hnc
  let eO7 := eO7_0.trans (transpositionMulEquiv_projOrthMinusZMod3 7)
  let cA := eO7.symm ∘ poA
  let cB := eO7.symm ∘ poB
  have hcA : IsTranspositionChain
      (Group.generatedDoubleCentralizerSet Group.fi23TranspositionSet d1 d2) cA :=
    (eO7.symm.isTranspositionChain_iff _).mpr hpoA
  have hcB : IsTranspositionChain
      (Group.generatedDoubleCentralizerSet Group.fi23TranspositionSet d1 d2) cB :=
    (eO7.symm.isTranspositionChain_iff _).mpr hpoB
  let toFi22 := fun x ↦ eFi22 (Group.doubleToSingleCentralizerQuot Group.fi23TranspositionSet
    d1 d2 x)
  let rA : Fin 8 → Group.Fi22Group := fun j ↦ toFi22 (cA (Fin.rev j))
  let rB : Fin 8 → Group.Fi22Group := fun j ↦ toFi22 (cB (Fin.rev j))
  have mk_r_ch : ∀ {c}, IsTranspositionChain
      (Group.generatedDoubleCentralizerSet Group.fi23TranspositionSet d1 d2) c →
      IsTranspositionChain Group.fi22TranspositionSet (fun j : Fin 8 ↦ toFi22 (c (Fin.rev j))) :=
    fun {c} hc ↦ by
      have hch : IsTranspositionChain Group.fi22TranspositionSet (fun j ↦ toFi22 (c j)) :=
        (eFi22.isTranspositionChain_iff _).mpr
          (Group.isTranspositionChain_doubleToSingleCentralizerQuot hG23 hd1 hnc hc)
      exact ⟨fun j ↦ hch.1 j.rev, hch.2.1.comp Fin.rev_injective, fun i j hij ↦ by
        rw [hch.2.2 i.rev j.rev (Fin.rev_injective.ne hij), Fin.val_rev, Fin.val_rev]
        have := i.isLt; have := j.isLt; omega⟩
  have hrA := mk_r_ch hcA
  have hrB := mk_r_ch hcB
  have hr_agree : ∀ j : Fin 8, j ≠ 3 → rA j = rB j := fun j hj ↦ congrArg (toFi22 ∘ eO7.symm)
    (hpo_agree j.rev fun h ↦ hj (Fin.ext (by
      have hv := congrArg Fin.val h; simp only [Fin.val_rev] at hv; omega)))
  have hr_diff : rA 3 ≠ rB 3 := fun heq ↦
    hpo_diff (eO7.symm.injective (doubleToSingleCentralizerQuot_injective hG23 hd1 hnc
      (eFi22.injective heq)))
  let r0 := rA 0; let r1 := rA 1
  have hnc01 : ¬ Commute r0 r1 := fun hc ↦ ((hrA.2.2 0 1 (by decide)).mp hc).1 rfl
  let H22 := Group.generatedDoubleCentralizer Group.Fi22Group Group.fi22TranspositionSet r0 r1
  have mk_tail : ∀ (r : Fin 8 → Group.Fi22Group),
      IsTranspositionChain Group.fi22TranspositionSet r → r 0 = r0 → r 1 = r1 →
      ∃ t : Fin 5 → H22, (∀ i, (t i : Group.Fi22Group) = r i.succ.succ.succ) ∧
        IsTranspositionChain
          (Group.generatedDoubleCentralizerSet Group.fi22TranspositionSet r0 r1) t := by
    intro r hr h0 h1
    let t : Fin 5 → H22 := fun i ↦ ⟨r i.succ.succ.succ, by
      rw [show H22 = _ from
        Group.generatedDoubleCentralizer_def Group.Fi22Group Group.fi22TranspositionSet r0 r1]
      exact Subgroup.subset_closure ⟨hr.1 _, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rcases hy with rfl | rfl
        · rw [← h0]; exact ((hr.2.2 0 i.succ.succ.succ (Fin.ne_of_val_ne (by simp))).mpr
            ⟨by simp, by simp⟩).eq
        · rw [← h1]; exact ((hr.2.2 1 i.succ.succ.succ
            (Fin.ne_of_val_ne (by simp))).mpr ⟨by simp, by simp⟩).eq⟩⟩
    refine ⟨t, fun _ ↦ rfl, fun i ↦ hr.1 _,
      fun i j hij ↦ Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _
        (hr.2.1 (congrArg Subtype.val hij)))), fun i j hij ↦ ?_⟩
    have hiff := hr.2.2 i.succ.succ.succ j.succ.succ.succ
      ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne hij)))
    simp only [Fin.val_succ] at hiff
    exact ⟨fun hc ↦ by have := hiff.mp (congrArg Subtype.val hc.eq); omega,
      fun hidx ↦ Subtype.ext ((hiff.mpr (by omega)).eq)⟩
  obtain ⟨tailA, htailA_val, htailA_ch⟩ := mk_tail rA hrA rfl rfl
  obtain ⟨tailB, htailB_val, htailB_ch⟩ :=
    mk_tail rB hrB (hr_agree 0 (by decide)).symm (hr_agree 1 (by decide)).symm
  obtain ⟨eO6_0⟩ := PaperLib.Group.fi22_doubleCentralizer_equiv (hrA.1 0) (hrA.1 1) hnc01
  let eO6 := eO6_0.trans (transpositionMulEquiv_projOrthPlusZMod3 6)
  let tA := eO6 ∘ tailA; let tB := eO6 ∘ tailB
  have htA := (eO6.isTranspositionChain_iff _).mpr htailA_ch
  have htB := (eO6.isTranspositionChain_iff _).mpr htailB_ch
  have ht_agree : ∀ i : Fin 4, tB i.succ = tA i.succ := fun i ↦ congrArg eO6 (Subtype.ext (by
    rw [htailB_val i.succ, htailA_val i.succ]
    exact (hr_agree i.succ.succ.succ.succ (Fin.ne_of_val_ne (by simp))).symm))
  have ht_diff : tA 0 ≠ tB 0 := fun heq ↦ hr_diff (by
    have h3 : (0 : Fin 5).succ.succ.succ = (3 : Fin 8) := rfl
    rw [← h3, ← htailA_val 0, ← htailB_val 0]
    exact congrArg Subtype.val (eO6.injective heq))
  obtain ⟨hinj6, _⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simp) (orthFormPlusF3 6)
    (fun _ hz ↦ center_orthReflectionGroupF3_plus_eq_scalar (by omega) hz)
  obtain ⟨dA, hdA_mk, hdA⟩ := exists_lift_transpositionChain_of_injOn
    (conj_mem_orthReflectionGenSetF3 (orthFormPlusF3 6) 1) _ hinj6
    (by rw [← projOrthReflectionSetF3_def]; exact htA)
  choose wA hwA hdA_eq using fun i : Fin 5 ↦ (mem_orthReflectionGenSetF3_iff _ _ _).mp (hdA.1 i)
  have htA_mk : ∀ i : Fin 5,
      tA i = QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 6) (wA i) (hwA i)) := fun i ↦
    (hdA_mk i).symm.trans (congrArg QuotientGroup.mk
      (show dA i = orthReflectionGenF3 (orthFormPlusF3 6) (wA i) (hwA i) from
        Subtype.ext (hdA_eq i)))
  obtain ⟨dB0, hdB0_mem, hdB0_mk⟩ :=
    (Set.ext_iff.mp (projOrthReflectionSetF3_def (orthFormPlusF3 6) 1) (tB 0)).mp (htB.1 0)
  obtain ⟨wB0, hwB0, hdB0_eq⟩ := (mem_orthReflectionGenSetF3_iff _ _ _).mp hdB0_mem
  let wB : Fin 5 → (Fin 6 → ZMod 3) := Fin.cases wB0 (fun i : Fin 4 ↦ wA i.succ)
  have hwB : ∀ i : Fin 5, orthFormPlusF3 6 (wB i) = 1 := Fin.cases hwB0 (fun i ↦ hwA i.succ)
  have htB_mk : ∀ i : Fin 5,
      tB i = QuotientGroup.mk (orthReflectionGenF3 (orthFormPlusF3 6) (wB i) (hwB i)) :=
    Fin.cases ((hdB0_mk.symm).trans (congrArg QuotientGroup.mk (Subtype.ext hdB0_eq)))
      (fun i ↦ (ht_agree i).trans (htA_mk i.succ))
  have hdiff_w : wA 0 ≠ wB 0 ∧ wA 0 ≠ -wB 0 :=
    ⟨fun h ↦ ht_diff (by rw [htA_mk 0, htB_mk 0]; exact congrArg QuotientGroup.mk (Subtype.ext
        ((orthReflectionF3_eq_iff (orthFormPlusF3 6) (hwA 0) (hwB 0)).mpr (Or.inl h)))),
     fun h ↦ ht_diff (by rw [htA_mk 0, htB_mk 0]; exact congrArg QuotientGroup.mk (Subtype.ext
        ((orthReflectionF3_eq_iff (orthFormPlusF3 6) (hwA 0) (hwB 0)).mpr (Or.inr h))))⟩
  have finish : ∀ {c} (_ : IsTranspositionChain
        (Group.generatedDoubleCentralizerSet Group.fi23TranspositionSet d1 d2) c)
      (tail : Fin 5 → H22), (∀ i, (tail i : Group.Fi22Group) = toFi22 (c i.succ.succ.succ.rev)) →
      toFi22 (c (Fin.rev 0)) = r0 → toFi22 (c (Fin.rev 1)) = r1 →
      ∀ (ci : orthPlusPlusF3SixIndepFiveChains), ci.1.1 = eO6 ∘ tail →
      ∃ g6 ∈ Group.generatedDoubleCentralizer Group.Fi22Group Group.fi22TranspositionSet
          (toFi22 (c (Fin.rev 0))) (toFi22 (c (Fin.rev 1))),
        g6 ∈ Group.fi22TranspositionSet ∧ IsTranspositionChain Group.fi22TranspositionSet
          (Fin.snoc (α := fun _ ↦ Group.Fi22Group)
            (fun i : Fin 5 ↦ toFi22 (c i.succ.succ.succ.rev)) g6) := by
    intro c _ tail htail_val hr0_eq hr1_eq ci hci
    obtain ⟨d6_po, hd6_po, -⟩ := existsUnique_extend_orthPlusPlusF3SixIndepFiveChain ci
    rw [hci] at hd6_po
    let g6H : H22 := eO6.symm d6_po
    have hsnoc_H : IsTranspositionChain
        (Group.generatedDoubleCentralizerSet Group.fi22TranspositionSet r0 r1)
        (Fin.snoc (α := fun _ ↦ H22) tail g6H) := by
      have heq : eO6.symm ∘ Fin.snoc (eO6 ∘ tail) d6_po = Fin.snoc (α := fun _ ↦ H22) tail g6H :=
        funext <| Fin.lastCases (by rw [Function.comp_apply, Fin.snoc_last, Fin.snoc_last])
          fun i ↦ by
            rw [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply,
              eO6.symm_apply_apply]
      rw [← heq]; exact (eO6.symm.isTranspositionChain_iff _).mpr hd6_po
    have hval : ∀ k : Fin 6, (Fin.snoc (α := fun _ ↦ H22) tail g6H k : Group.Fi22Group) =
        Fin.snoc (α := fun _ ↦ Group.Fi22Group) (fun i : Fin 5 ↦ toFi22 (c i.succ.succ.succ.rev))
          (g6H : Group.Fi22Group) k :=
      Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last]) fun i ↦ by
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, htail_val i]
    refine ⟨(g6H : Group.Fi22Group), by rw [hr0_eq, hr1_eq]; exact g6H.2,
      by have h5 := hsnoc_H.1 (Fin.last 5); rwa [Fin.snoc_last] at h5,
      fun k ↦ by rw [← hval k]; exact hsnoc_H.1 k,
      fun i j hij ↦ hsnoc_H.2.1 (Subtype.ext (by rw [hval i, hval j]; exact hij)),
      fun i j hij ↦ by
        rw [← hval i, ← hval j]
        exact ⟨fun hc' ↦ (hsnoc_H.2.2 i j hij).mp (Subtype.ext hc'.eq),
          fun hidx ↦ congrArg Subtype.val ((hsnoc_H.2.2 i j hij).mpr hidx).eq⟩⟩
  rcases linearIndependent_or_of_two_f3_fiveChains (orthFormPlusF3 6) hwA hwB (fun _ ↦ rfl)
      hdiff_w (polarBilin_chain_of_projOrthChain htA hwA htA_mk)
      (polarBilin_chain_of_projOrthChain htB hwB htB_mk) with hliA | hliB
  · exact ⟨cA, hcA, finish hcA tailA htailA_val rfl rfl ⟨⟨tA, htA⟩, wA, hwA, htA_mk, hliA⟩ rfl⟩
  · exact ⟨cB, hcB, finish hcB tailB htailB_val (hr_agree 0 (by decide)).symm
      (hr_agree 1 (by decide)).symm ⟨⟨tB, htB⟩, wB, hwB, htB_mk, hliB⟩ rfl⟩

/-- **Proposition 10 (`main.tex:250–260`)**: for the second Fischer sporadic group $Fi_{23}$
(`M(23)`), $\varphi(Fi_{23}) = 12$. -/
theorem symEmbedBound_fi23 :
    symEmbedBound Group.Fi23Group Group.fi23TranspositionSet = 12 := by
  have hG := PaperLib.Group.isThreeTranspositionGroup_fi23Group
  obtain ⟨⟨c9_fi22, hc9_fi22⟩, hno10_fi22⟩ := fi22_has_nine_and_no_ten
  refine symEmbedBound_eq_of_chain_bounds hG ?_ ?_
  · -- First obtain a non-commuting pair x₁, x₂ ∈ D(Fi23) by lifting c9_fi22
    obtain ⟨e0⟩ := PaperLib.Group.fi23_centralizerQuot_equiv Group.fi23BaseTransposition_mem
    obtain ⟨cL0, -, hcL0_ch, -, -⟩ := Group.exists_lift_chain_of_centralizerQuot hG
      Group.fi23BaseTransposition_mem ((e0.symm.isTranspositionChain_iff _).mpr hc9_fi22)
    let x₁ := cL0 0
    let x₂ := cL0 1
    have hx₁ : x₁ ∈ Group.fi23TranspositionSet := hcL0_ch.1 0
    have hx₂ : x₂ ∈ Group.fi23TranspositionSet := hcL0_ch.1 1
    have hnc12 : ¬ Commute x₁ x₂ := fun hc ↦ ((hcL0_ch.2.2 0 1 (by decide)).mp hc).1 rfl
    obtain ⟨eFi22⟩ := PaperLib.Group.fi23_centralizerQuot_equiv hx₁
    obtain ⟨eO0⟩ := PaperLib.Group.fi23_doubleCentralizer_equiv hx₁ hx₂ hnc12
    let eO := eO0.trans (transpositionMulEquiv_projOrthMinusZMod3 7)
    obtain ⟨-, hno9_po⟩ := po7_minus_has_eight_and_no_nine
    obtain ⟨c₈, hc₈, htail⟩ := exists_fi23_eightChain_tail_extends hx₁ hx₂ hnc12 eFi22
    let c₈_fi22 : Fin 8 → Group.Fi22Group :=
      fun i ↦ eFi22 (Group.doubleToSingleCentralizerQuot Group.fi23TranspositionSet x₁ x₂ (c₈ i))
    have hc₈_fi22 : IsTranspositionChain Group.fi22TranspositionSet c₈_fi22 :=
      (eFi22.isTranspositionChain_iff _).mpr
        (Group.isTranspositionChain_doubleToSingleCentralizerQuot hG hx₁ hnc12 hc₈)
    let r : Fin 8 → Group.Fi22Group := fun j ↦ c₈_fi22 (Fin.rev j)
    have hr : IsTranspositionChain Group.fi22TranspositionSet r :=
      ⟨fun j ↦ hc₈_fi22.1 (Fin.rev j), hc₈_fi22.2.1.comp Fin.rev_injective, fun i j hij ↦ by
        rw [hc₈_fi22.2.2 (Fin.rev i) (Fin.rev j) (Fin.rev_injective.ne hij),
          Fin.val_rev, Fin.val_rev]
        have := i.isLt; have := j.isLt; omega⟩
    obtain ⟨w₉, hw₉_snoc, -⟩ := fi22_eightChain_unique_extend_of_tail_extends hr htail
    have hw₉_cons : IsTranspositionChain Group.fi22TranspositionSet
        (Fin.cons (α := fun _ ↦ Group.Fi22Group) w₉ c₈_fi22) := by
      let f9 : Fin 9 → Group.Fi22Group :=
        fun j ↦ Fin.snoc (α := fun _ ↦ Group.Fi22Group) r w₉ (Fin.rev j)
      have hf9_ch : IsTranspositionChain Group.fi22TranspositionSet f9 :=
        ⟨fun j ↦ hw₉_snoc.1 (Fin.rev j), hw₉_snoc.2.1.comp Fin.rev_injective, fun i j hij ↦ by
          rw [hw₉_snoc.2.2 (Fin.rev i) (Fin.rev j) (Fin.rev_injective.ne hij),
            Fin.val_rev, Fin.val_rev]
          have := i.isLt; have := j.isLt; omega⟩
      have hf9_eq : f9 = Fin.cons (α := fun _ ↦ Group.Fi22Group) w₉ c₈_fi22 :=
        funext <| Fin.cases
          (by dsimp [f9]; rw [snoc_eight]; rfl)
          fun i ↦ by
            dsimp [f9, r]
            have hlt : (Fin.rev i.succ).1 < 8 := by simp [Fin.val_rev]; omega
            have hcast : Fin.rev i.succ = (⟨(Fin.rev i.succ).1, hlt⟩ : Fin 8).castSucc := rfl
            rw [hcast, Fin.snoc_castSucc]
            congr 1; ext; simp [Fin.val_rev]; omega
      exact hf9_eq ▸ hf9_ch
    have hq_cons : IsTranspositionChain
        (Group.transpositionCentralizerQuotSet Group.fi23TranspositionSet x₁)
        (Fin.cons (α := fun _ ↦ Group.transpositionCentralizerQuot Group.Fi23Group x₁)
          (eFi22.symm w₉)
          (fun i ↦ Group.doubleToSingleCentralizerQuot Group.fi23TranspositionSet x₁ x₂
            (c₈ i))) := by
      have heq : eFi22.symm ∘ Fin.cons (α := fun _ ↦ Group.Fi22Group) w₉ c₈_fi22 =
          Fin.cons (α := fun _ ↦ Group.transpositionCentralizerQuot Group.Fi23Group x₁)
            (eFi22.symm w₉)
            (fun i ↦ Group.doubleToSingleCentralizerQuot Group.fi23TranspositionSet x₁ x₂
              (c₈ i)) :=
        funext <| Fin.cases rfl fun _ ↦ eFi22.toMulEquiv.symm_apply_apply _
      rw [← heq]
      exact (eFi22.symm.isTranspositionChain_iff _).mpr hw₉_cons
    obtain ⟨x₃, hcomm13, hx3_ne_x1, -, hch3⟩ :=
      lift_prepended_doubleCentralizer_chain hG hx₁ (by decide) c₈ hc₈ (eFi22.symm w₉) hq_cons
    have hnc23 : ¬ Commute x₂ x₃ := fun hcomm23 ↦ by
      obtain ⟨x₃D, -, hf9_ch⟩ :=
        exists_cons_generatedDoubleCentralizer_of_commute hcomm13 hcomm23 c₈ hc₈ hch3
      exact hno9_po (eO ∘ Fin.cons x₃D c₈) ((eO.isTranspositionChain_iff _).mpr hf9_ch)
    exact ⟨_, prepend_two_to_centralizer_chain hx₁ hx₂ hnc12 hcomm13 hnc23 hx3_ne_x1.symm c₈ hch3⟩
  · intro c12 hc12
    obtain ⟨cQ, hcQ⟩ := isTranspositionChain_centralizerQuot_init hG (m := 10) hc12
    obtain ⟨eFi22⟩ := PaperLib.Group.fi23_centralizerQuot_equiv (hc12.1 (Fin.last 11))
    exact hno10_fi22 (eFi22 ∘ cQ) ((eFi22.isTranspositionChain_iff _).mpr hcQ)

/-- **Proposition 11 Erratum Witness (`main.tex:264`)**: contrary to the wording at `main.tex:264`
("$G$ has a subgroup of type $M(23)$"), no group homomorphism `Fi23Group →* Fi24Group` maps
`fi23TranspositionSet` into `fi24TranspositionSet`. -/
theorem not_exists_transpositionHom_fi23_to_fi24_erratum :
    ¬ ∃ φ : Group.Fi23Group →* Group.Fi24Group,
      ∀ d ∈ Group.fi23TranspositionSet, φ d ∈ Group.fi24TranspositionSet :=
  Group.not_exists_transpositionHom_fi23_to_fi24

/-- **Proposition 11 (`main.tex:261–265`)**: for the third Fischer sporadic 3-transposition group
$Fi_{24} = Fi_{24}' \cdot 2$ (`M(24)`), $\varphi(Fi_{24}) = 12$. -/
theorem symEmbedBound_fi24 :
    symEmbedBound Group.Fi24Group Group.fi24TranspositionSet = 12 := by
  have hG := PaperLib.Group.isThreeTranspositionGroup_fi24Group
  refine symEmbedBound_eq_of_chain_bounds hG ?_ ?_
  · let _ : Finite Group.Fi23Group := PaperLib.Group.finite_fi23Group
    obtain ⟨⟨c11_23, hc11_23⟩, -⟩ :=
      chain_bounds_of_symEmbedBound PaperLib.Group.isThreeTranspositionGroup_fi23Group
        symEmbedBound_fi23
    obtain ⟨eFi23⟩ := PaperLib.Group.fi24_centralizerQuot_equiv Group.fi24BaseTransposition_mem
    obtain ⟨c11_24, -, hc11_24, -, -⟩ :=
      Group.exists_lift_chain_of_centralizerQuot hG Group.fi24BaseTransposition_mem
        ((eFi23.symm.isTranspositionChain_iff _).mpr hc11_23)
    exact ⟨c11_24, hc11_24⟩
  · intro c12 hc12
    have hx₁ : c12 0 ∈ Group.fi24TranspositionSet := hc12.1 0
    have hx₂ : c12 1 ∈ Group.fi24TranspositionSet := hc12.1 1
    have hnc12 : ¬ Commute (c12 0) (c12 1) := fun hc ↦ ((hc12.2.2 0 1 (by decide)).mp hc).1 rfl
    have hc9_H := Group.isTranspositionChain_generatedDoubleCentralizer (k := 9) hc12
    obtain ⟨π, hπ_swap, hπ_equiv⟩ :=
      PaperLib.Group.fi24_doubleCentralizer_triality_equiv hx₁ hx₂ hnc12
    have hc9_comap :=
      PaperLib.Group.isTranspositionChain_comap_zpowers_of_swapHom π hπ_swap (by decide) hc9_H
    obtain ⟨eO0⟩ := hπ_equiv _ (hπ_swap _ (hc9_H.1 ⟨0, by decide⟩))
    let eO := eO0.trans (transpositionMulEquiv_projOrthPlusZMod3 8)
    exact po8_plus_no_nine (eO ∘ _) ((eO.isTranspositionChain_iff _).mpr hc9_comap)

end Fi23AndFi24

end Papers.arxiv_2203_10801
