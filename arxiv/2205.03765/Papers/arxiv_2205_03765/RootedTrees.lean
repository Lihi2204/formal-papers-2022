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

public import Papers.arxiv_2205_03765.RootedTreeCovers

/-!
# Equality of Symbolic and Ordinary Powers of Weighted Rooted Trees

Proof that `assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s =
MvPolynomial.weightedEdgeIdeal R D w ^ s` for every weighted rooted tree `(D, w)` whose root source
`x₀` has undirected degree `1` and in which every vertex of undirected degree at least `2` has
weight at least `2`, together with the joint non-vacuity instantiation `binaryRootedTree16`.

## Main declarations

- `assocSymbolicPow_weightedEdgeIdeal_eq_pow_of_isRootedTree`,
  `assocSymbolicPow_weightedEdgeIdeal_binaryRootedTree16_eq_pow`.

## Source correspondence

Formalizes Theorem 6.6 of Mousumi Mandal and Dipak Kumar Pradhan, *Properties of
symbolic powers of edge ideals of weighted oriented graphs*, `arXiv:2205.03765v1`.

## Source formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_03765
/-! ### 4. Equality of symbolic and ordinary powers for weighted rooted trees -/

section RootedTreeSymbolicPowers
variable {V : Type*}

private lemma monomial_add_one {R : Type*} [CommSemiring R] (α γ : V →₀ ℕ) :
    MvPolynomial.monomial (α + γ) (1 : R) =
      MvPolynomial.monomial α 1 * MvPolynomial.monomial γ 1 := by
  rw [MvPolynomial.monomial_mul_monomial, mul_one]

private lemma ideal_pow_anti {R : Type*} [CommSemiring R] (I : Ideal R) {a b : ℕ} (hab : a ≤ b) :
    I ^ b ≤ I ^ a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [pow_add]; exact Ideal.mul_le_left

private lemma ideal_mul_pow_le_sup_pow {R : Type*} [CommSemiring R] (A B : Ideal R) (a b : ℕ) :
    A ^ a * B ^ b ≤ (A ⊔ B) ^ (a + b) := by
  rw [pow_add]
  exact Ideal.mul_mono (Ideal.pow_right_mono le_sup_left a) (Ideal.pow_right_mono le_sup_right b)

private lemma monomial_mem_sup_pow_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {A B : Ideal (MvPolynomial V R)} (hA : MvPolynomial.IsMonomialIdeal A)
    (hB : MvPolynomial.IsMonomialIdeal B) (k : ℕ) (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : R) ∈ (A ⊔ B) ^ k ↔
      ∃ a f : ℕ, a + f = k ∧ MvPolynomial.monomial β (1 : R) ∈ A ^ a * B ^ f := by
  induction k generalizing β with
  | zero =>
    simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top, true_iff]
    exact ⟨0, 0, rfl, by simp [Ideal.one_eq_top]⟩
  | succ k ih =>
    refine ⟨fun hmem ↦ ?_, fun ⟨a, f, haf, hmem⟩ ↦ haf ▸ ideal_mul_pow_le_sup_pow A B a f hmem⟩
    rw [pow_succ, ← MvPolynomial.mem_monomialUpperSet_iff,
      ((hA.sup hB).pow k).mem_monomialUpperSet_mul_iff (hA.sup hB)] at hmem
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hmem
    obtain ⟨a, f, rfl, hγ₁_af⟩ := (ih γ₁).mp (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₁)
    rcases (hA.monomial_mem_sup_iff hB).mp (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₂) with
      hγ₂A | hγ₂B
    · refine ⟨a + 1, f, by omega, MvPolynomial.monomial_one_mem_of_le hle ?_⟩
      have hcomm : (A ^ a * B ^ f) * A = A ^ (a + 1) * B ^ f := by
        rw [mul_assoc, mul_comm (B ^ f) A, ← mul_assoc, ← pow_succ]
      rw [monomial_add_one, ← hcomm]; exact Ideal.mul_mem_mul hγ₁_af hγ₂A
    · refine ⟨a, f + 1, by omega, MvPolynomial.monomial_one_mem_of_le hle ?_⟩
      rw [monomial_add_one, pow_succ, ← mul_assoc]; exact Ideal.mul_mem_mul hγ₁_af hγ₂B

private lemma exists_finset_sum_interpolate (N : Finset V) (lo hi : V → ℕ) (t : ℕ)
    (hle : ∀ y ∈ N, lo y ≤ hi y) (hlo : ∑ y ∈ N, lo y ≤ t) (hhi : t ≤ ∑ y ∈ N, hi y) :
    ∃ mid : V → ℕ, (∀ y ∈ N, lo y ≤ mid y ∧ mid y ≤ hi y) ∧ ∑ y ∈ N, mid y = t := by
  classical
  induction N using Finset.induction_on generalizing t with
  | empty =>
    simp only [Finset.sum_empty] at hlo hhi; obtain rfl : t = 0 := by omega
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hlo hhi
    let ma : ℕ := min (hi a) (t - ∑ y ∈ s, lo y)
    have hlo_a : lo a ≤ ma := le_min (hle a (Finset.mem_insert_self a s)) (by omega)
    have hhi_a : ma ≤ hi a := min_le_left _ _
    have ht'_hi : t - ma ≤ ∑ y ∈ s, hi y := by
      have := Finset.sum_le_sum fun y hy ↦ hle y (Finset.mem_insert_of_mem hy); dsimp [ma]; omega
    obtain ⟨mid_s, hmid_s, hsum_s⟩ := ih (t - ma)
      (fun y hy ↦ hle y (Finset.mem_insert_of_mem hy)) (by dsimp [ma]; omega) ht'_hi
    refine ⟨Function.update mid_s a ma, fun y hy ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl | hys
      · simp [hlo_a, hhi_a]
      · rw [Function.update_of_ne (fun heq : y = a ↦ ha (heq ▸ hys))]; exact hmid_s y hys
    · rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl fun y hy ↦
        Function.update_of_ne (fun heq : y = a ↦ ha (heq ▸ hy)) _ _, hsum_s]; dsimp [ma]; omega

private lemma sum_update_succ [DecidableEq V] {N : Finset V} {y₀ : V} (hy₀ : y₀ ∈ N) (f : V → ℕ) :
    ∑ y ∈ N, Function.update f y₀ (f y₀ + 1) y = ∑ y ∈ N, f y + 1 := by
  rw [← Finset.add_sum_erase N _ hy₀, ← Finset.add_sum_erase N f hy₀, Function.update_self,
    Finset.sum_congr rfl fun y hy ↦ Function.update_of_ne (Finset.ne_of_mem_erase hy) _ _]; omega

private def IsSubtreeAt (T : Digraph V) (r : V) : Prop :=
  T.IsRootedForest ∧ T.IsSource r ∧ ∀ ⦃u v : V⦄, T.Adj u v → Relation.ReflTransGen T.Adj r u

private def reachSet (T : Digraph V) (r y : V) : Set V :=
  {z : V | Relation.ReflTransGen (T.deleteVertex r).Adj y z}

private def childSubtree (T : Digraph V) (r y : V) : Digraph V where
  Adj u v := T.Adj u v ∧ u ∈ reachSet T r y

private noncomputable def filtReach (T : Digraph V) (r y : V) (β : V →₀ ℕ) : V →₀ ℕ :=
  @Finsupp.filter V ℕ _ (· ∈ reachSet T r y) (Classical.decPred _) β

private lemma filtReach_pos {T : Digraph V} {r y z : V} (β : V →₀ ℕ) (hz : z ∈ reachSet T r y) :
    filtReach T r y β z = β z :=
  @Finsupp.filter_apply_pos V ℕ _ (· ∈ reachSet T r y) (Classical.decPred _) β z hz

private lemma filtReach_neg {T : Digraph V} {r y z : V} (β : V →₀ ℕ) (hz : z ∉ reachSet T r y) :
    filtReach T r y β z = 0 :=
  @Finsupp.filter_apply_neg V ℕ _ (· ∈ reachSet T r y) (Classical.decPred _) β z hz

private lemma filtReach_add_le (T : Digraph V) (r y : V) {γ₁ γ₂ γ : V →₀ ℕ} (hle : γ₁ + γ₂ ≤ γ) :
    filtReach T r y γ₁ + filtReach T r y γ₂ ≤ filtReach T r y γ := fun z ↦ by
  rw [Finsupp.add_apply]; by_cases hz : z ∈ reachSet T r y
  · rw [filtReach_pos _ hz, filtReach_pos _ hz, filtReach_pos _ hz]; exact hle z
  · rw [filtReach_neg _ hz, filtReach_neg _ hz, filtReach_neg _ hz]

private noncomputable def filtNe (x₀ : V) (β : V →₀ ℕ) : V →₀ ℕ :=
  @Finsupp.filter V ℕ _ (· ≠ x₀) (Classical.decPred _) β

private lemma filtNe_pos {x₀ z : V} (β : V →₀ ℕ) (hz : z ≠ x₀) : filtNe x₀ β z = β z :=
  @Finsupp.filter_apply_pos V ℕ _ (· ≠ x₀) (Classical.decPred _) β z hz

private lemma filtNe_self (x₀ : V) (β : V →₀ ℕ) : filtNe x₀ β x₀ = 0 :=
  @Finsupp.filter_apply_neg V ℕ _ (· ≠ x₀) (Classical.decPred _) β x₀ (not_not.mpr rfl)

private lemma notMem_reachSet_root {T : Digraph V} {r y : V} (hloop : T.IsLoopless)
    (hry : T.Adj r y) : r ∉ reachSet T r y := by
  intro hr; rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨_, _, hwr⟩
  · exact hloop r hry
  · exact hwr.2.2 rfl

private lemma childSubtree_le_deleteArc {T : Digraph V} {r y : V} (hloop : T.IsLoopless)
    (hry : T.Adj r y) : childSubtree T r y ≤ T.deleteArc r y :=
  fun _ _ ⟨huv, hu⟩ ↦ ⟨huv, fun ⟨hur, _⟩ ↦ notMem_reachSet_root hloop hry (hur ▸ hu)⟩

private lemma childSubtree_endpoints_mem_reachSet {T : Digraph V} {r y u v : V}
    (hT : IsSubtreeAt T r) (hry : T.Adj r y) (huv : (childSubtree T r y).Adj u v) :
    u ∈ reachSet T r y ∧ v ∈ reachSet T r y :=
  ⟨huv.2, huv.2.tail ⟨huv.1,
    fun hur ↦ notMem_reachSet_root hT.1.isOrientedForest.isLoopless hry (hur ▸ huv.2),
    fun hvr ↦ hT.2.1 u (hvr ▸ huv.1)⟩⟩

private lemma disjoint_reachSet {T : Digraph V} {r y₁ y₂ : V} (hT : IsSubtreeAt T r)
    (hry₁ : T.Adj r y₁) (hry₂ : T.Adj r y₂) (hne : y₁ ≠ y₂) :
    Disjoint (reachSet T r y₁) (reachSet T r y₂) := by
  rw [Set.disjoint_left]; intro z hz₁; induction hz₁ with
  | refl =>
    intro hz₂; rcases Relation.ReflTransGen.cases_tail hz₂ with h | ⟨_, _, hwy₁⟩
    · exact hne h
    · exact hwy₁.2.1 (hT.1.eq_of_adj_right hwy₁.1 hry₁)
  | @tail _ b _ hstep ih =>
    intro hz₂; rcases Relation.ReflTransGen.cases_tail hz₂ with rfl | ⟨_, hwy₂, hwb⟩
    · exact hstep.2.1 (hT.1.eq_of_adj_right hstep.1 hry₂)
    · exact ih (hT.1.eq_of_adj_right hwb.1 hstep.1 ▸ hwy₂)

private lemma isSubtreeAt_childSubtree {T : Digraph V} {r y : V} (hT : IsSubtreeAt T r)
    (hry : T.Adj r y) : IsSubtreeAt (childSubtree T r y) y := by
  refine ⟨hT.1.anti (fun _ _ h ↦ h.1), fun u ⟨huy, hu⟩ ↦
    notMem_reachSet_root hT.1.isOrientedForest.isLoopless hry (hT.1.eq_of_adj_right huy hry ▸ hu),
    fun u _ ⟨_, hu⟩ ↦ ?_⟩
  suffices ∀ z, Relation.ReflTransGen (T.deleteVertex r).Adj y z →
      Relation.ReflTransGen (childSubtree T r y).Adj y z from this u hu
  intro z hz; induction hz with
  | refl => exact .refl
  | tail hpath hstep ih => exact ih.tail ⟨hstep.1, hpath⟩

private lemma arc_partition_of_isSubtreeAt {T : Digraph V} {r u v : V} (hT : IsSubtreeAt T r)
    (huv : T.Adj u v) :
    (u = r ∧ T.Adj r v) ∨ ∃ y : V, T.Adj r y ∧ (childSubtree T r y).Adj u v := by
  suffices ∀ z, Relation.ReflTransGen T.Adj r z →
      z = r ∨ ∃ y : V, T.Adj r y ∧ z ∈ reachSet T r y from
    (this u (hT.2.2 huv)).imp (fun hur ↦ ⟨hur, hur ▸ huv⟩) fun ⟨y, hry, hu⟩ ↦ ⟨y, hry, huv, hu⟩
  intro z hz; induction hz with
  | refl => exact .inl rfl
  | @tail w b _ hwb ih =>
    rcases ih with rfl | ⟨y, hry, hw⟩
    · exact .inr ⟨b, hwb, .refl⟩
    · have hwr : w ≠ r := fun h ↦
        notMem_reachSet_root hT.1.isOrientedForest.isLoopless hry (h ▸ hw)
      exact .inr ⟨y, hry, hw.tail ⟨hwb, hwr, fun h ↦ hT.2.1 w (h ▸ hwb)⟩⟩

private lemma eq_bot_of_isSubtreeAt_of_isSink {T : Digraph V} {r : V} (hT : IsSubtreeAt T r)
    (hsink : T.IsSink r) : T = ⊥ := by
  ext u v; simp only [Digraph.bot_adj, iff_false]; intro huv
  rcases Relation.ReflTransGen.cases_head (hT.2.2 huv) with rfl | ⟨z, hrz, _⟩
  · exact hsink v huv
  · exact hsink z hrz

private noncomputable def pureVarPow (R : Type*) [CommSemiring R] (w : V → ℕ) (v : V) :
    Ideal (MvPolynomial V R) := Ideal.span ({MvPolynomial.X v ^ w v} : Set (MvPolynomial V R))

private lemma pureVarPow_pow_eq_span_monomial (R : Type*) [CommSemiring R] (w : V → ℕ) (v : V)
    (a : ℕ) : pureVarPow R w v ^ a =
      Ideal.span ({MvPolynomial.monomial (Finsupp.single v (w v * a)) (1 : R)} :
        Set (MvPolynomial V R)) := by
  rw [pureVarPow, Ideal.span_singleton_pow, ← pow_mul, MvPolynomial.X_pow_eq_monomial]

private lemma isMonomialIdeal_pureVarPow (R : Type*) [CommSemiring R] (w : V → ℕ) (v : V) :
    MvPolynomial.IsMonomialIdeal (pureVarPow R w v) := by
  have h := pureVarPow_pow_eq_span_monomial R w v 1
  rw [pow_one, mul_one, ← Set.image_singleton (f := fun α : V →₀ ℕ ↦ MvPolynomial.monomial α 1)]
    at h
  exact h ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

private lemma span_X_pow_mul_pureVarPow_le (R : Type*) [CommSemiring R] {D : Digraph V} (w : V → ℕ)
    {u v : V} (huv : D.Adj u v) (k : ℕ) :
    Ideal.span ({MvPolynomial.X u ^ k} : Set (MvPolynomial V R)) * pureVarPow R w v ^ k ≤
      MvPolynomial.weightedEdgeIdeal R D w ^ k := by
  rw [pureVarPow, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, ← mul_pow,
    Ideal.span_le]; rintro _ ⟨rfl⟩
  exact Ideal.pow_mem_pow (MvPolynomial.weightedEdgeMonomial_def R w u v ▸
    MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w huv) k

private lemma monomial_mem_pureVarPow_pow_mul_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {M : Ideal (MvPolynomial V R)} (hM : MvPolynomial.IsMonomialIdeal M) (w : V → ℕ) (v : V)
    (a : ℕ) (β : V →₀ ℕ) : MvPolynomial.monomial β (1 : R) ∈ pureVarPow R w v ^ a * M ↔
      w v * a ≤ β v ∧ MvPolynomial.monomial (β - Finsupp.single v (w v * a)) (1 : R) ∈ M := by
  rw [← MvPolynomial.mem_monomialUpperSet_iff,
    ((isMonomialIdeal_pureVarPow R w v).pow a).mem_monomialUpperSet_mul_iff hM]; constructor
  · rintro ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩
    have hγ₁_mem := MvPolynomial.mem_monomialUpperSet_iff.mp hγ₁
    rw [pureVarPow_pow_eq_span_monomial,
      ← Set.image_singleton (f := fun α : V →₀ ℕ ↦ MvPolynomial.monomial α 1),
      MvPolynomial.mem_ideal_span_monomial_image] at hγ₁_mem
    obtain ⟨_, rfl, h1le⟩ := hγ₁_mem γ₁ (by
      classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
    have hw_γ₁ : w v * a ≤ γ₁ v := Finsupp.single_le_iff.mp h1le
    have hwa_β : w v * a ≤ β v := hw_γ₁.trans ((Nat.le_add_right _ _).trans (hle v))
    refine ⟨hwa_β, MvPolynomial.monomial_one_mem_of_le (fun z ↦ ?_)
      (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₂)⟩
    have hz := hle z; simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hz ⊢
    by_cases hzv : z = v
    · subst hzv; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hzv]; omega
  · rintro ⟨hwa_β, hmemM⟩
    refine ⟨Finsupp.single v (w v * a), ?_, β - Finsupp.single v (w v * a),
      MvPolynomial.mem_monomialUpperSet_iff.mpr hmemM, fun z ↦ ?_⟩
    · rw [MvPolynomial.mem_monomialUpperSet_iff, pureVarPow_pow_eq_span_monomial]
      exact Ideal.subset_span rfl
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply]; by_cases hzv : z = v
      · subst hzv; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hzv]; omega

private lemma monomial_filtReach_mem_childSubtree (R : Type*) [CommSemiring R] {T : Digraph V}
    {r y u v : V} (hT : IsSubtreeAt T r) (hry : T.Adj r y) (hchild : (childSubtree T r y).Adj u v)
    {w : V → ℕ} {γ : V →₀ ℕ} (he_le : MvPolynomial.weightedEdgeExponent w u v ≤ γ) :
    MvPolynomial.monomial (filtReach T r y γ) (1 : R) ∈
      MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w := by
  obtain ⟨hu_s, hv_s⟩ := childSubtree_endpoints_mem_reachSet hT hry hchild
  have he_filt : MvPolynomial.weightedEdgeExponent w u v ≤ filtReach T r y γ := fun z ↦ by
    by_cases hzu : z = u
    · subst hzu; rw [filtReach_pos _ hu_s]; exact he_le z
    · by_cases hzv : z = v
      · subst hzv; rw [filtReach_pos _ hv_s]; exact he_le z
      · rw [MvPolynomial.weightedEdgeExponent_apply_of_ne w hzu hzv]; exact Nat.zero_le _
  exact MvPolynomial.monomial_one_mem_of_le he_filt (MvPolynomial.weightedEdgeMonomial_eq_monomial R
    w u v ▸ MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w hchild)

private lemma mem_weightedEdgeIdeal_pow_of_deleteVertex_source (R : Type*) [CommSemiring R]
    {D : Digraph V} {w : V → ℕ} {x₀ x₁ : V} (hx₀₁ : D.Adj x₀ x₁) {b d : ℕ} {β : V →₀ ℕ}
    (hb : b ≤ β x₀) (hmem : MvPolynomial.monomial (filtNe x₀ β) (1 : R) ∈
      pureVarPow R w x₁ ^ b * MvPolynomial.weightedEdgeIdeal R (D.deleteVertex x₀) w ^ d) :
    MvPolynomial.monomial β (1 : R) ∈ MvPolynomial.weightedEdgeIdeal R D w ^ (b + d) := by
  have hprod_mem : MvPolynomial.monomial (Finsupp.single x₀ b + filtNe x₀ β) (1 : R) ∈
      Ideal.span ({MvPolynomial.X x₀ ^ b} : Set (MvPolynomial V R)) *
        (pureVarPow R w x₁ ^ b * MvPolynomial.weightedEdgeIdeal R (D.deleteVertex x₀) w ^ d) := by
    rw [monomial_add_one, ← MvPolynomial.X_pow_eq_monomial]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hmem
  rw [← mul_assoc] at hprod_mem
  have hdel_d : MvPolynomial.weightedEdgeIdeal R (D.deleteVertex x₀) w ^ d ≤
      MvPolynomial.weightedEdgeIdeal R D w ^ d :=
    Ideal.pow_right_mono (MvPolynomial.weightedEdgeIdeal_mono R (D.deleteVertex_le x₀) w) d
  have hle_β : Finsupp.single x₀ b + filtNe x₀ β ≤ β := fun z ↦ by
    rw [Finsupp.add_apply]; by_cases hzx₀ : z = x₀
    · subst hzx₀; rw [Finsupp.single_eq_same, filtNe_self, add_zero]; exact hb
    · rw [Finsupp.single_eq_of_ne hzx₀, zero_add, filtNe_pos β hzx₀]
  rw [pow_add]; exact MvPolynomial.monomial_one_mem_of_le hle_β
    (Ideal.mul_mono (span_X_pow_mul_pureVarPow_le R w hx₀₁ b) hdel_d hprod_mem)

private lemma decomp_subtree_mul_pow (R : Type*) [CommSemiring R] [Nontrivial R] {T : Digraph V}
    {r : V} (hT : IsSubtreeAt T r) {w : V → ℕ} (N : Finset V) (hN : ∀ y, y ∈ N ↔ T.Adj r y)
    (a f : ℕ) (β : V →₀ ℕ) (hmem : MvPolynomial.monomial β (1 : R) ∈
      pureVarPow R w r ^ a * MvPolynomial.weightedEdgeIdeal R T w ^ f) :
    ∃ p subF : V → ℕ, ∑ y ∈ N, (p y + subF y) = f ∧ w r * a + ∑ y ∈ N, p y ≤ β r ∧
      ∀ y ∈ N, MvPolynomial.monomial (filtReach T r y β) (1 : R) ∈
        pureVarPow R w y ^ p y *
          MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w ^ subF y := by
  classical
  obtain ⟨hw_r, hmem_f⟩ := (monomial_mem_pureVarPow_pow_mul_iff
    ((MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R T w).pow f) w r a β).mp hmem
  set γ₀ : V →₀ ℕ := β - Finsupp.single r (w r * a)
  have hfilt_eq : ∀ y ∈ N, filtReach T r y γ₀ = filtReach T r y β := fun y hy ↦ by
    ext z; by_cases hzs : z ∈ reachSet T r y
    · have hzr : z ≠ r := fun h ↦
        notMem_reachSet_root hT.1.isOrientedForest.isLoopless ((hN y).mp hy) (h ▸ hzs)
      rw [filtReach_pos _ hzs, filtReach_pos _ hzs]; simp [γ₀, hzr]
    · rw [filtReach_neg _ hzs, filtReach_neg _ hzs]
  suffices haux : ∀ (m : ℕ) (γ : V →₀ ℕ),
      MvPolynomial.monomial γ (1 : R) ∈ MvPolynomial.weightedEdgeIdeal R T w ^ m →
      ∃ p subF : V → ℕ, ∑ y ∈ N, (p y + subF y) = m ∧ ∑ y ∈ N, p y ≤ γ r ∧
        ∀ y ∈ N, MvPolynomial.monomial (filtReach T r y γ) (1 : R) ∈ pureVarPow R w y ^ p y *
          MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w ^ subF y by
    obtain ⟨p, subF, hsum, hpr, hchildren⟩ := haux f γ₀ hmem_f
    refine ⟨p, subF, hsum, ?_, fun y hy ↦ hfilt_eq y hy ▸ hchildren y hy⟩
    have hγr : γ₀ r = β r - w r * a := by simp [γ₀]
    omega
  intro m; induction m with
  | zero =>
    exact fun _ _ ↦ ⟨fun _ ↦ 0, fun _ ↦ 0, by simp, by simp, fun _ _ ↦ by simp [Ideal.one_eq_top]⟩
  | succ m ih =>
    intro γ hγ
    rw [pow_succ, ← MvPolynomial.mem_monomialUpperSet_iff,
      ((MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R T w).pow m).mem_monomialUpperSet_mul_iff
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R T w)] at hγ
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hγ
    obtain ⟨p₁, subF₁, hsum₁, hpr₁, hchild₁⟩ := ih γ₁ (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₁)
    have hγ₂_mem := MvPolynomial.mem_monomialUpperSet_iff.mp hγ₂
    rw [MvPolynomial.weightedEdgeIdeal_eq_span_monomial,
      MvPolynomial.mem_ideal_span_monomial_image] at hγ₂_mem
    obtain ⟨_, ⟨u, v, huv, rfl⟩, he_le⟩ := hγ₂_mem γ₂ (by
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
    have hne_uv := hT.1.isOrientedForest.isLoopless.ne_of_adj huv
    rcases arc_partition_of_isSubtreeAt hT huv with ⟨hur, hrv⟩ | ⟨y₀, hry₀, hchild_uv⟩
    · have hvN : v ∈ N := (hN v).mpr hrv
      let p : V → ℕ := Function.update p₁ v (p₁ v + 1)
      have hp_sum : ∑ y ∈ N, p y = ∑ y ∈ N, p₁ y + 1 := sum_update_succ hvN p₁
      have hsum_new : ∑ y ∈ N, (p y + subF₁ y) = m + 1 := by
        rw [Finset.sum_add_distrib] at hsum₁ ⊢; omega
      have h1_γ₂r : 1 ≤ γ₂ r := hur ▸
        ((MvPolynomial.weightedEdgeExponent_apply_left hne_uv).symm.trans_le (he_le u))
      have hpr_new : ∑ y ∈ N, p y ≤ γ r := by
        have := hle r; simp only [Finsupp.add_apply] at this; omega
      refine ⟨p, subF₁, hsum_new, hpr_new, fun y hy ↦ ?_⟩; by_cases hyv : y = v
      · subst hyv; simp only [p, Function.update_self]
        have hwv_γ₂ : w y ≤ filtReach T r y γ₂ y := by
          rw [filtReach_pos _ (.refl : y ∈ reachSet T r y)]
          exact (MvPolynomial.weightedEdgeExponent_apply_right hne_uv).symm.trans_le (he_le y)
        have hγ₂_pure : MvPolynomial.monomial (filtReach T r y γ₂) (1 : R) ∈ pureVarPow R w y := by
          rw [pureVarPow, MvPolynomial.X_pow_eq_monomial]
          exact MvPolynomial.monomial_one_mem_of_le (Finsupp.single_le_iff.mpr hwv_γ₂)
            (Ideal.subset_span rfl)
        refine MvPolynomial.monomial_one_mem_of_le (filtReach_add_le T r y hle) ?_
        have hcomm : (pureVarPow R w y ^ p₁ y *
            MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w ^ subF₁ y) * pureVarPow R w y =
            pureVarPow R w y ^ (p₁ y + 1) *
              MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w ^ subF₁ y := by
          rw [mul_assoc, mul_comm _ (pureVarPow R w y), ← mul_assoc, ← pow_succ]
        rw [monomial_add_one, ← hcomm]; exact Ideal.mul_mem_mul (hchild₁ y hy) hγ₂_pure
      · simp only [p, Function.update_of_ne hyv]
        exact MvPolynomial.monomial_one_mem_of_le (le_self_add.trans (filtReach_add_le T r y hle))
          (hchild₁ y hy)
    · have hy₀N : y₀ ∈ N := (hN y₀).mpr hry₀
      let subF : V → ℕ := Function.update subF₁ y₀ (subF₁ y₀ + 1)
      have hsubF_sum : ∑ y ∈ N, subF y = ∑ y ∈ N, subF₁ y + 1 := sum_update_succ hy₀N subF₁
      have hsum_new : ∑ y ∈ N, (p₁ y + subF y) = m + 1 := by
        rw [Finset.sum_add_distrib] at hsum₁ ⊢; omega
      have hpr_new : ∑ y ∈ N, p₁ y ≤ γ r := hpr₁.trans ((Nat.le_add_right _ _).trans (hle r))
      refine ⟨p₁, subF, hsum_new, hpr_new, fun y hy ↦ ?_⟩; by_cases hyy₀ : y = y₀
      · subst hyy₀; simp only [subF, Function.update_self]
        refine MvPolynomial.monomial_one_mem_of_le (filtReach_add_le T r y hle) ?_
        rw [monomial_add_one, pow_succ, ← mul_assoc]
        exact Ideal.mul_mem_mul (hchild₁ y hy)
          (monomial_filtReach_mem_childSubtree R hT hry₀ hchild_uv he_le)
      · simp only [subF, Function.update_of_ne hyy₀]
        exact MvPolynomial.monomial_one_mem_of_le (le_self_add.trans (filtReach_add_le T r y hle))
          (hchild₁ y hy)

private lemma reconstruct_subtree_mul_pow (R : Type*) [CommSemiring R] {T : Digraph V} {r : V}
    (hT : IsSubtreeAt T r) {w : V → ℕ} (N : Finset V) (hN : ∀ y, y ∈ N ↔ T.Adj r y) (c : ℕ)
    (cY dY : V → ℕ) (β : V →₀ ℕ) (hdeg_r : w r * c + ∑ y ∈ N, cY y ≤ β r)
    (hchildren : ∀ y ∈ N, MvPolynomial.monomial (filtReach T r y β) (1 : R) ∈
      pureVarPow R w y ^ cY y * MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w ^ dY y) :
    MvPolynomial.monomial β (1 : R) ∈
      pureVarPow R w r ^ c * MvPolynomial.weightedEdgeIdeal R T w ^ (∑ y ∈ N, (cY y + dY y)) := by
  classical
  let η : V → (V →₀ ℕ) := fun y ↦ Finsupp.single r (cY y) + filtReach T r y β
  have hη_mem : ∀ y ∈ N, MvPolynomial.monomial (η y) (1 : R) ∈
      MvPolynomial.weightedEdgeIdeal R T w ^ (cY y + dY y) := by
    intro y hy
    have hprod_mem : MvPolynomial.monomial (η y) (1 : R) ∈
        Ideal.span ({MvPolynomial.X r ^ cY y} : Set (MvPolynomial V R)) *
          (pureVarPow R w y ^ cY y *
            MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w ^ dY y) := by
      dsimp [η]; rw [monomial_add_one, ← MvPolynomial.X_pow_eq_monomial]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (hchildren y hy)
    rw [← mul_assoc] at hprod_mem
    have hsub_pow : MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w ^ dY y ≤
        MvPolynomial.weightedEdgeIdeal R T w ^ dY y :=
      Ideal.pow_right_mono
        (MvPolynomial.weightedEdgeIdeal_mono R (show childSubtree T r y ≤ T from fun _ _ h ↦ h.1) w)
        (dY y)
    rw [pow_add]
    exact Ideal.mul_mono (span_X_pow_mul_pureVarPow_le R w ((hN y).mp hy) (cY y)) hsub_pow hprod_mem
  have hsum_mem : ∀ S : Finset V, S ⊆ N → MvPolynomial.monomial (∑ y ∈ S, η y) (1 : R) ∈
      MvPolynomial.weightedEdgeIdeal R T w ^ (∑ y ∈ S, (cY y + dY y)) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; simp [Ideal.one_eq_top]
    | @insert a s ha ih =>
      intro hsub; rw [Finset.sum_insert ha, Finset.sum_insert ha, pow_add, monomial_add_one]
      exact Ideal.mul_mem_mul (hη_mem a (hsub (Finset.mem_insert_self a s)))
        (ih (fun y hy ↦ hsub (Finset.mem_insert_of_mem hy)))
  have hrc_mem : MvPolynomial.monomial (Finsupp.single r (w r * c)) (1 : R) ∈
      pureVarPow R w r ^ c := by rw [pureVarPow_pow_eq_span_monomial]; exact Ideal.subset_span rfl
  have htot_le : Finsupp.single r (w r * c) + ∑ y ∈ N, η y ≤ β := by
    intro z
    have hsum_apply : (∑ y ∈ N, η y) z = ∑ y ∈ N, η y z :=
      map_sum (Finsupp.lapply z : (V →₀ ℕ) →ₗ[ℕ] ℕ) η N
    rw [Finsupp.add_apply, hsum_apply]; by_cases hzr : z = r
    · subst hzr
      have hη_r : ∀ y ∈ N, η y z = cY y := fun y hy ↦ by
        change (Finsupp.single z (cY y) + filtReach T z y β) z = cY y
        rw [Finsupp.add_apply, Finsupp.single_eq_same,
          filtReach_neg β (notMem_reachSet_root hT.1.isOrientedForest.isLoopless ((hN y).mp hy)),
          add_zero]
      rw [Finsupp.single_eq_same, Finset.sum_congr rfl hη_r]; exact hdeg_r
    · rw [Finsupp.single_eq_of_ne hzr, zero_add]
      have hη_z : ∀ y ∈ N, η y z = filtReach T r y β z := fun y _ ↦ by
        change (Finsupp.single r (cY y) + filtReach T r y β) z = _
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hzr, zero_add]
      rw [Finset.sum_congr rfl hη_z]
      by_cases hex : ∃ y ∈ N, z ∈ reachSet T r y
      · obtain ⟨y₀, hy₀N, hzy₀⟩ := hex
        rw [Finset.sum_eq_single y₀ (fun y hy hyne ↦ ?_) (fun hnot ↦ (hnot hy₀N).elim),
          filtReach_pos β hzy₀]
        exact filtReach_neg β
          (Set.disjoint_left.mp (disjoint_reachSet hT ((hN y₀).mp hy₀N) ((hN y).mp hy) hyne.symm)
            hzy₀)
      · push Not at hex
        rw [Finset.sum_eq_zero fun y hy ↦ filtReach_neg β (hex y hy)]; exact Nat.zero_le _
  refine MvPolynomial.monomial_one_mem_of_le htot_le ?_
  rw [monomial_add_one]; exact Ideal.mul_mem_mul hrc_mem (hsum_mem N Finset.Subset.rfl)

private lemma children_interp_step (R : Type*) [CommSemiring R] {T : Digraph V}
    {r : V} (hT : IsSubtreeAt T r) {w : V → ℕ} (N : Finset V) (hN : ∀ y, y ∈ N ↔ T.Adj r y)
    (q subG kY : V → ℕ) (c t : ℕ) (β γ : V →₀ ℕ)
    (hfilt : ∀ y ∈ N, filtReach T r y γ = filtReach T r y β)
    (hq_mem : ∀ y ∈ N, MvPolynomial.monomial (filtReach T r y β) (1 : R) ∈
      pureVarPow R w y ^ q y * MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w ^ subG y)
    (hkY_mem : ∀ y ∈ N, MvPolynomial.monomial (filtReach T r y β) (1 : R) ∈
      (pureVarPow R w y ⊔ MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w) ^ kY y)
    (hlo : ∑ y ∈ N, (q y + subG y) ≤ t) (hhi : t ≤ ∑ y ∈ N, max (q y + subG y) (kY y))
    (hdeg : w r * c + ∑ y ∈ N, q y + 2 * (t - ∑ y ∈ N, (q y + subG y)) ≤ γ r)
    (hih : ∀ y ∈ N, ∀ k' : ℕ, q y + subG y ≤ k' →
      MvPolynomial.monomial (filtReach T r y β) (1 : R) ∈
        (pureVarPow R w y ⊔ MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w) ^ k' →
      ∃ cy dy : ℕ, cy + dy = k' ∧ cy ≤ q y + 2 * (k' - q y - subG y) ∧
        MvPolynomial.monomial (filtReach T r y β) (1 : R) ∈
          pureVarPow R w y ^ cy * MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w ^ dy) :
    MvPolynomial.monomial γ (1 : R) ∈
      pureVarPow R w r ^ c * MvPolynomial.weightedEdgeIdeal R T w ^ t := by
  classical
  obtain ⟨k', hk'_b, hk'_sum⟩ := exists_finset_sum_interpolate N (fun y ↦ q y + subG y)
    (fun y ↦ max (q y + subG y) (kY y)) t (fun _ _ ↦ le_max_left _ _) hlo hhi
  have hchild : ∀ y : V, ∃ cy dy : ℕ, y ∈ N → cy + dy = k' y ∧
      cy ≤ q y + 2 * (k' y - q y - subG y) ∧ MvPolynomial.monomial (filtReach T r y β) (1 : R) ∈
        pureVarPow R w y ^ cy * MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w ^ dy := by
    intro y; by_cases hy : y ∈ N
    · have hk'_sup : MvPolynomial.monomial (filtReach T r y β) (1 : R) ∈
          (pureVarPow R w y ⊔ MvPolynomial.weightedEdgeIdeal R (childSubtree T r y) w) ^ k' y := by
        rcases le_total (q y + subG y) (kY y) with hqk | hkq
        · have hk'_le : k' y ≤ kY y := by have := (hk'_b y hy).2; rwa [max_eq_right hqk] at this
          exact ideal_pow_anti _ hk'_le (hkY_mem y hy)
        · have hk'_le : k' y ≤ q y + subG y := by
            have := (hk'_b y hy).2; rwa [max_eq_left hkq] at this
          exact ideal_pow_anti _ hk'_le (ideal_mul_pow_le_sup_pow _ _ _ _ (hq_mem y hy))
      obtain ⟨cy, dy, h1, h2, h3⟩ := hih y hy (k' y) (hk'_b y hy).1 hk'_sup
      exact ⟨cy, dy, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h ↦ (hy h).elim⟩
  choose cY dY hcY_dY using hchild
  have hsum_cd : ∑ y ∈ N, (cY y + dY y) = t := by
    rw [Finset.sum_congr rfl fun y hy ↦ (hcY_dY y hy).1, hk'_sum]
  have hcY_sum : ∑ y ∈ N, cY y ≤ ∑ y ∈ N, q y + 2 * ∑ y ∈ N, (k' y - (q y + subG y)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y hy ↦ by have h := (hcY_dY y hy).2.1; rwa [Nat.sub_sub] at h
  have hdiff_sum : ∑ y ∈ N, (k' y - (q y + subG y)) + ∑ y ∈ N, (q y + subG y) = t := by
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun y hy ↦ Nat.sub_add_cancel (hk'_b y hy).1, hk'_sum]
  rw [← hsum_cd]; exact reconstruct_subtree_mul_pow R hT N hN c cY dY γ (by omega)
    (fun y hy ↦ (hfilt y hy).symm ▸ (hcY_dY y hy).2.2)

section FintypeTreeInterp
variable [Fintype V]

private lemma tree_interp (R : Type*) [CommSemiring R] [Nontrivial R] {w : V → ℕ} :
    ∀ (n : ℕ) (T : Digraph V) (r : V), T.arcCount = n → IsSubtreeAt T r →
      (∀ v : V, (∃ z : V, T.Adj v z) → 2 ≤ w v) → ∀ (a f k : ℕ), a + f ≤ k → ∀ (β : V →₀ ℕ),
        MvPolynomial.monomial β (1 : R) ∈
          pureVarPow R w r ^ a * MvPolynomial.weightedEdgeIdeal R T w ^ f →
        MvPolynomial.monomial β (1 : R) ∈
          (pureVarPow R w r ⊔ MvPolynomial.weightedEdgeIdeal R T w) ^ k →
        ∃ c d : ℕ, c + d = k ∧ c ≤ a + 2 * (k - a - f) ∧ MvPolynomial.monomial β (1 : R) ∈
          pureVarPow R w r ^ c * MvPolynomial.weightedEdgeIdeal R T w ^ d := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T r hn hT hwr a f k hafk β hmem₁ hmem₂
    obtain ⟨b, g, hbg, hmem_bg⟩ := (monomial_mem_sup_pow_iff (isMonomialIdeal_pureVarPow R w r)
      (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R T w) k β).mp hmem₂
    let δ : ℕ := k - a - f
    by_cases hble : b ≤ a + 2 * δ
    · exact ⟨b, g, hbg, hble, hmem_bg⟩
    · have hblt : a + 2 * δ < b := not_le.mp hble
      have hex_out : ∃ z : V, T.Adj r z := by
        by_contra hno; push Not at hno
        have hbot : T = ⊥ := eq_bot_of_isSubtreeAt_of_isSink hT hno
        obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by dsimp [δ] at hblt; omega : f ≠ 0)
        rw [hbot, MvPolynomial.weightedEdgeIdeal_bot, pow_succ] at hmem₁
        have hbot_mem : MvPolynomial.monomial β (1 : R) ∈ (⊥ : Ideal (MvPolynomial V R)) :=
          (Ideal.mul_le_right.trans Ideal.mul_le_right) hmem₁
        have hc := congrArg (fun p : MvPolynomial V R ↦ p.coeff β) (Ideal.mem_bot.mp hbot_mem)
        rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at hc
        exact one_ne_zero hc
      have hwr2 : 2 ≤ w r := hwr r hex_out
      let N : Finset V := Finset.univ.filter (fun y : V ↦ T.Adj r y)
      have hN : ∀ y : V, y ∈ N ↔ T.Adj r y := fun y ↦ by simp [N]
      obtain ⟨p, subF, hsum_pf, _, hchild_pf⟩ := decomp_subtree_mul_pow R hT N hN a f β hmem₁
      obtain ⟨q, subG, hsum_qg, hdeg_b, hchild_qg⟩ :=
        decomp_subtree_mul_pow R hT N hN b g β hmem_bg
      have hw_step : w r * (a + 2 * δ) + 2 * (b - (a + 2 * δ)) ≤ w r * b := by
        calc w r * (a + 2 * δ) + 2 * (b - (a + 2 * δ))
            ≤ w r * (a + 2 * δ) + w r * (b - (a + 2 * δ)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hwr2) _
          _ = w r * b := by rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hblt)]
      refine ⟨a + 2 * δ, k - (a + 2 * δ), by omega, le_rfl,
        children_interp_step R hT N hN q subG (fun y ↦ p y + subF y) (a + 2 * δ) (k - (a + 2 * δ))
          β β (fun _ _ ↦ rfl) hchild_qg
          (fun y hy ↦ ideal_mul_pow_le_sup_pow _ _ _ _ (hchild_pf y hy))
          (by rw [hsum_qg]; dsimp [δ] at hblt ⊢; omega)
          ((by dsimp [δ]; omega : k - (a + 2 * δ) ≤ f).trans
            (hsum_pf ▸ Finset.sum_le_sum fun _ _ ↦ le_max_right _ _))
          (by rw [hsum_qg]; omega) fun y hy k' hk'le hk'sup ↦ ?_⟩
      have hry : T.Adj r y := (hN y).mp hy
      have harc_lt : (childSubtree T r y).arcCount < n := by
        have hle_del := childSubtree_le_deleteArc hT.1.isOrientedForest.isLoopless hry
        have hle_cnt : (childSubtree T r y).arcCount ≤ (T.deleteArc r y).arcCount := by
          rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
          exact Finset.card_le_card fun x hx ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_del (Finset.mem_filter.mp hx).2⟩
        have := Digraph.arcCount_deleteArc_add_one hry; omega
      exact ih _ harc_lt (childSubtree T r y) y rfl (isSubtreeAt_childSubtree hT hry)
        (fun v ⟨z, hvz⟩ ↦ hwr v ⟨z, hvz.1⟩) (q y) (subG y) k' hk'le _ (hchild_qg y hy) hk'sup

/-- For any weighted rooted tree `(D, w)` over an integral domain `R` whose root source `x₀` has
undirected degree `1` and in which every vertex of undirected degree at least `2` has weight at
least `2`, the `s`-th associated-prime symbolic power equals the `s`-th ordinary power:
`assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s =
MvPolynomial.weightedEdgeIdeal R D w ^ s`
for all `s : ℕ`. -/
theorem assocSymbolicPow_weightedEdgeIdeal_eq_pow_of_isRootedTree (R : Type*) [CommRing R]
    [IsDomain R] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    (htree : D.IsRootedTree) {x₀ : V} (hx₀ : D.IsSource x₀) (hdeg₀ : undirectedDegree D x₀ = 1)
    (hdeg : ∀ v : V, 2 ≤ undirectedDegree D v → 2 ≤ w v) (s : ℕ) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s =
      MvPolynomial.weightedEdgeIdeal R D w ^ s := by
  classical
  refine le_antisymm ?_ (pow_le_assocSymbolicPow _ s)
  obtain ⟨x₁, hx₀₁, hx₀_uniq⟩ :=
    existsUnique_adj_of_isRootedTree_of_undirectedDegree_eq_one htree hx₀ hdeg₀
  have hx₀₁_ne : x₀ ≠ x₁ := hD.isLoopless.ne_of_adj hx₀₁
  let C₁ : Set V := Set.univ \ {x₀}; let C₂ : Set V := Set.univ \ {x₁}
  have hmax₁ := isMaximalStrongVertexCover_univ_sdiff_root hD htree hx₀ hdeg₀ hdeg
  have hmax₂ := isMaximalStrongVertexCover_univ_sdiff_rootChild hD htree hx₀ hdeg₀ hx₀₁ hdeg
  rw [(isMonomialIdeal_assocSymbolicPow_weightedEdgeIdeal R hD s).monomialUpperSet_subset_iff.symm]
  intro β hβ; rw [SetLike.mem_coe, MvPolynomial.mem_monomialUpperSet_iff] at hβ ⊢
  rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD s,
    Ideal.mem_iInf] at hβ
  have hβ₁ := Ideal.mem_iInf.mp (hβ C₁) hmax₁
  have hβ₂ := Ideal.mem_iInf.mp (hβ C₂) hmax₂
  let T : Digraph V := D.deleteVertex x₀
  have hT_sub : IsSubtreeAt T x₁ := by
    refine ⟨htree.isRootedForest.deleteVertex x₀,
      (Digraph.isSource_deleteVertex_iff D hx₀₁_ne.symm).mpr fun u hu ↦
        htree.isRootedForest.eq_of_adj_right hu hx₀₁, fun u _ huv ↦ ?_⟩
    have : Nonempty V := ⟨x₀⟩; obtain ⟨r, ⟨hr, hreach⟩, _⟩ := htree.existsUnique_root
    have hpath : Relation.ReflTransGen D.Adj x₀ u :=
      (isSource_iff_eq_root htree hx₀ r).mp hr ▸ hreach u
    suffices ∀ z : V, Relation.ReflTransGen D.Adj x₀ z → z ≠ x₀ →
        Relation.ReflTransGen T.Adj x₁ z from this u hpath huv.2.1
    intro z hz; induction hz with
    | refl => exact fun hne ↦ (hne rfl).elim
    | @tail y' b _ hyb ih =>
      exact fun hb0 ↦ if hy0 : y' = x₀ then (hx₀_uniq b (hy0 ▸ hyb)) ▸ .refl
        else (ih hy0).tail ⟨hyb, hy0, hb0⟩
  have hwr_T : ∀ v : V, (∃ z : V, T.Adj v z) → 2 ≤ w v := fun v ⟨z, hvz⟩ ↦ by
    have hv_nsrc : ¬ D.IsSource v := fun hs ↦ hvz.2.1 ((isSource_iff_eq_root htree hx₀ v).mp hs)
    rw [Digraph.isSource_iff] at hv_nsrc; push Not at hv_nsrc; obtain ⟨p, hpv⟩ := hv_nsrc
    exact hdeg v (undirectedDegree_def D v ▸
      two_le_ncard_of_pair (fun heq : p = z ↦ hD.isOriented hvz.1 (heq ▸ hpv))
        (mem_undirectedNeighborSet_iff.mpr (.inr hpv))
        (mem_undirectedNeighborSet_iff.mpr (.inl hvz.1)))
  let N : Finset V := Finset.univ.filter (fun y : V ↦ T.Adj x₁ y)
  have hN : ∀ y : V, y ∈ N ↔ T.Adj x₁ y := fun y ↦ by simp [N]
  have hN_D : ∀ y : V, y ∈ N ↔ D.Adj x₁ y := fun y ↦ by
    rw [hN, Digraph.deleteVertex_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx₀₁_ne.symm, fun hy0 ↦ hx₀ x₁ (hy0 ▸ h)⟩⟩
  rw [coverSubIdeal_univ_sdiff_root_eq R hD htree hx₀ hdeg₀ hx₀₁] at hβ₁
  obtain ⟨p₀, f₀, hp₀f₀, hβ_p₀f₀⟩ := (monomial_mem_sup_pow_iff (isMonomialIdeal_pureVarPow R w x₁)
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R T w) s β).mp hβ₁
  obtain ⟨p, subF, hsum_pf, hdeg_p₀, hchild_pf⟩ :=
    decomp_subtree_mul_pow R hT_sub N hN p₀ f₀ β hβ_p₀f₀
  have hreach_ne_x₀ : ∀ y ∈ N, ∀ z ∈ reachSet T x₁ y, z ≠ x₀ := fun y hy z hz ↦ by
    rcases Relation.ReflTransGen.cases_tail hz with rfl | ⟨_, _, huz⟩
    · exact ((hN z).mp hy).2.2
    · exact huz.1.2.2
  have hfilt_x₀_eq : ∀ y ∈ N, filtReach T x₁ y (filtNe x₀ β) = filtReach T x₁ y β := fun y hy ↦ by
    ext z; by_cases hz : z ∈ reachSet T x₁ y
    · rw [filtReach_pos _ hz, filtReach_pos _ hz, filtNe_pos β (hreach_ne_x₀ y hy z hz)]
    · rw [filtReach_neg _ hz, filtReach_neg _ hz]
  let K : Ideal (MvPolynomial V R) := weightPurePowerIdeal R w (D.outNeighborSet x₁) ⊔
    MvPolynomial.weightedEdgeIdeal R (D.deleteVertices {x₀, x₁}) w
  have hK_mon : MvPolynomial.IsMonomialIdeal K :=
    (isMonomialIdeal_weightPurePowerIdeal R w _).sup
      (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R _ w)
  have hX₀_pure : Ideal.span ({MvPolynomial.X x₀} : Set (MvPolynomial V R)) =
      pureVarPow R w x₀ := by rw [pureVarPow, hD.weight_eq_one_of_isSource hx₀, pow_one]
  have hC₂_eq : coverSubIdeal R D w C₂ = pureVarPow R w x₀ ⊔ K := by
    dsimp only [K]
    rw [coverSubIdeal_univ_sdiff_rootChild_eq R hD htree.isRootedForest hx₀ hx₀₁,
      Ideal.span_union, hX₀_pure, sup_assoc, weightPurePowerIdeal_def]
  rw [hC₂_eq] at hβ₂
  obtain ⟨b₀, r₀, hb₀r₀, hβ_b₀r₀⟩ :=
    (monomial_mem_sup_pow_iff (isMonomialIdeal_pureVarPow R w x₀) hK_mon s β).mp hβ₂
  obtain ⟨hb₀_le_x₀, hγ_r₀⟩ :=
    (monomial_mem_pureVarPow_pow_mul_iff (hK_mon.pow r₀) w x₀ b₀ β).mp hβ_b₀r₀
  rw [hD.weight_eq_one_of_isSource hx₀, one_mul] at hb₀_le_x₀ hγ_r₀
  have hK_step : ∀ γ₂ : V →₀ ℕ, MvPolynomial.monomial γ₂ (1 : R) ∈ K →
      ∃ y₀ ∈ N, MvPolynomial.monomial (filtReach T x₁ y₀ γ₂) (1 : R) ∈
        pureVarPow R w y₀ ⊔ MvPolynomial.weightedEdgeIdeal R (childSubtree T x₁ y₀) w := by
    intro γ₂ hγ₂
    rcases ((isMonomialIdeal_weightPurePowerIdeal R w _).monomial_mem_sup_iff
      (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R _ w)).mp hγ₂ with hγ₂_pure | hγ₂_edge
    · obtain ⟨y₀, hy₀_out, hwy₀⟩ := monomial_one_mem_weightPurePowerIdeal_iff.mp hγ₂_pure
      refine ⟨y₀, (hN_D y₀).mpr hy₀_out, Ideal.mem_sup_left ?_⟩
      rw [pureVarPow, MvPolynomial.X_pow_eq_monomial]
      exact MvPolynomial.monomial_one_mem_of_le
        (Finsupp.single_le_iff.mpr (by rwa [filtReach_pos _ (.refl : y₀ ∈ reachSet T x₁ y₀)]))
        (Ideal.subset_span rfl)
    · rw [MvPolynomial.weightedEdgeIdeal_eq_span_monomial,
        MvPolynomial.mem_ideal_span_monomial_image] at hγ₂_edge
      obtain ⟨_, ⟨u, v, huv_del, rfl⟩, he_le⟩ := hγ₂_edge γ₂ (by
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
      have huv_T : T.Adj u v :=
        ⟨huv_del.1, fun hu0 ↦ huv_del.2.1 (.inl hu0), fun hv0 ↦ huv_del.2.2 (.inl hv0)⟩
      obtain ⟨y₀, hry₀, hchild_uv⟩ := (arc_partition_of_isSubtreeAt hT_sub huv_T).resolve_left
        fun h ↦ huv_del.2.1 (.inr h.1)
      exact ⟨y₀, (hN y₀).mpr hry₀,
        Ideal.mem_sup_right (monomial_filtReach_mem_childSubtree R hT_sub hry₀ hchild_uv he_le)⟩
  have hK_decomp : ∀ (m : ℕ) (γ : V →₀ ℕ), MvPolynomial.monomial γ (1 : R) ∈ K ^ m →
      ∃ kY : V → ℕ, ∑ y ∈ N, kY y = m ∧ ∀ y ∈ N,
        MvPolynomial.monomial (filtReach T x₁ y γ) (1 : R) ∈
          (pureVarPow R w y ⊔ MvPolynomial.weightedEdgeIdeal R (childSubtree T x₁ y) w) ^ kY y := by
    intro m; induction m with
    | zero => exact fun _ _ ↦ ⟨fun _ ↦ 0, by simp, fun _ _ ↦ by simp [Ideal.one_eq_top]⟩
    | succ m ih =>
      intro γ hγ; rw [pow_succ, ← MvPolynomial.mem_monomialUpperSet_iff,
        (hK_mon.pow m).mem_monomialUpperSet_mul_iff hK_mon] at hγ
      obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hγ
      obtain ⟨kY₁, hkY₁_sum, hkY₁_mem⟩ := ih γ₁ (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₁)
      obtain ⟨y₀, hy₀N, hγ₂_y₀⟩ := hK_step γ₂ (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₂)
      refine ⟨Function.update kY₁ y₀ (kY₁ y₀ + 1), hkY₁_sum ▸ sum_update_succ hy₀N kY₁,
        fun y hy ↦ ?_⟩
      by_cases hyy₀ : y = y₀
      · subst hyy₀; simp only [Function.update_self, pow_succ]
        refine MvPolynomial.monomial_one_mem_of_le (filtReach_add_le T x₁ y hle) ?_
        rw [monomial_add_one]; exact Ideal.mul_mem_mul (hkY₁_mem y hy) hγ₂_y₀
      · simp only [Function.update_of_ne hyy₀]
        exact MvPolynomial.monomial_one_mem_of_le (le_self_add.trans (filtReach_add_le T x₁ y hle))
          (hkY₁_mem y hy)
  obtain ⟨kY, hkY_sum, hkY_mem_γ⟩ := hK_decomp r₀ (β - Finsupp.single x₀ b₀) hγ_r₀
  have hkY_mem : ∀ y ∈ N, MvPolynomial.monomial (filtReach T x₁ y β) (1 : R) ∈
      (pureVarPow R w y ⊔ MvPolynomial.weightedEdgeIdeal R (childSubtree T x₁ y) w) ^ kY y := by
    intro y hy
    have heq : filtReach T x₁ y (β - Finsupp.single x₀ b₀) = filtReach T x₁ y β := by
      ext z; by_cases hz : z ∈ reachSet T x₁ y
      · rw [filtReach_pos _ hz, filtReach_pos _ hz]; simp [hreach_ne_x₀ y hy z hz]
      · rw [filtReach_neg _ hz, filtReach_neg _ hz]
    exact heq ▸ hkY_mem_γ y hy
  by_cases hp_le_b : p₀ ≤ b₀
  · rw [← hp₀f₀]
    refine mem_weightedEdgeIdeal_pow_of_deleteVertex_source R hx₀₁ (hp_le_b.trans hb₀_le_x₀) ?_
    rw [← hsum_pf]; exact reconstruct_subtree_mul_pow R hT_sub N hN p₀ p subF (filtNe x₀ β)
      (by rwa [filtNe_pos β hx₀₁_ne.symm]) (fun y hy ↦ (hfilt_x₀_eq y hy).symm ▸ hchild_pf y hy)
  · have hb_lt_p : b₀ < p₀ := not_le.mp hp_le_b
    obtain ⟨y₀, hy₀N⟩ := Finset.nonempty_iff_ne_empty.mpr fun hemp : N = ∅ ↦ by
      rw [hemp, Finset.sum_empty] at hkY_sum; omega
    have hwx₁_2 : 2 ≤ w x₁ := hwr_T x₁ ⟨y₀, (hN y₀).mp hy₀N⟩
    have hw_step : w x₁ * b₀ + 2 * (p₀ - b₀) ≤ w x₁ * p₀ := by
      calc w x₁ * b₀ + 2 * (p₀ - b₀)
          ≤ w x₁ * b₀ + w x₁ * (p₀ - b₀) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hwx₁_2) _
        _ = w x₁ * p₀ := by rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hb_lt_p)]
    rw [← hb₀r₀]
    refine mem_weightedEdgeIdeal_pow_of_deleteVertex_source R hx₀₁ hb₀_le_x₀
      (children_interp_step R hT_sub N hN p subF kY b₀ r₀ β (filtNe x₀ β) hfilt_x₀_eq hchild_pf
        hkY_mem (by omega) (hkY_sum ▸ Finset.sum_le_sum fun _ _ ↦ le_max_right _ _)
        (by rw [filtNe_pos β hx₀₁_ne.symm, hsum_pf]; omega) fun y hy k' hk'le hk'sup ↦ ?_)
    exact tree_interp R _ (childSubtree T x₁ y) y rfl
      (isSubtreeAt_childSubtree hT_sub ((hN y).mp hy))
      (fun v ⟨z, hvz⟩ ↦ hwr_T v ⟨z, hvz.1⟩) (p y) (subF y) k' hk'le _ (hchild_pf y hy) hk'sup

end FintypeTreeInterp

/-- Joint non-vacuity instantiation on the 16-vertex binary weighted rooted tree: for every integral
domain `R` and every `s : ℕ`, the `s`-th symbolic and ordinary powers of
`MvPolynomial.weightedEdgeIdeal R binaryRootedTree16 binaryRootedTree16Weights` coincide. -/
theorem assocSymbolicPow_weightedEdgeIdeal_binaryRootedTree16_eq_pow (R : Type*) [CommRing R]
    [IsDomain R] (s : ℕ) :
    assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal R binaryRootedTree16 binaryRootedTree16Weights) s =
      MvPolynomial.weightedEdgeIdeal R binaryRootedTree16 binaryRootedTree16Weights ^ s := by
  obtain ⟨hD, hx₀, hdeg₀, hdeg⟩ := isWeightedOrientedGraph_binaryRootedTree16
  exact assocSymbolicPow_weightedEdgeIdeal_eq_pow_of_isRootedTree R hD
    isRootedTree_binaryRootedTree16 hx₀ hdeg₀ hdeg s

end RootedTreeSymbolicPowers

end Papers.arxiv_2205_03765
