module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwang Cao, Gaojun Luo, "Fractional revival
   on abelian Cayley graphs", arXiv:2208.05107 (v1), https://arxiv.org/abs/2208.05107. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_05107.CubelikeGraphs
public import Papers.arxiv_2208_05107.BentBooleanSpectrum

/-!
# Bent and Semi-Bent Cubelike Constructions (Example 4.2 and Corollary 4.5)

Formalizes Corollary 4.5 (`\label{bentconstruction}`, `main.tex:1028-1059`) and Example 4.2
(`\label{exam-4.2}`, `main.tex:930-971`) from Section 4 (`\label{S4}`) of Xiwang Cao and
Gaojun Luo, *"Fractional revival on abelian Cayley graphs"*, `arXiv:2208.05107v1`, together with
the exact spectral congruences, repaired amplitudes/times, and explicit counterexamples, proved
under standard Lean axioms.

## Mathematical Discrepancies and Repairs

1. In Example 4.2 (`main.tex:956-968`), `λ_χ ≡ 5 (mod 8)` on `G₀` and `λ_χ = -1` on `G₁`, so at
   `t = π / 4` proper fractional revival holds with amplitudes `(-i √2 / 2, -√2 / 2)`
   (`example42_hasProperFractionalRevivalAt`), refuting `(cos(π / 4), i sin(π / 4))`
   (`not_hasFractionalRevivalAt_example42_cos_sin`).
2. In Corollary 4.5 (`main.tex:1028-1057`), for bent `f` in `2 * k` variables (`2 ≤ k`),
   `cor45_bent_hasFractionalRevivalAt` gives proper FR with `(-i sin(π / 2 ^ k), -cos(π / 2 ^ k))`
   when `f 0 = 0` (`cor45_bent_hasProperFractionalRevivalAt`), whereas `f 0 = 1` gives `α = 0`
   perfect state transfer (`counterexample_cor45_bent_one_at_zero` via `quadBent4One`).
3. In Corollary 4.5 for semi-bent `f` (`2 ≤ k`), `f 0 = 0` gives proper FR at `t = π / 2 ^ k`
   (`cor45_semiBent_hasProperFractionalRevivalAt`, not `π / 2 ^ (k + 1)`), `f 0 = 1` gives
   periodicity `U(π / 2 ^ k) = e^{-i π / 2 ^ k} I`
   (`cor45_semiBent_periodic_of_apply_zero_eq_one`), and `connectedSemiBent4` refutes FR at
   `t = π / 8` between all vertex pairs (`counterexample_cor45_semiBent_time`).
-/

public section

namespace Papers.arxiv_2208_05107

/-! ### 1. Elementary Helpers, Corollary 4.5 Carrier, and Spectral Setup -/

section HelpersAndCarrier

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod2_neg_eq_self (x : ZMod 2) : -x = x := by revert x; decide
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private lemma neg_one_pow_zmod2_add_int (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by revert a b; decide
private lemma neg_one_pow_zmod2_eq_one_sub_two_ite (a : ZMod 2) :
    (-1 : ℤ) ^ a.val = 1 - 2 * (if a = 1 then 1 else 0) := by revert a; decide
private lemma neg_one_pow_zmod2_add_complex (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  exact_mod_cast neg_one_pow_zmod2_add_int a b
private lemma sum_zmod2_pair_quad (a b : ZMod 2) :
    (∑ p : ZMod 2 × ZMod 2, (-1 : ℤ) ^ (p.1 * p.2 + (a * p.1 + b * p.2)).val) =
      2 * (-1 : ℤ) ^ (a * b).val := by revert a b; decide
private lemma eq_of_neg_one_pow_zmod2 {a b : ZMod 2}
    (h : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp_all [ZMod.val_one] <;> norm_num at h
private lemma vec_two_nsmul {n : ℕ} (x : Fin n → ZMod 2) : 2 • x = 0 :=
  funext fun i ↦ by rw [Pi.smul_apply, two_nsmul, zmod2_add_self]; rfl
private lemma prod_zmod2_vec_two_nsmul {m : ℕ} (g : ZMod 2 × (Fin m → ZMod 2)) : 2 • g = 0 :=
  Prod.ext (by rw [Prod.smul_fst, two_nsmul, zmod2_add_self]; rfl) (vec_two_nsmul g.2)
private lemma prod_zmod2_vec_neg {m : ℕ} (g : ZMod 2 × (Fin m → ZMod 2)) : -g = g :=
  Prod.ext (zmod2_neg_eq_self g.1) (funext fun i ↦ zmod2_neg_eq_self (g.2 i))

/-- Prepending `0 : ZMod 2` to `(0 : Fin n → ZMod 2)` yields `(0 : Fin (n + 1) → ZMod 2)`. -/
@[simp]
theorem fin_cons_zero_zero_eq_zero (n : ℕ) :
    Fin.cons (0 : ZMod 2) (0 : Fin n → ZMod 2) = (0 : Fin (n + 1) → ZMod 2) :=
  funext (Fin.cases rfl (fun _ ↦ rfl))

private def headTailAddEquiv (n : ℕ) :
    (Fin (n + 1) → ZMod 2) ≃+ (ZMod 2 × (Fin n → ZMod 2)) where
  toFun g := (g 0, Fin.tail g)
  invFun p := Fin.cons p.1 p.2
  left_inv g := Fin.cons_self_tail g
  right_inv p := by ext <;> simp
  map_add' _ _ := Prod.ext rfl rfl

private lemma headTailAddEquiv_symm_apply {n : ℕ} (p : ZMod 2 × (Fin n → ZMod 2)) :
    (headTailAddEquiv n).symm p = Fin.cons p.1 p.2 := rfl

/-- Duplicated-support cubelike connection set
`{(1, 0_n)} ∪ {(0, s) : s ∈ supp(f)} ∪ {(1, s) : s ∈ supp(f)}` in `Fin (n + 1) → ZMod 2`. -/
def cor45Set {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Set (Fin (n + 1) → ZMod 2) :=
  {g | (g 0 = 0 ∧ f (Fin.tail g) = 1) ∨ (g 0 = 1 ∧ f (Fin.tail g) = 1) ∨ g = Fin.cons 1 0}

/-- Definitional expansion of `cor45Set`. -/
theorem cor45Set_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    cor45Set f = {g | (g 0 = 0 ∧ f (Fin.tail g) = 1) ∨ (g 0 = 1 ∧ f (Fin.tail g) = 1) ∨
      g = Fin.cons 1 0} := by rfl

/-- Membership characterization for `cor45Set f`. -/
@[simp, grind =]
theorem mem_cor45Set_iff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (g : Fin (n + 1) → ZMod 2) :
    g ∈ cor45Set f ↔ (g 0 = 0 ∧ f (Fin.tail g) = 1) ∨ (g 0 = 1 ∧ f (Fin.tail g) = 1) ∨
      g = Fin.cons 1 0 := by rfl

/-- Decidable membership in `cor45Set f`. -/
instance instDecidableMemCor45Set {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    DecidablePred (· ∈ cor45Set f) := fun g ↦ decidable_of_iff _ (mem_cor45Set_iff f g).symm

private lemma addCayleyAdjSet_cor45Set_eq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    SimpleGraph.addCayleyAdjSet (cor45Set f) =
      (headTailAddEquiv n) ⁻¹' SimpleGraph.addCayleyAdjSet
        (thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y))) := by
  ext g
  have hneg_g : -g = g := funext fun i ↦ zmod2_neg_eq_self (g i)
  simp only [Set.mem_preimage, SimpleGraph.mem_addCayleyAdjSet_iff, hneg_g, prod_zmod2_vec_neg,
    or_self, mem_cor45Set_iff, mem_thm36Set_iff, mem_boolSupportFinset_iff]
  change ((g 0 = 0 ∧ f (Fin.tail g) = 1) ∨ _ ∨ _) ∧ g ≠ 0 ↔ _
  by_cases hg0 : g = 0
  · subst hg0; simp [show Fin.tail (0 : Fin (n + 1) → ZMod 2) = 0 from rfl, headTailAddEquiv]
  · have hne0 : headTailAddEquiv n g ≠ 0 := by
      rw [ne_eq, ← map_zero (headTailAddEquiv n), (headTailAddEquiv n).injective.eq_iff]; exact hg0
    simp only [headTailAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk] at hne0 ⊢
    simp only [hg0, ne_eq, not_false_eq_true, and_true, hne0]
    by_cases ht0 : Fin.tail g = 0
    · have hg0_1 : g 0 = 1 := (zmod2_eq_zero_or_one (g 0)).resolve_left fun h ↦
        hg0 (by rw [← Fin.cons_self_tail g, h, ht0, fin_cons_zero_zero_eq_zero])
      simp [show g = Fin.cons 1 0 by rw [← Fin.cons_self_tail g, hg0_1, ht0]]
    · simp [ht0, show g ≠ Fin.cons 1 0 from fun h ↦ ht0 (by simp [h]), or_comm]

/-- Graph isomorphism `SimpleGraph.addCayley (cor45Set f) ≃g SimpleGraph.addCayley
(thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y)))`. -/
def cor45Set_iso_thm36Set {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    SimpleGraph.addCayley (cor45Set f) ≃g
      SimpleGraph.addCayley
        (thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y))) where
  toEquiv := (headTailAddEquiv n).toEquiv
  map_rel_iff' {u v} := by
    rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet,
      SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet, addCayleyAdjSet_cor45Set_eq f]
    simp [map_sub]

/-- Forward evaluation of `cor45Set_iso_thm36Set`. -/
@[simp] theorem cor45Set_iso_thm36Set_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (g : Fin (n + 1) → ZMod 2) : cor45Set_iso_thm36Set f g = (g 0, Fin.tail g) := by rfl

/-- Inverse evaluation of `cor45Set_iso_thm36Set`. -/
@[simp] theorem cor45Set_iso_thm36Set_symm_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (p : ZMod 2 × (Fin n → ZMod 2)) :
    (cor45Set_iso_thm36Set f).symm p = Fin.cons p.1 p.2 := by rfl

private lemma addCayleyAdjEig_cor45Set_eq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (χ : AddChar (Fin (n + 1) → ZMod 2) ℂ) :
    SimpleGraph.addCayleyAdjEig (cor45Set f) χ =
      SimpleGraph.addCayleyAdjEig
        (thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y)))
        (χ.compAddMonoidHom (headTailAddEquiv n).symm.toAddMonoidHom) := by
  classical
  apply Complex.ofReal_injective
  rw [SimpleGraph.ofReal_addCayleyAdjEig, SimpleGraph.ofReal_addCayleyAdjEig]
  refine Finset.sum_bij (fun s _ ↦ headTailAddEquiv n s)
    (fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rwa [addCayleyAdjSet_cor45Set_eq f] at hs)
    (fun _ _ _ _ h ↦ (headTailAddEquiv n).injective h)
    (fun t ht ↦ ⟨(headTailAddEquiv n).symm t, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [addCayleyAdjSet_cor45Set_eq f, Set.mem_preimage, AddEquiv.apply_symm_apply]
      exact ht, (headTailAddEquiv n).apply_symm_apply t⟩)
    (fun s _ ↦ by simp)

private lemma vecWalshTransform_zero_eq {n : ℕ} (g : (Fin n → ZMod 2) → ZMod 2) :
    vecWalshTransform g 0 = (2 : ℤ) ^ n - 2 * ((boolSupportFinset g).card : ℤ) := by
  rw [vecWalshTransform_apply]
  simp_rw [zero_dotProduct, add_zero, neg_one_pow_zmod2_eq_one_sub_two_ite,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_filter,
    boolSupportFinset_def, Finset.sum_const, nsmul_one, Nat.cast_pow, Nat.cast_ofNat]

private lemma vecWalshTransform_eraseZero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (a : Fin n → ZMod 2) :
    vecWalshTransform (fun y ↦ if y = 0 then 0 else f y) a =
      vecWalshTransform f a + (1 - (-1 : ℤ) ^ (f 0).val) := by
  rw [vecWalshTransform_apply, vecWalshTransform_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2)),
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin n → ZMod 2)) _ (Finset.mem_univ 0),
    Finset.sum_congr rfl fun x hx ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)]]
  simp only [ite_true, dotProduct_zero, add_zero, ZMod.val_zero, pow_zero]; ring

private lemma addCayleyAdjEig_thm36Set_support_charSet1 {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) {χ : AddChar (ZMod 2 × (Fin n → ZMod 2)) ℂ}
    (hχ : χ ∈ charSet1 ((1, 0) : ZMod 2 × (Fin n → ZMod 2))) :
    SimpleGraph.addCayleyAdjEig
        (thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y))) χ = -1 := by
  let S₀ := boolSupportFinset (fun y ↦ if y = 0 then 0 else f y)
  apply Complex.ofReal_injective
  rw [← cubelikeSplitSet_self S₀, ofReal_addCayleyAdjEig_cubelikeSplitSet (by simp [S₀])
    (by simp [S₀]) χ, (mem_charSet1_iff _ _).mp hχ]; push_cast; ring

private lemma intCayleyEig_thm36Set_support_of_charSet0 {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) {χ : AddChar (ZMod 2 × (Fin n → ZMod 2)) ℂ}
    (hχ : χ ∈ charSet0 ((1, 0) : ZMod 2 × (Fin n → ZMod 2)))
    {a : Fin n → ZMod 2} (ha : ∀ s : Fin n → ZMod 2, χ (0, s) = vecAddChar a s) :
    intCayleyEig (thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y))) χ =
      (if a = 0 then (2 : ℤ) ^ n else 0) + (if f 0 = 0 then 1 else -1) -
        vecWalshTransform f a := by
  let f' : (Fin n → ZMod 2) → ZMod 2 := fun y ↦ if y = 0 then 0 else f y
  let S₀ := boolSupportFinset f'
  have h0 : (0 : Fin n → ZMod 2) ∉ S₀ := by simp [S₀, f']
  have hTs : ∀ s ∈ S₀, -s ∈ S₀ := fun s hs ↦ by
    rwa [show -s = s from funext fun i ↦ zmod2_neg_eq_self (s i)]
  have heig := ofReal_addCayleyAdjEig_cubelikeSplitSet h0 h0 χ
  rw [cubelikeSplitSet_self S₀, (mem_charSet0_iff _ _).mp hχ, one_mul,
    Finset.sum_congr rfl fun s _ ↦ ha s, show (∑ s ∈ S₀, vecAddChar a s) =
      ((SimpleGraph.addCayleyAdjEig (boolSupportSet f') (vecAddChar a) : ℝ) : ℂ) by
      rw [← SimpleGraph.ofReal_addCayleyAdjEig_finset hTs h0, coe_boolSupportFinset]] at heig
  have h41 := addCayleyAdjEig_boolSupportSet_vec (f := f') (by simp [f'])
  refine intCayleyEig_eq_of_coe_eq (Complex.ofReal_injective ?_); rw [heig]
  have hw' := vecWalshTransform_eraseZero f a
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [vecAddChar_zero, h41.1]; simp only [↓reduceIte]
    have hz := vecWalshTransform_zero_eq f'
    have hz_int : ((boolSupportFinset f').card : ℤ) + ((boolSupportFinset f').card : ℤ) + 1 =
        (2 : ℤ) ^ n + (if f 0 = 0 then 1 else -1) - vecWalshTransform f 0 := by
      rcases zmod2_eq_zero_or_one (f 0) with hf0 | hf0 <;>
        simp only [hf0, ↓reduceIte, one_ne_zero, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one,
          sub_self, add_zero] at hw' ⊢ <;> linarith
    exact_mod_cast hz_int.symm
  · rw [h41.2 ha0, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
    rcases zmod2_eq_zero_or_one (f 0) with hf0 | hf0 <;>
      simp only [hf0, ↓reduceIte, one_ne_zero, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one,
        sub_self, add_zero] at hw' ⊢ <;> · rw [hw']; push_cast; ring

private lemma adj_addCayley_of_mem_zmod2 {n : ℕ} {S : Set (Fin n → ZMod 2)}
    (u v : Fin n → ZMod 2) (hv : v ∈ S) (hv0 : v ≠ 0) :
    (SimpleGraph.addCayley S).Adj u (u + v) :=
  (SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet _).mpr <| by
    rw [add_sub_cancel_left, SimpleGraph.mem_addCayleyAdjSet_iff]; exact ⟨Or.inl hv, hv0⟩

private lemma connected_addCayley_of_reach_basis {n : ℕ} {S : Set (Fin (n + 1) → ZMod 2)}
    (h10 : (Fin.cons 1 0 : Fin (n + 1) → ZMod 2) ∈ S)
    (hbasis : ∀ i : Fin n,
      (SimpleGraph.addCayley S).Reachable 0 (Fin.cons 0 (Pi.single i (1 : ZMod 2)))) :
    (SimpleGraph.addCayley S).Connected := by
  let Γ := SimpleGraph.addCayley S
  have htrans (z : Fin (n + 1) → ZMod 2) {a b : Fin (n + 1) → ZMod 2}
      (hr : Γ.Reachable a b) : Γ.Reachable (z + a) (z + b) := by
    obtain ⟨w⟩ := hr; induction w with
    | nil => rfl
    | @cons u v _ huv _ ih =>
      refine (SimpleGraph.Adj.reachable ?_).trans ih
      rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet] at huv ⊢
      simpa [add_sub_add_left_eq_sub] using huv
  have h10_reach : Γ.Reachable 0 (Fin.cons 1 0 : Fin (n + 1) → ZMod 2) := by
    simpa only [zero_add] using (adj_addCayley_of_mem_zmod2 0 (Fin.cons 1 0) h10
      fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0)).reachable
  have hreach_supp : ∀ t : Finset (Fin n), ∀ v : Fin n → ZMod 2, (∀ i ∉ t, v i = 0) →
      Γ.Reachable 0 (Fin.cons 0 v) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro v hv; rw [show v = 0 from funext fun i ↦ hv i (Finset.notMem_empty i),
        fin_cons_zero_zero_eq_zero]
    | @insert i t hit ih =>
      intro v hv
      rcases zmod2_eq_zero_or_one (v i) with hi | hi
      · exact ih v fun j hj ↦ if hji : j = i then hji ▸ hi else hv j (by simp [hj, hji])
      · let v' : Fin n → ZMod 2 := fun j ↦ if j = i then 0 else v j
        have hsplit : Fin.cons (0 : ZMod 2) v =
            (Fin.cons 0 (Pi.single i 1) : Fin (n + 1) → ZMod 2) + Fin.cons 0 v' := by
          ext k; refine Fin.cases (by simp) (fun j ↦ ?_) k
          by_cases hji : j = i <;> simp [v', hji, hi]
        rw [hsplit]
        exact (hbasis i).trans (by
          simpa only [add_zero] using htrans _ (ih v' fun j hj ↦ by
            by_cases hji : j = i
            · simp [v', hji]
            · simp [v', hji, hv j (by simp [hj, hji])]))
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨0, fun g ↦ ?_⟩
  have htail := hreach_supp Finset.univ (Fin.tail g) fun _ h ↦ absurd (Finset.mem_univ _) h
  rcases zmod2_eq_zero_or_one (g 0) with h0 | h1
  · exact (by rw [← h0, Fin.cons_self_tail] : Fin.cons 0 (Fin.tail g) = g) ▸ htail
  · rw [show g = (Fin.cons 1 0 : Fin (n + 1) → ZMod 2) + Fin.cons 0 (Fin.tail g) by
      ext k; exact Fin.cases (by simp [h1]) (fun _ ↦ by simp [Fin.tail]) k]
    exact h10_reach.trans (by simpa only [add_zero] using htrans _ htail)

private lemma reach_cons_zero_single_of_add {n : ℕ} {S : Set (Fin (n + 1) → ZMod 2)}
    {v w : Fin n → ZMod 2} (hv : (Fin.cons 0 v : Fin (n + 1) → ZMod 2) ∈ S) (hv0 : v ≠ 0)
    (hw : (Fin.cons 0 w : Fin (n + 1) → ZMod 2) ∈ S) (hw0 : w ≠ 0)
    {i : Fin n} (hvw : v + w = Pi.single i 1) :
    (SimpleGraph.addCayley S).Reachable 0 (Fin.cons 0 (Pi.single i (1 : ZMod 2))) := by
  have h1 := (adj_addCayley_of_mem_zmod2 0 (Fin.cons 0 v) hv
    fun h ↦ hv0 (funext fun j ↦ by simpa using congrFun h j.succ)).reachable
  have h2 := (adj_addCayley_of_mem_zmod2 (Fin.cons 0 v) (Fin.cons 0 w) hw
    fun h ↦ hw0 (funext fun j ↦ by simpa using congrFun h j.succ)).reachable
  rw [zero_add] at h1
  rw [show (Fin.cons 0 v : Fin (n + 1) → ZMod 2) + Fin.cons 0 w =
      Fin.cons 0 (Pi.single i (1 : ZMod 2)) by
    ext k; exact Fin.cases (by simp) (fun _ ↦ by simp [← hvw]) k] at h2
  exact h1.trans h2

private def prodVecAddChar {m : ℕ} (p : ZMod 2 × (Fin m → ZMod 2)) :
    AddChar (ZMod 2 × (Fin m → ZMod 2)) ℂ where
  toFun g := (-1 : ℂ) ^ (p.1 * g.1 + dotProduct p.2 g.2).val
  map_zero_eq_one' := by simp [dotProduct]
  map_add_eq_mul' a b := by
    rw [Prod.fst_add, Prod.snd_add, mul_add, dotProduct_add,
      show p.1 * a.1 + p.1 * b.1 + (dotProduct p.2 a.2 + dotProduct p.2 b.2) =
        (p.1 * a.1 + dotProduct p.2 a.2) + (p.1 * b.1 + dotProduct p.2 b.2) by ring,
      neg_one_pow_zmod2_add_complex]

private lemma prodVecAddChar_apply {m : ℕ} (p g : ZMod 2 × (Fin m → ZMod 2)) :
    prodVecAddChar p g = (-1 : ℂ) ^ (p.1 * g.1 + dotProduct p.2 g.2).val := rfl

private noncomputable def prodVecAddCharEquiv (m : ℕ) :
    (ZMod 2 × (Fin m → ZMod 2)) ≃ AddChar (ZMod 2 × (Fin m → ZMod 2)) ℂ := by
  refine Equiv.ofBijective (prodVecAddChar (m := m)) ⟨?_, ?_⟩
  · intro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
    refine Prod.ext (eq_of_neg_one_pow_zmod2 <| by
      simpa [prodVecAddChar_apply, dotProduct] using congrFun (congrArg DFunLike.coe hpq) (1, 0))
      (funext fun i ↦ eq_of_neg_one_pow_zmod2 <| by
        simpa [prodVecAddChar_apply] using congrFun (congrArg DFunLike.coe hpq) (0, Pi.single i 1))
  · intro χ; obtain ⟨b, a, hb, ha⟩ := addChar_zmod2_vec_eq χ; refine ⟨(b, a), ?_⟩; ext ⟨c, s⟩
    have hcs : (c, s) = c.val • ((1, 0) : ZMod 2 × (Fin m → ZMod 2)) + (0, s) := by
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [ZMod.val_one]
    rw [hcs, χ.map_add_eq_mul, χ.map_nsmul_eq_pow, hb, ha s, vecAddChar_apply, prodVecAddChar_apply]
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      simp [ZMod.val_one, neg_one_pow_zmod2_add_complex]

end HelpersAndCarrier

/-! ### 2. Corollary 4.5: Bent and Semi-Bent Constructions (`\label{bentconstruction}`) -/

section Corollary45

private lemma thm36_support_charSet0_exp_of_dvd {k : ℕ}
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} {c : ℤ}
    (hc : ∀ a : Fin (2 * k) → ZMod 2, (2 : ℤ) ^ (k + 1) ∣
      c - ((if a = 0 then (2 : ℤ) ^ (2 * k) else 0) + (if f 0 = 0 then 1 else -1) -
        vecWalshTransform f a))
    {χ : AddChar (ZMod 2 × (Fin (2 * k) → ZMod 2)) ℂ}
    (hχ : χ ∈ charSet0 ((1, 0) : ZMod 2 × (Fin (2 * k) → ZMod 2))) :
    Complex.exp (Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) *
      (SimpleGraph.addCayleyAdjEig
        (thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y))) χ : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) * (c : ℂ)) := by
  let S₀ := boolSupportFinset (fun y ↦ if y = 0 then 0 else f y)
  have hInt : (SimpleGraph.addCayley (thm36Set S₀)).IsIntegral :=
    isIntegral_addCayley_of_two_nsmul prod_zmod2_vec_two_nsmul _
  obtain ⟨_, a, -, ha⟩ := addChar_zmod2_vec_eq χ
  have hdvd : ((2 * 2 ^ k : ℕ) : ℤ) ∣ c - intCayleyEig (thm36Set S₀) χ := by
    rw [show ((2 * 2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1) by push_cast; rw [pow_succ'],
      intCayleyEig_thm36Set_support_of_charSet0 f hχ ha]
    exact hc a
  rw [← coe_intCayleyEig hInt χ, Complex.ofReal_intCast]
  simpa using exp_I_mul_pi_div_pow_of_modEq (by positivity : 0 < 2 ^ k) hdvd

private lemma exp_I_pi_div_two_pow_add_two_pow (k : ℕ) (b : ℤ) :
    Complex.exp (Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) * ((b + (2 : ℤ) ^ k : ℤ) : ℂ)) =
      -Complex.exp (Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) * (b : ℂ)) := by
  have h2t : Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) * ((2 : ℤ) ^ k : ℂ) =
      Real.pi * Complex.I := by push_cast; field_simp
  rw [show Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) * ((b + (2 : ℤ) ^ k : ℤ) : ℂ) =
      Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) * (b : ℂ) + Real.pi * Complex.I by
      push_cast at h2t ⊢; linear_combination h2t,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma pi_div_two_pow_lt_pi_div_two {k : ℕ} (hk : 2 ≤ k) :
    Real.pi / 2 ^ k < Real.pi / 2 := by
  have h4 : (4 : ℝ) ≤ 2 ^ k := by
    exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
  exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)

private lemma cor45_iso_add_one_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u : Fin (n + 1) → ZMod 2) :
    cor45Set_iso_thm36Set f (u + Fin.cons 1 0) =
      cor45Set_iso_thm36Set f u + ((1, 0) : ZMod 2 × (Fin n → ZMod 2)) := by
  rw [cor45Set_iso_thm36Set_apply, cor45Set_iso_thm36Set_apply]; ext <;> simp [Fin.tail]

private lemma cor45_bent_charSet0_exp {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBentVecBool (k := k) f)
    {χ : AddChar (ZMod 2 × (Fin (2 * k) → ZMod 2)) ℂ}
    (hχ : χ ∈ charSet0 ((1, 0) : ZMod 2 × (Fin (2 * k) → ZMod 2))) :
    Complex.exp (Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) *
      (SimpleGraph.addCayleyAdjEig
        (thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y))) χ : ℂ)) =
      -Complex.exp (Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) *
        ((if f 0 = 0 then (1 : ℤ) else -1 : ℤ) : ℂ)) := by
  let b : ℤ := if f 0 = 0 then 1 else -1
  refine (thm36_support_charSet0_exp_of_dvd (f := f) (c := b + (2 : ℤ) ^ k) (fun a ↦ ?_) hχ).trans
    (exp_I_pi_div_two_pow_add_two_pow k b)
  rw [show (b + (2 : ℤ) ^ k) - ((if a = 0 then (2 : ℤ) ^ (2 * k) else 0) + b -
      vecWalshTransform f a) =
      (vecWalshTransform f a + (2 : ℤ) ^ k) - (if a = 0 then (2 : ℤ) ^ (2 * k) else 0) by ring]
  refine dvd_sub ?_ (by split_ifs <;> [exact pow_dvd_pow 2 (by omega); exact dvd_zero _])
  rcases ((isBentVecBool_def f).mp hf).2 a with hpos | hneg
  · rw [hpos, show (2 : ℤ) ^ k + (2 : ℤ) ^ k = (2 : ℤ) ^ (k + 1) by rw [pow_succ']; ring]
  · rw [hneg, neg_add_cancel]; exact dvd_zero _

private lemma cor45_semiBent_charSet0_exp {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsSemiBentVecBool (k := k) f)
    {χ : AddChar (ZMod 2 × (Fin (2 * k) → ZMod 2)) ℂ}
    (hχ : χ ∈ charSet0 ((1, 0) : ZMod 2 × (Fin (2 * k) → ZMod 2))) :
    Complex.exp (Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) *
      (SimpleGraph.addCayleyAdjEig
        (thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y))) χ : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) *
        ((if f 0 = 0 then (1 : ℤ) else -1 : ℤ) : ℂ)) :=
  thm36_support_charSet0_exp_of_dvd (f := f) (c := if f 0 = 0 then 1 else -1) (fun a ↦ by
    rw [show (if f 0 = 0 then (1 : ℤ) else -1) - ((if a = 0 then (2 : ℤ) ^ (2 * k) else 0) +
        (if f 0 = 0 then 1 else -1) - vecWalshTransform f a) =
        vecWalshTransform f a - (if a = 0 then (2 : ℤ) ^ (2 * k) else 0) by ring]
    refine dvd_sub ?_ (by split_ifs <;> [exact pow_dvd_pow 2 (by omega); exact dvd_zero _])
    rcases ((isSemiBentVecBool_def f).mp hf).2 a with hz | hpos | hneg
    · rw [hz]; exact dvd_zero _
    · rw [hpos]
    · rw [hneg]; exact dvd_neg.mpr dvd_rfl) hχ

private lemma cor45_hasProperFractionalRevivalAt_of_exp {k : ℕ}
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} {z₀ : ℂ}
    (hz0 : z₀ + Complex.exp (-(Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ))) ≠ 0)
    (hz1 : z₀ - Complex.exp (-(Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ))) ≠ 0)
    (hexp0 : ∀ χ ∈ charSet0 ((1, 0) : ZMod 2 × (Fin (2 * k) → ZMod 2)),
      Complex.exp (Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) *
        (SimpleGraph.addCayleyAdjEig
          (thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y))) χ : ℂ)) = z₀)
    (u : Fin (2 * k + 1) → ZMod 2) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley (cor45Set f))
      ((z₀ + Complex.exp (-(Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ)))) / 2)
      ((z₀ - Complex.exp (-(Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ)))) / 2)
      u (u + Fin.cons 1 0) (Real.pi / 2 ^ k) := by
  have hexp1 : ∀ χ ∈ charSet1 ((1, 0) : ZMod 2 × (Fin (2 * k) → ZMod 2)),
      Complex.exp (Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ) *
        (SimpleGraph.addCayleyAdjEig
          (thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y))) χ : ℂ)) =
        Complex.exp (-(Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ))) := fun χ hχ ↦ by
    rw [addCayleyAdjEig_thm36Set_support_charSet1 f hχ]; push_cast; ring_nf
  have hfr := hasProperFractionalRevivalAt_of_two_nsmul_charSet_exp
    (S := thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y)))
    prod_zmod2_vec_two_nsmul (addOrderOf_one_zero_prod_vec (2 * k))
    hz0 hz1 hexp0 hexp1 (cor45Set_iso_thm36Set f u)
  rw [← hasProperFractionalRevivalAt_iso_iff (cor45Set_iso_thm36Set f), cor45_iso_add_one_zero]
  exact hfr

/-- For a bent Boolean function `f` in `2 * k` variables (`2 ≤ k`) with `f 0 = 0`,
`SimpleGraph.addCayley (cor45Set f)` exhibits proper fractional revival at `t = π / 2 ^ k` with
amplitudes `(-i sin(π / 2 ^ k), -cos(π / 2 ^ k))`. -/
theorem cor45_bent_hasProperFractionalRevivalAt {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBentVecBool (k := k) f)
    (hf0 : f 0 = 0) (u : Fin (2 * k + 1) → ZMod 2) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley (cor45Set f))
      (-(Complex.I * Complex.sin (Real.pi / 2 ^ k))) (-Complex.cos (Real.pi / 2 ^ k))
      u (u + Fin.cons 1 0) (Real.pi / 2 ^ k) := by
  let t : ℝ := Real.pi / 2 ^ k
  obtain ⟨hadd, hsub, hne_add, hne_sub⟩ := exp_I_theta_halves_ne_zero
    (div_pos Real.pi_pos (by positivity)) (pi_div_two_pow_lt_pi_div_two hk)
  have hfr := cor45_hasProperFractionalRevivalAt_of_exp (f := f)
    (z₀ := -Complex.exp (Complex.I * (t : ℂ))) (fun hc ↦ hne_sub (by linear_combination -hc))
    (fun hc ↦ hne_add (by linear_combination -hc))
    (fun χ hχ ↦ by simpa [hf0, t] using cor45_bent_charSet0_exp hk hf hχ) u
  have hα : (-Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-(Complex.I * (t : ℂ)))) / 2 =
      -(Complex.I * Complex.sin (Real.pi / 2 ^ k)) := by
    rw [show (-Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-(Complex.I * (t : ℂ)))) / 2 =
        -((Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (-(Complex.I * (t : ℂ)))) / 2) by
        ring, hsub]; push_cast [t]; rfl
  have hβ : (-Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (-(Complex.I * (t : ℂ)))) / 2 =
      -Complex.cos (Real.pi / 2 ^ k) := by
    rw [show (-Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (-(Complex.I * (t : ℂ)))) / 2 =
        -((Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-(Complex.I * (t : ℂ)))) / 2) by
        ring, hadd]; push_cast [t]; rfl
  rwa [hα, hβ] at hfr

/-- Existence of positive-time proper fractional revival on `SimpleGraph.addCayley (cor45Set f)`
for any bent Boolean function `f` (`2 ≤ k`) with `f 0 = 0`. -/
theorem cor45_bent_hasProperFractionalRevival {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBentVecBool (k := k) f)
    (hf0 : f 0 = 0) (u : Fin (2 * k + 1) → ZMod 2) :
    HasProperFractionalRevival (SimpleGraph.addCayley (cor45Set f)) u (u + Fin.cons 1 0) :=
  (hasProperFractionalRevival_def _ _ _).mpr
    ⟨Real.pi / 2 ^ k, div_pos Real.pi_pos (by positivity), _, _,
      cor45_bent_hasProperFractionalRevivalAt hk hf hf0 u⟩

private lemma cor45_bent_hasPerfectStateTransferAt_of_apply_zero_eq_one {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBentVecBool (k := k) f)
    (hf0 : f 0 = 1) (u : Fin (2 * k + 1) → ZMod 2) :
    (SimpleGraph.addCayley (cor45Set f)).HasFractionalRevivalAt
      0 (-Complex.exp (-(Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ))))
      u (u + Fin.cons 1 0) (Real.pi / 2 ^ k) ∧
    (SimpleGraph.addCayley (cor45Set f)).HasPerfectStateTransferAt
      u (u + Fin.cons 1 0) (Real.pi / 2 ^ k) := by
  let S₀ := boolSupportFinset (fun y ↦ if y = 0 then 0 else f y)
  let t : ℝ := Real.pi / 2 ^ k
  have hu_diff : cor45Set_iso_thm36Set f u - cor45Set_iso_thm36Set f (u + Fin.cons 1 0) =
      ((1, 0) : ZMod 2 × (Fin (2 * k) → ZMod 2)) := by
    rw [cor45_iso_add_one_zero]; ext <;> simp
  have hfr : (SimpleGraph.addCayley (cor45Set f)).HasFractionalRevivalAt
      0 (-Complex.exp (-(Complex.I * (t : ℂ)))) u (u + Fin.cons 1 0) t := by
    rw [← SimpleGraph.Iso.hasFractionalRevivalAt_iff (cor45Set_iso_thm36Set f),
      hasFractionalRevivalAt_addCayley_iff (thm36Set S₀) (neg_ne_zero.mpr (Complex.exp_ne_zero _))]
    refine ⟨hu_diff.symm ▸ addOrderOf_one_zero_prod_vec (2 * k),
      isIntegral_addCayley_of_two_nsmul prod_zmod2_vec_two_nsmul _,
      fun χ hχ ↦ by rw [hu_diff] at hχ; simpa [hf0, t] using cor45_bent_charSet0_exp hk hf hχ,
      fun χ hχ ↦ by
        rw [hu_diff] at hχ; rw [addCayleyAdjEig_thm36Set_support_charSet1 f hχ]; simp [t]⟩
  exact ⟨hfr,
    ((SimpleGraph.addCayley (cor45Set f)).hasFractionalRevivalAt_zero_iff_hasPerfectStateTransferAt
      (div_pos Real.pi_pos (by positivity))).mp ⟨_, hfr⟩⟩

/-- Generalized fractional revival on `SimpleGraph.addCayley (cor45Set f)` at `t = π / 2 ^ k` for
any bent Boolean function `f` (`2 ≤ k`). -/
theorem cor45_bent_hasFractionalRevivalAt {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBentVecBool (k := k) f)
    (u : Fin (2 * k + 1) → ZMod 2) :
    ∃ α β : ℂ, (SimpleGraph.addCayley (cor45Set f)).HasFractionalRevivalAt
      α β u (u + Fin.cons 1 0) (Real.pi / 2 ^ k) := by
  rcases zmod2_eq_zero_or_one (f 0) with hf0 | hf0
  · exact ⟨_, _, (cor45_bent_hasProperFractionalRevivalAt hk hf hf0 u).hasFractionalRevivalAt⟩
  · exact ⟨_, _, (cor45_bent_hasPerfectStateTransferAt_of_apply_zero_eq_one hk hf hf0 u).1⟩

/-- Existence of positive-time generalized fractional revival on
`SimpleGraph.addCayley (cor45Set f)` for any bent Boolean function `f` (`2 ≤ k`). -/
theorem cor45_bent_hasFractionalRevival {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBentVecBool (k := k) f)
    (u : Fin (2 * k + 1) → ZMod 2) :
    (SimpleGraph.addCayley (cor45Set f)).HasFractionalRevival u (u + Fin.cons 1 0) := by
  obtain ⟨α, β, hfr⟩ := cor45_bent_hasFractionalRevivalAt hk hf u
  exact ((SimpleGraph.addCayley (cor45Set f)).hasFractionalRevival_def _ _).mpr
    ⟨Real.pi / 2 ^ k, div_pos Real.pi_pos (by positivity), α, β, hfr⟩

/-- For a semi-bent Boolean function `f` in `2 * k` variables (`2 ≤ k`) with `f 0 = 0`,
`SimpleGraph.addCayley (cor45Set f)` exhibits proper fractional revival at `t = π / 2 ^ k` with
amplitudes `(cos(π / 2 ^ k), i sin(π / 2 ^ k))`. -/
theorem cor45_semiBent_hasProperFractionalRevivalAt {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsSemiBentVecBool (k := k) f)
    (hf0 : f 0 = 0) (u : Fin (2 * k + 1) → ZMod 2) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley (cor45Set f))
      (Complex.cos (Real.pi / 2 ^ k)) (Complex.I * Complex.sin (Real.pi / 2 ^ k))
      u (u + Fin.cons 1 0) (Real.pi / 2 ^ k) := by
  obtain ⟨hadd, hsub, hne_add, hne_sub⟩ := exp_I_theta_halves_ne_zero
    (div_pos Real.pi_pos (by positivity)) (pi_div_two_pow_lt_pi_div_two hk)
  have hfr := cor45_hasProperFractionalRevivalAt_of_exp (f := f) hne_add hne_sub
    (fun χ hχ ↦ by simpa [hf0] using cor45_semiBent_charSet0_exp hk hf hχ) u
  rw [hadd, hsub] at hfr; simpa using hfr

/-- Existence of positive-time proper fractional revival on `SimpleGraph.addCayley (cor45Set f)`
for any semi-bent Boolean function `f` (`2 ≤ k`) with `f 0 = 0`. -/
theorem cor45_semiBent_hasProperFractionalRevival {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsSemiBentVecBool (k := k) f)
    (hf0 : f 0 = 0) (u : Fin (2 * k + 1) → ZMod 2) :
    HasProperFractionalRevival (SimpleGraph.addCayley (cor45Set f)) u (u + Fin.cons 1 0) :=
  (hasProperFractionalRevival_def _ _ _).mpr
    ⟨Real.pi / 2 ^ k, div_pos Real.pi_pos (by positivity), _, _,
      cor45_semiBent_hasProperFractionalRevivalAt hk hf hf0 u⟩

/-- For semi-bent `f` in `2 * k` variables (`2 ≤ k`) with `f 0 = 1`, `quantumWalk (π / 2 ^ k) =
exp(-i π / 2 ^ k) • 1`. -/
theorem cor45_semiBent_periodic_of_apply_zero_eq_one {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsSemiBentVecBool (k := k) f) (hf0 : f 0 = 1) :
    (SimpleGraph.addCayley (cor45Set f)).quantumWalk (Real.pi / 2 ^ k) =
      Complex.exp (-Complex.I * ((Real.pi / 2 ^ k : ℝ) : ℂ)) • 1 := by
  let t : ℝ := Real.pi / 2 ^ k
  have hexp_all : ∀ χ : AddChar (ZMod 2 × (Fin (2 * k) → ZMod 2)) ℂ,
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig
        (thm36Set (boolSupportFinset (fun y ↦ if y = 0 then 0 else f y))) χ : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ)) := fun χ ↦ by
    rcases addChar_apply_eq_one_or_neg_one_of_two_nsmul
      (prod_zmod2_vec_two_nsmul (1, 0)) χ with hχ0 | hχ1
    · simpa [hf0, t] using cor45_semiBent_charSet0_exp hk hf ((mem_charSet0_iff _ _).mpr hχ0)
    · rw [addCayleyAdjEig_thm36Set_support_charSet1 f ((mem_charSet1_iff _ _).mpr hχ1)]
      push_cast; ring_nf
  refine Matrix.ext fun u v ↦ ?_
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [← (cor45Set_iso_thm36Set f).quantumWalk_apply t u v, SimpleGraph.addCayley_quantumWalk_apply]
  simp_rw [hexp_all]
  rw [← Finset.mul_sum, mul_left_comm, AddChar.sum_apply_eq_ite]
  have hcard_ne : (Fintype.card (ZMod 2 × (Fin (2 * k) → ZMod 2)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases huv : u = v
  · subst huv; simp only [sub_self, ↓reduceIte, mul_one]; rw [mul_comm, inv_mul_cancel₀ hcard_ne,
      one_mul]
  · have hsub : cor45Set_iso_thm36Set f u - cor45Set_iso_thm36Set f v ≠ 0 :=
      sub_ne_zero.mpr ((cor45Set_iso_thm36Set f).injective.ne huv)
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hsub]; simp [huv]

end Corollary45

/-! ### 3. Quadratic Bent Witness and Example 4.2 (`\label{exam-4.2}`) -/

section Example42

private def pairProdEquivFin4 : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) ≃ (Fin 4 → ZMod 2) where
  toFun t := ![t.1.1, t.1.2, t.2.1, t.2.2]
  invFun x := ((x 0, x 1), (x 2, x 3))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv x := by ext i; fin_cases i <;> rfl

/-- Four-variable quadratic bent Boolean function `x₀ x₁ + x₂ x₃` on `Fin 4 → ZMod 2`. -/
def quadBent4 (x : Fin 4 → ZMod 2) : ZMod 2 := x 0 * x 1 + x 2 * x 3

/-- Definitional expansion of `quadBent4`. -/
theorem quadBent4_def :
    quadBent4 = fun x : Fin 4 → ZMod 2 ↦ x 0 * x 1 + x 2 * x 3 := by rfl

/-- Evaluation lemma for `quadBent4`. -/
@[simp, grind =]
theorem quadBent4_apply (x : Fin 4 → ZMod 2) : quadBent4 x = x 0 * x 1 + x 2 * x 3 := by rfl

private lemma vecWalshTransform_quadBent4 (a : Fin 4 → ZMod 2) :
    vecWalshTransform quadBent4 a = 4 * (-1 : ℤ) ^ (a 0 * a 1 + a 2 * a 3).val := by
  rw [vecWalshTransform_apply, ← pairProdEquivFin4.sum_comp, Fintype.sum_prod_type]
  have hterm (p q : ZMod 2 × ZMod 2) :
      (-1 : ℤ) ^ (quadBent4 (pairProdEquivFin4 (p, q)) +
          dotProduct a (pairProdEquivFin4 (p, q))).val =
        (-1 : ℤ) ^ (p.1 * p.2 + (a 0 * p.1 + a 1 * p.2)).val *
        (-1 : ℤ) ^ (q.1 * q.2 + (a 2 * q.1 + a 3 * q.2)).val := by
    rw [show quadBent4 (pairProdEquivFin4 (p, q)) + dotProduct a (pairProdEquivFin4 (p, q)) =
        (p.1 * p.2 + (a 0 * p.1 + a 1 * p.2)) + (q.1 * q.2 + (a 2 * q.1 + a 3 * q.2)) by
        simp [pairProdEquivFin4, quadBent4_apply, dotProduct, Fin.sum_univ_four]; ring,
      neg_one_pow_zmod2_add_int]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_zmod2_pair_quad]
  rw [show (2 * (-1 : ℤ) ^ (a 0 * a 1).val) * (2 * (-1 : ℤ) ^ (a 2 * a 3).val) =
      4 * ((-1 : ℤ) ^ (a 0 * a 1).val * (-1 : ℤ) ^ (a 2 * a 3).val) by ring,
    ← neg_one_pow_zmod2_add_int]

/-- `quadBent4` is a bent Boolean function on `Fin 4 → ZMod 2` (`k = 2`). -/
theorem isBentVecBool_quadBent4 : IsBentVecBool (k := 2) quadBent4 := by
  rw [isBentVecBool_def]; refine ⟨by decide, fun a ↦ ?_⟩
  rw [vecWalshTransform_quadBent4]
  rcases zmod2_eq_zero_or_one (a 0 * a 1 + a 2 * a 3) with h0 | h1
  · left; simp [h0]
  · right; simp [h1, ZMod.val_one]

/-- The six-element set `S₀ = {1100, 0011, 1011, 0111, 1101, 1110} ⊆ Fin 4 → ZMod 2`. -/
def example42S0 : Finset (Fin 4 → ZMod 2) :=
  {![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]}

/-- Definitional expansion of `example42S0`. -/
theorem example42S0_def :
    example42S0 = ({![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 0, 1],
      ![1, 1, 1, 0]} : Finset (Fin 4 → ZMod 2)) := by rfl

/-- Membership characterization for `example42S0`. -/
@[simp, grind =]
theorem mem_example42S0_iff (x : Fin 4 → ZMod 2) :
    x ∈ example42S0 ↔
      x = ![1, 1, 0, 0] ∨ x = ![0, 0, 1, 1] ∨ x = ![1, 0, 1, 1] ∨ x = ![0, 1, 1, 1] ∨
        x = ![1, 1, 0, 1] ∨ x = ![1, 1, 1, 0] := by simp [example42S0_def]

/-- The Boolean support finset `boolSupportFinset quadBent4` equals `example42S0`. -/
theorem boolSupportFinset_quadBent4 : boolSupportFinset quadBent4 = example42S0 := by
  ext x; rw [mem_boolSupportFinset_iff, mem_example42S0_iff, quadBent4_apply]; revert x; decide

/-- Five-dimensional cubelike connection set
`{(10000)} ∪ {(0, s) : s ∈ example42S0} ∪ {(1, s) : s ∈ example42S0}` in `Fin 5 → ZMod 2`. -/
def example42Set : Set (Fin 5 → ZMod 2) :=
  {g : Fin 5 → ZMod 2 | (g 0 = 0 ∧ (Fin.tail g : Fin 4 → ZMod 2) ∈ example42S0) ∨
    (g 0 = 1 ∧ (Fin.tail g : Fin 4 → ZMod 2) ∈ example42S0) ∨ g = Fin.cons 1 0}

/-- Definitional expansion of `example42Set`. -/
theorem example42Set_def :
    example42Set =
      {g : Fin 5 → ZMod 2 | (g 0 = 0 ∧ (Fin.tail g : Fin 4 → ZMod 2) ∈ example42S0) ∨
        (g 0 = 1 ∧ (Fin.tail g : Fin 4 → ZMod 2) ∈ example42S0) ∨ g = Fin.cons 1 0} := by rfl

/-- Membership characterization for `example42Set`. -/
@[simp, grind =]
theorem mem_example42Set_iff (g : Fin 5 → ZMod 2) :
    g ∈ example42Set ↔
      (g 0 = 0 ∧ (Fin.tail g : Fin 4 → ZMod 2) ∈ example42S0) ∨
        (g 0 = 1 ∧ (Fin.tail g : Fin 4 → ZMod 2) ∈ example42S0) ∨ g = Fin.cons 1 0 := by rfl

/-- Decidable membership in `example42Set`. -/
instance instDecidableMemExample42Set : DecidablePred (· ∈ example42Set) :=
  fun g ↦ decidable_of_iff _ (mem_example42Set_iff g).symm

/-- `cor45Set quadBent4` coincides with `example42Set`. -/
theorem cor45Set_quadBent4 : cor45Set quadBent4 = example42Set := by
  ext g; rw [mem_cor45Set_iff, mem_example42Set_iff, ← boolSupportFinset_quadBent4,
    mem_boolSupportFinset_iff]

/-- Graph isomorphism `SimpleGraph.addCayley example42Set ≃g SimpleGraph.addCayley
(thm36Set example42S0)`. -/
def example42Set_iso_thm36Set :
    SimpleGraph.addCayley example42Set ≃g SimpleGraph.addCayley (thm36Set example42S0) where
  toEquiv := (headTailAddEquiv 4).toEquiv
  map_rel_iff' {u v} := by
    rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet,
      SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet, ← cor45Set_quadBent4,
      addCayleyAdjSet_cor45Set_eq quadBent4,
      show (fun y ↦ if y = (0 : Fin 4 → ZMod 2) then 0 else quadBent4 y) = quadBent4 from
        funext fun y ↦ by by_cases hy : y = 0 <;> simp [hy],
      boolSupportFinset_quadBent4]
    simp [map_sub]

/-- Forward evaluation of `example42Set_iso_thm36Set`. -/
@[simp] theorem example42Set_iso_thm36Set_apply (g : Fin 5 → ZMod 2) :
    example42Set_iso_thm36Set g = (g 0, Fin.tail g) := by rfl

/-- Inverse evaluation of `example42Set_iso_thm36Set`. -/
@[simp] theorem example42Set_iso_thm36Set_symm_apply (p : ZMod 2 × (Fin 4 → ZMod 2)) :
    example42Set_iso_thm36Set.symm p = Fin.cons p.1 p.2 := by rfl

/-- The Cayley graph `SimpleGraph.addCayley example42Set` is connected. -/
theorem connected_addCayley_example42Set :
    (SimpleGraph.addCayley example42Set).Connected := by
  have step (i : Fin 4) (v w : Fin 4 → ZMod 2) (hv : v ∈ example42S0) (hv0 : v ≠ 0)
      (hw : w ∈ example42S0) (hw0 : w ≠ 0) (hvw : v + w = Pi.single i 1) :=
    reach_cons_zero_single_of_add
      ((mem_example42Set_iff _).mpr <| Or.inl ⟨rfl, by rw [Fin.tail_cons]; exact hv⟩) hv0
      ((mem_example42Set_iff _).mpr <| Or.inl ⟨rfl, by rw [Fin.tail_cons]; exact hw⟩) hw0 hvw
  refine connected_addCayley_of_reach_basis ((mem_example42Set_iff _).mpr (Or.inr (Or.inr rfl)))
    fun i ↦ ?_
  fin_cases i
  · exact step 0 ![0, 0, 1, 1] ![1, 0, 1, 1] (by decide) (by decide) (by decide) (by decide)
      (by ext j; fin_cases j <;> decide)
  · exact step 1 ![0, 0, 1, 1] ![0, 1, 1, 1] (by decide) (by decide) (by decide) (by decide)
      (by ext j; fin_cases j <;> decide)
  · exact step 2 ![1, 1, 0, 0] ![1, 1, 1, 0] (by decide) (by decide) (by decide) (by decide)
      (by ext j; fin_cases j <;> decide)
  · exact step 3 ![1, 1, 0, 0] ![1, 1, 0, 1] (by decide) (by decide) (by decide) (by decide)
      (by ext j; fin_cases j <;> decide)

/-- Exact adjacency eigenvalues and mod-`8` congruences for `SimpleGraph.addCayley example42Set`:
`λ_{(0,0)} = 13`, `λ_{(0,y)} ∈ {5, -3}` for `y ≠ 0`, `λ_{(1,y)} = -1`, `λ_χ ≡ 5 (mod 8)` on
`charSet0 (Fin.cons 1 0)`, and `λ_χ = -1` on `charSet1 (Fin.cons 1 0)`. -/
theorem eigenvalues_addCayley_example42Set :
    SimpleGraph.addCayleyAdjEig example42Set (0 : AddChar (Fin 5 → ZMod 2) ℂ) = 13 ∧
      (∀ y : Fin 4 → ZMod 2, y ≠ 0 →
        SimpleGraph.addCayleyAdjEig example42Set (vecAddChar (Fin.cons 0 y)) = 5 ∨
          SimpleGraph.addCayleyAdjEig example42Set (vecAddChar (Fin.cons 0 y)) = -3) ∧
      (∀ y : Fin 4 → ZMod 2,
        SimpleGraph.addCayleyAdjEig example42Set (vecAddChar (Fin.cons 1 y)) = -1) ∧
      (∀ χ ∈ charSet0 (Fin.cons (1 : ZMod 2) (0 : Fin 4 → ZMod 2)),
        intCayleyEig example42Set χ % 8 = 5) ∧
      (∀ χ ∈ charSet1 (Fin.cons (1 : ZMod 2) (0 : Fin 4 → ZMod 2)),
        SimpleGraph.addCayleyAdjEig example42Set χ = -1) := by
  let S₀ := boolSupportFinset (fun y ↦ if y = 0 then 0 else quadBent4 y)
  have hInt : (SimpleGraph.addCayley (thm36Set S₀)).IsIntegral :=
    isIntegral_addCayley_of_two_nsmul prod_zmod2_vec_two_nsmul _
  have hInt42 : (SimpleGraph.addCayley example42Set).IsIntegral :=
    isIntegral_addCayley_of_two_nsmul vec_two_nsmul _
  have hpull (χ : AddChar (Fin 5 → ZMod 2) ℂ) :
      SimpleGraph.addCayleyAdjEig example42Set χ = SimpleGraph.addCayleyAdjEig (thm36Set S₀)
        (χ.compAddMonoidHom (headTailAddEquiv 4).symm.toAddMonoidHom) := by
    rw [← cor45Set_quadBent4, addCayleyAdjEig_cor45Set_eq]
  have h0_val (χ : AddChar (Fin 5 → ZMod 2) ℂ) (hχ : χ ∈ charSet0 (Fin.cons 1 0)) {a}
      (ha : ∀ s, (χ.compAddMonoidHom (headTailAddEquiv 4).symm.toAddMonoidHom) (0, s) =
        vecAddChar a s) :
      intCayleyEig example42Set χ =
        (if a = 0 then 16 else 0) + 1 - vecWalshTransform quadBent4 a := by
    have he := intCayleyEig_thm36Set_support_of_charSet0 quadBent4
      (by rwa [mem_charSet0_iff, AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom,
        headTailAddEquiv_symm_apply, ← mem_charSet0_iff]) ha
    simp only [show quadBent4 0 = 0 by simp, ↓reduceIte] at he
    have hint_eq : intCayleyEig example42Set χ = intCayleyEig (thm36Set S₀)
        (χ.compAddMonoidHom (headTailAddEquiv 4).symm.toAddMonoidHom) :=
      Int.cast_injective (α := ℝ) (by rw [coe_intCayleyEig hInt42, coe_intCayleyEig hInt, hpull])
    rw [hint_eq, he]; norm_num
  have h1_val (χ : AddChar (Fin 5 → ZMod 2) ℂ) (hχ : χ ∈ charSet1 (Fin.cons 1 0)) :
      SimpleGraph.addCayleyAdjEig example42Set χ = -1 := by
    rw [hpull, addCayleyAdjEig_thm36Set_support_charSet1 quadBent4
      (by rwa [mem_charSet1_iff, AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom,
        headTailAddEquiv_symm_apply, ← mem_charSet1_iff])]
  refine ⟨?_, ?_, ?_, ?_, h1_val⟩
  · have h := h0_val 0 ((mem_charSet0_iff _ _).mpr rfl) (a := 0) (fun _ ↦ by simp)
    rw [← coe_intCayleyEig hInt42, h, vecWalshTransform_quadBent4]; simp
  · intro y hy
    have h := h0_val (vecAddChar (Fin.cons 0 y))
      (by rw [mem_charSet0_iff, vecAddChar_apply, dotProduct, Fin.sum_univ_succ]; simp)
      (a := y) fun s ↦ by
        rw [AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom,
          headTailAddEquiv_symm_apply, vecAddChar_apply, vecAddChar_apply, dotProduct,
          Fin.sum_univ_succ]; simp [dotProduct]
    rw [← coe_intCayleyEig hInt42, h, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy]
    rcases ((isBentVecBool_def (k := 2) quadBent4).mp isBentVecBool_quadBent4).2 y with hp | hn
    · right; rw [hp]; norm_num
    · left; rw [hn]; norm_num
  · intro y; exact h1_val _ (by
      rw [mem_charSet1_iff, vecAddChar_apply, dotProduct, Fin.sum_univ_succ]; simp [ZMod.val_one])
  · intro χ hχ
    obtain ⟨_, a, -, ha⟩ := addChar_zmod2_vec_eq
      (χ.compAddMonoidHom (headTailAddEquiv 4).symm.toAddMonoidHom)
    rw [h0_val χ hχ ha]
    rcases ((isBentVecBool_def (k := 2) quadBent4).mp isBentVecBool_quadBent4).2 a with h | h <;>
      · rw [h]; by_cases ha0 : a = 0 <;> simp only [ha0, ↓reduceIte] <;> norm_num

/-- `SimpleGraph.addCayley example42Set` exhibits proper fractional revival between `u` and
`u + Fin.cons 1 0` at `t = π / 4` with amplitudes `(-i √2 / 2, -√2 / 2)`. -/
theorem example42_hasProperFractionalRevivalAt (u : Fin 5 → ZMod 2) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley example42Set)
      (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) (-((Real.sqrt 2 / 2 : ℝ) : ℂ))
      u (u + Fin.cons 1 0) (Real.pi / 4) := by
  have hfr := cor45_bent_hasProperFractionalRevivalAt (k := 2) le_rfl isBentVecBool_quadBent4
    (by simp) u
  have hcos4 : Complex.cos (Real.pi / 2 ^ 2) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / 2 ^ 2 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin4 : Complex.sin (Real.pi / 2 ^ 2) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / 2 ^ 2 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_four]
  rw [hcos4, hsin4, show Real.pi / 2 ^ 2 = Real.pi / 4 by norm_num] at hfr
  let e : SimpleGraph.addCayley example42Set ≃g SimpleGraph.addCayley (cor45Set quadBent4) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {a b} ↦ by
        simp [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet, cor45Set_quadBent4] }
  rw [← hasProperFractionalRevivalAt_iso_iff e]; simpa [e, neg_mul] using hfr

/-- Existence of positive-time proper fractional revival on
`SimpleGraph.addCayley example42Set`. -/
theorem example42_hasProperFractionalRevival (u : Fin 5 → ZMod 2) :
    HasProperFractionalRevival (SimpleGraph.addCayley example42Set) u (u + Fin.cons 1 0) :=
  (hasProperFractionalRevival_def _ _ _).mpr
    ⟨Real.pi / 4, div_pos Real.pi_pos zero_lt_four, _, _,
      example42_hasProperFractionalRevivalAt u⟩

/-- Refutation of `(cos(π / 4), i sin(π / 4))` fractional revival on
`SimpleGraph.addCayley example42Set` at `t = π / 4`. -/
theorem not_hasFractionalRevivalAt_example42_cos_sin (u v : Fin 5 → ZMod 2) :
    ¬ (SimpleGraph.addCayley example42Set).HasFractionalRevivalAt
      (Complex.cos (Real.pi / 4)) (Complex.I * Complex.sin (Real.pi / 4)) u v (Real.pi / 4) := by
  intro hfr
  obtain ⟨-, -, -, hdiag_cos, -⟩ :=
    ((SimpleGraph.addCayley example42Set).hasFractionalRevivalAt_iff_entries
      (Complex.cos (Real.pi / 4)) (Complex.I * Complex.sin (Real.pi / 4)) u v (Real.pi / 4)).mp
      hfr
  obtain ⟨-, -, -, -, hdiag_true, -⟩ :=
    (hasProperFractionalRevivalAt_iff_entries _ _ _ _ _ _).mp
      (example42_hasProperFractionalRevivalAt u)
  have hcos : Complex.cos (Real.pi / 4) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]
  have heq := congrArg Complex.re (hdiag_true.symm.trans (hdiag_cos.trans hcos))
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_self, neg_zero] at heq
  linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]

end Example42

/-! ### 4. Corollary 4.5 Erratum Counterexamples -/

section Corollary45Errata

/-- Complementary four-variable quadratic bent Boolean function `x₀ x₁ + x₂ x₃ + 1` (`f 0 = 1`).
-/
def quadBent4One (x : Fin 4 → ZMod 2) : ZMod 2 := x 0 * x 1 + x 2 * x 3 + 1

/-- Definitional expansion of `quadBent4One`. -/
theorem quadBent4One_def :
    quadBent4One = fun x : Fin 4 → ZMod 2 ↦ x 0 * x 1 + x 2 * x 3 + 1 := by rfl

/-- Evaluation lemma for `quadBent4One`. -/
@[simp, grind =]
theorem quadBent4One_apply (x : Fin 4 → ZMod 2) :
    quadBent4One x = x 0 * x 1 + x 2 * x 3 + 1 := by rfl

/-- Counterexample refuting proper fractional revival (`α ≠ 0`) on `cor45Set f` when `f 0 = 1`:
`quadBent4One` is bent (`k = 2`) with connected Cayley graph `addCayley (cor45Set quadBent4One)`
and exhibits perfect state transfer (`α = 0`) at `t = π / 4`. -/
theorem counterexample_cor45_bent_one_at_zero :
    IsBentVecBool (k := 2) quadBent4One ∧
      quadBent4One 0 = 1 ∧
      (SimpleGraph.addCayley (cor45Set quadBent4One)).Connected ∧
      (SimpleGraph.addCayley (cor45Set quadBent4One)).HasPerfectStateTransferAt
        0 (Fin.cons 1 0) (Real.pi / 4) ∧
      ∀ α β : ℂ, ¬ HasProperFractionalRevivalAt
        (SimpleGraph.addCayley (cor45Set quadBent4One)) α β 0 (Fin.cons 1 0) (Real.pi / 4) := by
  have hbent : IsBentVecBool (k := 2) quadBent4One :=
    (show quadBent4One = fun x ↦ 1 + quadBent4 x from funext fun x ↦ by simp; ring) ▸
      isBentVecBool_quadBent4.one_add
  have hf0 : quadBent4One 0 = 1 := by simp
  let Γ := SimpleGraph.addCayley (cor45Set quadBent4One)
  have hConn : Γ.Connected := by
    refine connected_addCayley_of_reach_basis ((mem_cor45Set_iff _ _).mpr (Or.inr (Or.inr rfl)))
      fun i ↦ ?_
    have hmem : (Fin.cons 0 (Pi.single i (1 : ZMod 2)) : Fin 5 → ZMod 2) ∈
        cor45Set quadBent4One := (mem_cor45Set_iff _ _).mpr <| Or.inl ⟨rfl, by
      rw [Fin.tail_cons]; fin_cases i <;> decide⟩
    simpa only [zero_add] using (adj_addCayley_of_mem_zmod2 0 (Fin.cons 0 (Pi.single i 1)) hmem
      fun h ↦ by have hs := congrFun h i.succ; simp at hs).reachable
  obtain ⟨hfr, hpst⟩ := cor45_bent_hasPerfectStateTransferAt_of_apply_zero_eq_one
    (k := 2) le_rfl hbent hf0 0
  rw [zero_add, show Real.pi / 2 ^ 2 = Real.pi / 4 by norm_num] at hfr hpst
  refine ⟨hbent, hf0, hConn, hpst, fun α β hprop ↦ ?_⟩
  obtain ⟨-, hα, -, -, hwalk, -⟩ := (hasProperFractionalRevivalAt_iff_entries _ _ _ _ _ _).mp hprop
  obtain ⟨-, -, -, hdiag0, -⟩ :=
    (Γ.hasFractionalRevivalAt_iff_entries 0 _ 0 (Fin.cons 1 0) (Real.pi / 4)).mp hfr
  exact hα (hwalk.symm.trans hdiag0)

/-- Four-variable semi-bent Boolean function `x₀ x₁ + x₂` (`f 0 = 0`). -/
def connectedSemiBent4 (x : Fin 4 → ZMod 2) : ZMod 2 := x 0 * x 1 + x 2

/-- Definitional expansion of `connectedSemiBent4`. -/
theorem connectedSemiBent4_def :
    connectedSemiBent4 = fun x : Fin 4 → ZMod 2 ↦ x 0 * x 1 + x 2 := by rfl

/-- Evaluation lemma for `connectedSemiBent4`. -/
@[simp, grind =]
theorem connectedSemiBent4_apply (x : Fin 4 → ZMod 2) :
    connectedSemiBent4 x = x 0 * x 1 + x 2 := by rfl

private lemma vecWalshTransform_connectedSemiBent4 (a : Fin 4 → ZMod 2) :
    vecWalshTransform connectedSemiBent4 a =
      if a 2 = 1 ∧ a 3 = 0 then 8 * (-1 : ℤ) ^ (a 0 * a 1).val else 0 := by
  rw [vecWalshTransform_apply, ← pairProdEquivFin4.sum_comp, Fintype.sum_prod_type]
  have hterm (p q : ZMod 2 × ZMod 2) :
      (-1 : ℤ) ^ (connectedSemiBent4 (pairProdEquivFin4 (p, q)) +
          dotProduct a (pairProdEquivFin4 (p, q))).val =
        (-1 : ℤ) ^ (p.1 * p.2 + (a 0 * p.1 + a 1 * p.2)).val *
        ((-1 : ℤ) ^ (q.1 + a 2 * q.1).val * (-1 : ℤ) ^ (a 3 * q.2).val) := by
    rw [show connectedSemiBent4 (pairProdEquivFin4 (p, q)) +
          dotProduct a (pairProdEquivFin4 (p, q)) =
        (p.1 * p.2 + (a 0 * p.1 + a 1 * p.2)) + ((q.1 + a 2 * q.1) + a 3 * q.2) by
        simp [pairProdEquivFin4, connectedSemiBent4_apply, dotProduct, Fin.sum_univ_four]; ring,
      neg_one_pow_zmod2_add_int (p.1 * p.2 + (a 0 * p.1 + a 1 * p.2)),
      neg_one_pow_zmod2_add_int (q.1 + a 2 * q.1)]
  have sum_one_add (x : ZMod 2) :
      (∑ y : ZMod 2, (-1 : ℤ) ^ (y + x * y).val) = if x = 1 then 2 else 0 := by revert x; decide
  have sum_lin (x : ZMod 2) :
      (∑ y : ZMod 2, (-1 : ℤ) ^ (x * y).val) = if x = 0 then 2 else 0 := by revert x; decide
  have hqsum (p : ZMod 2 × ZMod 2) :
      ∑ q : ZMod 2 × ZMod 2, (-1 : ℤ) ^ (p.1 * p.2 + (a 0 * p.1 + a 1 * p.2)).val *
          ((-1 : ℤ) ^ (q.1 + a 2 * q.1).val * (-1 : ℤ) ^ (a 3 * q.2).val) =
        (-1 : ℤ) ^ (p.1 * p.2 + (a 0 * p.1 + a 1 * p.2)).val *
          ((if a 2 = 1 then 2 else 0) * (if a 3 = 0 then 2 else 0)) := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_one_add, sum_lin]
  simp_rw [hterm, hqsum, ← Finset.sum_mul, sum_zmod2_pair_quad]
  by_cases h2 : a 2 = 1 <;> by_cases h3 : a 3 = 0 <;> simp [h2, h3]; ring

private lemma connectedSemiBent4_quantumWalk_pi_div_eight_apply (z : Fin 4 → ZMod 2)
    (hz : z = ![0, 0, 1, 0] ∨ z = ![0, 0, 0, 1]) :
    (SimpleGraph.addCayley (cor45Set connectedSemiBent4)).quantumWalk (Real.pi / 8)
        0 (Fin.cons 0 z) =
      (if z = ![0, 0, 1, 0] then (1 / 4 : ℂ) else -(1 / 4 : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 8 : ℝ) : ℂ)) := by
  let S₀ := boolSupportFinset (fun y ↦ if y = 0 then 0 else connectedSemiBent4 y)
  have hInt : (SimpleGraph.addCayley (thm36Set S₀)).IsIntegral :=
    isIntegral_addCayley_of_two_nsmul prod_zmod2_vec_two_nsmul _
  let t : ℝ := Real.pi / 8
  have hzero_sub : cor45Set_iso_thm36Set connectedSemiBent4 0 -
      cor45Set_iso_thm36Set connectedSemiBent4 (Fin.cons 0 z) = (0, z) := by
    rw [cor45Set_iso_thm36Set_apply, cor45Set_iso_thm36Set_apply]; ext <;> simp [Fin.tail]
  have heqv (p : ZMod 2 × (Fin 4 → ZMod 2)) : prodVecAddCharEquiv 4 p = prodVecAddChar p := rfl
  rw [← (cor45Set_iso_thm36Set connectedSemiBent4).quantumWalk_apply t 0 (Fin.cons 0 z),
    SimpleGraph.addCayley_quantumWalk_apply, hzero_sub,
    ← (prodVecAddCharEquiv 4).sum_comp, Fintype.sum_prod_type]
  simp_rw [heqv]
  have hsum_char : (∑ a : Fin 4 → ZMod 2, prodVecAddChar (0, a) (0, z)) = 0 := by
    have hz_ne : z ≠ 0 := by rcases hz with rfl | rfl <;> decide
    have h0c : (∑ a : Fin 4 → ZMod 2, ((-1 : ℤ) ^ (dotProduct a z).val : ℂ)) = 0 := by
      exact_mod_cast (by simpa [hz_ne] using sum_neg_one_pow_dotProduct z)
    simpa [prodVecAddChar_apply] using h0c
  have hb0 (a : Fin 4 → ZMod 2) :
      Complex.exp (Complex.I * (t : ℂ) *
        (SimpleGraph.addCayleyAdjEig (thm36Set S₀) (prodVecAddChar (0, a)) : ℂ)) =
        ((if a 2 = 1 ∧ a 3 = 0 then (-1 : ℤ) else 1 : ℤ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ)) := by
    have heig := intCayleyEig_thm36Set_support_of_charSet0 connectedSemiBent4
      (χ := prodVecAddChar (0, a)) (by simp [mem_charSet0_iff, prodVecAddChar_apply]) (a := a)
      fun s ↦ by simp [prodVecAddChar_apply, vecAddChar_apply]
    rw [← coe_intCayleyEig hInt, heig, vecWalshTransform_connectedSemiBent4]
    have hexp (c : ℤ) (hc : ((2 * 8 : ℕ) : ℤ) ∣ c - ((if a = 0 then (2 : ℤ) ^ 4 else 0) +
        (if connectedSemiBent4 0 = 0 then 1 else -1) -
        if a 2 = 1 ∧ a 3 = 0 then 8 * (-1 : ℤ) ^ (a 0 * a 1).val else 0)) :
        Complex.exp (Complex.I * (t : ℂ) * ((((if a = 0 then (2 : ℤ) ^ 4 else 0) +
          (if connectedSemiBent4 0 = 0 then 1 else -1) -
          if a 2 = 1 ∧ a 3 = 0 then 8 * (-1 : ℤ) ^ (a 0 * a 1).val else 0 : ℤ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (t : ℂ) * (c : ℂ)) := by
      rw [show (t : ℂ) = ((Real.pi / ((8 : ℕ) : ℝ) : ℝ) : ℂ) by norm_num [t],
        Complex.ofReal_intCast]
      exact exp_I_mul_pi_div_pow_of_modEq (q := 8) (by decide) hc
    by_cases hcond : a 2 = 1 ∧ a 3 = 0
    · have ha0 : a ≠ 0 := fun h ↦ by simp [h] at hcond
      rw [hexp (1 + (2 : ℤ) ^ 3) (by
          simp only [hcond, and_self, ↓reduceIte, ha0, connectedSemiBent4_apply, Fin.isValue,
            Pi.zero_apply, mul_zero, add_zero]
          rcases zmod2_eq_zero_or_one (a 0 * a 1) with h01 | h01 <;> simp [h01, ZMod.val_one]),
        show (t : ℝ) = Real.pi / 2 ^ 3 by norm_num [t], exp_I_pi_div_two_pow_add_two_pow 3 1]
      simp [hcond]
    · rw [hexp 1 (by simp only [hcond, ↓reduceIte, connectedSemiBent4_apply, Fin.isValue,
        Pi.zero_apply, mul_zero, add_zero]; split_ifs <;> norm_num)]
      simp [hcond]
  have hsum1 : (∑ a : Fin 4 → ZMod 2, Complex.exp (Complex.I * (t : ℂ) *
      (SimpleGraph.addCayleyAdjEig (thm36Set S₀) (prodVecAddChar (1, a)) : ℂ)) *
      prodVecAddChar (1, a) (0, z)) = 0 := by
    have hb1 (a : Fin 4 → ZMod 2) : Complex.exp (Complex.I * (t : ℂ) *
        (SimpleGraph.addCayleyAdjEig (thm36Set S₀) (prodVecAddChar (1, a)) : ℂ)) =
        Complex.exp (-(Complex.I * (t : ℂ))) := by
      rw [addCayleyAdjEig_thm36Set_support_charSet1 connectedSemiBent4
        (by simp [mem_charSet1_iff, prodVecAddChar_apply, ZMod.val_one])]; push_cast; ring_nf
    simp_rw [hb1, ← Finset.mul_sum]
    rw [show (∑ a : Fin 4 → ZMod 2, prodVecAddChar (1, a) (0, z)) = 0 by
      simpa [prodVecAddChar_apply] using hsum_char, mul_zero]
  have hsum0 : (∑ a : Fin 4 → ZMod 2, Complex.exp (Complex.I * (t : ℂ) *
      (SimpleGraph.addCayleyAdjEig (thm36Set S₀) (prodVecAddChar (0, a)) : ℂ)) *
      prodVecAddChar (0, a) (0, z)) =
      (if z = ![0, 0, 1, 0] then (8 : ℂ) else -8) * Complex.exp (Complex.I * (t : ℂ)) := by
    have hz_int : (∑ a : Fin 4 → ZMod 2,
        (if a 2 = 1 ∧ a 3 = 0 then (-1 : ℤ) else 1) * (-1 : ℤ) ^ (dotProduct a z).val) =
        if z = ![0, 0, 1, 0] then 8 else -8 := by rcases hz with rfl | rfl <;> decide
    have hc := congrArg (Int.cast (R := ℂ)) hz_int
    push_cast at hc
    rw [Finset.sum_congr rfl fun a _ ↦ by
        rw [hb0 a, prodVecAddChar_apply, mul_zero, zero_add, mul_right_comm],
      ← Finset.sum_mul]
    simpa [mul_comm (Complex.exp _), apply_ite (Int.cast (R := ℂ))] using
      congrArg (· * Complex.exp (Complex.I * (t : ℂ))) hc
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide),
    hsum0, hsum1, add_zero, show (Fintype.card (ZMod 2 × (Fin 4 → ZMod 2)) : ℂ) = 32 by
      rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num]
  split_ifs <;> ring

/-- Counterexample refuting fractional revival at `t = π / 8` on `cor45Set f` for `4`-variable
semi-bent functions (`k = 2`): `connectedSemiBent4` is semi-bent with `connectedSemiBent4 0 = 0`,
`addCayley (cor45Set connectedSemiBent4)` is connected, yet no vertex pair exhibits fractional
revival at `t = π / 8`. -/
theorem counterexample_cor45_semiBent_time :
    IsSemiBentVecBool (k := 2) connectedSemiBent4 ∧
      connectedSemiBent4 0 = 0 ∧
      (SimpleGraph.addCayley (cor45Set connectedSemiBent4)).Connected ∧
      ∀ (u v : Fin 5 → ZMod 2) (α β : ℂ),
        ¬ (SimpleGraph.addCayley (cor45Set connectedSemiBent4)).HasFractionalRevivalAt
          α β u v (Real.pi / 8) := by
  have hsb : IsSemiBentVecBool (k := 2) connectedSemiBent4 := by
    rw [isSemiBentVecBool_def]; refine ⟨by decide, fun a ↦ ?_⟩
    rw [vecWalshTransform_connectedSemiBent4]; split_ifs
    · rcases zmod2_eq_zero_or_one (a 0 * a 1) with h0 | h1
      · right; left; simp [h0]
      · right; right; simp [h1, ZMod.val_one]
    · left; rfl
  let Γ := SimpleGraph.addCayley (cor45Set connectedSemiBent4)
  have hConn : Γ.Connected := by
    have step2 (i : Fin 4) (v w : Fin 4 → ZMod 2) (hv : connectedSemiBent4 v = 1) (hv0 : v ≠ 0)
        (hw : connectedSemiBent4 w = 1) (hw0 : w ≠ 0) (hvw : v + w = Pi.single i 1) :=
      reach_cons_zero_single_of_add
        ((mem_cor45Set_iff _ _).mpr <| Or.inl ⟨rfl, by rw [Fin.tail_cons]; exact hv⟩) hv0
        ((mem_cor45Set_iff _ _).mpr <| Or.inl ⟨rfl, by rw [Fin.tail_cons]; exact hw⟩) hw0 hvw
    refine connected_addCayley_of_reach_basis ((mem_cor45Set_iff _ _).mpr (Or.inr (Or.inr rfl)))
      fun i ↦ ?_
    fin_cases i
    · exact step2 0 ![0, 0, 1, 0] ![1, 0, 1, 0] (by decide) (by decide) (by decide) (by decide)
        (by ext j; fin_cases j <;> decide)
    · exact step2 1 ![0, 0, 1, 0] ![0, 1, 1, 0] (by decide) (by decide) (by decide) (by decide)
        (by ext j; fin_cases j <;> decide)
    · dsimp; rw [show Pi.single (2 : Fin 4) (1 : ZMod 2) = ![0, 0, 1, 0] by
        ext j; fin_cases j <;> decide]
      simpa only [zero_add] using (adj_addCayley_of_mem_zmod2 0 (Fin.cons 0 ![0, 0, 1, 0])
        ((mem_cor45Set_iff _ _).mpr <| Or.inl ⟨rfl, by rw [Fin.tail_cons]; decide⟩)
        (by decide)).reachable
    · exact step2 3 ![0, 0, 1, 0] ![0, 0, 1, 1] (by decide) (by decide) (by decide) (by decide)
        (by ext j; fin_cases j <;> decide)
  refine ⟨hsb, by simp, hConn, fun u v α β hfr ↦ ?_⟩
  let δ₁ : Fin 5 → ZMod 2 := Fin.cons 0 ![0, 0, 1, 0]
  let δ₂ : Fin 5 → ZMod 2 := Fin.cons 0 ![0, 0, 0, 1]
  have hrow (w : Fin 5 → ZMod 2) (hwu : w ≠ u) (hwv : w ≠ v) :
      Γ.quantumWalk (Real.pi / 8) u w = 0 := by
    have hmul := congrFun ((Γ.hasFractionalRevivalAt_def α β u v (Real.pi / 8)).mp hfr).2.2.2 w
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Γ.quantumWalk_apply_comm] at hmul
    simpa [hwu, hwv] using hmul
  have hw1 := connectedSemiBent4_quantumWalk_pi_div_eight_apply ![0, 0, 1, 0] (Or.inl rfl)
  simp only [↓reduceIte] at hw1
  rw [← SimpleGraph.addCayley_quantumWalk_add _ (Real.pi / 8) 0 δ₁ u, zero_add, add_comm δ₁ u]
    at hw1
  have hw2 := connectedSemiBent4_quantumWalk_pi_div_eight_apply ![0, 0, 0, 1] (Or.inr rfl)
  simp only [(by decide : (![0, 0, 0, 1] : Fin 4 → ZMod 2) ≠ ![0, 0, 1, 0]), ↓reduceIte] at hw2
  rw [← SimpleGraph.addCayley_quantumWalk_add _ (Real.pi / 8) 0 δ₂ u, zero_add, add_comm δ₂ u]
    at hw2
  have hne (x y : Fin 5 → ZMod 2) (hxy : x ≠ y) : u + x ≠ u + y := fun h ↦ hxy (add_left_cancel h)
  by_cases h1v : u + δ₁ = v
  · exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
      (hw2 ▸ hrow (u + δ₂) (by simpa using hne δ₂ 0 (by decide))
        (h1v ▸ (hne δ₁ δ₂ (by decide)).symm))
  · exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
      (hw1 ▸ hrow (u + δ₁) (by simpa using hne δ₁ 0 (by decide)) h1v)

end Corollary45Errata

end Papers.arxiv_2208_05107
