module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizheng Li, Dingguo Wang, "Cohomology and
   Deformation theory of Modified Rota-Baxter Leibniz algebras", arXiv:2211.09991v1,
   https://arxiv.org/abs/2211.09991v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09991.CochainComplex
public import Papers.arxiv_2211_09991.Examples

/-!
# Section 3.2: Cohomology of Modified Rota–Baxter Leibniz Algebras

This module formalizes Section 3.2 of Li–Wang (`arXiv:2211.09991`):
1. The chain map `Φ^n : C^n_Leib(L, V) →ₗ[R] C^n_MO(L, V)` between the Loday–Pirashvili cochain
   complex and the operator cochain complex, together with explicit low-degree formulas
   (`n = 0, 1, 2`) and the all-degree proof of `∂^n ∘ Φ^n = Φ^{n+1} ∘ δ^n` (Proposition 3.2).
2. The mapping-cone cochain complex `(C^•_MLeib(L, V), d^•)` (Definition 3.3), `d^{n+1} ∘ d^n = 0`,
   and the cohomology groups `H^•_MLeib(L, V)` with explicit low-degree `H^0`, `H^1`, `H^2` cocycle
   and coboundary characterizations.
3. The short exact sequence of cochain complexes `0 → C^•_MO → C^{•+1}_MLeib → C^{•+1}_Leib → 0`
   (Equation (3)) and the induced long exact sequence in cohomology.
4. A concrete counterexample on `CyclicLeibniz ℚ` showing why the Section 3.2 even-`r` formula
   requires the corrected sign `(-λ)^{r/2}` without outer `K_V` composition (see
   `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2211_09991

universe u v w

/-! ### Chain map `Φ^n : C^n_Leib(L, V) →ₗ[R] C^n_MO(L, V)` (Proposition 3.2) -/

section ChainMapPhi

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Argument tuple obtained from `x : Fin n → L` by applying `K` at indices outside `S` and
keeping `x i` at indices `i ∈ S`. -/
def phiArg (K : L →ₗ[R] L) {n : ℕ} (x : Fin n → L) (S : Finset (Fin n)) : Fin n → L :=
  fun i ↦ if i ∈ S then x i else K (x i)

@[simp] theorem phiArg_apply_mem (K : L →ₗ[R] L) {n : ℕ} (x : Fin n → L)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    phiArg K x S i = x i := by
  simp only [phiArg, hi, ↓reduceIte]

@[simp] theorem phiArg_apply_not_mem (K : L →ₗ[R] L) {n : ℕ} (x : Fin n → L)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    phiArg K x S i = K (x i) := by
  simp only [phiArg, hi, ↓reduceIte]

private theorem phiArg_update (K : L →ₗ[R] L) {n : ℕ} (x : Fin n → L)
    (S : Finset (Fin n)) (r : Fin n) (v : L) :
    phiArg K (Function.update x r v) S =
      Function.update (phiArg K x S) r (if r ∈ S then v else K v) := by
  funext i
  simp only [phiArg, Function.update_apply]
  by_cases hir : i = r
  · subst hir
    split_ifs <;> rfl
  · simp [hir]

/-- Summand indexed by `S : Finset (Fin n)` in `Φ^n(f)(x)`. -/
def phiTerm {wt : R} {K : L →ₗ[R] L} (rep : ModifiedRotaBaxterRep R V wt K)
    {n : ℕ} (f : LeibnizCochain R L V n) (x : Fin n → L) (S : Finset (Fin n)) : V :=
  if Even S.card then
    (-wt) ^ (S.card / 2) • f (phiArg K x S)
  else
    -((-wt) ^ (S.card / 2) • rep.opV (f (phiArg K x S)))

/-- The chain map `Φ^n : C^n_Leib(L, V) →ₗ[R] C^n_MO(L, V)` of Section 3.2. -/
def phiMap {wt : R} {K : L →ₗ[R] L} (_hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    LeibnizCochain R L V n →ₗ[R] OpCochain R L V n where
  toFun f :=
    { toFun := fun x ↦ ∑ S : Finset (Fin n), phiTerm rep f x S
      map_update_add' := fun x r a b ↦ by
        obtain rfl : (‹DecidableEq (Fin n)› : DecidableEq (Fin n)) = instDecidableEqFin _ :=
          Subsingleton.elim _ _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [phiTerm, phiArg_update]
        by_cases hr : r ∈ S
        · simp only [hr, ↓reduceIte, f.map_update_add]
          split_ifs <;> simp only [map_add, smul_add, neg_add]
        · simp only [hr, ↓reduceIte, map_add, f.map_update_add]
          split_ifs <;> simp only [smul_add, neg_add]
      map_update_smul' := fun x r c a ↦ by
        obtain rfl : (‹DecidableEq (Fin n)› : DecidableEq (Fin n)) = instDecidableEqFin _ :=
          Subsingleton.elim _ _
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [phiTerm, phiArg_update, RingHom.id_apply]
        by_cases hr : r ∈ S
        · simp only [hr, ↓reduceIte, f.map_update_smul, RingHom.id_apply]
          split_ifs <;> simp only [map_smul, smul_comm c, smul_neg]
        · simp only [hr, ↓reduceIte, map_smul, f.map_update_smul, RingHom.id_apply]
          split_ifs <;> simp only [smul_comm c, smul_neg] }
  map_add' f g := by
    ext x
    simp only [MultilinearMap.coe_mk, add_apply, phiTerm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs
    · simp only [smul_add]
    · simp only [map_add, smul_add, neg_add]
  map_smul' c f := by
    ext x
    simp only [MultilinearMap.coe_mk, smul_apply, RingHom.id_apply, phiTerm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> simp only [map_smul, smul_comm c, smul_neg]

/-- Pointwise evaluation formula for `phiMap`. -/
theorem phiMap_apply {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) (f : LeibnizCochain R L V n)
    (x : Fin n → L) :
    phiMap hK rep n f x = ∑ S : Finset (Fin n), phiTerm rep f x S :=
  rfl

/-- In degree `0`, `Φ^0` is the identity map. -/
@[simp] theorem phiMap_zero {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (f : LeibnizCochain R L V 0) :
    phiMap hK rep 0 f = f := by
  ext x
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  rw [phiMap_apply, huniv, Finset.sum_singleton]
  dsimp only [phiTerm]
  split_ifs with h
  · simp only [Finset.card_empty, Nat.zero_div, pow_zero, one_smul]
    exact congrArg f (Subsingleton.elim _ _)
  · exact absurd Even.zero h

/-- Explicit degree-`1` formula `Φ^1(f)(x) = f(K x) - K_V(f(x))`. -/
theorem phiMap_one_apply {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (f : LeibnizCochain R L V 1) (x : L) :
    phiMap hK rep 1 f ![x] = f ![K x] - rep.opV (f ![x]) := by
  rw [phiMap_apply]
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  have harg0 : phiArg K ![x] ∅ = ![K x] := by
    ext i; fin_cases i; rfl
  have harg1 : phiArg K ![x] {0} = ![x] := by
    ext i; fin_cases i; rfl
  have hdiv1 : (1 : ℕ) / 2 = 0 := Nat.div_eq_of_lt (by omega)
  simp only [phiTerm, Finset.card_empty, Even.zero, ↓reduceIte, pow_zero, one_smul,
    harg0, Finset.card_singleton, Nat.not_even_one, hdiv1, harg1, ← sub_eq_add_neg]

/-- Degree-`1` formula under `cochain1Equiv`. -/
theorem cochain1Equiv_phiMap_one {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (f : LeibnizCochain R L V 1) (x : L) :
    cochain1Equiv R L V (phiMap hK rep 1 f) x =
      cochain1Equiv R L V f (K x) - rep.opV (cochain1Equiv R L V f x) := by
  simp only [cochain1Equiv_apply]
  have hx : (fun _ : Fin 1 ↦ x) = ![x] := by ext i; fin_cases i; rfl
  have hKx : (fun _ : Fin 1 ↦ K x) = ![K x] := by ext i; fin_cases i; rfl
  rw [hx, hKx, phiMap_one_apply]

/-- Explicit degree-`2` formula
`Φ^2(f)(x, y) = f(K x, K y) - K_V(f(x, K y)) - K_V(f(K x, y)) - λ f(x, y)`. -/
theorem phiMap_two_apply {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (f : LeibnizCochain R L V 2) (x y : L) :
    phiMap hK rep 2 f ![x, y] =
      f ![K x, K y] - rep.opV (f ![x, K y]) - rep.opV (f ![K x, y]) - wt • f ![x, y] := by
  rw [phiMap_apply]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  have h00 : phiArg K ![x, y] ∅ = ![K x, K y] := by ext i; fin_cases i <;> rfl
  have h10 : phiArg K ![x, y] {0} = ![x, K y] := by ext i; fin_cases i <;> rfl
  have h01 : phiArg K ![x, y] {1} = ![K x, y] := by ext i; fin_cases i <;> rfl
  have h11 : phiArg K ![x, y] {0, 1} = ![x, y] := by ext i; fin_cases i <;> rfl
  have hc11 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  have he2 : Even (2 : ℕ) := ⟨1, rfl⟩
  have hdiv1 : (1 : ℕ) / 2 = 0 := Nat.div_eq_of_lt (by omega)
  have hdiv2 : (2 : ℕ) / 2 = 1 := Nat.div_self (by omega)
  simp only [phiTerm, Finset.card_empty, Even.zero, ↓reduceIte, pow_zero, one_smul,
    h00, Finset.card_singleton, Nat.not_even_one, hdiv1, h10, h01, hc11, he2, hdiv2,
    pow_one, neg_smul, h11]
  abel

/-- Degree-`2` formula under `cochain2Equiv`. -/
theorem cochain2Equiv_phiMap_two {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (f : LeibnizCochain R L V 2) (x y : L) :
    cochain2Equiv R L V (phiMap hK rep 2 f) x y =
      cochain2Equiv R L V f (K x) (K y) - rep.opV (cochain2Equiv R L V f x (K y)) -
        rep.opV (cochain2Equiv R L V f (K x) y) - wt • cochain2Equiv R L V f x y :=
  phiMap_two_apply hK rep f x y

/-! ### Proof of Proposition 3.2: `∂^n ∘ Φ^n = Φ^{n+1} ∘ δ^n` -/

private def embedSubset {n : ℕ} (q : Fin (n + 1)) (T : Finset (Fin n)) :
    Finset (Fin (n + 1)) :=
  T.map ⟨q.succAbove, Fin.succAbove_right_injective⟩

private theorem mem_embedSubset_iff {n : ℕ} (q : Fin (n + 1)) (T : Finset (Fin n))
    (m : Fin (n + 1)) :
    m ∈ embedSubset q T ↔ ∃ r ∈ T, q.succAbove r = m := by
  simp [embedSubset]

private theorem not_mem_embedSubset {n : ℕ} (q : Fin (n + 1)) (T : Finset (Fin n)) :
    q ∉ embedSubset q T := by
  rw [mem_embedSubset_iff]
  rintro ⟨r, _, h⟩
  exact Fin.succAbove_ne q r h

private theorem card_embedSubset {n : ℕ} (q : Fin (n + 1)) (T : Finset (Fin n)) :
    (embedSubset q T).card = T.card :=
  Finset.card_map _

private theorem card_insert_embedSubset {n : ℕ} (q : Fin (n + 1)) (T : Finset (Fin n)) :
    (insert q (embedSubset q T)).card = T.card + 1 := by
  rw [Finset.card_insert_of_notMem (not_mem_embedSubset q T), card_embedSubset]

private theorem sum_subsets_split_at {M : Type*} [AddCommMonoid M] {n : ℕ}
    (q : Fin (n + 1)) (g : Finset (Fin (n + 1)) → M) :
    (∑ S : Finset (Fin (n + 1)), g S) =
      (∑ T : Finset (Fin n), g (embedSubset q T)) +
        ∑ T : Finset (Fin n), g (insert q (embedSubset q T)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (n + 1)) ↦ q ∉ S)]
  congr 1
  · refine (Finset.sum_bij
      (s := (Finset.univ : Finset (Finset (Fin n))))
      (t := Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ q ∉ S))
      (i := fun T _ ↦ embedSubset q T)
      (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_mem_embedSubset q T⟩)
      (fun T₁ _ T₂ _ h ↦ (Finset.map_injective ⟨q.succAbove, Fin.succAbove_right_injective⟩) h)
      (fun S hS ↦ ?_)
      (fun _ _ ↦ rfl)).symm
    have hqS : q ∉ S := (Finset.mem_filter.mp hS).2
    refine ⟨S.preimage q.succAbove (Fin.succAbove_right_injective.injOn), Finset.mem_univ _, ?_⟩
    ext m
    simp only [mem_embedSubset_iff, Finset.mem_preimage]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hm
      have hmq : m ≠ q := fun h ↦ hqS (h ▸ hm)
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hmq
      exact ⟨r, hm, rfl⟩
  · refine (Finset.sum_bij
      (s := (Finset.univ : Finset (Finset (Fin n))))
      (t := Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ ¬q ∉ S))
      (i := fun T _ ↦ insert q (embedSubset q T))
      (fun T _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_not.mpr (Finset.mem_insert_self q _)⟩)
      (fun T₁ _ T₂ _ h ↦ ?_)
      (fun S hS ↦ ?_)
      (fun _ _ ↦ rfl)).symm
    · have h1 := congrArg (fun U : Finset (Fin (n + 1)) ↦ U.erase q) h
      simp only [Finset.erase_insert (not_mem_embedSubset q T₁),
        Finset.erase_insert (not_mem_embedSubset q T₂)] at h1
      exact (Finset.map_injective ⟨q.succAbove, Fin.succAbove_right_injective⟩) h1
    · have hqS : q ∈ S := Classical.not_not.mp (Finset.mem_filter.mp hS).2
      refine ⟨(S.erase q).preimage q.succAbove (Fin.succAbove_right_injective.injOn),
        Finset.mem_univ _, ?_⟩
      ext m
      simp only [Finset.mem_insert, mem_embedSubset_iff, Finset.mem_preimage, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨r, ⟨_, hr⟩, rfl⟩)
        · exact hqS
        · exact hr
      · intro hm
        by_cases hmq : m = q
        · exact Or.inl hmq
        · right
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hmq
          exact ⟨r, ⟨hmq, hm⟩, rfl⟩

private theorem removeNth_phiArg_embed {n : ℕ} (K : L →ₗ[R] L)
    (x : Fin (n + 1) → L) (q : Fin (n + 1)) (T : Finset (Fin n)) :
    q.removeNth (phiArg K x (embedSubset q T)) = phiArg K (q.removeNth x) T := by
  funext r
  simp only [Fin.removeNth_apply, phiArg]
  by_cases hr : r ∈ T
  · have hm : q.succAbove r ∈ embedSubset q T :=
      (mem_embedSubset_iff q T _).mpr ⟨r, hr, rfl⟩
    simp [hr, hm]
  · have hm : q.succAbove r ∉ embedSubset q T := by
      rw [mem_embedSubset_iff]
      rintro ⟨r', hr', heq⟩
      exact hr ((Fin.succAbove_right_injective heq) ▸ hr')
    simp [hr, hm]

private theorem removeNth_phiArg_insert {n : ℕ} (K : L →ₗ[R] L)
    (x : Fin (n + 1) → L) (q : Fin (n + 1)) (T : Finset (Fin n)) :
    q.removeNth (phiArg K x (insert q (embedSubset q T))) = phiArg K (q.removeNth x) T := by
  funext r
  simp only [Fin.removeNth_apply, phiArg, Finset.mem_insert,
    or_iff_right (Fin.succAbove_ne q r)]
  by_cases hr : r ∈ T
  · have hm : q.succAbove r ∈ embedSubset q T :=
      (mem_embedSubset_iff q T _).mpr ⟨r, hr, rfl⟩
    simp [hr, hm]
  · have hm : q.succAbove r ∉ embedSubset q T := by
      rw [mem_embedSubset_iff]
      rintro ⟨r', hr', heq⟩
      exact hr ((Fin.succAbove_right_injective heq) ▸ hr')
    simp [hr, hm]

private theorem lact_phiTerm_pair {wt : R} {K : L →ₗ[R] L}
    (rep : ModifiedRotaBaxterRep R V wt K) {n : ℕ} (f : LeibnizCochain R L V n)
    (x : Fin (n + 1) → L) (i : Fin n) (T : Finset (Fin n)) :
    (rep.lact (K (x i.castSucc)) (phiTerm rep f (i.castSucc.removeNth x) T) -
        rep.opV (rep.lact (x i.castSucc) (phiTerm rep f (i.castSucc.removeNth x) T))) =
      phiTerm rep (lactSlotMultilinear rep.toLeibnizBimodule f i) x
        (embedSubset i.castSucc T) +
      phiTerm rep (lactSlotMultilinear rep.toLeibnizBimodule f i) x
        (insert i.castSucc (embedSubset i.castSucc T)) := by
  let q := i.castSucc
  have harg0 : phiArg K x (embedSubset q T) q = K (x q) :=
    phiArg_apply_not_mem K x (not_mem_embedSubset q T)
  have harg1 : phiArg K x (insert q (embedSubset q T)) q = x q :=
    phiArg_apply_mem K x (Finset.mem_insert_self q _)
  have hrem0 : q.removeNth (phiArg K x (embedSubset q T)) = phiArg K (q.removeNth x) T :=
    removeNth_phiArg_embed K x q T
  have hrem1 : q.removeNth (phiArg K x (insert q (embedSubset q T))) = phiArg K (q.removeNth x) T :=
    removeNth_phiArg_insert K x q T
  dsimp only [phiTerm, lactSlotMultilinear_apply]
  rw [card_embedSubset, card_insert_embedSubset, harg0, harg1, hrem0, hrem1]
  by_cases he : Even T.card
  · have hodd : ¬Even (T.card + 1) := by
      rw [Nat.even_add_one]; exact not_not.mpr he
    have hdiv : (T.card + 1) / 2 = T.card / 2 := by
      obtain ⟨k, hk⟩ := he; omega
    simp only [he, hodd, hdiv, ↓reduceIte, map_smul]
    abel
  · have he1 : Even (T.card + 1) := by
      rw [Nat.even_add_one]; exact he
    have hdiv : (T.card + 1) / 2 = T.card / 2 + 1 := by
      rw [Nat.not_even_iff_odd] at he
      obtain ⟨k, hk⟩ := he; omega
    simp only [he, he1, hdiv, ↓reduceIte, map_neg, map_smul]
    have hop := rep.lact_op (x q) (f (phiArg K (q.removeNth x) T))
    have hpow : (-wt) ^ (T.card / 2 + 1) = (-wt) ^ (T.card / 2) * (-wt) := pow_succ _ _
    rw [hop, hpow, mul_smul, neg_smul]
    simp only [map_add, smul_add, smul_neg]
    abel

private theorem ract_phiTerm_pair {wt : R} {K : L →ₗ[R] L}
    (rep : ModifiedRotaBaxterRep R V wt K) {n : ℕ} (f : LeibnizCochain R L V n)
    (x : Fin (n + 1) → L) (T : Finset (Fin n)) :
    (rep.ract (phiTerm rep f ((Fin.last n).removeNth x) T) (K (x (Fin.last n))) -
        rep.opV (rep.ract (phiTerm rep f ((Fin.last n).removeNth x) T) (x (Fin.last n)))) =
      phiTerm rep (ractSlotMultilinear rep.toLeibnizBimodule f) x
        (embedSubset (Fin.last n) T) +
      phiTerm rep (ractSlotMultilinear rep.toLeibnizBimodule f) x
        (insert (Fin.last n) (embedSubset (Fin.last n) T)) := by
  let q := Fin.last n
  have harg0 : phiArg K x (embedSubset q T) q = K (x q) :=
    phiArg_apply_not_mem K x (not_mem_embedSubset q T)
  have harg1 : phiArg K x (insert q (embedSubset q T)) q = x q :=
    phiArg_apply_mem K x (Finset.mem_insert_self q _)
  have hrem0 : q.removeNth (phiArg K x (embedSubset q T)) = phiArg K (q.removeNth x) T :=
    removeNth_phiArg_embed K x q T
  have hrem1 : q.removeNth (phiArg K x (insert q (embedSubset q T))) = phiArg K (q.removeNth x) T :=
    removeNth_phiArg_insert K x q T
  dsimp only [phiTerm, ractSlotMultilinear_apply]
  rw [card_embedSubset, card_insert_embedSubset, harg0, harg1, hrem0, hrem1]
  by_cases he : Even T.card
  · have hodd : ¬Even (T.card + 1) := by
      rw [Nat.even_add_one]; exact not_not.mpr he
    have hdiv : (T.card + 1) / 2 = T.card / 2 := by
      obtain ⟨k, hk⟩ := he; omega
    simp only [he, hodd, hdiv, ↓reduceIte, map_smul, LinearMap.smul_apply]
    abel
  · have he1 : Even (T.card + 1) := by
      rw [Nat.even_add_one]; exact he
    have hdiv : (T.card + 1) / 2 = T.card / 2 + 1 := by
      rw [Nat.not_even_iff_odd] at he
      obtain ⟨k, hk⟩ := he; omega
    simp only [he, he1, hdiv, ↓reduceIte, map_neg, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply]
    have hop := rep.ract_op (x q) (f (phiArg K (q.removeNth x) T))
    have hpow : (-wt) ^ (T.card / 2 + 1) = (-wt) ^ (T.card / 2) * (-wt) := pow_succ _ _
    rw [hop, hpow, mul_smul, neg_smul]
    simp only [map_add, smul_add, smul_neg]
    abel

private lemma succAbove_pred_eq_of_lt {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    i.succAbove (j.pred (Fin.ne_zero_of_lt hij)) = j := by
  apply Fin.ext
  have hle : (i : ℕ) ≤ (j.pred (Fin.ne_zero_of_lt hij) : ℕ) := by
    simp only [Fin.val_pred]; omega
  rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr hle)]
  simp

private lemma ite_succAbove_mem_embedSubset {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin n))
    (m : Fin n) (x : Fin (n + 1) → L) (K : L →ₗ[R] L) :
    (if i.succAbove m ∈ embedSubset i T then x (i.succAbove m) else K (x (i.succAbove m))) =
      if m ∈ T then x (i.succAbove m) else K (x (i.succAbove m)) := by
  by_cases hmT : m ∈ T
  · have hmE : i.succAbove m ∈ embedSubset i T := (mem_embedSubset_iff i T _).mpr ⟨m, hmT, rfl⟩
    simp only [hmT, hmE, ↓reduceIte]
  · have hmE : i.succAbove m ∉ embedSubset i T := by
      rw [mem_embedSubset_iff]
      rintro ⟨r, hr, heq⟩
      have hrp : r = m := Fin.succAbove_right_injective heq
      subst hrp
      exact hmT hr
    simp only [hmT, hmE, ↓reduceIte]

private theorem bracketContract_phiArg_00 {wt : R} {n : ℕ} (K : L →ₗ[R] L)
    {hK : IsModifiedRotaBaxterOp wt K}
    (x : Fin (n + 1) → L) {i j : Fin (n + 1)} (hij : i < j) (T : Finset (Fin n))
    (hp : j.pred (Fin.ne_zero_of_lt hij) ∉ T) :
    bracketContract (phiArg K x (embedSubset i T)) hij =
      Function.update (phiArg K (twistedBracketContract K hK x hij) T)
        (j.pred (Fin.ne_zero_of_lt hij)) ⁅K (x i), K (x j)⁆ := by
  let p := j.pred (Fin.ne_zero_of_lt hij)
  have hpi : i.succAbove p = j := succAbove_pred_eq_of_lt hij
  have hi_not : i ∉ embedSubset i T := not_mem_embedSubset i T
  have hj_not : j ∉ embedSubset i T := by
    rw [← hpi, mem_embedSubset_iff]
    rintro ⟨r, hr, heq⟩
    have hrp : r = p := Fin.succAbove_right_injective heq
    subst hrp
    exact hp hr
  funext m
  by_cases hm : m = p
  · subst hm
    rw [bracketContract_apply_pred, Function.update_self]
    simp only [phiArg, hi_not, hj_not, ↓reduceIte]
  · rw [bracketContract_apply_of_ne _ hij hm, Function.update_of_ne hm]
    dsimp only [phiArg]
    rw [twistedBracketContract_def, Function.update_of_ne hm, Fin.removeNth_apply]
    exact ite_succAbove_mem_embedSubset i T m x K

private theorem bracketContract_phiArg_11 {wt : R} {n : ℕ} (K : L →ₗ[R] L)
    {hK : IsModifiedRotaBaxterOp wt K}
    (x : Fin (n + 1) → L) {i j : Fin (n + 1)} (hij : i < j) (T : Finset (Fin n))
    (_hp : j.pred (Fin.ne_zero_of_lt hij) ∉ T) :
    bracketContract (phiArg K x (insert i (insert j (embedSubset i T)))) hij =
      Function.update (phiArg K (twistedBracketContract K hK x hij) T)
        (j.pred (Fin.ne_zero_of_lt hij)) ⁅x i, x j⁆ := by
  let p := j.pred (Fin.ne_zero_of_lt hij)
  have hpi : i.succAbove p = j := succAbove_pred_eq_of_lt hij
  funext m
  by_cases hm : m = p
  · subst hm
    have hj_mem : j ∈ insert i (insert j (embedSubset i T)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self j _)
    rw [bracketContract_apply_pred, Function.update_self]
    simp only [phiArg, Finset.mem_insert_self, hj_mem, ↓reduceIte]
  · rw [bracketContract_apply_of_ne _ hij hm, Function.update_of_ne hm]
    dsimp only [phiArg]
    rw [twistedBracketContract_def, Function.update_of_ne hm, Fin.removeNth_apply]
    have hmi : i.succAbove m ≠ i := Fin.succAbove_ne i m
    have hmj : i.succAbove m ≠ j := by
      intro h; apply hm; apply Fin.succAbove_right_injective (p := i); rw [h, hpi]
    simp only [Finset.mem_insert, hmi, hmj, false_or]
    exact ite_succAbove_mem_embedSubset i T m x K

private theorem bracketContract_phiArg_01 {wt : R} {n : ℕ} (K : L →ₗ[R] L)
    {hK : IsModifiedRotaBaxterOp wt K}
    (x : Fin (n + 1) → L) {i j : Fin (n + 1)} (hij : i < j) (T : Finset (Fin n))
    (hp : j.pred (Fin.ne_zero_of_lt hij) ∈ T) :
    bracketContract (phiArg K x (embedSubset i T)) hij =
      Function.update (phiArg K (twistedBracketContract K hK x hij) T)
        (j.pred (Fin.ne_zero_of_lt hij)) ⁅K (x i), x j⁆ := by
  let p := j.pred (Fin.ne_zero_of_lt hij)
  have hpi : i.succAbove p = j := succAbove_pred_eq_of_lt hij
  have hi_not : i ∉ embedSubset i T := not_mem_embedSubset i T
  have hj_mem : j ∈ embedSubset i T := (mem_embedSubset_iff i T _).mpr ⟨p, hp, hpi⟩
  funext m
  by_cases hm : m = p
  · subst hm
    rw [bracketContract_apply_pred, Function.update_self]
    simp only [phiArg, hi_not, hj_mem, ↓reduceIte]
  · rw [bracketContract_apply_of_ne _ hij hm, Function.update_of_ne hm]
    dsimp only [phiArg]
    rw [twistedBracketContract_def, Function.update_of_ne hm, Fin.removeNth_apply]
    exact ite_succAbove_mem_embedSubset i T m x K

private theorem bracketContract_phiArg_10 {wt : R} {n : ℕ} (K : L →ₗ[R] L)
    {hK : IsModifiedRotaBaxterOp wt K}
    (x : Fin (n + 1) → L) {i j : Fin (n + 1)} (hij : i < j) (T : Finset (Fin n))
    (_hp : j.pred (Fin.ne_zero_of_lt hij) ∈ T) :
    bracketContract
        (phiArg K x (insert i (embedSubset i (T.erase (j.pred (Fin.ne_zero_of_lt hij)))))) hij =
      Function.update (phiArg K (twistedBracketContract K hK x hij) T)
        (j.pred (Fin.ne_zero_of_lt hij)) ⁅x i, K (x j)⁆ := by
  let p := j.pred (Fin.ne_zero_of_lt hij)
  have hpi : i.succAbove p = j := succAbove_pred_eq_of_lt hij
  have hj_not : j ∉ insert i (embedSubset i (T.erase p)) := by
    simp only [Finset.mem_insert, ne_of_gt hij, false_or, mem_embedSubset_iff]
    rintro ⟨r, hr, heq⟩
    have hrp : r = p := Fin.succAbove_right_injective (heq.trans hpi.symm)
    subst hrp
    exact (Finset.mem_erase.mp hr).1 rfl
  funext m
  by_cases hm : m = p
  · subst hm
    rw [bracketContract_apply_pred, Function.update_self]
    simp only [phiArg, Finset.mem_insert_self, ↓reduceIte]
    exact congrArg (fun u ↦ ⁅x i, u⁆) (ite_eq_right (fun h ↦ absurd h hj_not))
  · rw [bracketContract_apply_of_ne _ hij hm, Function.update_of_ne hm]
    dsimp only [phiArg]
    rw [twistedBracketContract_def, Function.update_of_ne hm, Fin.removeNth_apply]
    have hmi : i.succAbove m ≠ i := Fin.succAbove_ne i m
    change (if i.succAbove m ∈ insert i (embedSubset i (T.erase p)) then x (i.succAbove m)
      else K (x (i.succAbove m))) = _
    simp only [Finset.mem_insert, hmi, false_or]
    by_cases hmT : m ∈ T
    · have hm_er : m ∈ T.erase p := Finset.mem_erase.mpr ⟨hm, hmT⟩
      have hmE : i.succAbove m ∈ embedSubset i (T.erase p) :=
        (mem_embedSubset_iff i _ _).mpr ⟨m, hm_er, rfl⟩
      simp only [hmT, hmE, ↓reduceIte]
    · have hmE : i.succAbove m ∉ embedSubset i (T.erase p) := by
        rw [mem_embedSubset_iff]
        rintro ⟨r, hr, heq⟩
        have hrp : r = m := Fin.succAbove_right_injective heq
        subst hrp
        exact hmT (Finset.mem_of_mem_erase hr)
      simp only [hmT, hmE, ↓reduceIte]

private theorem bracket_phiTerm_not_mem {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K)
    {n : ℕ} (f : LeibnizCochain R L V n) (x : Fin (n + 1) → L)
    {i j : Fin (n + 1)} (hij : i < j) (T : Finset (Fin n))
    (hp : j.pred (Fin.ne_zero_of_lt hij) ∉ T) :
    phiTerm rep f (twistedBracketContract K hK x hij) T =
      phiTerm rep (bracketContractSlotMultilinear f hij) x (embedSubset i T) +
      phiTerm rep (bracketContractSlotMultilinear f hij) x
        (insert i (insert j (embedSubset i T))) := by
  let p := j.pred (Fin.ne_zero_of_lt hij)
  have hpi : i.succAbove p = j := succAbove_pred_eq_of_lt hij
  have hj_not : j ∉ embedSubset i T := by
    rw [← hpi, mem_embedSubset_iff]
    rintro ⟨r, hr, heq⟩
    have hrp : r = p := Fin.succAbove_right_injective heq
    rw [hrp] at hr
    exact hp hr
  have hi_not : i ∉ insert j (embedSubset i T) := by
    simp [ne_of_lt hij, not_mem_embedSubset i T]
  have hcard0 : (embedSubset i T).card = T.card := card_embedSubset i T
  have hcard1 : (insert i (insert j (embedSubset i T))).card = T.card + 2 := by
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_not, hcard0]
  have hbase : phiArg K (twistedBracketContract K hK x hij) T =
      Function.update (phiArg K (twistedBracketContract K hK x hij) T) p
        (K (⁅K (x i), x j⁆ + ⁅x i, K (x j)⁆)) := by
    funext m
    by_cases hm : m = p
    · subst hm
      rw [Function.update_self]
      dsimp only [phiArg]
      rw [twistedBracketContract_def, Function.update_self]
      simp only [p, hp, ↓reduceIte]
    · simp [Function.update_of_ne hm]
  have hrb : K (⁅K (x i), x j⁆ + ⁅x i, K (x j)⁆) = ⁅K (x i), K (x j)⁆ - wt • ⁅x i, x j⁆ :=
    eq_sub_of_add_eq (hK (x i) (x j)).symm
  have hf_split : f (phiArg K (twistedBracketContract K hK x hij) T) =
      f (bracketContract (phiArg K x (embedSubset i T)) hij) -
        wt • f (bracketContract (phiArg K x (insert i (insert j (embedSubset i T)))) hij) := by
    rw [hbase, hrb, sub_eq_add_neg, ← neg_smul, f.map_update_add, f.map_update_smul,
      RingHom.id_apply, bracketContract_phiArg_00 K x hij T hp,
      bracketContract_phiArg_11 K x hij T hp, neg_smul, ← sub_eq_add_neg]
  have he_iff : Even (T.card + 2) ↔ Even T.card := by simp [Nat.even_add]
  have hdiv : (T.card + 2) / 2 = T.card / 2 + 1 := by omega
  simp only [phiTerm, bracketContractSlotMultilinear_apply, hcard0, hcard1, he_iff, hdiv, hf_split]
  by_cases he : Even T.card
  · simp only [he, ↓reduceIte, smul_sub]
    have hpow : (-wt) ^ (T.card / 2 + 1) = (-wt) ^ (T.card / 2) * (-wt) := pow_succ _ _
    rw [hpow, mul_smul, neg_smul, smul_comm ((-wt) ^ (T.card / 2)) wt, sub_eq_add_neg]
    congr 1
    rw [smul_comm wt ((-wt) ^ (T.card / 2)) _, smul_neg]
  · simp only [he, ↓reduceIte, map_sub, map_smul, smul_sub, neg_sub]
    have hpow : (-wt) ^ (T.card / 2 + 1) = (-wt) ^ (T.card / 2) * (-wt) := pow_succ _ _
    rw [hpow, mul_smul, neg_smul, smul_comm ((-wt) ^ (T.card / 2)) wt]
    simp only [smul_neg, neg_neg, sub_eq_add_neg, add_comm]
    rw [smul_comm wt ((-wt) ^ (T.card / 2)) _]

private theorem bracket_phiTerm_mem {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K)
    {n : ℕ} (f : LeibnizCochain R L V n) (x : Fin (n + 1) → L)
    {i j : Fin (n + 1)} (hij : i < j) (T : Finset (Fin n))
    (hp : j.pred (Fin.ne_zero_of_lt hij) ∈ T) :
    phiTerm rep f (twistedBracketContract K hK x hij) T =
      phiTerm rep (bracketContractSlotMultilinear f hij) x (embedSubset i T) +
      phiTerm rep (bracketContractSlotMultilinear f hij) x
        (insert i (embedSubset i (T.erase (j.pred (Fin.ne_zero_of_lt hij))))) := by
  let p := j.pred (Fin.ne_zero_of_lt hij)
  have hcard0 : (embedSubset i T).card = T.card := card_embedSubset i T
  have hcard1 : (insert i (embedSubset i (T.erase p))).card = T.card := by
    rw [Finset.card_insert_of_notMem (not_mem_embedSubset i _), card_embedSubset,
      Finset.card_erase_add_one hp]
  have hbase : phiArg K (twistedBracketContract K hK x hij) T =
      Function.update (phiArg K (twistedBracketContract K hK x hij) T) p
        (⁅K (x i), x j⁆ + ⁅x i, K (x j)⁆) := by
    funext m
    by_cases hm : m = p
    · subst hm
      rw [Function.update_self]
      dsimp only [phiArg]
      rw [twistedBracketContract_def, Function.update_self]
      simp only [p, hp, ↓reduceIte]
    · simp [Function.update_of_ne hm]
  have hf_split : f (phiArg K (twistedBracketContract K hK x hij) T) =
      f (bracketContract (phiArg K x (embedSubset i T)) hij) +
        f (bracketContract (phiArg K x (insert i (embedSubset i (T.erase p)))) hij) := by
    rw [hbase, f.map_update_add, bracketContract_phiArg_01 K x hij T hp,
      bracketContract_phiArg_10 K x hij T hp]
  simp only [phiTerm, bracketContractSlotMultilinear_apply, p, hcard0, hcard1, hf_split]
  by_cases he : Even T.card
  · simp only [he, ↓reduceIte, smul_add]
  · simp only [he, ↓reduceIte, map_add, smul_add, neg_add]

private theorem sum_bracket_phiTerm_eq {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K)
    {n : ℕ} (f : LeibnizCochain R L V n) (x : Fin (n + 1) → L)
    {i j : Fin (n + 1)} (hij : i < j) :
    (∑ T : Finset (Fin n), phiTerm rep f (twistedBracketContract K hK x hij) T) =
      ∑ S : Finset (Fin (n + 1)), phiTerm rep (bracketContractSlotMultilinear f hij) x S := by
  let p := j.pred (Fin.ne_zero_of_lt hij)
  have hpi : i.succAbove p = j := by
    apply Fin.ext
    have hle : (i : ℕ) ≤ (p : ℕ) := by
      simp only [p, Fin.val_pred]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr hle)]
    simp [p]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) ↦ p ∉ T)]
  have h_not : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∉ T),
      phiTerm rep f (twistedBracketContract K hK x hij) T) =
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∉ T),
        phiTerm rep (bracketContractSlotMultilinear f hij) x (embedSubset i T)) +
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∉ T),
        phiTerm rep (bracketContractSlotMultilinear f hij) x
          (insert i (insert j (embedSubset i T))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    exact bracket_phiTerm_not_mem hK rep f x hij T (Finset.mem_filter.mp hT).2
  have h_mem : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ ¬p ∉ T),
      phiTerm rep f (twistedBracketContract K hK x hij) T) =
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∈ T),
        phiTerm rep (bracketContractSlotMultilinear f hij) x (embedSubset i T)) +
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∈ T),
        phiTerm rep (bracketContractSlotMultilinear f hij) x
          (insert i (embedSubset i (T.erase p))) := by
    simp only [not_not]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    exact bracket_phiTerm_mem hK rep f x hij T (Finset.mem_filter.mp hT).2
  rw [h_not, h_mem, ← add_assoc, add_right_comm
    (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∉ T),
      phiTerm rep (bracketContractSlotMultilinear f hij) x (embedSubset i T))
    (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∉ T),
      phiTerm rep (bracketContractSlotMultilinear f hij) x
        (insert i (insert j (embedSubset i T))))
    (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∈ T),
      phiTerm rep (bracketContractSlotMultilinear f hij) x (embedSubset i T))]
  have hsum_emb : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∉ T),
        phiTerm rep (bracketContractSlotMultilinear f hij) x (embedSubset i T)) +
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∈ T),
        phiTerm rep (bracketContractSlotMultilinear f hij) x (embedSubset i T)) =
      ∑ T : Finset (Fin n),
        phiTerm rep (bracketContractSlotMultilinear f hij) x (embedSubset i T) := by
    simpa only [not_not] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) ↦ p ∉ T)
        (fun T ↦ phiTerm rep (bracketContractSlotMultilinear f hij) x (embedSubset i T))
  rw [hsum_emb, sum_subsets_split_at i (phiTerm rep (bracketContractSlotMultilinear f hij) x),
    add_assoc]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
    (fun T ↦ p ∉ T)
    (fun T ↦ phiTerm rep (bracketContractSlotMultilinear f hij) x (insert i (embedSubset i T)))]
  rw [add_comm]
  have h_elim :
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∈ T),
        phiTerm rep (bracketContractSlotMultilinear f hij) x
          (insert i (embedSubset i (T.erase p)))) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∉ T),
        phiTerm rep (bracketContractSlotMultilinear f hij) x (insert i (embedSubset i T)) := by
    refine Finset.sum_bij
      (fun (T : Finset (Fin n))
        (_ : T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∈ T)) ↦ T.erase p)
      (fun T _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.notMem_erase p T⟩)
      (fun T₁ hT₁ T₂ hT₂ h ↦ ?_)
      (fun T' hT' ↦ ?_)
      (fun _ _ ↦ rfl)
    · have hp1 : p ∈ T₁ := (Finset.mem_filter.mp hT₁).2
      have hp2 : p ∈ T₂ := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, h]
    · have hp' : p ∉ T' := (Finset.mem_filter.mp hT').2
      refine ⟨insert p T',
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self p T'⟩, ?_⟩
      exact Finset.erase_insert hp'
  have h_keep :
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∉ T),
        phiTerm rep (bracketContractSlotMultilinear f hij) x
          (insert i (insert j (embedSubset i T)))) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ ¬p ∉ T),
        phiTerm rep (bracketContractSlotMultilinear f hij) x (insert i (embedSubset i T)) := by
    refine Finset.sum_bij
      (fun (T : Finset (Fin n))
        (_ : T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ p ∉ T)) ↦ insert p T)
      (fun T _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Classical.not_not.mpr (Finset.mem_insert_self p T)⟩)
      (fun T₁ hT₁ T₂ hT₂ h ↦ ?_)
      (fun T' hT' ↦ ?_)
      (fun T hT ↦ ?_)
    · have hp1 : p ∉ T₁ := (Finset.mem_filter.mp hT₁).2
      have hp2 : p ∉ T₂ := (Finset.mem_filter.mp hT₂).2
      have he := congrArg (fun U : Finset (Fin n) ↦ U.erase p) h
      simpa [Finset.erase_insert hp1, Finset.erase_insert hp2] using he
    · have hp' : p ∈ T' := Classical.not_not.mp (Finset.mem_filter.mp hT').2
      refine ⟨T'.erase p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase p T'⟩, ?_⟩
      exact Finset.insert_erase hp'
    · have hp : p ∉ T := (Finset.mem_filter.mp hT).2
      congr 1
      ext m
      simp only [Finset.mem_insert, mem_embedSubset_iff]
      constructor
      · rintro (rfl | rfl | ⟨r, hr, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨p, Or.inl rfl, hpi⟩
        · exact Or.inr ⟨r, Or.inr hr, rfl⟩
      · rintro (rfl | ⟨r, rfl | hr, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hpi)
        · exact Or.inr (Or.inr ⟨r, hr, rfl⟩)
  rw [h_elim, h_keep]

/-- Proposition 3.2: `Φ^• : C^•_Leib(L, V) → C^•_MO(L, V)` is a morphism of cochain complexes, i.e.,
`∂^n ∘ Φ^n = Φ^{n+1} ∘ δ^n` for every `n : ℕ`. -/
theorem phiMap_comm_coboundary {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    (opCoboundary hK rep n).comp (phiMap hK rep n) =
      (phiMap hK rep (n + 1)).comp (leibnizCoboundary rep.toLeibnizBimodule n) := by
  ext f x
  simp only [LinearMap.comp_apply, opCoboundary_apply, phiMap_apply]
  have hL : (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
        (rep.lact (K (x i.castSucc)) (∑ T : Finset (Fin n),
            phiTerm rep f (i.castSucc.removeNth x) T) -
          rep.opV (rep.lact (x i.castSucc) (∑ T : Finset (Fin n),
            phiTerm rep f (i.castSucc.removeNth x) T)))) =
      ∑ S : Finset (Fin (n + 1)),
        ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
          phiTerm rep (lactSlotMultilinear rep.toLeibnizBimodule f i) x S := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    rw [sum_subsets_split_at i.castSucc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← smul_add, lact_phiTerm_pair rep f x i T]
  have hR : (-1 : ℤ) ^ (n + 1) •
        (rep.ract (∑ T : Finset (Fin n), phiTerm rep f ((Fin.last n).removeNth x) T)
            (K (x (Fin.last n))) -
          rep.opV (rep.ract (∑ T : Finset (Fin n), phiTerm rep f ((Fin.last n).removeNth x) T)
            (x (Fin.last n)))) =
      ∑ S : Finset (Fin (n + 1)),
        (-1 : ℤ) ^ (n + 1) •
          phiTerm rep (ractSlotMultilinear rep.toLeibnizBimodule f) x S := by
    simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib, Finset.smul_sum]
    rw [sum_subsets_split_at (Fin.last n), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← smul_add, ract_phiTerm_pair rep f x T]
  have hB : (∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
        (-1 : ℤ) ^ ((i : ℕ) + 1) •
          ∑ T : Finset (Fin n),
            phiTerm rep f (twistedBracketContract K hK x (Finset.mem_Ioi.mp j.2)) T) =
      ∑ S : Finset (Fin (n + 1)),
        ∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            phiTerm rep (bracketContractSlotMultilinear f (Finset.mem_Ioi.mp j.2)) x S := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_bracket_phiTerm_eq hK rep f x (Finset.mem_Ioi.mp j.2), Finset.smul_sum]
  rw [hL, hR, hB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [phiTerm, lactSlotMultilinear_apply, ractSlotMultilinear_apply,
    bracketContractSlotMultilinear_apply, leibnizCoboundary_apply]
  split_ifs
  · simp only [smul_add, Finset.smul_sum]
    simp_rw [smul_comm ((-1 : ℤ) ^ _)]
  · simp only [map_add, map_sum, map_zsmul, smul_add, Finset.smul_sum, smul_neg, neg_add,
      ← Finset.sum_neg_distrib]
    simp_rw [smul_comm ((-1 : ℤ) ^ _)]

/-- Pointwise evaluation of Proposition 3.2: `∂^n (Φ^n f) = Φ^{n+1} (δ^n f)`. -/
@[simp] theorem opCoboundary_phiMap {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) (f : LeibnizCochain R L V n) :
    opCoboundary hK rep n (phiMap hK rep n f) =
      phiMap hK rep (n + 1) (leibnizCoboundary rep.toLeibnizBimodule n f) :=
  LinearMap.congr_fun (phiMap_comm_coboundary hK rep n) f

end ChainMapPhi

/-! ### Definition 3.3: Cochain complex and cohomology of a modified Rota–Baxter Leibniz algebra -/

section ModifiedLeibnizCohomology

/-- Definition 3.3: The `n`-cochain space `C^n_MLeib(L, V)` of a modified Rota–Baxter Leibniz
algebra `(L, K)` with coefficients in `(V, ρ^L, ρ^R, K_V)`:
`C^0_MLeib(L, V) = C^0_Leib(L, V)` and `C^{n+1}_MLeib(L, V) = C^{n+1}_Leib(L, V) × C^n_MO(L, V)`. -/
abbrev MLeibCochain (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] : ℕ → Type (max v w)
  | 0 => LeibnizCochain R L V 0
  | n + 1 => LeibnizCochain R L V (n + 1) × OpCochain R L V n

theorem mLeibCochain_succ_eq (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] (n : ℕ) :
    MLeibCochain R L V (n + 1) = (LeibnizCochain R L V (n + 1) × OpCochain R L V n) := rfl

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

instance instAddCommGroupMLeibCochain : (n : ℕ) → AddCommGroup (MLeibCochain R L V n)
  | 0 => (inferInstance : AddCommGroup (LeibnizCochain R L V 0))
  | m + 1 => (inferInstance : AddCommGroup (LeibnizCochain R L V (m + 1) × OpCochain R L V m))

instance instModuleMLeibCochain : (n : ℕ) → Module R (MLeibCochain R L V n)
  | 0 => (inferInstance : Module R (LeibnizCochain R L V 0))
  | m + 1 => (inferInstance : Module R (LeibnizCochain R L V (m + 1) × OpCochain R L V m))

/-- Degree-`0` differential `d^0 : C^0_Leib(L, V) →ₗ[R] C^1_Leib(L, V) × C^0_MO(L, V)`. -/
def mLeibCoboundaryZero {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) :
    LeibnizCochain R L V 0 →ₗ[R] LeibnizCochain R L V 1 × OpCochain R L V 0 where
  toFun f := (leibnizCoboundary rep.toLeibnizBimodule 0 f, -phiMap hK rep 0 f)
  map_add' f g := Prod.ext (map_add _ f g) (by simp only [Prod.snd_add, map_add]; abel)
  map_smul' r f := Prod.ext (map_smul _ r f)
    (by simp only [Prod.smul_snd, map_smul, RingHom.id_apply, smul_neg])

/-- Positive-degree differential
`d^{n+1} : C^{n+1}_Leib(L, V) × C^n_MO(L, V) →ₗ[R] C^{n+2}_Leib(L, V) × C^{n+1}_MO(L, V)`. -/
def mLeibCoboundarySucc {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    (LeibnizCochain R L V (n + 1) × OpCochain R L V n) →ₗ[R]
      (LeibnizCochain R L V (n + 2) × OpCochain R L V (n + 1)) where
  toFun fg :=
    (leibnizCoboundary rep.toLeibnizBimodule (n + 1) fg.1,
      -opCoboundary hK rep n fg.2 - phiMap hK rep (n + 1) fg.1)
  map_add' fg₁ fg₂ :=
    Prod.ext (map_add _ fg₁.1 fg₂.1) (by
      simp only [Prod.snd_add, Prod.fst_add, map_add]
      abel)
  map_smul' r fg :=
    Prod.ext (map_smul _ r fg.1) (by
      simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply, smul_sub, smul_neg])

/-- Definition 3.3: The differential `d^n : C^n_MLeib(L, V) →ₗ[R] C^{n+1}_MLeib(L, V)` on the
negative shift of the mapping cone of `Φ^•`:
`d^0(f) = (δ^0(f), -Φ^0(f))` and `d^{n+1}(f, g) = (δ^{n+1}(f), -∂^n(g) - Φ^{n+1}(f))`. -/
def mLeibCoboundary {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) :
    (n : ℕ) → MLeibCochain R L V n →ₗ[R] MLeibCochain R L V (n + 1)
  | 0 => mLeibCoboundaryZero hK rep
  | n + 1 => mLeibCoboundarySucc hK rep n

theorem mleibCochain_mk_eq_zero (n : ℕ)
    (f : LeibnizCochain R L V (n + 1)) (g : OpCochain R L V n) :
    ((f, g) : MLeibCochain R L V (n + 1)) = 0 ↔ f = 0 ∧ g = 0 :=
  Prod.mk_eq_zero

theorem mleibCochain_mk_inj (n : ℕ)
    (f₁ f₂ : LeibnizCochain R L V (n + 1)) (g₁ g₂ : OpCochain R L V n) :
    ((f₁, g₁) : MLeibCochain R L V (n + 1)) = ((f₂, g₂) : MLeibCochain R L V (n + 1)) ↔
      f₁ = f₂ ∧ g₁ = g₂ :=
  Prod.mk_inj

theorem mLeibCoboundary_zero_apply {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K)
    (f : MLeibCochain R L V 0) :
    mLeibCoboundary hK rep 0 f =
      ((leibnizCoboundary rep.toLeibnizBimodule 0 f, -phiMap hK rep 0 f) :
        MLeibCochain R L V 1) := by
  simp only [mLeibCoboundary.eq_1]
  rfl

theorem mLeibCoboundary_succ_apply {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K)
    (n : ℕ) (f : LeibnizCochain R L V (n + 1)) (g : OpCochain R L V n) :
    mLeibCoboundary hK rep (n + 1) ((f, g) : MLeibCochain R L V (n + 1)) =
      ((leibnizCoboundary rep.toLeibnizBimodule (n + 1) f,
        -opCoboundary hK rep n g - phiMap hK rep (n + 1) f) : MLeibCochain R L V (n + 2)) := by
  simp only [mLeibCoboundary.eq_2]
  rfl

/-- Definition 3.3: `d^{n+1} ∘ d^n = 0` in every degree `n : ℕ`. -/
theorem mLeibCoboundary_comp_self {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    (mLeibCoboundary hK rep (n + 1)).comp (mLeibCoboundary hK rep n) = 0 := by
  cases n with
  | zero =>
    refine LinearMap.ext fun f ↦ ?_
    dsimp only [MLeibCochain] at f
    rw [LinearMap.comp_apply, mLeibCoboundary_zero_apply, mLeibCoboundary_succ_apply,
      LinearMap.zero_apply, leibnizCoboundary_leibnizCoboundary, map_neg, opCoboundary_phiMap,
      neg_neg, sub_self]
    rfl
  | succ m =>
    refine LinearMap.ext fun fg ↦ ?_
    dsimp only [MLeibCochain] at fg
    rcases fg with ⟨f, g⟩
    rw [LinearMap.comp_apply, mLeibCoboundary_succ_apply, mLeibCoboundary_succ_apply,
      LinearMap.zero_apply, leibnizCoboundary_leibnizCoboundary, map_sub, map_neg,
      opCoboundary_opCoboundary, opCoboundary_phiMap]
    simp only [neg_zero, zero_sub, neg_neg, sub_self]
    rfl

/-- Evaluation of `d^{n+1}(d^n x)` is zero. -/
theorem mLeibCoboundary_mLeibCoboundary {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ)
    (x : MLeibCochain R L V n) :
    mLeibCoboundary hK rep (n + 1) (mLeibCoboundary hK rep n x) = 0 :=
  LinearMap.congr_fun (mLeibCoboundary_comp_self hK rep n) x

/-- The `R`-submodule of `n`-cocycles `Z^n_MLeib(L, V) = ker(d^n)`. -/
noncomputable def MLeibCocycle {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    Submodule R (MLeibCochain R L V n) :=
  LinearMap.ker (mLeibCoboundary hK rep n)

/-- The `R`-submodule of `(n + 1)`-coboundaries `B^{n+1}_MLeib(L, V) = range(d^n)`. -/
noncomputable def MLeibCoboundarySubmodule {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    Submodule R (MLeibCochain R L V (n + 1)) :=
  LinearMap.range (mLeibCoboundary hK rep n)

/-- Definition 3.3: The cohomology `H^{n+1}_MLeib(L, V)` of a modified Rota–Baxter Leibniz
algebra. -/
abbrev MLeibCohomology {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) : Type (max v w) :=
  MLeibCocycle hK rep (n + 1) ⧸
    (MLeibCoboundarySubmodule hK rep n).comap (MLeibCocycle hK rep (n + 1)).subtype

/-- Degree-`0` cohomology `H^0_MLeib(L, V) = ker(d^0)`. -/
abbrev HMLeib0 {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) : Type (max v w) :=
  MLeibCocycle hK rep 0

/-- Degree-`1` cohomology `H^1_MLeib(L, V)`. -/
abbrev HMLeib1 {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) : Type (max v w) :=
  MLeibCohomology hK rep 0

/-- Degree-`2` cohomology `H^2_MLeib(L, V)`. -/
abbrev HMLeib2 {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) : Type (max v w) :=
  MLeibCohomology hK rep 1

/-- Quotient map from `(n + 1)`-cocycles to `MLeibCohomology`. -/
noncomputable def mkMLeibCohomology {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ)
    (x : MLeibCocycle hK rep (n + 1)) : MLeibCohomology hK rep n :=
  Submodule.Quotient.mk x

/-- Two `(n + 1)`-cocycles represent the same class in `MLeibCohomology` iff their difference lies
in the image of `d^n`. -/
theorem mkMLeibCohomology_eq_iff {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ)
    (x y : MLeibCocycle hK rep (n + 1)) :
    mkMLeibCohomology hK rep n x = mkMLeibCohomology hK rep n y ↔
      ∃ z : MLeibCochain R L V n,
        mLeibCoboundary hK rep n z = (x : MLeibCochain R L V (n + 1)) - y := by
  rw [mkMLeibCohomology, mkMLeibCohomology, Submodule.Quotient.eq, Submodule.mem_comap,
    Submodule.coe_subtype, Submodule.coe_sub, MLeibCoboundarySubmodule, LinearMap.mem_range]

/-- Explicit characterization of `(n + 1)`-cocycles in `C^{n+1}_MLeib(L, V)`:
`(f, g)` is a cocycle iff `δ^{n+1}(f) = 0` and `∂^n(g) + Φ^{n+1}(f) = 0`. -/
theorem mem_mLeibCocycle_succ_iff {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ)
    (f : LeibnizCochain R L V (n + 1)) (g : OpCochain R L V n) :
    ((f, g) : MLeibCochain R L V (n + 1)) ∈ MLeibCocycle hK rep (n + 1) ↔
      leibnizCoboundary rep.toLeibnizBimodule (n + 1) f = 0 ∧
        opCoboundary hK rep n g + phiMap hK rep (n + 1) f = 0 := by
  rw [MLeibCocycle, LinearMap.mem_ker, mLeibCoboundary_succ_apply, mleibCochain_mk_eq_zero,
    sub_eq_zero]
  constructor
  · rintro ⟨hf, hg⟩
    refine ⟨hf, ?_⟩
    have hg' : opCoboundary hK rep n g = -phiMap hK rep (n + 1) f :=
      neg_eq_iff_eq_neg.mp hg
    rw [hg', neg_add_cancel]
  · rintro ⟨hf, hfg⟩
    exact ⟨hf, neg_eq_of_add_eq_zero_right hfg⟩

/-- Explicit characterization of `2`-coboundaries in `C^2_MLeib(L, V)`:
`(ψ, χ)` lies in `range(d^1)` iff `∃ γ₁ γ₀, ψ = δ^1(γ₁) ∧ χ = -∂^0(γ₀) - Φ^1(γ₁)`. -/
theorem mem_mLeibCoboundarySubmodule_one_iff {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K)
    (ψ : LeibnizCochain R L V 2) (χ : OpCochain R L V 1) :
    ((ψ, χ) : MLeibCochain R L V 2) ∈ MLeibCoboundarySubmodule hK rep 1 ↔
      ∃ (γ₁ : LeibnizCochain R L V 1) (γ₀ : OpCochain R L V 0),
        leibnizCoboundary rep.toLeibnizBimodule 1 γ₁ = ψ ∧
          -opCoboundary hK rep 0 γ₀ - phiMap hK rep 1 γ₁ = χ := by
  rw [MLeibCoboundarySubmodule, LinearMap.mem_range]
  constructor
  · rintro ⟨x, h⟩
    dsimp only [MLeibCochain] at x
    rcases x with ⟨γ₁, γ₀⟩
    rw [mLeibCoboundary_succ_apply] at h
    exact ⟨γ₁, γ₀, Prod.mk_inj.mp h⟩
  · rintro ⟨γ₁, γ₀, h1, h2⟩
    refine ⟨((γ₁, γ₀) : MLeibCochain R L V 1), ?_⟩
    rw [mLeibCoboundary_succ_apply]
    exact Prod.ext h1 h2

end ModifiedLeibnizCohomology

/-! ### Short exact sequence (3) and induced long exact sequence in cohomology -/

section LongExactSequence

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Inclusion `C^n_MO(L, V) →ₗ[R] C^{n+1}_MLeib(L, V)`, `g ↦ (0, g)`, in the short exact sequence
(3) of Section 3.2. -/
def coneIn (n : ℕ) : OpCochain R L V n →ₗ[R] MLeibCochain R L V (n + 1) :=
  LinearMap.inr R (LeibnizCochain R L V (n + 1)) (OpCochain R L V n)

/-- Projection `C^{n+1}_MLeib(L, V) →ₗ[R] C^{n+1}_Leib(L, V)`, `(f, g) ↦ f`, in the short exact
sequence (3) of Section 3.2. -/
def coneProj (n : ℕ) : MLeibCochain R L V (n + 1) →ₗ[R] LeibnizCochain R L V (n + 1) :=
  LinearMap.fst R (LeibnizCochain R L V (n + 1)) (OpCochain R L V n)

theorem coneIn_apply (n : ℕ) (g : OpCochain R L V n) :
    coneIn (R := R) (L := L) (V := V) n g = ((0, g) : MLeibCochain R L V (n + 1)) :=
  rfl

theorem coneProj_apply (n : ℕ) (f : LeibnizCochain R L V (n + 1))
    (g : OpCochain R L V n) :
    coneProj (R := R) (L := L) (V := V) n ((f, g) : MLeibCochain R L V (n + 1)) = f :=
  rfl

/-- Exactness of `0 → C^n_MO → C^{n+1}_MLeib → C^{n+1}_Leib → 0` (Equation (3)): injectivity of
`coneIn`. -/
theorem coneIn_injective (n : ℕ) : Function.Injective (coneIn (R := R) (L := L) (V := V) n) :=
  LinearMap.inr_injective

/-- Exactness of `0 → C^n_MO → C^{n+1}_MLeib → C^{n+1}_Leib → 0` (Equation (3)): surjectivity of
`coneProj`. -/
theorem coneProj_surjective (n : ℕ) : Function.Surjective (coneProj (R := R) (L := L) (V := V) n) :=
  LinearMap.fst_surjective

/-- Exactness of `0 → C^n_MO → C^{n+1}_MLeib → C^{n+1}_Leib → 0` (Equation (3)):
`range(coneIn n) = ker(coneProj n)`. -/
theorem range_coneIn_eq_ker_coneProj (n : ℕ) :
    LinearMap.range (coneIn (R := R) (L := L) (V := V) n) =
      LinearMap.ker (coneProj (R := R) (L := L) (V := V) n) :=
  LinearMap.range_inr R (LeibnizCochain R L V (n + 1)) (OpCochain R L V n)

/-- Anti-commutation `d^{n+1} ∘ coneIn n = -(coneIn (n + 1) ∘ ∂^n)`. -/
theorem mLeibCoboundary_comp_coneIn {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    (mLeibCoboundary hK rep (n + 1)).comp (coneIn n) =
      -((coneIn (n + 1)).comp (opCoboundary hK rep n)) := by
  refine LinearMap.ext fun g ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply, coneIn_apply,
    mLeibCoboundary_succ_apply, coneIn_apply]
  refine Prod.ext ?_ ?_
  · simp only [map_zero, Prod.fst_neg, neg_zero]
  · simp only [map_zero, sub_zero, Prod.snd_neg]

/-- Commutation `coneProj (n + 1) ∘ d^{n+1} = δ^{n+1} ∘ coneProj n`. -/
theorem coneProj_comp_mLeibCoboundary {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    (coneProj (n + 1)).comp (mLeibCoboundary hK rep (n + 1)) =
      (leibnizCoboundary rep.toLeibnizBimodule (n + 1)).comp (coneProj n) := by
  refine LinearMap.ext fun fg ↦ ?_
  dsimp only [MLeibCochain] at fg
  rcases fg with ⟨f, g⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mLeibCoboundary_succ_apply, coneProj_apply,
    coneProj_apply]

private theorem coneProj_mLeibCoboundary_mem_range {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K)
    (n : ℕ) (z : MLeibCochain R L V n) :
    coneProj n (mLeibCoboundary hK rep n z) ∈
      LinearMap.range (leibnizCoboundary rep.toLeibnizBimodule n) := by
  cases n with
  | zero =>
    dsimp only [MLeibCochain] at z
    rw [mLeibCoboundary_zero_apply, coneProj_apply]
    exact ⟨z, rfl⟩
  | succ m =>
    dsimp only [MLeibCochain] at z
    rcases z with ⟨z₁, z₂⟩
    rw [mLeibCoboundary_succ_apply, coneProj_apply]
    exact ⟨z₁, rfl⟩

/-- Induced map on cohomology `H^{n+1}_MO(L, V) →ₗ[R] H^{n+2}_MLeib(L, V)`, `[g] ↦ [(0, g)]`. -/
noncomputable def cohomologyConeIn {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    OpCohomology hK rep n →ₗ[R] MLeibCohomology hK rep (n + 1) :=
  Submodule.mapQ _ _
    (((coneIn (n + 1)).comp (OpCocycle hK rep (n + 1)).subtype).codRestrict
      (MLeibCocycle hK rep (n + 2)) fun g ↦ by
        rw [MLeibCocycle, LinearMap.mem_ker]
        change mLeibCoboundary hK rep ((n + 1) + 1) (coneIn (n + 1) g.1) = 0
        rw [← LinearMap.comp_apply, mLeibCoboundary_comp_coneIn hK rep (n + 1)]
        have hg : opCoboundary hK rep (n + 1) g.1 = 0 := g.2
        rw [LinearMap.neg_apply, LinearMap.comp_apply, hg, map_zero, neg_zero])
    (by
      rintro ⟨g, hg⟩ hmem
      simp only [Submodule.mem_comap, Submodule.coe_subtype,
        mem_OpCoboundarySubmodule_iff] at hmem
      obtain ⟨h, rfl⟩ := hmem
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.codRestrict_apply,
        LinearMap.comp_apply, MLeibCoboundarySubmodule, LinearMap.mem_range]
      refine ⟨coneIn n (-h), ?_⟩
      rw [← LinearMap.comp_apply, mLeibCoboundary_comp_coneIn]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, neg_neg])

/-- Induced map on cohomology `H^{n+1}_MLeib(L, V) →ₗ[R] H^{n+1}_Leib(L, V)`, `[(f, g)] ↦ [f]`. -/
noncomputable def cohomologyConeProj {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    MLeibCohomology hK rep n →ₗ[R] LeibnizCohomology rep.toLeibnizBimodule n :=
  Submodule.mapQ _ _
    (((coneProj n).comp (MLeibCocycle hK rep (n + 1)).subtype).codRestrict
      (LeibnizCocycle rep.toLeibnizBimodule (n + 1)) fun fg ↦ by
        rcases fg with ⟨fg, hfg⟩
        rw [MLeibCocycle, LinearMap.mem_ker] at hfg
        dsimp only [MLeibCochain] at fg
        rcases fg with ⟨f, g⟩
        rw [mLeibCoboundary_succ_apply] at hfg
        have hf : leibnizCoboundary rep.toLeibnizBimodule (n + 1) f = 0 :=
          (Prod.mk_inj.mp hfg).1
        rw [LinearMap.comp_apply, Submodule.coe_subtype, coneProj_apply]
        exact hf)
    (by
      rintro ⟨fg, hfg⟩ hmem
      simp only [Submodule.mem_comap, Submodule.coe_subtype, MLeibCoboundarySubmodule,
        LinearMap.mem_range] at hmem
      obtain ⟨z, hz⟩ := hmem
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.codRestrict_apply,
        LinearMap.comp_apply, mem_LeibnizCoboundarySubmodule_iff]
      rw [← hz]
      exact coneProj_mLeibCoboundary_mem_range hK rep n z)

/-- Connecting homomorphism `H^{n+1}_Leib(L, V) →ₗ[R] H^{n+1}_MO(L, V)` induced by `-Φ^{n+1}` in
the long exact sequence of Section 3.2. -/
noncomputable def cohomologyConnecting {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    LeibnizCohomology rep.toLeibnizBimodule n →ₗ[R] OpCohomology hK rep n :=
  Submodule.mapQ _ _
    (((-(phiMap hK rep (n + 1))).comp
        (LeibnizCocycle rep.toLeibnizBimodule (n + 1)).subtype).codRestrict
      (OpCocycle hK rep (n + 1)) fun f ↦ by
        simp only [mem_OpCocycle_iff, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearMap.neg_apply, map_neg, opCoboundary_phiMap, neg_eq_zero]
        have hf : leibnizCoboundary rep.toLeibnizBimodule (n + 1) f = 0 := f.2
        rw [hf, map_zero])
    (by
      rintro ⟨f, hf⟩ hmem
      simp only [Submodule.mem_comap, Submodule.coe_subtype,
        mem_LeibnizCoboundarySubmodule_iff] at hmem
      obtain ⟨h, rfl⟩ := hmem
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.codRestrict_apply,
        LinearMap.comp_apply, LinearMap.neg_apply, mem_OpCoboundarySubmodule_iff]
      refine ⟨-phiMap hK rep n h, ?_⟩
      simp only [map_neg, opCoboundary_phiMap])

theorem cohomologyConeIn_mk {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ)
    (g : OpCocycle hK rep (n + 1)) :
    cohomologyConeIn hK rep n (mkOpCohomology hK rep n g) =
      mkMLeibCohomology hK rep (n + 1)
        ⟨coneIn (n + 1) g.1, by
          rw [MLeibCocycle, LinearMap.mem_ker]
          change mLeibCoboundary hK rep ((n + 1) + 1) (coneIn (n + 1) g.1) = 0
          rw [← LinearMap.comp_apply, mLeibCoboundary_comp_coneIn hK rep (n + 1)]
          have hg : opCoboundary hK rep (n + 1) g.1 = 0 := g.2
          rw [LinearMap.neg_apply, LinearMap.comp_apply, hg, map_zero, neg_zero]⟩ :=
  rfl

theorem cohomologyConeProj_mk {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ)
    (fg : MLeibCocycle hK rep (n + 1)) :
    cohomologyConeProj hK rep n (mkMLeibCohomology hK rep n fg) =
      mkLeibnizCohomology rep.toLeibnizBimodule n
        ⟨coneProj n fg.1, by
          rcases fg with ⟨fg, hfg⟩
          rw [MLeibCocycle, LinearMap.mem_ker] at hfg
          dsimp only [MLeibCochain] at fg
          rcases fg with ⟨f, g⟩
          rw [mLeibCoboundary_succ_apply] at hfg
          exact (Prod.mk_inj.mp hfg).1⟩ :=
  rfl

@[simp] theorem cohomologyConnecting_mk {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ)
    (f : LeibnizCocycle rep.toLeibnizBimodule (n + 1)) :
    cohomologyConnecting hK rep n (mkLeibnizCohomology rep.toLeibnizBimodule n f) =
      mkOpCohomology hK rep n
        ⟨-phiMap hK rep (n + 1) f.1, by
          simp only [mem_OpCocycle_iff, map_neg, opCoboundary_phiMap, neg_eq_zero]
          have hf : leibnizCoboundary rep.toLeibnizBimodule (n + 1) f.1 = 0 := f.2
          rw [hf, map_zero]⟩ :=
  rfl

/-- Long exact sequence in cohomology (Section 3.2): exactness at `H^{n+2}_MLeib(L, V)`, i.e.,
`range(cohomologyConeIn n) = ker(cohomologyConeProj (n + 1))`. -/
theorem range_cohomologyConeIn_eq_ker_cohomologyConeProj {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    LinearMap.range (cohomologyConeIn hK rep n) =
      LinearMap.ker (cohomologyConeProj hK rep (n + 1)) := by
  ext x
  obtain ⟨⟨fg, hfg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  dsimp only [MLeibCochain] at fg
  rcases fg with ⟨f, g⟩
  change (∃ y : OpCohomology hK rep n, cohomologyConeIn hK rep n y =
      mkMLeibCohomology hK rep (n + 1) ⟨((f, g) : MLeibCochain R L V (n + 2)), hfg⟩) ↔
    cohomologyConeProj hK rep (n + 1)
      (mkMLeibCohomology hK rep (n + 1) ⟨((f, g) : MLeibCochain R L V (n + 2)), hfg⟩) =
    mkLeibnizCohomology rep.toLeibnizBimodule (n + 1) 0
  rw [cohomologyConeProj_mk, mkLeibnizCohomology_eq_iff, Submodule.coe_zero, sub_zero]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨g', hg'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change cohomologyConeIn hK rep n (mkOpCohomology hK rep n ⟨g', hg'⟩) = _ at hy
    rw [cohomologyConeIn_mk, mkMLeibCohomology_eq_iff] at hy
    obtain ⟨z, hz⟩ := hy
    have hz1 := congrArg (coneProj (n + 1)) hz
    rw [← LinearMap.comp_apply, coneProj_comp_mLeibCoboundary, map_sub,
      LinearMap.comp_apply] at hz1
    dsimp only [coneIn, coneProj, LinearMap.inr_apply, LinearMap.fst_apply] at hz1
    rw [zero_sub] at hz1
    refine ⟨-(coneProj n z), ?_⟩
    dsimp only [coneProj, LinearMap.fst_apply]
    rw [map_neg, hz1, neg_neg]
  · rintro ⟨h, hh⟩
    dsimp only [coneProj, LinearMap.fst_apply] at hh
    have hg_coc : g + phiMap hK rep (n + 1) h ∈ OpCocycle hK rep (n + 1) := by
      have hfg2 := (mem_mLeibCocycle_succ_iff hK rep (n + 1) f g).mp hfg
      simp only [mem_OpCocycle_iff, map_add, opCoboundary_phiMap, hh]
      exact hfg2.2
    refine ⟨mkOpCohomology hK rep n ⟨g + phiMap hK rep (n + 1) h, hg_coc⟩, ?_⟩
    rw [cohomologyConeIn_mk, mkMLeibCohomology_eq_iff]
    refine ⟨((-h, 0) : MLeibCochain R L V (n + 1)), ?_⟩
    rw [mLeibCoboundary_succ_apply]
    dsimp only [coneIn, LinearMap.inr_apply]
    refine Prod.ext ?_ ?_
    · simp only [map_neg, hh, Prod.fst_sub, zero_sub]
    · simp only [map_zero, map_neg, neg_zero, Prod.snd_sub, add_sub_cancel_left, zero_sub,
        neg_neg]

/-- Long exact sequence in cohomology (Section 3.2): exactness at `H^{n+1}_Leib(L, V)`, i.e.,
`range(cohomologyConeProj n) = ker(cohomologyConnecting n)`. -/
theorem range_cohomologyConeProj_eq_ker_cohomologyConnecting {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    LinearMap.range (cohomologyConeProj hK rep n) =
      LinearMap.ker (cohomologyConnecting hK rep n) := by
  ext y
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change (∃ x : MLeibCohomology hK rep n, cohomologyConeProj hK rep n x =
      mkLeibnizCohomology rep.toLeibnizBimodule n ⟨f, hf⟩) ↔
    cohomologyConnecting hK rep n (mkLeibnizCohomology rep.toLeibnizBimodule n ⟨f, hf⟩) =
      mkOpCohomology hK rep n 0
  rw [cohomologyConnecting_mk, mkOpCohomology_eq_iff, Submodule.coe_zero, sub_zero]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨⟨fg', hfg'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    dsimp only [MLeibCochain] at fg'
    rcases fg' with ⟨f', g'⟩
    change cohomologyConeProj hK rep n
        (mkMLeibCohomology hK rep n ⟨((f', g') : MLeibCochain R L V (n + 1)), hfg'⟩) =
      mkLeibnizCohomology rep.toLeibnizBimodule n ⟨f, hf⟩ at hx
    rw [cohomologyConeProj_mk, mkLeibnizCohomology_eq_iff] at hx
    obtain ⟨z, hz⟩ := hx
    dsimp only [coneProj, LinearMap.fst_apply] at hz
    have hfg'2 := (mem_mLeibCocycle_succ_iff hK rep n f' g').mp hfg'
    refine ⟨g' + phiMap hK rep n z, ?_⟩
    simp only [map_add, opCoboundary_phiMap, hz]
    have h1 : opCoboundary hK rep n g' = -phiMap hK rep (n + 1) f' :=
      eq_neg_of_add_eq_zero_left hfg'2.2
    rw [h1, map_sub]
    abel_nf
  · rintro ⟨g, hg⟩
    have hfg : ((f, g) : MLeibCochain R L V (n + 1)) ∈ MLeibCocycle hK rep (n + 1) := by
      rw [mem_mLeibCocycle_succ_iff]
      refine ⟨hf, ?_⟩
      rw [hg, neg_add_cancel]
    refine ⟨mkMLeibCohomology hK rep n ⟨((f, g) : MLeibCochain R L V (n + 1)), hfg⟩, ?_⟩
    rw [cohomologyConeProj_mk]
    exact congrArg (mkLeibnizCohomology rep.toLeibnizBimodule n) (Subtype.ext rfl)

/-- Long exact sequence in cohomology (Section 3.2): exactness at `H^{n+1}_MO(L, V)`, i.e.,
`range(cohomologyConnecting n) = ker(cohomologyConeIn n)`. -/
theorem range_cohomologyConnecting_eq_ker_cohomologyConeIn {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    LinearMap.range (cohomologyConnecting hK rep n) =
      LinearMap.ker (cohomologyConeIn hK rep n) := by
  ext z
  obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change (∃ y : LeibnizCohomology rep.toLeibnizBimodule n, cohomologyConnecting hK rep n y =
      mkOpCohomology hK rep n ⟨g, hg⟩) ↔
    cohomologyConeIn hK rep n (mkOpCohomology hK rep n ⟨g, hg⟩) =
      mkMLeibCohomology hK rep (n + 1) 0
  rw [cohomologyConeIn_mk, mkMLeibCohomology_eq_iff, Submodule.coe_zero, sub_zero]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change cohomologyConnecting hK rep n (mkLeibnizCohomology rep.toLeibnizBimodule n ⟨f, hf⟩) =
      mkOpCohomology hK rep n ⟨g, hg⟩ at hy
    rw [cohomologyConnecting_mk, mkOpCohomology_eq_iff] at hy
    obtain ⟨u, hu⟩ := hy
    refine ⟨((f, u) : MLeibCochain R L V (n + 1)), ?_⟩
    rw [mLeibCoboundary_succ_apply]
    refine Prod.ext hf ?_
    have hu' : opCoboundary hK rep n u = -phiMap hK rep (n + 1) f - g := hu
    rw [hu']
    change -(-phiMap hK rep (n + 1) f - g) - phiMap hK rep (n + 1) f = g
    abel
  · rintro ⟨fg, hfg⟩
    dsimp only [MLeibCochain] at fg
    rcases fg with ⟨f, u⟩
    rw [mLeibCoboundary_succ_apply] at hfg
    obtain ⟨hf, hu⟩ := Prod.mk.injEq _ _ _ _ |>.mp hfg
    simp only [LinearMap.zero_apply, LinearMap.id_apply] at hf hu
    refine ⟨mkLeibnizCohomology rep.toLeibnizBimodule n ⟨f, hf⟩, ?_⟩
    rw [cohomologyConnecting_mk, mkOpCohomology_eq_iff]
    refine ⟨u, ?_⟩
    change opCoboundary hK rep n u = -phiMap hK rep (n + 1) f - g
    have hu' : -opCoboundary hK rep n u - phiMap hK rep (n + 1) f = g := hu
    calc
      opCoboundary hK rep n u = -(-opCoboundary hK rep n u - phiMap hK rep (n + 1) f) -
          phiMap hK rep (n + 1) f := by abel
      _ = -phiMap hK rep (n + 1) f - g := by rw [hu']; abel

end LongExactSequence

/-! ### Counterexample for Section 3.2 even-`r` formula misprint -/

section Section32Counterexample

/-- Literal transcription of the displayed formula for `Φ^2` in Section 3.2 of `arXiv:2211.09991v1`,
which applies `K_V ∘` outside `f` and uses coefficient `-(-λ)^{r/2+1}` on even-`r` terms. -/
noncomputable def paperDisplayedPhi2 {R : Type u} {L : Type v} {V : Type w} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
    {wt : R} {K : L →ₗ[R] L} (rep : ModifiedRotaBaxterRep R V wt K)
    (f : LeibnizCochain R L V 2) (x y : L) : V :=
  f ![K x, K y] - rep.opV (f ![x, K y]) - rep.opV (f ![K x, y]) -
    (-wt) ^ (2 : ℕ) • rep.opV (f ![x, y])

/-- On `CyclicLeibniz ℚ` with weight `wt = 1` and `K = cyclicFstProj`, `Φ^1` satisfies
`∂^1 (Φ^1 f) = Φ^2 (δ^1 f)` (Proposition 3.2), whereas `paperDisplayedPhi2` fails the chain-map
identity `∂^1 (Φ^1 f) = paperDisplayedPhi2 (δ^1 f)` at `x = y = (1, 0)`. -/
theorem paperDisplayedPhi2_fails_chainMap_on_cyclicLeibniz :
    ∃ (f : LeibnizCochain ℚ (CyclicLeibniz ℚ) (CyclicLeibniz ℚ) 1)
      (x y : CyclicLeibniz ℚ),
      cochain2Equiv ℚ (CyclicLeibniz ℚ) (CyclicLeibniz ℚ)
        (opCoboundary isModifiedRotaBaxterOp_cyclicFstProj
          (ModifiedRotaBaxterRep.regular ℚ (CyclicLeibniz ℚ) isModifiedRotaBaxterOp_cyclicFstProj) 1
          (phiMap isModifiedRotaBaxterOp_cyclicFstProj
            (ModifiedRotaBaxterRep.regular ℚ (CyclicLeibniz ℚ) isModifiedRotaBaxterOp_cyclicFstProj)
            1 f)) x y ≠
      paperDisplayedPhi2
        (ModifiedRotaBaxterRep.regular ℚ (CyclicLeibniz ℚ) isModifiedRotaBaxterOp_cyclicFstProj)
        (leibnizCoboundary
          (ModifiedRotaBaxterRep.regular ℚ (CyclicLeibniz ℚ)
            isModifiedRotaBaxterOp_cyclicFstProj).toLeibnizBimodule 1 f)
        x y := by
  let f : LeibnizCochain ℚ (CyclicLeibniz ℚ) (CyclicLeibniz ℚ) 1 :=
    (cochain1Equiv ℚ (CyclicLeibniz ℚ) (CyclicLeibniz ℚ)).symm LinearMap.id
  let x : CyclicLeibniz ℚ := (1, 0)
  have hδf₁ : ∀ a b : CyclicLeibniz ℚ,
      cochain2Equiv ℚ (CyclicLeibniz ℚ) (CyclicLeibniz ℚ)
        (leibnizCoboundary
          (ModifiedRotaBaxterRep.regular ℚ (CyclicLeibniz ℚ)
            isModifiedRotaBaxterOp_cyclicFstProj).toLeibnizBimodule 1 f) a b = ⁅a, b⁆ := by
    intro a b
    rw [cochain2Equiv_leibnizCoboundary_one]
    simp only [f, LinearEquiv.apply_symm_apply, LeibnizBimodule.d1_apply, LinearMap.id_coe, id_eq,
      ModifiedRotaBaxterRep.regular_lact_apply, ModifiedRotaBaxterRep.regular_ract_apply]
    abel
  have hδf₂ : ∀ a b : CyclicLeibniz ℚ,
      leibnizCoboundary
        (ModifiedRotaBaxterRep.regular ℚ (CyclicLeibniz ℚ)
          isModifiedRotaBaxterOp_cyclicFstProj).toLeibnizBimodule 1 f ![a, b] = ⁅a, b⁆ :=
    hδf₁
  refine ⟨f, x, x, ?_⟩
  have hxK : cyclicFstProj x = x := by
    rw [cyclicFstProj_apply]
    rfl
  have hsub : ∀ p q : CyclicLeibniz ℚ, p - q = CyclicLeibniz.mk (p.1 - q.1) (p.2 - q.2) :=
    fun _ _ ↦ rfl
  have hsmul : ∀ (c : ℚ) (p : CyclicLeibniz ℚ), c • p = CyclicLeibniz.mk (c * p.1) (c * p.2) :=
    fun _ _ ↦ rfl
  have h1 : cochain2Equiv ℚ (CyclicLeibniz ℚ) (CyclicLeibniz ℚ)
      (opCoboundary isModifiedRotaBaxterOp_cyclicFstProj
        (ModifiedRotaBaxterRep.regular ℚ (CyclicLeibniz ℚ) isModifiedRotaBaxterOp_cyclicFstProj) 1
        (phiMap isModifiedRotaBaxterOp_cyclicFstProj
          (ModifiedRotaBaxterRep.regular ℚ (CyclicLeibniz ℚ) isModifiedRotaBaxterOp_cyclicFstProj)
          1 f)) x x = (0, 0) := by
    rw [opCoboundary_phiMap, cochain2Equiv_phiMap_two]
    simp_rw [hδf₁, ModifiedRotaBaxterRep.regular_opV, hxK, CyclicLeibniz.bracket_def,
      cyclicFstProj_apply, hsub, hsmul]
    change CyclicLeibniz.mk _ _ = CyclicLeibniz.mk 0 0
    congr 1 <;> norm_num [x]
  have h2 : paperDisplayedPhi2
      (ModifiedRotaBaxterRep.regular ℚ (CyclicLeibniz ℚ) isModifiedRotaBaxterOp_cyclicFstProj)
      (leibnizCoboundary
        (ModifiedRotaBaxterRep.regular ℚ (CyclicLeibniz ℚ)
          isModifiedRotaBaxterOp_cyclicFstProj).toLeibnizBimodule 1 f) x x = (0, 1) := by
    dsimp only [paperDisplayedPhi2]
    simp_rw [hδf₂, ModifiedRotaBaxterRep.regular_opV, hxK, CyclicLeibniz.bracket_def,
      cyclicFstProj_apply, hsub, hsmul]
    change CyclicLeibniz.mk _ _ = CyclicLeibniz.mk 0 1
    congr 1 <;> norm_num [x]
  rw [h1, h2]
  intro h
  have := congrArg Prod.snd h
  norm_num at this

end Section32Counterexample

end Papers.arxiv_2211_09991
