module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawsan Khaskeia, Robert Shwartz,
   "Generalization of the basis theorem for the B-type Coxeter groups", arXiv:2205.00596,
   https://arxiv.org/abs/2205.00596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00596.ParabolicOGS
import Mathlib.Tactic.FinCases

/-!
# Alternating Parabolic–Sign Factorization and Coxeter Length in $B_n$

This module formalizes the unique alternating factorization
$\pi = u_1 \cdot v_1 \cdot u_2 \cdot v_2 \cdots v_{r-1} \cdot u_r$ of elements of `SignedPerm n`
($B_n$) into parabolic elements $u_j \in \dot{S}_n$ and longest sign-flips $v_j = \tau_{p_j}^{p_j}$,
together with the Coxeter length formulas for $\tau_k^{\pm k}$, $\dot{S}_n$, and $B_n$, from
Sections 4 and 5 of Sawsan Khaskeia and Robert Shwartz, *"Generalization of the basis theorem for
the B-type Coxeter groups"*, `arXiv:2205.00596v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_00596.BnAltFactorization`, `Papers.arxiv_2205_00596.bnAltProd`,
  `Papers.arxiv_2205_00596.BnAltFactorization.eval`,
  `Papers.arxiv_2205_00596.BnAltFactorization.IsValid`: carrier, evaluation, and support bounds.
* `Papers.arxiv_2205_00596.bnAltStep_neg_last`, `Papers.arxiv_2205_00596.bnAltStep_pos_at_gen`,
  `Papers.arxiv_2205_00596.bnAltStep_pos_between_gens`,
  `Papers.arxiv_2205_00596.bnAltFactorization`,
  `Papers.arxiv_2205_00596.existsUnique_bnAltFactorization`,
  `Papers.arxiv_2205_00596.bnAltFactorization_example_nine`: right-to-left peel decompositions,
  canonical alternating factorization, existence/uniqueness, and worked `SignedPerm 9` example.
* `Papers.arxiv_2205_00596.length_bnGenTau_zpow_neg_self`,
  `Papers.arxiv_2205_00596.length_bnGenTau_pow_self`,
  `Papers.arxiv_2205_00596.coxeterLength_eq_weighted_sum_of_mem_bnParabolicS`,
  `Papers.arxiv_2205_00596.coxeterLength_of_isBnAltFactorization`,
  `Papers.arxiv_2205_00596.coxeterLength_bnAltFactorization`,
  `Papers.arxiv_2205_00596.coxeterLength_altFactorization_example_five`: Coxeter length formulas
  on $\tau_k^{\pm k}$, $\dot{S}_n$, and $B_n$, and worked `SignedPerm 5` calculation.

## Source correspondence

*  (`main.tex:1297-1413`) and Example (`main.tex:1415-1469`): `BnAltFactorization`,
  `bnAltProd`, `BnAltFactorization.eval`, `BnAltFactorization.IsValid`, `bnAltStep_neg_last`,
  `bnAltStep_pos_at_gen`, `bnAltStep_pos_between_gens`, `bnAltFactorization`,
  `isValid_bnAltFactorization`, `eval_bnAltFactorization`, `eq_bnAltFactorization_iff`,
  `existsUnique_bnAltFactorization`, `bnAltFactorization_example_nine`.
*  (`main.tex:1487-1496`): `sum_range_two_mul_add_one`,
  `bnGenTau_zpow_neg_self_eq_wordProd_normalWord`, `length_bnGenTau_zpow_neg_self`,
  `length_bnGenTau_pow_self`, `sum_two_mul_sub_one_counterexample`.
*  (`main.tex:1498-1541`): `coxeterLength_eq_weighted_sum_of_mem_bnParabolicS`,
  `coxeterLength_eq_sum_bnCanonicalWord_of_mem_bnParabolicS`,
  `coxeterLength_eq_sum_bnOGSExp_of_mem_bnParabolicS`.
* Alternating Coxeter length (`main.tex:1548-1606`) and Example (`main.tex:1611-1631`):
  `length_mul_of_mem_parabolic_lt_of_bnCanonicalWord_ge`, `length_mul_bnGenTau_pow_self`,
  `coxeterLength_of_isBnAltFactorization`, `coxeterLength_bnAltFactorization`,
  `coxeterLength_repeated_v_counterexample`, `coxeterLength_altFactorization_example_five`.

## Formalization Notes

* In `arXiv:2205.00596v1`, Lemma 5.0.1 (, `main.tex:1488, 1495`) prints
  $\sum_{i=0}^{k-1} (2i - 1) = k^2$, whereas the normal-form factorization (`main.tex:1493`) has
  $2i + 1$ generators in block $i$. At $n = 1$, $k = 1$, $\sum_{i=0}^0 (2i - 1) = -1 \ne 1 =
  \ell(\tau_1^{-1})$ (`sum_two_mul_sub_one_counterexample`); `length_bnGenTau_zpow_neg_self` uses
  $2i + 1$.
* In `arXiv:2205.00596v1`, the informal ellipsis display of Theorem 5.0.3 (`main.tex:1550`)
  repeats $v_{r-1}$ twice ($\ell(u_r) + \ell(v_{r-1}) - \ell(u_{r-1}) - \ell(v_{r-1}) + \cdots$)
  instead of $-\ell(v_{r-2})$, whereas the proof (`main.tex:1601, 1605`) and Example 5.0.4
  (`main.tex:1624`) alternate over $v_{r-1}, \ldots, v_1$. On `SignedPerm 3` with $u_j = 1$ and
  pivots `[1, 2]`, $\ell(\tau_1^1 \tau_2^2) = 3$ while repeating $\ell(v_2)$ gives $0 \ne 3$
  (`coxeterLength_repeated_v_counterexample`).
-/

public section
namespace Papers.arxiv_2205_00596

private lemma finRange_take_succ {m k : ℕ} (hk : k < m) :
    (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), List.getElem_finRange]; rfl

/-! ### Alternating factorization structure and parabolic support lemmas -/

/-- Canonical OGS exponent tuple of `1 : SignedPerm n` is identically zero. -/
@[simp] theorem bnOGSExp_one (n : ℕ) (k : Fin n) : bnOGSExp (1 : SignedPerm n) k = 0 :=
  congrFun ((bnOGSExp_unique (i := fun _ ↦ 0)
    ((isBnOGSExp_iff _).mpr fun _ ↦ by omega) (by simp [bnOGSEval_def])).symm) k

/-- Sparse canonical OGS word of `1 : SignedPerm n` is `[]`. -/
@[simp] theorem bnCanonicalWord_one (n : ℕ) : bnCanonicalWord (1 : SignedPerm n) = [] :=
  (eq_bnCanonicalWord_iff.mpr ⟨isBnCanonicalWord_nil n, bnWordEval_nil n⟩).symm

/-- Equivalence between all canonical generator indices of `u` lying `≤ p` (resp. `≥ p`) and the
last (resp. first) generator index of `bnCanonicalWord u` when nonempty satisfying that bound. -/
theorem bnCanonicalWord_bounds_iff_head_getLast {n p : ℕ} (u : SignedPerm n) :
    ((∀ q ∈ bnCanonicalWord u, q.1 ≤ p) ↔
        ∀ h : bnCanonicalWord u ≠ [], ((bnCanonicalWord u).getLast h).1 ≤ p) ∧
      ((∀ q ∈ bnCanonicalWord u, p ≤ q.1) ↔
        ∀ h : bnCanonicalWord u ≠ [], p ≤ ((bnCanonicalWord u).head h).1) := by
  obtain ⟨hpw, _⟩ := (isBnCanonicalWord_iff n _).mp (isBnCanonicalWord_bnCanonicalWord u)
  set w := bnCanonicalWord u
  refine ⟨⟨fun h hne ↦ h _ (List.getLast_mem hne), fun h q hq ↦ ?_⟩,
    ⟨fun h hne ↦ h _ (List.head_mem hne), fun h q hq ↦ ?_⟩⟩
  · have hne : w ≠ [] := List.ne_nil_of_mem hq
    rw [← List.dropLast_append_getLast hne] at hpw hq; rw [List.pairwise_append] at hpw
    rcases List.mem_append.mp hq with hq₀ | hq₁
    · exact Nat.le_of_lt (lt_of_lt_of_le (hpw.2.2 q hq₀ _ (List.mem_singleton_self _)) (h hne))
    · rw [List.mem_singleton.mp hq₁]; exact h hne
  · cases hw_eq : w with
    | nil => simp [hw_eq] at hq
    | cons r rs =>
      have hne : w ≠ [] := by simp [hw_eq]
      have hpw' := List.pairwise_cons.mp (hw_eq ▸ hpw)
      have hhead : (w.head hne).1 = r.1 := by simp [hw_eq]
      rcases List.mem_cons.mp (hw_eq ▸ hq) with rfl | hq'
      · exact hhead ▸ h hne
      · exact le_trans (hhead ▸ h hne) (Nat.le_of_lt (hpw'.1 q hq'))

/-- Any sparse $\tau$-word whose generator indices are `≤ m` (`m ≤ n`) evaluates into the standard
parabolic subgroup $\dot{B}_m = \langle s_0, \ldots, s_{m-1} \rangle$. -/
theorem bnWordEval_mem_parabolic_lt {n m : ℕ} (hmn : m ≤ n) {w : List (ℕ × ℤ)}
    (hw : ∀ q ∈ w, q.1 ≤ m) :
    bnWordEval n w ∈ (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < m} := by
  induction w with
  | nil => rw [bnWordEval_nil]; exact Subgroup.one_mem _
  | cons q ws ih =>
    rw [bnWordEval_cons]
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (bnGenTau_mem_parabolic_lt hmn (hw q List.mem_cons_self)) _)
      (ih fun r hr ↦ hw r (List.mem_cons_of_mem _ hr))

/-- Any `u : SignedPerm n` whose canonical OGS generators all satisfy `q.1 ≤ m` (`m ≤ n`) belongs
to the standard parabolic subgroup $\dot{B}_m$. -/
theorem mem_parabolic_lt_of_bnCanonicalWord_le {n m : ℕ} (hmn : m ≤ n) {u : SignedPerm n}
    (hu : ∀ q ∈ bnCanonicalWord u, q.1 ≤ m) :
    u ∈ (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < m} :=
  bnWordEval_bnCanonicalWord u ▸ bnWordEval_mem_parabolic_lt hmn hu

/-- Evaluates the alternating product $u_1 \cdot \tau_{p_1}^{p_1} \cdot u_2 \cdots
\tau_{p_{r-1}}^{p_{r-1}} \cdot u_r$ from a list of factors `us` and pivot indices `ps`. -/
def bnAltProd (n : ℕ) : List (SignedPerm n) → List ℕ → SignedPerm n
  | [], _ => 1
  | u :: _, [] => u
  | u :: us, p :: ps => u * bnGenTau n p ^ p * bnAltProd n us ps

@[simp] theorem bnAltProd_nil (n : ℕ) (ps : List ℕ) : bnAltProd n [] ps = 1 := (rfl)
@[simp] theorem bnAltProd_cons_nil (n : ℕ) (u : SignedPerm n) (us : List (SignedPerm n)) :
    bnAltProd n (u :: us) [] = u := (rfl)
@[simp] theorem bnAltProd_cons_cons (n : ℕ) (u : SignedPerm n) (us : List (SignedPerm n))
    (p : ℕ) (ps : List ℕ) :
    bnAltProd n (u :: us) (p :: ps) = u * bnGenTau n p ^ p * bnAltProd n us ps := (rfl)

/-- Right-step append identity for `bnAltProd` when `us.length = ps.length + 1`. -/
theorem bnAltProd_append_singleton {n : ℕ} {us : List (SignedPerm n)} {ps : List ℕ}
    (hlen : us.length = ps.length + 1) (u : SignedPerm n) (p : ℕ) :
    bnAltProd n (us ++ [u]) (ps ++ [p]) = bnAltProd n us ps * bnGenTau n p ^ p * u := by
  induction ps generalizing us with
  | nil => rcases us with _ | ⟨u₀, _ | ⟨_, _⟩⟩ <;> simp_all
  | cons p₀ ps' ih =>
    rcases us with _ | ⟨u₀, us'⟩
    · simp at hlen
    · simp only [List.cons_append, bnAltProd_cons_cons,
        ih (us := us') (by simpa using hlen), mul_assoc]

/-- Alternating factorization data $u_1 \cdot v_1 \cdot u_2 \cdot v_2 \cdots v_{r-1} \cdot u_r$ in
`SignedPerm n`, storing `uFactors = [u_1, ..., u_r]` and `pivots = [p_1, ..., p_{r-1}]`. -/
@[ext] structure BnAltFactorization (n : ℕ) where
  /-- The parabolic $\dot{S}_n$-factors $u_1, \ldots, u_r$. -/
  uFactors : List (SignedPerm n)
  /-- The pivot indices $p_1 < \cdots < p_{r-1}$ specifying $v_j = \tau_{p_j}^{p_j}$. -/
  pivots : List ℕ

/-- Group element evaluated by `F : BnAltFactorization n`. -/
def BnAltFactorization.eval {n : ℕ} (F : BnAltFactorization n) : SignedPerm n :=
  bnAltProd n F.uFactors F.pivots

theorem BnAltFactorization.eval_def {n : ℕ} (F : BnAltFactorization n) :
    F.eval = bnAltProd n F.uFactors F.pivots := (rfl)

/-- Validity predicate for the canonical alternating factorization of $B_n$. -/
def BnAltFactorization.IsValid {n : ℕ} (F : BnAltFactorization n) : Prop :=
  F.uFactors.length = F.pivots.length + 1 ∧
    (∀ u ∈ F.uFactors, u ∈ bnParabolicS n) ∧
    (F.pivots.Pairwise (· < ·) ∧ ∀ p ∈ F.pivots, 1 ≤ p ∧ p ≤ n) ∧
    (∀ (j : ℕ) (hj : j < F.pivots.length) (hju : j < F.uFactors.length),
      ∀ q ∈ bnCanonicalWord (F.uFactors[j]), q.1 ≤ F.pivots[j]) ∧
    (∀ (j : ℕ), 0 < j → ∀ (hju : j < F.uFactors.length) (hjp : j - 1 < F.pivots.length),
      ∀ q ∈ bnCanonicalWord (F.uFactors[j]), F.pivots[j - 1] ≤ q.1)

theorem BnAltFactorization.isValid_iff {n : ℕ} (F : BnAltFactorization n) :
    F.IsValid ↔
      F.uFactors.length = F.pivots.length + 1 ∧
        (∀ u ∈ F.uFactors, u ∈ bnParabolicS n) ∧
        (F.pivots.Pairwise (· < ·) ∧ ∀ p ∈ F.pivots, 1 ≤ p ∧ p ≤ n) ∧
        (∀ (j : ℕ) (hj : j < F.pivots.length) (hju : j < F.uFactors.length),
          ∀ q ∈ bnCanonicalWord (F.uFactors[j]), q.1 ≤ F.pivots[j]) ∧
        (∀ (j : ℕ), 0 < j → ∀ (hju : j < F.uFactors.length) (hjp : j - 1 < F.pivots.length),
          ∀ q ∈ bnCanonicalWord (F.uFactors[j]), F.pivots[j - 1] ≤ q.1) := Iff.rfl

private lemma bnAltProd_mem_parabolic_lt {n m : ℕ} (hmn : m ≤ n) :
    ∀ (us : List (SignedPerm n)) (ps : List ℕ),
      (∀ u ∈ us, u ∈ (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < m}) →
      (∀ p ∈ ps, p ≤ m) →
      bnAltProd n us ps ∈ (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < m}
  | [], _, _, _ => Subgroup.one_mem _
  | u :: _, [], hu, _ => hu u List.mem_cons_self
  | u :: us, p :: ps, hu, hp =>
    Subgroup.mul_mem _
      (Subgroup.mul_mem _ (hu u List.mem_cons_self)
        (Subgroup.pow_mem _ (bnGenTau_mem_parabolic_lt hmn (hp p List.mem_cons_self)) p))
      (bnAltProd_mem_parabolic_lt hmn us ps
        (fun x hx ↦ hu x (List.mem_cons_of_mem _ hx))
        (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)))

private lemma isValid_prefix_of_append {n : ℕ} {us : List (SignedPerm n)} {ps : List ℕ}
    {u : SignedPerm n} {p : ℕ}
    (hF : (BnAltFactorization.mk (us ++ [u]) (ps ++ [p])).IsValid) :
    (BnAltFactorization.mk us ps).IsValid ∧ (1 ≤ p ∧ p ≤ n) ∧ (∀ q ∈ ps, q < p) ∧
      u ∈ bnParabolicS n ∧ (∀ q ∈ bnCanonicalWord u, p ≤ q.1) ∧
      bnAltProd n us ps ∈ (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < p} := by
  obtain ⟨hlen, hus, ⟨hpw, hpb⟩, hhi, hlo⟩ := hF
  dsimp only at hlen hus hpw hpb hhi hlo
  simp only [List.length_append, List.length_singleton] at hlen
  have hlen₀ : us.length = ps.length + 1 := by omega
  rw [List.pairwise_append] at hpw
  have hp_bounds : 1 ≤ p ∧ p ≤ n := hpb p (by simp)
  have hlt_p : ∀ q ∈ ps, q < p := fun q hq ↦ hpw.2.2 q hq p (List.mem_singleton_self p)
  have hu_mem : u ∈ bnParabolicS n := hus u (by simp)
  have hu_lo : ∀ q ∈ bnCanonicalWord u, p ≤ q.1 := fun q hq ↦ by
    have hj_u : us.length < (us ++ [u]).length := by simp
    have hj_p : us.length - 1 < (ps ++ [p]).length := by simp; omega
    have h1 := hlo us.length (by omega) hj_u hj_p q
    simp only [List.getElem_append_right (le_rfl : us.length ≤ us.length), Nat.sub_self,
      List.getElem_singleton] at h1
    have hps_eq : (ps ++ [p])[us.length - 1]'hj_p = p := by
      have hidx : us.length - 1 = ps.length := by omega
      simp [hidx]
    exact hps_eq ▸ h1 hq
  have hF₀ : (BnAltFactorization.mk us ps).IsValid := by
    refine ⟨hlen₀, fun x hx ↦ hus x (List.mem_append_left _ hx),
      ⟨hpw.1, fun q hq ↦ hpb q (List.mem_append_left _ hq)⟩, ?_, ?_⟩
    · intro j hj hju q hq; dsimp only at hj hju hq ⊢
      have h1 := hhi j (by simp; omega) (by simp; omega) q
      rw [List.getElem_append_left hju, List.getElem_append_left hj] at h1; exact h1 hq
    · intro j hj0 hju hjp q hq; dsimp only at hju hjp hq ⊢
      have h1 := hlo j hj0 (by simp; omega) (by simp; omega) q
      rw [List.getElem_append_left hju, List.getElem_append_left hjp] at h1; exact h1 hq
  refine ⟨hF₀, hp_bounds, hlt_p, hu_mem, hu_lo,
    bnAltProd_mem_parabolic_lt hp_bounds.2 us ps (fun x hx ↦ ?_)
      (fun q hq ↦ Nat.le_of_lt (hlt_p q hq))⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  refine mem_parabolic_lt_of_bnCanonicalWord_le hp_bounds.2 fun q hq ↦ ?_
  have h1 := hhi j (by simp; omega) (by simp; omega) q
  rw [List.getElem_append_left hj] at h1
  have hle := h1 hq
  by_cases hjp : j < ps.length
  · rw [List.getElem_append_left hjp] at hle
    exact le_trans hle (Nat.le_of_lt (hlt_p ps[j] (List.getElem_mem hjp)))
  · have hj_eq : j = ps.length := by omega
    simpa [hj_eq] using hle

/-! ### Prefix sign-flip commutation, parabolic splitting, and uniqueness -/

private lemma bnOneLine_prefixNeg_mul {n : ℕ} (p : ℕ) (x : SignedPerm n) (j : Fin n) :
    bnOneLine (SignedPerm.prefixNeg p * x) j =
      (if (j : ℕ) < p then -1 else 1) * bnOneLine x j := by
  have hp_val : bnOneLine (SignedPerm.prefixNeg (n := n) p) j =
      if (j : ℕ) < p then -(((j : ℕ) : ℤ) + 1) else ((j : ℕ) : ℤ) + 1 := by
    rw [bnOneLine_def, SignedPerm.prefixNeg_inv, SignedPerm.signedVal_prefixNeg]
  rw [bnOneLine_mul]
  have hneg : (bnOneLine (SignedPerm.prefixNeg (n := n) p) j < 0) ↔ (j : ℕ) < p := by
    rw [hp_val]; split_ifs <;> omega
  have habs : (bnOneLine (SignedPerm.prefixNeg (n := n) p) j).natAbs - 1 = (j : ℕ) := by
    rw [hp_val]; split_ifs with h <;> [rw [Int.natAbs_neg]; skip] <;> norm_cast
  have hfin : (⟨(bnOneLine (SignedPerm.prefixNeg (n := n) p) j).natAbs - 1,
      by have := natAbs_bnOneLine_bounds (SignedPerm.prefixNeg p) j; omega⟩ : Fin n) = j :=
    Fin.ext habs
  rw [hfin]
  by_cases hj : (j : ℕ) < p
  · simp [hj, hneg.mpr hj]
  · simp [hj, show ¬ bnOneLine (SignedPerm.prefixNeg p) j < 0 from fun h ↦ hj (hneg.mp h)]

private lemma prefixNeg_comm {n : ℕ} (p q : ℕ) :
    SignedPerm.prefixNeg (n := n) p * SignedPerm.prefixNeg q =
      SignedPerm.prefixNeg q * SignedPerm.prefixNeg p := by
  rw [eq_iff_forall_bnOneLine]; intro j
  rw [← mul_one (SignedPerm.prefixNeg p * SignedPerm.prefixNeg q),
    ← mul_one (SignedPerm.prefixNeg q * SignedPerm.prefixNeg p),
    mul_assoc, mul_assoc, bnOneLine_prefixNeg_mul, bnOneLine_prefixNeg_mul,
    bnOneLine_prefixNeg_mul, bnOneLine_prefixNeg_mul]; ring

private lemma prefixNeg_mul_prod_map {n : ℕ} (p : ℕ) (ps : List ℕ) :
    SignedPerm.prefixNeg (n := n) p * (ps.map (SignedPerm.prefixNeg (n := n))).prod =
      (ps.map (SignedPerm.prefixNeg (n := n))).prod * SignedPerm.prefixNeg p := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, prefixNeg_comm p q, mul_assoc, ih, ← mul_assoc]

private lemma prod_map_prefixNeg_mul_self {n : ℕ} (ps : List ℕ) :
    (ps.map (SignedPerm.prefixNeg (n := n))).prod *
      (ps.map (SignedPerm.prefixNeg (n := n))).prod = 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ← mul_assoc (ps.map _).prod, ← prefixNeg_mul_prod_map p ps,
      mul_assoc (SignedPerm.prefixNeg p), ih, mul_one, SignedPerm.prefixNeg_mul_self]

/-- Moving all sign-flip pivots $v_j = \tau_{p_j}^{p_j}$ to the left of a valid alternating
factorization separates `F.eval` into `(pivots.map prefixNeg).prod * uFactors.prod`. -/
theorem BnAltFactorization.eval_eq_prod_prefixNeg_mul_prod {n : ℕ} {F : BnAltFactorization n}
    (hF : F.IsValid) :
    F.eval = (F.pivots.map (SignedPerm.prefixNeg (n := n))).prod * F.uFactors.prod := by
  rcases F with ⟨us, ps⟩
  induction ps using List.reverseRecOn generalizing us with
  | nil =>
    obtain ⟨u₀, rfl⟩ := List.length_eq_one_iff.mp hF.1
    simp [BnAltFactorization.eval]
  | append_singleton ps' p ih =>
    have hlen : us.length = ps'.length + 2 := by simpa using hF.1
    have hne : us ≠ [] := by intro h; simp [h] at hlen
    obtain ⟨us', u_last, rfl⟩ : ∃ us' u_last, us = us' ++ [u_last] :=
      ⟨us.dropLast, us.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hlen' : us'.length = ps'.length + 1 := by simpa using hlen
    obtain ⟨hF₀, hp_b, -, -, -, hpara⟩ := isValid_prefix_of_append hF
    have ih₀ := ih us' hF₀
    dsimp only [BnAltFactorization.eval] at ih₀ ⊢
    rw [bnAltProd_append_singleton hlen', bnGenTau_pow_self hp_b.2,
      SignedPerm.commute_prefixNeg_of_mem_parabolic_lt hp_b.2 hpara, ih₀,
      List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      List.prod_append, List.prod_singleton, ← mul_assoc (SignedPerm.prefixNeg p),
      prefixNeg_mul_prod_map p ps', mul_assoc, mul_assoc]

private lemma bnOneLine_prod_prefixNeg_of_ge {n : ℕ} :
    ∀ (ps : List ℕ) (j : Fin n), (∀ q ∈ ps, q ≤ (j : ℕ)) →
      bnOneLine ((ps.map (SignedPerm.prefixNeg (n := n))).prod) j = ((j : ℕ) : ℤ) + 1
  | [], j, _ => bnOneLine_one j
  | p :: ps, j, hge => by
    simp only [List.map_cons, List.prod_cons, bnOneLine_prefixNeg_mul,
      not_lt.mpr (hge p List.mem_cons_self), ↓reduceIte, one_mul]
    exact bnOneLine_prod_prefixNeg_of_ge ps j fun q hq ↦ hge q (List.mem_cons_of_mem _ hq)

private lemma bnOneLine_prod_prefixNeg_append_neg {n : ℕ} {ps : List ℕ} {p : ℕ}
    (hp₁ : 1 ≤ p) (hpn : p ≤ n) (hlt : ∀ q ∈ ps, q < p) :
    bnOneLine (((ps ++ [p]).map (SignedPerm.prefixNeg (n := n))).prod) ⟨p - 1, by omega⟩ < 0 := by
  let j₀ : Fin n := ⟨p - 1, by omega⟩
  have hge : ∀ q ∈ ps, q ≤ (j₀ : ℕ) := fun q hq ↦ by have := hlt q hq; dsimp [j₀]; omega
  rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
    ← prefixNeg_mul_prod_map, bnOneLine_prefixNeg_mul, bnOneLine_prod_prefixNeg_of_ge ps j₀ hge]
  dsimp [j₀]; split_ifs <;> omega

private lemma le_last_of_neg_imp {n : ℕ} {ps₁ ps₂ : List ℕ} {p₁ p₂ : ℕ}
    (hp₁ : 1 ≤ p₁ ∧ p₁ ≤ n) (hlt₁ : ∀ q ∈ ps₁, q < p₁) (hlt₂ : ∀ q ∈ ps₂, q < p₂)
    (himp : ∀ j : Fin n,
      bnOneLine (((ps₁ ++ [p₁]).map (SignedPerm.prefixNeg (n := n))).prod) j < 0 →
        bnOneLine (((ps₂ ++ [p₂]).map (SignedPerm.prefixNeg (n := n))).prod) j < 0) :
    p₁ ≤ p₂ := by
  by_contra hnot
  let j₀ : Fin n := ⟨p₁ - 1, by omega⟩
  have hneg₂ := himp j₀ (bnOneLine_prod_prefixNeg_append_neg hp₁.1 hp₁.2 hlt₁)
  have hge₂ : ∀ q ∈ ps₂ ++ [p₂], q ≤ (j₀ : ℕ) := fun q hq ↦ by
    dsimp [j₀]
    rcases List.mem_append.mp hq with hq' | hq₂
    · have := hlt₂ q hq'; omega
    · rw [List.mem_singleton.mp hq₂]; omega
  have hpos₂ := bnOneLine_prod_prefixNeg_of_ge (ps₂ ++ [p₂]) j₀ hge₂; omega

private lemma eq_pivots_of_forall_bnOneLine_neg_iff {n : ℕ} :
    ∀ (ps₁ ps₂ : List ℕ),
      ps₁.Pairwise (· < ·) → (∀ p ∈ ps₁, 1 ≤ p ∧ p ≤ n) →
      ps₂.Pairwise (· < ·) → (∀ p ∈ ps₂, 1 ≤ p ∧ p ≤ n) →
      (∀ j : Fin n, bnOneLine ((ps₁.map (SignedPerm.prefixNeg (n := n))).prod) j < 0 ↔
        bnOneLine ((ps₂.map (SignedPerm.prefixNeg (n := n))).prod) j < 0) →
      ps₁ = ps₂ := by
  intro ps₁
  induction ps₁ using List.reverseRecOn with
  | nil =>
    intro ps₂ _ _ hpw₂ hb₂ hiff
    rcases ps₂.eq_nil_or_concat with rfl | ⟨ps₂', p₂, hps₂⟩
    · rfl
    · subst hps₂; rw [List.concat_eq_append] at hpw₂ hb₂ hiff; rw [List.pairwise_append] at hpw₂
      have hp₂ := hb₂ p₂ (by simp)
      have hneg₂ := bnOneLine_prod_prefixNeg_append_neg hp₂.1 hp₂.2
        fun q hq ↦ hpw₂.2.2 q hq p₂ (List.mem_singleton_self p₂)
      have hpos₁ : ¬ bnOneLine (([].map (SignedPerm.prefixNeg (n := n))).prod)
          ⟨p₂ - 1, by omega⟩ < 0 := by simp [bnOneLine_one]; omega
      exact absurd ((hiff _).mpr hneg₂) hpos₁
  | append_singleton ps₁' p₁ ih =>
    intro ps₂ hpw₁ hb₁ hpw₂ hb₂ hiff
    rw [List.pairwise_append] at hpw₁
    have hp₁ := hb₁ p₁ (by simp)
    have hlt₁ : ∀ q ∈ ps₁', q < p₁ := fun q hq ↦ hpw₁.2.2 q hq p₁ (List.mem_singleton_self p₁)
    rcases ps₂.eq_nil_or_concat with rfl | ⟨ps₂', p₂, hps₂⟩
    · have hneg₁ := bnOneLine_prod_prefixNeg_append_neg hp₁.1 hp₁.2 hlt₁
      have hpos₂ : ¬ bnOneLine (([].map (SignedPerm.prefixNeg (n := n))).prod)
          ⟨p₁ - 1, by omega⟩ < 0 := by simp [bnOneLine_one]; omega
      exact absurd ((hiff _).mp hneg₁) hpos₂
    · subst hps₂; rw [List.concat_eq_append] at hpw₂ hb₂ hiff ⊢; rw [List.pairwise_append] at hpw₂
      have hp₂ := hb₂ p₂ (by simp)
      have hlt₂ : ∀ q ∈ ps₂', q < p₂ := fun q hq ↦ hpw₂.2.2 q hq p₂ (List.mem_singleton_self p₂)
      have hp_eq : p₁ = p₂ := le_antisymm
        (le_last_of_neg_imp hp₁ hlt₁ hlt₂ fun j ↦ (hiff j).mp)
        (le_last_of_neg_imp hp₂ hlt₂ hlt₁ fun j ↦ (hiff j).mpr)
      subst hp_eq; suffices ps₁' = ps₂' by rw [this]
      refine ih ps₂' hpw₁.1 (fun q hq ↦ hb₁ q (List.mem_append_left _ hq))
        hpw₂.1 (fun q hq ↦ hb₂ q (List.mem_append_left _ hq)) fun j ↦ ?_
      have hj := hiff j
      rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        ← prefixNeg_mul_prod_map, bnOneLine_prefixNeg_mul,
        List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        ← prefixNeg_mul_prod_map, bnOneLine_prefixNeg_mul] at hj
      have hne₁ := bnOneLine_ne_zero ((ps₁'.map (SignedPerm.prefixNeg (n := n))).prod) j
      have hne₂ := bnOneLine_ne_zero ((ps₂'.map (SignedPerm.prefixNeg (n := n))).prod) j
      by_cases hlt : (j : ℕ) < p₁ <;> simp only [hlt, ↓reduceIte] at hj <;> omega

private lemma bnOGSExp_eq_zero_of_canonicalWord_le {n p : ℕ} {u : SignedPerm n}
    (hu : ∀ q ∈ bnCanonicalWord u, q.1 ≤ p) {k : Fin n} (hk : p < (k : ℕ) + 1) :
    bnOGSExp u k = 0 := by
  by_contra hne
  have := hu ((k : ℕ) + 1, bnOGSExp u k) (mem_bnCanonicalWord_iff.mpr ⟨k, rfl, rfl, hne⟩); omega

private lemma bnOGSExp_eq_zero_of_canonicalWord_ge {n p : ℕ} {w : SignedPerm n}
    (hw : ∀ q ∈ bnCanonicalWord w, p ≤ q.1) {k : Fin n} (hk : (k : ℕ) + 1 < p) :
    bnOGSExp w k = 0 := by
  by_contra hne
  have := hw ((k : ℕ) + 1, bnOGSExp w k) (mem_bnCanonicalWord_iff.mpr ⟨k, rfl, rfl, hne⟩); omega

private lemma take_bnOGSExp_bounds {n : ℕ} {u : SignedPerm n} (hu : u ∈ bnParabolicS n)
    (K : ℕ) (hK : K ≤ n) :
    -(K : ℤ) ≤ (((List.finRange n).take K).map (bnOGSExp u)).sum ∧
      (((List.finRange n).take K).map (bnOGSExp u)).sum ≤ 0 := by
  obtain ⟨_, hsum, hpre⟩ := (isBnParabolicSExp_iff n _).mp (mem_bnParabolicS_iff_bnOGSExp.mp hu)
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · simp
  · rcases eq_or_lt_of_le hK with rfl | hKlt
    · rw [List.take_of_length_le (by simp), ← Fin.sum_univ_def, hsum]; omega
    · exact hpre K hK0 hKlt

private lemma sum_take_eq_zero_of_lt {n M : ℕ} {e : Fin n → ℤ}
    (he : ∀ k : Fin n, (k : ℕ) < M → e k = 0) :
    (((List.finRange n).take M).map e).sum = 0 :=
  List.sum_eq_zero fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hk
    simp only [List.length_take, List.length_finRange] at hidx
    rw [List.getElem_take, List.getElem_finRange]; exact he _ (by dsimp; omega)

private lemma sum_drop_eq_zero_of_ge {n M : ℕ} {e : Fin n → ℤ}
    (he : ∀ k : Fin n, M ≤ (k : ℕ) → e k = 0) :
    (((List.finRange n).drop M).map e).sum = 0 :=
  List.sum_eq_zero fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hk
    rw [List.getElem_drop, List.getElem_finRange]; exact he _ (by dsimp; omega)

private lemma bnOGSEval_add_of_split {n p : ℕ} (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    {e₁ e₂ : Fin n → ℤ} (he₁ : ∀ k : Fin n, p < (k : ℕ) + 1 → e₁ k = 0)
    (he₂ : ∀ k : Fin n, (k : ℕ) + 1 < p → e₂ k = 0) :
    bnOGSEval n (fun k ↦ e₁ k + e₂ k) = bnOGSEval n e₁ * bnOGSEval n e₂ := by
  have hsplit_list : List.finRange n =
      (List.finRange n).take (p - 1) ++ [⟨p - 1, by omega⟩] ++ (List.finRange n).drop p := by
    rw [← finRange_take_succ (by omega), show p - 1 + 1 = p by omega, List.take_append_drop]
  have htake_e₂ : ∀ k ∈ (List.finRange n).take (p - 1), e₂ k = 0 := fun k hk ↦ by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hk
    simp only [List.length_take, List.length_finRange] at hidx
    rw [List.getElem_take, List.getElem_finRange]; exact he₂ _ (by dsimp; omega)
  have hdrop_e₁ : ∀ k ∈ (List.finRange n).drop p, e₁ k = 0 := fun k hk ↦ by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hk
    rw [List.getElem_drop, List.getElem_finRange]; exact he₁ _ (by dsimp; omega)
  let f (e : Fin n → ℤ) (k : Fin n) := bnGenTau n ((k : ℕ) + 1) ^ e k
  have hp₁_drop : (((List.finRange n).drop p).map (f e₁)).prod = 1 :=
    List.prod_eq_one fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; simp [f, hdrop_e₁ k hk]
  have hp₂_take : (((List.finRange n).take (p - 1)).map (f e₂)).prod = 1 :=
    List.prod_eq_one fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; simp [f, htake_e₂ k hk]
  have hs_take : ((List.finRange n).take (p - 1)).map (f fun k ↦ e₁ k + e₂ k) =
      ((List.finRange n).take (p - 1)).map (f e₁) :=
    List.map_congr_left fun k hk ↦ by dsimp [f]; rw [htake_e₂ k hk, add_zero]
  have hs_drop : ((List.finRange n).drop p).map (f fun k ↦ e₁ k + e₂ k) =
      ((List.finRange n).drop p).map (f e₂) :=
    List.map_congr_left fun k hk ↦ by dsimp [f]; rw [hdrop_e₁ k hk, zero_add]
  rw [bnOGSEval_def, bnOGSEval_def, bnOGSEval_def]
  change ((List.finRange n).map (f fun k ↦ e₁ k + e₂ k)).prod =
    ((List.finRange n).map (f e₁)).prod * ((List.finRange n).map (f e₂)).prod
  rw [hsplit_list]
  simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
    hs_take, hs_drop, hp₁_drop, hp₂_take, mul_one, one_mul]
  dsimp only [f]; rw [zpow_add]; simp only [mul_assoc]

private lemma bnOGSExp_mul_of_split_at_pivot {n p : ℕ} (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    {u w : SignedPerm n} (hu_mem : u ∈ bnParabolicS n) (hw_mem : w ∈ bnParabolicS n)
    (hu : ∀ q ∈ bnCanonicalWord u, q.1 ≤ p) (hw : ∀ q ∈ bnCanonicalWord w, p ≤ q.1) :
    bnOGSExp (u * w) = fun k ↦ bnOGSExp u k + bnOGSExp w k := by
  obtain ⟨hu_val, hu_sum, _⟩ :=
    (isBnParabolicSExp_iff n _).mp (mem_bnParabolicS_iff_bnOGSExp.mp hu_mem)
  obtain ⟨hw_val, _, _⟩ := (isBnParabolicSExp_iff n _).mp (mem_bnParabolicS_iff_bnOGSExp.mp hw_mem)
  have hu_val' := (isBnOGSExp_iff _).mp hu_val; have hw_val' := (isBnOGSExp_iff _).mp hw_val
  have he₁ : ∀ k : Fin n, p < (k : ℕ) + 1 → bnOGSExp u k = 0 :=
    fun _ ↦ bnOGSExp_eq_zero_of_canonicalWord_le hu
  have he₂ : ∀ k : Fin n, (k : ℕ) + 1 < p → bnOGSExp w k = 0 :=
    fun _ ↦ bnOGSExp_eq_zero_of_canonicalWord_ge hw
  let k₀ : Fin n := ⟨p - 1, by omega⟩
  have hu_k₀_nonneg : 0 ≤ bnOGSExp u k₀ := by
    have hdrop0 := sum_drop_eq_zero_of_ge (M := p) (e := bnOGSExp u) fun k hk ↦ he₁ k (by omega)
    have htot : (((List.finRange n).take p).map (bnOGSExp u)).sum +
        (((List.finRange n).drop p).map (bnOGSExp u)).sum = 0 := by
      rw [← List.sum_append, ← List.map_append, List.take_append_drop, ← Fin.sum_univ_def, hu_sum]
    have htake_p : (List.finRange n).take p = (List.finRange n).take (p - 1) ++ [k₀] := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega]
      exact finRange_take_succ (by omega)
    rw [hdrop0, add_zero, htake_p, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton] at htot
    have hb := (take_bnOGSExp_bounds hu_mem (p - 1) (by omega)).2; omega
  have hw_k₀_nonpos : bnOGSExp w k₀ ≤ 0 := by
    have htake0 := sum_take_eq_zero_of_lt (M := p - 1) (e := bnOGSExp w)
      fun k hk ↦ he₂ k (by omega)
    have htake_p : (((List.finRange n).take p).map (bnOGSExp w)).sum = bnOGSExp w k₀ := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, finRange_take_succ (by omega)]
      rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, htake0,
        zero_add]
    have hb := (take_bnOGSExp_bounds hw_mem p hpn).2; omega
  symm
  refine bnOGSExp_unique ((isBnOGSExp_iff _).mpr fun k ↦ ?_) ?_
  · rcases lt_trichotomy ((k : ℕ) + 1) p with hlt | heq | hgt
    · rw [he₂ k hlt, add_zero]; exact hu_val' k
    · obtain rfl : k = k₀ := Fin.ext (by dsimp [k₀]; omega)
      have hb₁ := hu_val' k₀; have hb₂ := hw_val' k₀
      have hk₀ : (k₀ : ℕ) = p - 1 := rfl
      omega
    · rw [he₁ k hgt, zero_add]; exact hw_val' k
  · rw [bnOGSEval_add_of_split hp₁ hpn he₁ he₂, bnOGSEval_bnOGSExp, bnOGSEval_bnOGSExp]

private lemma prod_uFactors_props {n : ℕ} :
    ∀ (ps : List ℕ) (us : List (SignedPerm n)) (p₀ : ℕ) (hlen : us.length = ps.length + 1),
      (∀ u ∈ us, u ∈ bnParabolicS n) → ps.Pairwise (· < ·) →
      (∀ p ∈ ps, p₀ ≤ p ∧ 1 ≤ p ∧ p ≤ n) →
      (∀ (j : ℕ) (hj : j < ps.length) (hju : j < us.length),
        ∀ q ∈ bnCanonicalWord (us[j]), q.1 ≤ ps[j]) →
      (∀ (j : ℕ), 0 < j → ∀ (hju : j < us.length) (hjp : j - 1 < ps.length),
        ∀ q ∈ bnCanonicalWord (us[j]), ps[j - 1] ≤ q.1) →
      (∀ q ∈ bnCanonicalWord (us[0]'(by omega)), p₀ ≤ q.1) →
      us.prod ∈ bnParabolicS n ∧ ∀ q ∈ bnCanonicalWord us.prod, p₀ ≤ q.1
  | [], us, p₀, hlen, hus, _, _, _, _, h0 => by
    obtain ⟨u₀, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨by simpa using hus u₀ List.mem_cons_self, by simpa using h0⟩
  | p :: ps', us, p₀, hlen, hus, hpw, hpb, hhi, hlo, h0 => by
    rcases us with _ | ⟨u₀, us'⟩
    · simp at hlen
    · rw [List.pairwise_cons] at hpw
      obtain ⟨_, hp₁, hpn⟩ := hpb p List.mem_cons_self
      have hlen' : us'.length = ps'.length + 1 := by simpa using hlen
      have hu₀_mem : u₀ ∈ bnParabolicS n := hus u₀ List.mem_cons_self
      have hu₀_hi : ∀ q ∈ bnCanonicalWord u₀, q.1 ≤ p := hhi 0 (by simp) (by simp)
      obtain ⟨hprod'_mem, hprod'_lo⟩ := prod_uFactors_props ps' us' p hlen'
        (fun x hx ↦ hus x (List.mem_cons_of_mem _ hx)) hpw.2
        (fun q hq ↦ ⟨Nat.le_of_lt (hpw.1 q hq), (hpb q (List.mem_cons_of_mem _ hq)).2⟩)
        (fun j hj hju ↦ hhi (j + 1) (by simp; omega) (by simp; omega))
        (fun j hj0 hju hjp ↦ by
          rcases j with _ | m
          · omega
          · exact hlo (m + 2) (by omega) (by simp; omega) (by simp; omega))
        (hlo 1 (by omega) (by simp; omega) (by simp))
      refine ⟨Subgroup.mul_mem _ hu₀_mem hprod'_mem, fun q hq ↦ ?_⟩
      obtain ⟨k, hp1, -, hne⟩ := mem_bnCanonicalWord_iff.mp hq
      rw [List.prod_cons, bnOGSExp_mul_of_split_at_pivot hp₁ hpn hu₀_mem hprod'_mem
        hu₀_hi hprod'_lo] at hne
      dsimp only [List.getElem_cons_zero] at h0
      dsimp only at hne; rw [hp1]; by_contra hlt
      rw [bnOGSExp_eq_zero_of_canonicalWord_ge h0 (k := k) (by omega),
        bnOGSExp_eq_zero_of_canonicalWord_ge hprod'_lo (k := k) (by omega), add_zero] at hne
      exact hne rfl

private lemma isValid_cons_tail {n p : ℕ} {u : SignedPerm n} {us : List (SignedPerm n)}
    {ps : List ℕ} (hF : (BnAltFactorization.mk (u :: us) (p :: ps)).IsValid) :
    (BnAltFactorization.mk us ps).IsValid := by
  obtain ⟨hlen, hus, ⟨hpw, hpb⟩, hhi, hlo⟩ := hF
  dsimp only at hlen hus hpw hpb hhi hlo; rw [List.pairwise_cons] at hpw
  refine ⟨by simpa using hlen, fun x hx ↦ hus x (List.mem_cons_of_mem _ hx),
    ⟨hpw.2, fun q hq ↦ hpb q (List.mem_cons_of_mem _ hq)⟩,
    fun j hj hju ↦ hhi (j + 1) (by simp; omega) (by simp; omega), fun j hj0 hju hjp ↦ ?_⟩
  dsimp only at hju hjp; rcases j with _ | m
  · omega
  · exact hlo (m + 2) (by omega) (by simp; omega) (by simp; omega)

private lemma eq_uFactors_of_prod_eq {n : ℕ} :
    ∀ (ps : List ℕ) (us₁ us₂ : List (SignedPerm n)),
      (BnAltFactorization.mk us₁ ps).IsValid → (BnAltFactorization.mk us₂ ps).IsValid →
      us₁.prod = us₂.prod → us₁ = us₂
  | [], us₁, us₂, hF₁, hF₂, hprod => by
    obtain ⟨u₁, rfl⟩ := List.length_eq_one_iff.mp hF₁.1
    obtain ⟨u₂, rfl⟩ := List.length_eq_one_iff.mp hF₂.1
    simpa using hprod
  | p :: ps', us₁, us₂, hF₁, hF₂, hprod => by
    rcases us₁ with _ | ⟨u₁, us₁'⟩
    · have h1 := hF₁.1; simp at h1
    · rcases us₂ with _ | ⟨u₂, us₂'⟩
      · have h2 := hF₂.1; simp at h2
      · have hF₁' := isValid_cons_tail hF₁; have hF₂' := isValid_cons_tail hF₂
        obtain ⟨hlen₁, hus₁, ⟨hpw, hpb⟩, hhi₁, hlo₁⟩ := hF₁
        obtain ⟨hlen₂, hus₂, -, hhi₂, hlo₂⟩ := hF₂
        dsimp only at hus₁ hpw hpb hhi₁ hlo₁ hus₂ hhi₂ hlo₂
        simp only [List.length_cons] at hlen₁ hlen₂; rw [List.pairwise_cons] at hpw
        have hp_b := hpb p List.mem_cons_self
        have hpb' : ∀ q ∈ ps', p ≤ q ∧ 1 ≤ q ∧ q ≤ n := fun q hq ↦
          ⟨Nat.le_of_lt (hpw.1 q hq), hpb q (List.mem_cons_of_mem _ hq)⟩
        obtain ⟨hw₁_mem, hw₁_lo⟩ := prod_uFactors_props ps' us₁' p hF₁'.1 hF₁'.2.1 hpw.2 hpb'
          hF₁'.2.2.2.1 hF₁'.2.2.2.2 (hlo₁ 1 (by omega) (by simp; omega) (by simp))
        obtain ⟨hw₂_mem, hw₂_lo⟩ := prod_uFactors_props ps' us₂' p hF₂'.1 hF₂'.2.1 hpw.2 hpb'
          hF₂'.2.2.2.1 hF₂'.2.2.2.2 (hlo₂ 1 (by omega) (by simp; omega) (by simp))
        have hu₁_mem := hus₁ u₁ List.mem_cons_self; have hu₂_mem := hus₂ u₂ List.mem_cons_self
        have hu₁_hi : ∀ q ∈ bnCanonicalWord u₁, q.1 ≤ p := hhi₁ 0 (by simp) (by simp)
        have hu₂_hi : ∀ q ∈ bnCanonicalWord u₂, q.1 ≤ p := hhi₂ 0 (by simp) (by simp)
        simp only [List.prod_cons] at hprod
        have hexp_eq : (fun k ↦ bnOGSExp u₁ k + bnOGSExp us₁'.prod k) =
            (fun k ↦ bnOGSExp u₂ k + bnOGSExp us₂'.prod k) := by
          rw [← bnOGSExp_mul_of_split_at_pivot hp_b.1 hp_b.2 hu₁_mem hw₁_mem hu₁_hi hw₁_lo,
            ← bnOGSExp_mul_of_split_at_pivot hp_b.1 hp_b.2 hu₂_mem hw₂_mem hu₂_hi hw₂_lo, hprod]
        have hexp_u : bnOGSExp u₁ = bnOGSExp u₂ := by
          have hlt_eq : ∀ k : Fin n, (k : ℕ) + 1 < p → bnOGSExp u₁ k = bnOGSExp u₂ k :=
            fun k hk ↦ by
              have hc := congrFun hexp_eq k
              rwa [bnOGSExp_eq_zero_of_canonicalWord_ge hw₁_lo hk,
                bnOGSExp_eq_zero_of_canonicalWord_ge hw₂_lo hk, add_zero, add_zero] at hc
          have hgt_eq : ∀ k : Fin n, p < (k : ℕ) + 1 → bnOGSExp u₁ k = bnOGSExp u₂ k :=
            fun k hk ↦ by
              rw [bnOGSExp_eq_zero_of_canonicalWord_le hu₁_hi hk,
                bnOGSExp_eq_zero_of_canonicalWord_le hu₂_hi hk]
          ext k; rcases lt_trichotomy ((k : ℕ) + 1) p with hlt | heq | hgt
          · exact hlt_eq k hlt
          · have hsum₁ := ((isBnParabolicSExp_iff n _).mp
              (mem_bnParabolicS_iff_bnOGSExp.mp hu₁_mem)).2.1
            have hsum₂ := ((isBnParabolicSExp_iff n _).mp
              (mem_bnParabolicS_iff_bnOGSExp.mp hu₂_mem)).2.1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum₁ hsum₂
            have herase_eq : ∑ j ∈ Finset.univ.erase k, bnOGSExp u₁ j =
                ∑ j ∈ Finset.univ.erase k, bnOGSExp u₂ j :=
              Finset.sum_congr rfl fun j hj ↦ by
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)) with h1 | h2
                · exact hlt_eq j (by omega)
                · exact hgt_eq j (by omega)
            omega
          · exact hgt_eq k hgt
        have hu_eq : u₁ = u₂ := by
          rw [← bnOGSEval_bnOGSExp u₁, ← bnOGSEval_bnOGSExp u₂, hexp_u]
        subst hu_eq
        rw [eq_uFactors_of_prod_eq ps' us₁' us₂' hF₁' hF₂' (mul_left_cancel hprod)]

/-- Uniqueness of valid alternating factorizations evaluating to the same element of $B_n$. -/
theorem BnAltFactorization.eq_of_isValid_of_eval_eq {n : ℕ} {F₁ F₂ : BnAltFactorization n}
    (h₁ : F₁.IsValid) (h₂ : F₂.IsValid) (heval : F₁.eval = F₂.eval) : F₁ = F₂ := by
  have hdec₁ := F₁.eval_eq_prod_prefixNeg_mul_prod h₁
  have hdec₂ := F₂.eval_eq_prod_prefixNeg_mul_prod h₂
  have hU₁ : F₁.uFactors.prod ∈ bnParabolicS n := Subgroup.list_prod_mem _ h₁.2.1
  have hU₂ : F₂.uFactors.prod ∈ bnParabolicS n := Subgroup.list_prod_mem _ h₂.2.1
  have hneg_iff : ∀ (ps : List ℕ) (U : SignedPerm n), U ∈ bnParabolicS n →
      ∀ j : Fin n, bnOneLine ((ps.map (SignedPerm.prefixNeg (n := n))).prod * U) j < 0 ↔
        bnOneLine ((ps.map (SignedPerm.prefixNeg (n := n))).prod) j < 0 := by
    intro ps U hU j; set V := (ps.map (SignedPerm.prefixNeg (n := n))).prod
    rw [bnOneLine_mul]
    have hpos := mem_bnParabolicS_iff_bnOneLine_pos.mp hU
      ⟨(bnOneLine V j).natAbs - 1, by have := natAbs_bnOneLine_bounds V j; omega⟩
    have hne := bnOneLine_ne_zero V j; split_ifs <;> omega
  have hpiv : F₁.pivots = F₂.pivots :=
    eq_pivots_of_forall_bnOneLine_neg_iff F₁.pivots F₂.pivots h₁.2.2.1.1 h₁.2.2.1.2
      h₂.2.2.1.1 h₂.2.2.1.2 fun j ↦ by
        rw [← hneg_iff F₁.pivots F₁.uFactors.prod hU₁ j, ← hdec₁, heval, hdec₂,
          hneg_iff F₂.pivots F₂.uFactors.prod hU₂ j]
  have hprod_eq : F₁.uFactors.prod = F₂.uFactors.prod := by
    have heq := hdec₁.symm.trans (heval.trans hdec₂); rw [hpiv] at heq; exact mul_left_cancel heq
  exact BnAltFactorization.ext
    (eq_uFactors_of_prod_eq F₂.pivots _ _ (hpiv ▸ h₁) h₂ hprod_eq) hpiv

/-! ### Explicit right-to-left peel lemmas and canonical construction of `bnAltFactorization` -/

/-- Right-to-left peel step for a negative trailing exponent (`-k_m ≤ i_{k_m} < 0`): peeling
$u_r = 1$ and $v_{r-1} = \tau_{k_m}^{k_m}$ from $\tau_{k_m}^{i_{k_m}}$ leaves
$0 \le i_{k_m} + k_m < k_m$. -/
theorem bnAltStep_neg_last {n km : ℕ} {ikm : ℤ} (hkm : km ≤ n)
    (hlo : -(km : ℤ) ≤ ikm) (hneg : ikm < 0) :
    bnGenTau n km ^ ikm = bnGenTau n km ^ (ikm + km) * bnGenTau n km ^ km * 1 ∧
      0 ≤ ikm + km ∧ ikm + km < km ∧ (1 : SignedPerm n) ∈ bnParabolicS n := by
  refine ⟨?_, by omega, by omega, Subgroup.one_mem _⟩
  rw [mul_one, bnGenTau_pow_self hkm, ← bnGenTau_zpow_neg_self hkm, ← zpow_add,
    show ikm + (km : ℤ) + -(km : ℤ) = ikm by ring]

/-- Right-to-left peel step at generator index $k_x$ (`ρ_{x+1} ≤ k_x ≤ i_{k_x} + ρ_{x+1}`):
peeling $u_r = \tau_{k_x}^{-\rho_{x+1}} \cdot \mathrm{bnWordEval}\; w_{\mathrm{suf}} \in \dot{S}_n$
and $v_{r-1} = \tau_{k_x}^{k_x}$ leaves exponent $0 \le i_{k_x} + \rho_{x+1} - k_x < k_x$. -/
theorem bnAltStep_pos_at_gen {n kx : ℕ} {ikx : ℤ} {wsuf : List (ℕ × ℤ)}
    (hcan : IsBnCanonicalWord n ((kx, ikx) :: wsuf))
    (hwsuf_drop : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr : r < wsuf.length),
      0 ≤ ((wsuf.drop r).map Prod.snd).sum ∧ ((wsuf.drop r).map Prod.snd).sum ≤ (wsuf[r - 1]).1)
    (hrho_nonneg : 0 ≤ (wsuf.map Prod.snd).sum) (hrho_le : (wsuf.map Prod.snd).sum ≤ kx)
    (hrho_cross : (kx : ℤ) ≤ ikx + (wsuf.map Prod.snd).sum) :
    let rho := (wsuf.map Prod.snd).sum
    let ur := bnGenTau n kx ^ (-rho) * bnWordEval n wsuf
    bnGenTau n kx ^ ikx * bnWordEval n wsuf =
        bnGenTau n kx ^ (ikx + rho - kx) * bnGenTau n kx ^ kx * ur ∧
      0 ≤ ikx + rho - kx ∧ ikx + rho - kx < kx ∧ ur ∈ bnParabolicS n := by
  dsimp only
  obtain ⟨hpw_all, hmem_all⟩ := (isBnCanonicalWord_iff n _).mp hcan
  rw [List.pairwise_cons] at hpw_all
  obtain ⟨hkx₁, hkxn, _, hikx_hi, _⟩ := hmem_all (kx, ikx) List.mem_cons_self
  have hwsuf_can : IsBnCanonicalWord n wsuf := (isBnCanonicalWord_iff n wsuf).mpr
    ⟨hpw_all.2, fun q hq ↦ hmem_all q (List.mem_cons_of_mem _ hq)⟩
  set rho := (wsuf.map Prod.snd).sum
  refine ⟨?_, by omega, by omega, ?_⟩
  · conv_rhs => rw [← zpow_natCast (bnGenTau n kx) kx, ← zpow_add, ← mul_assoc, ← zpow_add,
      show ikx + rho - (kx : ℤ) + (kx : ℤ) + -rho = ikx by ring]
  · by_cases hrho0 : rho = 0
    · rw [hrho0, neg_zero, zpow_zero, one_mul]
      rcases wsuf with _ | ⟨q, qs⟩
      · rw [bnWordEval_nil]; exact Subgroup.one_mem _
      · have hq_b := hmem_all q (List.mem_cons_of_mem _ List.mem_cons_self)
        have hhead_neg : q.2 < 0 := by
          rcases qs with _ | ⟨q₂, qs₂⟩
          · exact absurd (by simpa [rho] using hrho0 : q.2 = 0) hq_b.2.2.2.2
          · have hb : 0 ≤ ((q₂ :: qs₂).map Prod.snd).sum := (hwsuf_drop 1 le_rfl (by simp)).1
            have hsum : q.2 + ((q₂ :: qs₂).map Prod.snd).sum = 0 := by simpa [rho] using hrho0
            have := hq_b.2.2.2.2; omega
        exact bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord
          ((isBnParabolicSWord_iff n _).mpr ⟨⟨hwsuf_can, fun _ ↦ hhead_neg⟩, hrho0, hwsuf_drop⟩)
    · let wfull : List (ℕ × ℤ) := (kx, -rho) :: wsuf
      have hw_can : IsBnCanonicalWord n wfull := (isBnCanonicalWord_iff n wfull).mpr
        ⟨List.pairwise_cons.mpr ⟨fun q hq ↦ hpw_all.1 q hq, hpw_all.2⟩, fun q hq ↦ by
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨hkx₁, hkxn, by omega, by omega, by omega⟩
          · exact hmem_all q (List.mem_cons_of_mem _ hq')⟩
      have hw_par : IsBnParabolicSWord n wfull := (isBnParabolicSWord_iff n wfull).mpr
        ⟨⟨hw_can, fun _ ↦ by dsimp [wfull]; omega⟩, by simp [wfull, rho], fun r hr1 hr ↦ by
          rcases r with _ | _ | m'
          · omega
          · exact ⟨by simpa [wfull, rho] using hrho_nonneg, by simpa [wfull, rho] using hrho_le⟩
          · simpa [wfull] using hwsuf_drop (m' + 1) (by omega) (by simpa [wfull] using hr)⟩
      simpa [wfull] using bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord hw_par

/-- Right-to-left peel step between generator indices (`1 ≤ ρ_x < k_x`): peeling
$u_r = \tau_{\rho_x}^{-\rho_x} \cdot \mathrm{bnWordEval}\; w_{\mathrm{suf}} \in \dot{S}_n$ and
$v_{r-1} = \tau_{\rho_x}^{\rho_x}$ at pivot $p = \rho_x$ consumes $w_{\mathrm{suf}}$ completely. -/
theorem bnAltStep_pos_between_gens {n : ℕ} {wsuf : List (ℕ × ℤ)}
    (hwsuf_can : IsBnCanonicalWord n wsuf)
    (hwsuf_drop : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr : r < wsuf.length),
      0 ≤ ((wsuf.drop r).map Prod.snd).sum ∧ ((wsuf.drop r).map Prod.snd).sum ≤ (wsuf[r - 1]).1)
    (hrho_pos : 1 ≤ (wsuf.map Prod.snd).sum)
    (hrho_lt : ∀ h : wsuf ≠ [], (wsuf.map Prod.snd).sum < (wsuf.head h).1) :
    let rho := (wsuf.map Prod.snd).sum
    let p := rho.toNat
    let ur := bnGenTau n p ^ (-rho) * bnWordEval n wsuf
    bnWordEval n wsuf = bnGenTau n p ^ p * ur ∧ 1 ≤ p ∧ p ≤ n ∧ ur ∈ bnParabolicS n := by
  dsimp only
  set rho := (wsuf.map Prod.snd).sum; set p := rho.toNat
  have hne : wsuf ≠ [] := by intro h; simp [h, rho] at hrho_pos
  obtain ⟨hpw, hmem⟩ := (isBnCanonicalWord_iff n wsuf).mp hwsuf_can
  have hhead_b := hmem (wsuf.head hne) (List.head_mem hne); have hlt_head := hrho_lt hne
  have hp_cast : (p : ℤ) = rho := Int.toNat_of_nonneg (by omega)
  have hp₁ : 1 ≤ p := by omega
  have hpn : p ≤ n := by omega
  refine ⟨?_, hp₁, hpn, ?_⟩
  · rw [← zpow_natCast (bnGenTau n p) p, hp_cast, ← mul_assoc, ← zpow_add, add_neg_cancel,
      zpow_zero, one_mul]
  · let wfull : List (ℕ × ℤ) := (p, -rho) :: wsuf
    have hw_can : IsBnCanonicalWord n wfull := (isBnCanonicalWord_iff n wfull).mpr
      ⟨List.pairwise_cons.mpr ⟨fun q hq ↦ by
          cases hwsuf_eq : wsuf with
          | nil => contradiction
          | cons r₀ rs₀ =>
            have hpw' := List.pairwise_cons.mp (hwsuf_eq ▸ hpw)
            have hhead_eq : (wsuf.head hne).1 = r₀.1 := by simp [hwsuf_eq]
            rcases List.mem_cons.mp (hwsuf_eq ▸ hq) with rfl | hq'
            · omega
            · have := hpw'.1 q hq'; omega,
        hpw⟩, fun q hq ↦ by
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨hp₁, hpn, by omega, by omega, by omega⟩
          · exact hmem q hq'⟩
    have hw_par : IsBnParabolicSWord n wfull := (isBnParabolicSWord_iff n wfull).mpr
      ⟨⟨hw_can, fun _ ↦ by dsimp [wfull]; omega⟩, by simp [wfull, rho], fun r hr1 hr ↦ by
        rcases r with _ | _ | m'
        · omega
        · simp [wfull, rho, hp_cast]; omega
        · simpa [wfull] using hwsuf_drop (m' + 1) (by omega) (by simpa [wfull] using hr)⟩
    simpa [wfull] using bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord hw_par

/-- Sign indicator bit (`true` when `bnOneLine π ⟨k, hk⟩ < 0`, `false` for `k ≥ n`). -/
def bnSignBit {n : ℕ} (π : SignedPerm n) (k : ℕ) : Bool :=
  if hk : k < n then decide (bnOneLine π ⟨k, hk⟩ < 0) else false

theorem bnSignBit_def {n : ℕ} (π : SignedPerm n) (k : ℕ) :
    bnSignBit π k = if hk : k < n then decide (bnOneLine π ⟨k, hk⟩ < 0) else false := (rfl)

/-- Extracts the strictly increasing sign-transition pivot list `p_1 < ⋯ < p_{r-1}` in `[1, n]`. -/
def bnAltPivots {n : ℕ} (π : SignedPerm n) : List ℕ :=
  ((List.range n).filter fun k ↦ bnSignBit π k != bnSignBit π (k + 1)).map (· + 1)

theorem bnAltPivots_def {n : ℕ} (π : SignedPerm n) :
    bnAltPivots π =
      ((List.range n).filter fun k ↦ bnSignBit π k != bnSignBit π (k + 1)).map (· + 1) := (rfl)

private lemma not_bne_eq_true_iff {a b c : Bool} (h : (b != c) = true) :
    ¬ ((a != b) = true) ↔ (a != c) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma eq_of_not_bne {b c : Bool} (h : ¬ (b != c) = true) : b = c := by
  cases b <;> cases c <;> simp_all

private lemma bnOneLine_prod_prefixNeg_range_filter {n : ℕ} (f : ℕ → Bool) (m : ℕ) (j : Fin n) :
    (bnOneLine ((((List.range m).filter fun k ↦ f k != f (k + 1)).map (· + 1) |>.map
        (SignedPerm.prefixNeg (n := n))).prod) j < 0) ↔
      (if (j : ℕ) < m then f (j : ℕ) != f m else false) = true := by
  induction m with
  | zero => simp [bnOneLine_one]; omega
  | succ m ih =>
    let l₀ := List.filter (fun k ↦ f k != f (k + 1)) (List.range m)
    let V := ((l₀.map (· + 1)).map (SignedPerm.prefixNeg (n := n))).prod
    rw [List.range_succ, List.filter_append, List.filter_singleton]
    by_cases hxor : (f m != f (m + 1)) = true
    · simp only [hxor, Bool.cond_true, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton]
      rw [← prefixNeg_mul_prod_map, bnOneLine_prefixNeg_mul]
      change ((if (j : ℕ) < m + 1 then (-1 : ℤ) else 1) * bnOneLine V j < 0) ↔ _
      have hne := bnOneLine_ne_zero V j
      have h_neg_mul : ((if (j : ℕ) < m + 1 then (-1 : ℤ) else 1) * bnOneLine V j < 0) ↔
          if (j : ℕ) < m + 1 then ¬ (bnOneLine V j < 0) else bnOneLine V j < 0 := by
        split_ifs <;> omega
      rw [h_neg_mul, ih]
      rcases lt_trichotomy (j : ℕ) m with hlt | heq | hgt
      · simp only [hlt, show (j : ℕ) < m + 1 by omega, ↓reduceIte]
        exact not_bne_eq_true_iff hxor
      · simp [heq, hxor]
      · simp [show ¬ ((j : ℕ) < m) by omega, show ¬ ((j : ℕ) < m + 1) by omega]
    · simp only [Bool.eq_false_iff.mpr hxor, Bool.cond_false, List.append_nil, ih]
      have hfeq : f m = f (m + 1) := eq_of_not_bne hxor
      rcases lt_trichotomy (j : ℕ) m with hlt | heq | hgt
      · simp [hlt, show (j : ℕ) < m + 1 by omega, hfeq]
      · simp [heq, hfeq]
      · simp [show ¬ ((j : ℕ) < m) by omega, show ¬ ((j : ℕ) < m + 1) by omega]

private lemma bnAltPivots_props {n : ℕ} (π : SignedPerm n) :
    (bnAltPivots π).Pairwise (· < ·) ∧
      (∀ p ∈ bnAltPivots π, 1 ≤ p ∧ p ≤ n) ∧
      ((bnAltPivots π).map (SignedPerm.prefixNeg (n := n))).prod * π ∈ bnParabolicS n := by
  refine ⟨?_, fun p hp ↦ ?_, ?_⟩
  · rw [bnAltPivots_def, List.pairwise_map]
    exact (List.pairwise_lt_range.filter _).imp fun h ↦ Nat.add_lt_add_right h 1
  · rw [bnAltPivots_def, List.mem_map] at hp; obtain ⟨k, hk, rfl⟩ := hp
    have hkn : k < n := List.mem_range.mp (List.mem_of_mem_filter hk); omega
  · rw [mem_bnParabolicS_iff_bnOneLine_pos]; intro j
    have hiff := bnOneLine_prod_prefixNeg_range_filter (bnSignBit π) n j
    rw [← bnAltPivots_def] at hiff
    have hfn : bnSignBit π n = false := by simp [bnSignBit_def]
    have hfj : bnSignBit π (j : ℕ) = decide (bnOneLine π j < 0) := by simp [bnSignBit_def, j.isLt]
    simp only [j.isLt, ↓reduceIte, hfn, hfj, Bool.bne_false, decide_eq_true_eq] at hiff
    set V := ((bnAltPivots π).map (SignedPerm.prefixNeg (n := n))).prod
    have hV : V.perm = 1 := by
      have : ∀ l : List ℕ, ((l.map (SignedPerm.prefixNeg (n := n))).prod).perm = 1 := fun l ↦ by
        induction l with
        | nil => rfl
        | cons q qs ih => simp [SignedPerm.prefixNeg_def, ih]
      exact this (bnAltPivots π)
    have habs_V : (bnOneLine V j).natAbs - 1 = (j : ℕ) := by
      rw [natAbs_bnOneLine, hV, symOneLine_one]; omega
    have hfin : (⟨(bnOneLine V j).natAbs - 1,
        by have := natAbs_bnOneLine_bounds V j; omega⟩ : Fin n) = j := Fin.ext habs_V
    rw [bnOneLine_mul, hfin]
    have hne := bnOneLine_ne_zero π j
    split_ifs with hVneg
    · have := hiff.mp hVneg; omega
    · have : ¬ bnOneLine π j < 0 := fun h ↦ hVneg (hiff.mpr h); omega

/-- Splits an element `U ∈ bnParabolicS n` at pivot `p` into `(u₁, u₂)` in `bnParabolicS n` with
canonical OGS indices `≤ p` and `≥ p` respectively. -/
noncomputable def splitParabolicAtPivot {n : ℕ} (U : SignedPerm n) (p : ℕ) :
    SignedPerm n × SignedPerm n :=
  let e := bnOGSExp U
  let sPre := (((List.finRange n).take (p - 1)).map e).sum
  let sAt := (((List.finRange n).take p).map e).sum
  (bnOGSEval n (fun k ↦ if (k : ℕ) < p - 1 then e k else if (k : ℕ) = p - 1 then -sPre else 0),
   bnOGSEval n (fun k ↦ if (k : ℕ) < p - 1 then 0 else if (k : ℕ) = p - 1 then sAt else e k))

theorem splitParabolicAtPivot_def {n : ℕ} (U : SignedPerm n) (p : ℕ) :
    splitParabolicAtPivot U p =
      let e := bnOGSExp U
      let sPre := (((List.finRange n).take (p - 1)).map e).sum
      let sAt := (((List.finRange n).take p).map e).sum
      (bnOGSEval n (fun k ↦ if (k : ℕ) < p - 1 then e k else if (k : ℕ) = p - 1 then -sPre else 0),
       bnOGSEval n (fun k ↦
        if (k : ℕ) < p - 1 then 0 else if (k : ℕ) = p - 1 then sAt else e k)) := (rfl)

private lemma splitParabolicAtPivot_props {n p p₀ : ℕ} (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    {U : SignedPerm n} (hU : U ∈ bnParabolicS n) (hlo : ∀ q ∈ bnCanonicalWord U, p₀ ≤ q.1) :
    let pair := splitParabolicAtPivot U p
    pair.1 ∈ bnParabolicS n ∧ pair.2 ∈ bnParabolicS n ∧ pair.1 * pair.2 = U ∧
      (∀ q ∈ bnCanonicalWord pair.1, p₀ ≤ q.1 ∧ q.1 ≤ p) ∧
      (∀ q ∈ bnCanonicalWord pair.2, p ≤ q.1) := by
  dsimp only [splitParabolicAtPivot]
  set e := bnOGSExp U
  obtain ⟨he_val, he_sum, _⟩ := (isBnParabolicSExp_iff n e).mp (mem_bnParabolicS_iff_bnOGSExp.mp hU)
  have he_val' := (isBnOGSExp_iff e).mp he_val
  have hS_b : ∀ K : ℕ, K ≤ n → -(K : ℤ) ≤ (((List.finRange n).take K).map e).sum ∧
      (((List.finRange n).take K).map e).sum ≤ 0 := take_bnOGSExp_bounds hU
  set sPre := (((List.finRange n).take (p - 1)).map e).sum
  set sAt := (((List.finRange n).take p).map e).sum
  have hsPre_b := hS_b (p - 1) (by omega); have hsAt_b := hS_b p hpn
  let k₀ : Fin n := ⟨p - 1, by omega⟩
  have hsAt_eq : sAt = sPre + e k₀ := by
    dsimp only [sAt, sPre]
    conv_lhs => rw [show p = (p - 1) + 1 by omega, finRange_take_succ (by omega)]
    rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  let e₁ : Fin n → ℤ := fun k ↦
    if (k : ℕ) < p - 1 then e k else if (k : ℕ) = p - 1 then -sPre else 0
  let e₂ : Fin n → ℤ := fun k ↦
    if (k : ℕ) < p - 1 then 0 else if (k : ℕ) = p - 1 then sAt else e k
  have he₁_valid : IsBnOGSExp n e₁ := (isBnOGSExp_iff e₁).mpr fun k ↦ by
    dsimp only [e₁]; split_ifs with h1 h2 <;> [exact he_val' k; omega; omega]
  have he₂_valid : IsBnOGSExp n e₂ := (isBnOGSExp_iff e₂).mpr fun k ↦ by
    dsimp only [e₂]; split_ifs with h1 h2 <;> [omega; omega; exact he_val' k]
  have htake_e₁ : ∀ K : ℕ, K ≤ n → (((List.finRange n).take K).map e₁).sum =
      if K ≤ p - 1 then (((List.finRange n).take K).map e).sum else 0 := by
    intro K hK; induction K with
    | zero => simp
    | succ K ih =>
      simp only [finRange_take_succ (show K < n by omega), List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, ih (by omega)]
      rcases lt_trichotomy K (p - 1) with hlt | heq | hgt
      · simp [e₁, hlt, show K ≤ p - 1 by omega, show K + 1 ≤ p - 1 by omega]
      · subst heq; simp [e₁, sPre]
      · simp [e₁, show ¬ (K ≤ p - 1) by omega, show ¬ (K + 1 ≤ p - 1) by omega,
          show ¬ (K < p - 1) by omega, show K ≠ p - 1 by omega]
  have htake_e₂ : ∀ K : ℕ, K ≤ n → (((List.finRange n).take K).map e₂).sum =
      if K ≤ p - 1 then 0 else (((List.finRange n).take K).map e).sum := by
    intro K hK; induction K with
    | zero => simp
    | succ K ih =>
      simp only [finRange_take_succ (show K < n by omega), List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, ih (by omega)]
      rcases lt_trichotomy K (p - 1) with hlt | heq | hgt
      · simp [e₂, hlt, show K ≤ p - 1 by omega, show K + 1 ≤ p - 1 by omega]
      · subst heq; simp [e₂, hsAt_eq, sPre, k₀]
      · simp [e₂, show ¬ (K ≤ p - 1) by omega, show ¬ (K + 1 ≤ p - 1) by omega,
          show ¬ (K < p - 1) by omega, show K ≠ p - 1 by omega]
  have hexp₁ := bnOGSExp_bnOGSEval he₁_valid; have hexp₂ := bnOGSExp_bnOGSEval he₂_valid
  have hu₁_mem : bnOGSEval n e₁ ∈ bnParabolicS n := by
    rw [mem_bnParabolicS_iff_bnOGSExp, hexp₁, isBnParabolicSExp_iff]
    refine ⟨he₁_valid, ?_, fun K _ _ ↦ ?_⟩
    · rw [Fin.sum_univ_def]
      have h := htake_e₁ n le_rfl; rw [List.take_of_length_le (by simp)] at h
      simpa [show ¬ (n ≤ p - 1) by omega] using h
    · rw [htake_e₁ K (by omega)]; split_ifs <;> [exact hS_b K (by omega); omega]
  have hu₂_mem : bnOGSEval n e₂ ∈ bnParabolicS n := by
    rw [mem_bnParabolicS_iff_bnOGSExp, hexp₂, isBnParabolicSExp_iff]
    refine ⟨he₂_valid, ?_, fun K _ _ ↦ ?_⟩
    · rw [Fin.sum_univ_def]
      have h := htake_e₂ n le_rfl; rw [List.take_of_length_le (by simp)] at h
      simpa [show ¬ (n ≤ p - 1) by omega, ← Fin.sum_univ_def, he_sum] using h
    · rw [htake_e₂ K (by omega)]; split_ifs <;> [omega; exact hS_b K (by omega)]
  have hmul : bnOGSEval n e₁ * bnOGSEval n e₂ = U := by
    rw [← bnOGSEval_add_of_split hp₁ hpn
      (fun k hk ↦ by dsimp [e₁]; simp [show ¬ ((k : ℕ) < p - 1) by omega,
        show (k : ℕ) ≠ p - 1 by omega])
      (fun k hk ↦ by dsimp [e₂]; simp [show (k : ℕ) < p - 1 by omega])]
    have hadd : (fun k ↦ e₁ k + e₂ k) = e := funext fun k ↦ by
      dsimp only [e₁, e₂]
      rcases lt_trichotomy (k : ℕ) (p - 1) with hlt | heq | hgt
      · simp [hlt]
      · obtain rfl : k = k₀ := Fin.ext heq; simp [k₀, hsAt_eq]
      · simp [show ¬ ((k : ℕ) < p - 1) by omega, show (k : ℕ) ≠ p - 1 by omega]
    rw [hadd, bnOGSEval_bnOGSExp]
  refine ⟨hu₁_mem, hu₂_mem, hmul, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨k, hq1, -, hne⟩ := mem_bnCanonicalWord_iff.mp hq
    rw [hexp₁] at hne; rw [hq1]
    have hkp : (k : ℕ) + 1 ≤ p := by
      by_contra hgt; dsimp only [e₁] at hne
      simp [show ¬ ((k : ℕ) < p - 1) by omega, show (k : ℕ) ≠ p - 1 by omega] at hne
    have hp₀_le : p₀ ≤ (k : ℕ) + 1 := by
      by_contra hlt; dsimp only [e₁] at hne
      split_ifs at hne with h1 h2
      · exact hne (bnOGSExp_eq_zero_of_canonicalWord_ge hlo (by omega))
      · have hs0 : sPre = 0 := sum_take_eq_zero_of_lt fun j hj ↦
          bnOGSExp_eq_zero_of_canonicalWord_ge hlo (by omega)
        rw [hs0, neg_zero] at hne; exact hne rfl
      · exact hne rfl
    exact ⟨hp₀_le, hkp⟩
  · obtain ⟨k, hq1, -, hne⟩ := mem_bnCanonicalWord_iff.mp hq
    rw [hexp₂] at hne; rw [hq1]; by_contra hlt
    dsimp only [e₂] at hne; simp [show (k : ℕ) < p - 1 by omega] at hne

/-- Recursively splits `U ∈ bnParabolicS n` along a pivot list `ps = [p_1, ..., p_{r-1}]`. -/
noncomputable def splitBnParabolicS {n : ℕ} (U : SignedPerm n) : List ℕ → List (SignedPerm n)
  | [] => [U]
  | p :: ps =>
    let pair := splitParabolicAtPivot U p
    pair.1 :: splitBnParabolicS pair.2 ps

@[simp] theorem splitBnParabolicS_nil {n : ℕ} (U : SignedPerm n) :
    splitBnParabolicS U [] = [U] := (rfl)

@[simp] theorem splitBnParabolicS_cons {n : ℕ} (U : SignedPerm n) (p : ℕ) (ps : List ℕ) :
    splitBnParabolicS U (p :: ps) =
      (splitParabolicAtPivot U p).1 :: splitBnParabolicS (splitParabolicAtPivot U p).2 ps := (rfl)

private lemma splitBnParabolicS_pos {n : ℕ} (U : SignedPerm n) (ps : List ℕ) :
    0 < (splitBnParabolicS U ps).length := by cases ps <;> simp

private lemma splitBnParabolicS_props {n : ℕ} :
    ∀ (ps : List ℕ) (U : SignedPerm n) (p₀ : ℕ),
      U ∈ bnParabolicS n → ps.Pairwise (· < ·) → (∀ p ∈ ps, 1 ≤ p ∧ p ≤ n) →
      (∀ q ∈ bnCanonicalWord U, p₀ ≤ q.1) →
      let us := splitBnParabolicS U ps
      us.length = ps.length + 1 ∧ us.prod = U ∧ (∀ u ∈ us, u ∈ bnParabolicS n) ∧
        (∀ q ∈ bnCanonicalWord ((splitBnParabolicS U ps)[0]'(splitBnParabolicS_pos U ps)),
          p₀ ≤ q.1) ∧
        (∀ (j : ℕ) (hj : j < ps.length) (hju : j < us.length),
          ∀ q ∈ bnCanonicalWord (us[j]), q.1 ≤ ps[j]) ∧
        (∀ (j : ℕ), 0 < j → ∀ (hju : j < us.length) (hjp : j - 1 < ps.length),
          ∀ q ∈ bnCanonicalWord (us[j]), ps[j - 1] ≤ q.1)
  | [], U, p₀, hU, _, _, hlo => by
    refine ⟨rfl, mul_one U, ?_, hlo, fun j hj ↦ by simp at hj, fun j _ _ hjp ↦ by simp at hjp⟩
    intro u hu; rw [List.mem_singleton.mp hu]; exact hU
  | p :: ps', U, p₀, hU, hpw, hpb, hlo => by
    rw [List.pairwise_cons] at hpw
    have hp_b := hpb p List.mem_cons_self
    obtain ⟨hu₁, hu₂, hmul, hsupp₁, hsupp₂⟩ := splitParabolicAtPivot_props hp_b.1 hp_b.2 hU hlo
    obtain ⟨hlen', hprod', hus', h0', hhi', hlo'⟩ :=
      splitBnParabolicS_props ps' (splitParabolicAtPivot U p).2 p hu₂ hpw.2
        (fun q hq ↦ hpb q (List.mem_cons_of_mem _ hq)) hsupp₂
    dsimp only [splitBnParabolicS]
    refine ⟨by simp [hlen'], by rw [List.prod_cons, hprod', hmul], ?_,
      fun q hq ↦ (hsupp₁ q hq).1, ?_, ?_⟩
    · intro u hu; rcases List.mem_cons.mp hu with rfl | hu' <;> [exact hu₁; exact hus' u hu']
    · intro j hj hju q hq; rcases j with _ | k
      · exact (hsupp₁ q hq).2
      · exact hhi' k (by simpa using hj) (by simpa using hju) q hq
    · intro j hj0 hju hjp q hq; rcases j with _ | _ | m
      · omega
      · exact h0' q hq
      · exact hlo' (m + 1) (by omega) (by simpa using hju) (by simpa using hjp) q hq

/-- Canonical alternating factorization $u_1 \cdot v_1 \cdot u_2 \cdots v_{r-1} \cdot u_r$ of
`π : SignedPerm n`. -/
noncomputable def bnAltFactorization {n : ℕ} (π : SignedPerm n) : BnAltFactorization n where
  uFactors := splitBnParabolicS (((bnAltPivots π).map (SignedPerm.prefixNeg (n := n))).prod * π)
    (bnAltPivots π)
  pivots := bnAltPivots π

theorem bnAltFactorization_def {n : ℕ} (π : SignedPerm n) :
    bnAltFactorization π =
      { uFactors := splitBnParabolicS
          (((bnAltPivots π).map (SignedPerm.prefixNeg (n := n))).prod * π) (bnAltPivots π)
        pivots := bnAltPivots π } := (rfl)

/-- `bnAltFactorization π` satisfies `BnAltFactorization.IsValid`. -/
theorem isValid_bnAltFactorization {n : ℕ} (π : SignedPerm n) :
    (bnAltFactorization π).IsValid := by
  obtain ⟨hpw, hpb, hU⟩ := bnAltPivots_props π
  obtain ⟨hlen, -, hus, -, hhi, hlo⟩ :=
    splitBnParabolicS_props (bnAltPivots π) _ 0 hU hpw hpb fun _ _ ↦ Nat.zero_le _
  exact ⟨hlen, hus, ⟨hpw, hpb⟩, hhi, hlo⟩

/-- Evaluating `bnAltFactorization π` recovers `π`. -/
@[simp] theorem eval_bnAltFactorization {n : ℕ} (π : SignedPerm n) :
    (bnAltFactorization π).eval = π := by
  have hvalid := isValid_bnAltFactorization π
  obtain ⟨hpw, hpb, hU⟩ := bnAltPivots_props π
  obtain ⟨-, hprod, -, -, -, -⟩ :=
    splitBnParabolicS_props (bnAltPivots π) _ 0 hU hpw hpb fun _ _ ↦ Nat.zero_le _
  rw [BnAltFactorization.eval_eq_prod_prefixNeg_mul_prod hvalid]
  dsimp only [bnAltFactorization]
  rw [hprod, ← mul_assoc, prod_map_prefixNeg_mul_self, one_mul]

/-- Characterization of `bnAltFactorization π` by validity and evaluation. -/
theorem eq_bnAltFactorization_iff {n : ℕ} {π : SignedPerm n} {F : BnAltFactorization n} :
    F = bnAltFactorization π ↔ F.IsValid ∧ F.eval = π :=
  ⟨fun h ↦ h ▸ ⟨isValid_bnAltFactorization π, eval_bnAltFactorization π⟩,
    fun ⟨hF, hev⟩ ↦ BnAltFactorization.eq_of_isValid_of_eval_eq hF
      (isValid_bnAltFactorization π) (hev.trans (eval_bnAltFactorization π).symm)⟩

/-- Every element `π : SignedPerm n` admits a unique valid alternating factorization
$u_1 \cdot v_1 \cdot u_2 \cdot v_2 \cdots v_{r-1} \cdot u_r$. -/
theorem existsUnique_bnAltFactorization {n : ℕ} (π : SignedPerm n) :
    ∃! F : BnAltFactorization n, F.IsValid ∧ F.eval = π :=
  ⟨bnAltFactorization π, ⟨isValid_bnAltFactorization π, eval_bnAltFactorization π⟩,
    fun _ hF ↦ eq_bnAltFactorization_iff.mpr hF⟩

private lemma parabolic_word_helper {n : ℕ} {w : List (ℕ × ℤ)}
    (hpw : w.Pairwise (fun a b ↦ a.1 < b.1))
    (hmem : ∀ p ∈ w, 1 ≤ p.1 ∧ p.1 ≤ n ∧ -(p.1 : ℤ) ≤ p.2 ∧ p.2 < p.1 ∧ p.2 ≠ 0)
    (hhead : ∀ h : w ≠ [], (w.head h).2 < 0) (hsum : (w.map Prod.snd).sum = 0)
    (hdrop : ∀ r : Fin w.length, 1 ≤ (r : ℕ) →
      0 ≤ ((w.drop (r : ℕ)).map Prod.snd).sum ∧
        ((w.drop (r : ℕ)).map Prod.snd).sum ≤ (w[(r : ℕ) - 1]).1) :
    bnWordEval n w ∈ bnParabolicS n ∧ bnCanonicalWord (bnWordEval n w) = w := by
  have hcan : IsBnCanonicalWord n w := (isBnCanonicalWord_iff n w).mpr ⟨hpw, hmem⟩
  have hpar : IsBnParabolicSWord n w := (isBnParabolicSWord_iff n w).mpr
    ⟨⟨hcan, hhead⟩, hsum, fun r hr1 hr ↦ hdrop ⟨r, hr⟩ hr1⟩
  exact ⟨bnWordEval_mem_bnParabolicS_of_isBnParabolicSWord hpar,
    (eq_bnCanonicalWord_iff.mpr ⟨hcan, rfl⟩).symm⟩

private lemma isValid_three_pivots {n : ℕ} (p₁ p₂ p₃ : ℕ) {u₁ u₂ u₃ : SignedPerm n}
    {w₁ w₂ w₃ : List (ℕ × ℤ)}
    (hpiv : [p₁, p₂, p₃].Pairwise (· < ·) ∧ ∀ p ∈ [p₁, p₂, p₃], 1 ≤ p ∧ p ≤ n)
    (hm₁ : u₁ ∈ bnParabolicS n) (hc₁ : bnCanonicalWord u₁ = w₁)
    (hm₂ : u₂ ∈ bnParabolicS n) (hc₂ : bnCanonicalWord u₂ = w₂)
    (hm₃ : u₃ ∈ bnParabolicS n) (hc₃ : bnCanonicalWord u₃ = w₃)
    (hb₁ : ∀ q ∈ w₁, p₁ ≤ q.1 ∧ q.1 ≤ p₂) (hb₂ : ∀ q ∈ w₂, p₂ ≤ q.1 ∧ q.1 ≤ p₃)
    (hb₃ : ∀ q ∈ w₃, p₃ ≤ q.1) :
    (BnAltFactorization.mk [1, u₁, u₂, u₃] [p₁, p₂, p₃]).IsValid := by
  refine ⟨rfl, ?_, hpiv, ?_, ?_⟩
  · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact hm₁
    · exact hm₂
    · exact hm₃
  · intro j hj _ q hq; rcases j with _ | _ | _ | j'
    · simp at hq
    · dsimp at hq ⊢; rw [hc₁] at hq; exact (hb₁ q hq).2
    · dsimp at hq ⊢; rw [hc₂] at hq; exact (hb₂ q hq).2
    · simp at hj; omega
  · intro j hj0 hju _ q hq; rcases j with _ | _ | _ | _ | j'
    · omega
    · dsimp at hq ⊢; rw [hc₁] at hq; exact (hb₁ q hq).1
    · dsimp at hq ⊢; rw [hc₂] at hq; exact (hb₂ q hq).1
    · dsimp at hq ⊢; rw [hc₃] at hq; exact hb₃ q hq
    · simp at hju; omega

/-- Worked alternating factorization example in `SignedPerm 9`:
$\pi = \tau_3^2 \cdot \tau_4^3 \cdot \tau_5^{-2} \cdot \tau_7^4 \cdot \tau_8^2 \cdot \tau_9^4$
has unique alternating factorization with pivots `[2, 4, 7]` and $\dot{S}_9$-factors
`[1, τ_2^{-2} τ_3^2, τ_4^{-1} τ_5^{-2} τ_7^3, τ_7^{-6} τ_8^2 τ_9^4]`. -/
theorem bnAltFactorization_example_nine :
    let π : SignedPerm 9 :=
      bnGenTau 9 3 ^ (2 : ℤ) * bnGenTau 9 4 ^ (3 : ℤ) * bnGenTau 9 5 ^ (-2 : ℤ) *
        bnGenTau 9 7 ^ (4 : ℤ) * bnGenTau 9 8 ^ (2 : ℤ) * bnGenTau 9 9 ^ (4 : ℤ)
    let F : BnAltFactorization 9 :=
      { uFactors := [1, bnGenTau 9 2 ^ (-2 : ℤ) * bnGenTau 9 3 ^ (2 : ℤ),
          bnGenTau 9 4 ^ (-1 : ℤ) * bnGenTau 9 5 ^ (-2 : ℤ) * bnGenTau 9 7 ^ (3 : ℤ),
          bnGenTau 9 7 ^ (-6 : ℤ) * bnGenTau 9 8 ^ (2 : ℤ) * bnGenTau 9 9 ^ (4 : ℤ)]
        pivots := [2, 4, 7] }
    F.IsValid ∧ F.eval = π ∧ bnAltFactorization π = F := by
  intro π F
  obtain ⟨hm₁, hc₁⟩ := parabolic_word_helper (n := 9) (w := [(2, -2), (3, 2)])
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hm₂, hc₂⟩ := parabolic_word_helper (n := 9) (w := [(4, -1), (5, -2), (7, 3)])
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hm₃, hc₃⟩ := parabolic_word_helper (n := 9) (w := [(7, -6), (8, 2), (9, 4)])
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [bnWordEval_cons, bnWordEval_nil, mul_one, ← mul_assoc] at hm₁ hc₁ hm₂ hc₂ hm₃ hc₃
  have hvalid : F.IsValid := isValid_three_pivots 2 4 7 ⟨by decide, by decide⟩
    hm₁ hc₁ hm₂ hc₂ hm₃ hc₃ (by decide) (by decide) (by decide)
  have heval : F.eval = π := by
    dsimp only [F, π, BnAltFactorization.eval, bnAltProd]
    have h2 : bnGenTau 9 2 ^ 2 * bnGenTau 9 2 ^ (-2 : ℤ) = 1 := by
      rw [← zpow_natCast, ← zpow_add]; norm_num
    have h4 : bnGenTau 9 4 ^ 4 * bnGenTau 9 4 ^ (-1 : ℤ) = bnGenTau 9 4 ^ (3 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add]; norm_num
    have h7 : bnGenTau 9 7 ^ (3 : ℤ) * bnGenTau 9 7 ^ 7 * bnGenTau 9 7 ^ (-6 : ℤ) =
        bnGenTau 9 7 ^ (4 : ℤ) := by
      rw [← zpow_natCast (bnGenTau 9 7) 7, ← zpow_add, ← zpow_add]; norm_num
    calc 1 * bnGenTau 9 2 ^ 2 *
          ((bnGenTau 9 2 ^ (-2 : ℤ) * bnGenTau 9 3 ^ (2 : ℤ)) * bnGenTau 9 4 ^ 4 *
            ((bnGenTau 9 4 ^ (-1 : ℤ) * bnGenTau 9 5 ^ (-2 : ℤ) * bnGenTau 9 7 ^ (3 : ℤ)) *
              bnGenTau 9 7 ^ 7 *
              (bnGenTau 9 7 ^ (-6 : ℤ) * bnGenTau 9 8 ^ (2 : ℤ) * bnGenTau 9 9 ^ (4 : ℤ))))
        = (bnGenTau 9 2 ^ 2 * bnGenTau 9 2 ^ (-2 : ℤ)) * bnGenTau 9 3 ^ (2 : ℤ) *
            (bnGenTau 9 4 ^ 4 * bnGenTau 9 4 ^ (-1 : ℤ)) * bnGenTau 9 5 ^ (-2 : ℤ) *
            (bnGenTau 9 7 ^ (3 : ℤ) * bnGenTau 9 7 ^ 7 * bnGenTau 9 7 ^ (-6 : ℤ)) *
            bnGenTau 9 8 ^ (2 : ℤ) * bnGenTau 9 9 ^ (4 : ℤ) := by
          rw [one_mul]; simp only [mul_assoc]
      _ = _ := by rw [h2, one_mul, h4, h7]
  exact ⟨hvalid, heval, (eq_bnAltFactorization_iff.mpr ⟨hvalid, heval⟩).symm⟩

/-! ### Coxeter length of $\tau_k^{\pm k}$ and of elements in $\dot{S}_n$ -/

/-- Sum of the first `k` odd positive integers: $\sum_{i=0}^{k-1} (2i + 1) = k^2$. -/
theorem sum_range_two_mul_add_one (k : ℕ) :
    (∑ i ∈ Finset.range k, (2 * i + 1)) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- Normal-form word factorization of $\tau_k^{-k}$ (`k ≤ n`) inside $\dot{B}_k$. -/
theorem bnGenTau_zpow_neg_self_eq_wordProd_normalWord {n k : ℕ} (hk : k ≤ n) :
    bnGenTau n k ^ (-(k : ℤ)) =
      SignedPerm.castLEEmb hk ((SignedPerm.coxeterSystemRev k).wordProd
        (SignedPerm.normalWord k fun i ↦ 2 * (i : ℕ) + 1)) := by
  rw [bnGenTau_zpow_neg_self hk, SignedPerm.prefixNeg_eq_castLEEmb_longestElement hk,
    SignedPerm.wordProd_normalWord_longestElement]

/-- Repaired Coxeter length formula for $\tau_k^{-k}$ (`k ≤ n`):
$\ell(\tau_k^{-k}) = \sum_{i=0}^{k-1} (2i + 1) = k^2$. -/
theorem length_bnGenTau_zpow_neg_self {n k : ℕ} (hk : k ≤ n) :
    (SignedPerm.coxeterSystemRev n).length (bnGenTau n k ^ (-(k : ℤ))) =
        (∑ i ∈ Finset.range k, (2 * i + 1)) ∧
      (SignedPerm.coxeterSystemRev n).length (bnGenTau n k ^ (-(k : ℤ))) = k ^ 2 := by
  rw [bnGenTau_zpow_neg_self hk, SignedPerm.length_prefixNeg hk, sum_range_two_mul_add_one]
  exact ⟨rfl, rfl⟩

/-- Coxeter length of $\tau_k^k$ (`k ≤ n`) equals $k^2$. -/
theorem length_bnGenTau_pow_self {n k : ℕ} (hk : k ≤ n) :
    (SignedPerm.coxeterSystemRev n).length (bnGenTau n k ^ k) = k ^ 2 := by
  rw [bnGenTau_pow_self hk, SignedPerm.length_prefixNeg hk]

/-- At $n = 1$, $k = 1$, the summand $2i - 1$ yields $\sum_{i=0}^0 (2i - 1) = -1 \ne 1 =
\ell(\tau_1^{-1})$. -/
theorem sum_two_mul_sub_one_counterexample :
    (∑ i ∈ Finset.range 1, (2 * (i : ℤ) - 1)) = -1 ∧ (-1 : ℤ) ≠ ((1 : ℕ) ^ 2 : ℤ) ∧
      (SignedPerm.coxeterSystemRev 1).length (bnGenTau 1 1 ^ (-1 : ℤ)) = 1 ∧
      (∑ i ∈ Finset.range 1, (2 * (i : ℤ) - 1)) ≠
        ((SignedPerm.coxeterSystemRev 1).length (bnGenTau 1 1 ^ (-1 : ℤ)) : ℤ) := by
  have hlen : (SignedPerm.coxeterSystemRev 1).length (bnGenTau 1 1 ^ (-1 : ℤ)) = 1 :=
    (length_bnGenTau_zpow_neg_self (n := 1) (k := 1) le_rfl).2
  exact ⟨by decide, by decide, hlen, by rw [hlen]; decide⟩

private lemma weighted_sum_filterMap_bnOGS {n : ℕ} (i : Fin n → ℤ) (l : List (Fin n)) :
    (((l.filterMap fun k : Fin n ↦ if i k = 0 then none else some ((k : ℕ) + 1, i k)).map
      fun p : ℕ × ℤ ↦ (p.1 : ℤ) * p.2)).sum =
      (l.map fun k : Fin n ↦ (((k : ℕ) + 1 : ℤ) * i k)).sum := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    split_ifs with hk <;> simp [hk, ih]

/-- For every element $\pi \in \dot{S}_n$, its Coxeter length in $B_n$ equals the weighted OGS
exponent sum $\sum_{j=1}^m k_j \cdot i_{k_j} = \sum_{k=1}^n k \cdot i_k$. -/
theorem coxeterLength_eq_weighted_sum_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) :
    ((SignedPerm.coxeterSystemRev n).length π : ℤ) =
        ((bnCanonicalWord π).map fun p ↦ (p.1 : ℤ) * p.2).sum ∧
      ((SignedPerm.coxeterSystemRev n).length π : ℤ) =
        ∑ k : Fin n, (((k : ℕ) + 1 : ℤ) * bnOGSExp π k) := by
  have hsparse_eq_dense : ((bnCanonicalWord π).map fun p ↦ (p.1 : ℤ) * p.2).sum =
      ∑ k : Fin n, (((k : ℕ) + 1 : ℤ) * bnOGSExp π k) := by
    rw [bnCanonicalWord_def, weighted_sum_filterMap_bnOGS, ← Fin.sum_univ_def]
  suffices hdense : ((SignedPerm.coxeterSystemRev n).length π : ℤ) =
      ∑ k : Fin n, (((k : ℕ) + 1 : ℤ) * bnOGSExp π k) from
    ⟨hdense.trans hsparse_eq_dense.symm, hdense⟩
  obtain ⟨σ, rfl⟩ := mem_bnParabolicS_iff_exists_ofPerm.mp hπ
  set y := ((symNormEquiv n).symm σ).1; have hy := ((symNormEquiv n).symm σ).2
  have hσ_len : (SignedPerm.coxeterSystemRev n).length (SignedPerm.permEmbedHom n σ) =
      ∑ u : Fin (n - 1), y u := by
    rw [SignedPerm.coxeterSystemRev_length_permEmbedHom]
    conv_lhs => rw [← (symNormEquiv n).apply_symm_apply σ, symNormEquiv_apply]
    exact length_wordProd_symNormWord hy
  rw [hσ_len, Nat.cast_sum]; rcases n with _ | m
  · simp
  · simp_rw [bnOGSExp_ofPerm, mul_sub]; rw [Finset.sum_sub_distrib]
    have hA : (∑ k : Fin (m + 1), (((k : ℕ) + 1 : ℤ) *
        if h0 : 0 < (k : ℕ) then (y ⟨(k : ℕ) - 1, by omega⟩ : ℤ) else 0)) =
        ∑ u : Fin m, (((u : ℕ) + 2 : ℤ) * (y u : ℤ)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add,
        Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.eta]
      exact Finset.sum_congr rfl fun u _ ↦ by push_cast; ring
    have hB : (∑ k : Fin (m + 1), (((k : ℕ) + 1 : ℤ) *
        if hk : (k : ℕ) < m + 1 - 1 then (y ⟨(k : ℕ), hk⟩ : ℤ) else 0)) =
        ∑ u : Fin m, (((u : ℕ) + 1 : ℤ) * (y u : ℤ)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.add_sub_cancel, lt_self_iff_false, ↓reduceDIte, mul_zero,
        add_zero, Fin.val_castSucc, Fin.is_lt, Fin.eta]
    rw [hA, hB, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Sparse form of the $\dot{S}_n$ Coxeter length formula. -/
theorem coxeterLength_eq_sum_bnCanonicalWord_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) :
    ((SignedPerm.coxeterSystemRev n).length π : ℤ) =
      ((bnCanonicalWord π).map fun p ↦ (p.1 : ℤ) * p.2).sum :=
  (coxeterLength_eq_weighted_sum_of_mem_bnParabolicS hπ).1

/-- Dense form of the $\dot{S}_n$ Coxeter length formula. -/
theorem coxeterLength_eq_sum_bnOGSExp_of_mem_bnParabolicS {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ bnParabolicS n) :
    ((SignedPerm.coxeterSystemRev n).length π : ℤ) =
      ∑ k : Fin n, (((k : ℕ) + 1 : ℤ) * bnOGSExp π k) :=
  (coxeterLength_eq_weighted_sum_of_mem_bnParabolicS hπ).2

/-! ### Alternating-sum Coxeter length formula on $B_n$ -/

/-- Right-multiplying $\pi_0 \in \dot{B}_q$ by $u \in \dot{S}_n$ with canonical OGS indices
$\ge q$ satisfies $\ell(\pi_0 \cdot u) = \ell(\pi_0) + \ell(u)$. -/
theorem length_mul_of_mem_parabolic_lt_of_bnCanonicalWord_ge {n q : ℕ} {π₀ u : SignedPerm n}
    (hπ₀ : π₀ ∈ (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < q})
    (hu : u ∈ bnParabolicS n) (hsupp : ∀ pair ∈ bnCanonicalWord u, q ≤ pair.1) :
    (SignedPerm.coxeterSystemRev n).length (π₀ * u) =
      (SignedPerm.coxeterSystemRev n).length π₀ + (SignedPerm.coxeterSystemRev n).length u := by
  refine (SignedPerm.coxeterSystemRev n).length_mul_of_forall_not_isLeftDescent hπ₀ fun i hi ↦ ?_
  rw [← mem_bnDes_iff_isLeftDescent]; exact notMem_bnDes_of_mem_bnParabolicS_of_lt hu hsupp hi

/-- Right-multiplying $\pi_1 \in \dot{B}_p$ (`p ≤ n`) by $v = \tau_p^p$ satisfies
$\ell(\pi_1 \cdot \tau_p^p) = \ell(\tau_p^p) - \ell(\pi_1)$. -/
theorem length_mul_bnGenTau_pow_self {n p : ℕ} (hp : p ≤ n) {π₁ : SignedPerm n}
    (hπ₁ : π₁ ∈ (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < p}) :
    ((SignedPerm.coxeterSystemRev n).length (π₁ * bnGenTau n p ^ p) : ℤ) =
      ((SignedPerm.coxeterSystemRev n).length (bnGenTau n p ^ p) : ℤ) -
        ((SignedPerm.coxeterSystemRev n).length π₁ : ℤ) := by
  rw [bnGenTau_pow_self hp]
  have hadd := SignedPerm.length_mul_prefixNeg_add_length hp hπ₁
  rw [SignedPerm.length_prefixNeg hp]; omega

/-- Alternating-sum Coxeter length formula for any valid `BnAltFactorization`. -/
theorem coxeterLength_of_isBnAltFactorization {n : ℕ} {F : BnAltFactorization n}
    (hF : F.IsValid) :
    let m := F.pivots.length
    ((SignedPerm.coxeterSystemRev n).length F.eval : ℤ) =
      ((SignedPerm.coxeterSystemRev n).length (F.uFactors[m]'(by have := hF.1; omega)) : ℤ) +
        ∑ i : Fin m, (-1 : ℤ) ^ (m - 1 - (i : ℕ)) *
          (((SignedPerm.coxeterSystemRev n).length (bnGenTau n F.pivots[i] ^ F.pivots[i]) : ℤ) -
            ((SignedPerm.coxeterSystemRev n).length
              (F.uFactors[(i : ℕ)]'(by have := hF.1; omega)) : ℤ)) := by
  rcases F with ⟨us, ps⟩
  induction ps using List.reverseRecOn generalizing us with
  | nil =>
    dsimp only [BnAltFactorization.eval, List.length_nil]
    obtain ⟨u₀, rfl⟩ := List.length_eq_one_iff.mp hF.1; simp
  | append_singleton ps' p ih =>
    have hlen : us.length = ps'.length + 2 := by simpa using hF.1
    have hne : us ≠ [] := by intro h; simp [h] at hlen
    obtain ⟨us', u_last, rfl⟩ : ∃ us' u_last, us = us' ++ [u_last] :=
      ⟨us.dropLast, us.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hlen' : us'.length = ps'.length + 1 := by simpa using hlen
    obtain ⟨hF₀, hp_b, -, hu_mem, hu_lo, hpara⟩ := isValid_prefix_of_append hF
    have ih₀ := ih us' hF₀; dsimp only [BnAltFactorization.eval] at ih₀ ⊢
    set m₀ := ps'.length
    have hpara_v : bnAltProd n us' ps' * bnGenTau n p ^ p ∈
        (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < p} :=
      Subgroup.mul_mem _ hpara (Subgroup.pow_mem _ (bnGenTau_mem_parabolic_lt hp_b.2 le_rfl) p)
    rw [bnAltProd_append_singleton hlen',
      length_mul_of_mem_parabolic_lt_of_bnCanonicalWord_ge hpara_v hu_mem hu_lo,
      Nat.cast_add, length_mul_bnGenTau_pow_self hp_b.2 hpara, ih₀]
    have hlen_append : (ps' ++ [p]).length = m₀ + 1 := by simp [m₀]
    let cs := SignedPerm.coxeterSystemRev n
    have hsum_cast : (∑ i : Fin (ps' ++ [p]).length,
          (-1 : ℤ) ^ ((ps' ++ [p]).length - 1 - (i : ℕ)) *
            ((cs.length (bnGenTau n (ps' ++ [p])[i] ^ (ps' ++ [p])[i]) : ℤ) -
              (cs.length ((us' ++ [u_last])[(i : ℕ)]'(by have := hF.1; omega)) : ℤ))) =
        ∑ i : Fin (m₀ + 1), (-1 : ℤ) ^ (m₀ - (i : ℕ)) *
          ((cs.length (bnGenTau n ((ps' ++ [p])[(i : ℕ)]'(by simp [m₀]; omega)) ^
              ((ps' ++ [p])[(i : ℕ)]'(by simp [m₀]; omega))) : ℤ) -
            (cs.length ((us' ++ [u_last])[(i : ℕ)]'(by omega)) : ℤ)) := by
      refine Finset.sum_bij (fun i _ ↦ Fin.cast hlen_append i)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.cast_injective hlen_append h)
        (fun j _ ↦ ⟨Fin.cast hlen_append.symm j, Finset.mem_univ _, by simp⟩) fun i _ ↦ ?_
      simp [hlen_append, Fin.getElem_fin]
    rw [hsum_cast, Fin.sum_univ_castSucc]
    have hlast_u : (us' ++ [u_last])[(ps' ++ [p]).length]'(by have := hF.1; omega) = u_last := by
      have hidx : (ps' ++ [p]).length = us'.length := by simp [m₀, hlen']
      simp [hidx]
    have hlast_p : (ps' ++ [p])[m₀]'(by simp [m₀]) = p := by simp [m₀]
    have hmid_u : (us' ++ [u_last])[m₀]'(by omega) = us'[m₀]'(by omega) :=
      List.getElem_append_left (by omega)
    have hsum_init : (∑ i : Fin m₀, (-1 : ℤ) ^ (m₀ - (i.castSucc : ℕ)) *
          ((cs.length (bnGenTau n ((ps' ++ [p])[(i.castSucc : ℕ)]'(by simp [m₀])) ^
              ((ps' ++ [p])[(i.castSucc : ℕ)]'(by simp [m₀]))) : ℤ) -
            (cs.length ((us' ++ [u_last])[(i.castSucc : ℕ)]'(by omega)) : ℤ))) =
        -(∑ i : Fin m₀, (-1 : ℤ) ^ (m₀ - 1 - (i : ℕ)) *
          ((cs.length (bnGenTau n ps'[i] ^ ps'[i]) : ℤ) -
            (cs.length (us'[(i : ℕ)]'(by omega)) : ℤ))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_lt : (i : ℕ) < m₀ := i.isLt
      have hpow : (-1 : ℤ) ^ (m₀ - (i : ℕ)) = -((-1 : ℤ) ^ (m₀ - 1 - (i : ℕ))) := by
        rw [show m₀ - (i : ℕ) = (m₀ - 1 - (i : ℕ)) + 1 by omega, pow_succ]; ring
      simp only [Fin.val_castSucc, Fin.getElem_fin, List.getElem_append_left hi_lt,
        List.getElem_append_left (show (i : ℕ) < us'.length by omega)]
      rw [hpow]; ring
    simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul, hlast_u, hlast_p, hmid_u, hsum_init]
    dsimp only [cs]; ring

/-- Alternating-sum Coxeter length formula specialized to `bnAltFactorization π`. -/
theorem coxeterLength_bnAltFactorization {n : ℕ} (π : SignedPerm n) :
    let m := (bnAltFactorization π).pivots.length
    ((SignedPerm.coxeterSystemRev n).length π : ℤ) =
      ((SignedPerm.coxeterSystemRev n).length
          ((bnAltFactorization π).uFactors[m]'(by
            have := (isValid_bnAltFactorization π).1; omega)) : ℤ) +
        ∑ i : Fin m, (-1 : ℤ) ^ (m - 1 - (i : ℕ)) *
          (((SignedPerm.coxeterSystemRev n).length
              (bnGenTau n (bnAltFactorization π).pivots[i] ^
                (bnAltFactorization π).pivots[i]) : ℤ) -
            ((SignedPerm.coxeterSystemRev n).length
              ((bnAltFactorization π).uFactors[(i : ℕ)]'(by
                have := (isValid_bnAltFactorization π).1; omega)) : ℤ)) := by
  have h := coxeterLength_of_isBnAltFactorization (isValid_bnAltFactorization π)
  rwa [eval_bnAltFactorization] at h

/-- On `SignedPerm 3` with $u_1 = u_2 = u_3 = 1$ and pivots `[1, 2]`, $\ell(\tau_1^1 \tau_2^2) = 3$,
whereas $\ell(u_3) + \ell(v_2) - \ell(u_2) - \ell(v_2) + \ell(u_1) = 0$. -/
theorem coxeterLength_repeated_v_counterexample :
    let F : BnAltFactorization 3 := { uFactors := [1, 1, 1], pivots := [1, 2] }
    let v₂ : SignedPerm 3 := bnGenTau 3 2 ^ 2
    F.IsValid ∧ (SignedPerm.coxeterSystemRev 3).length F.eval = 3 ∧
      (((SignedPerm.coxeterSystemRev 3).length (1 : SignedPerm 3) : ℤ) +
          ((SignedPerm.coxeterSystemRev 3).length v₂ : ℤ) -
          ((SignedPerm.coxeterSystemRev 3).length (1 : SignedPerm 3) : ℤ) -
          ((SignedPerm.coxeterSystemRev 3).length v₂ : ℤ) +
          ((SignedPerm.coxeterSystemRev 3).length (1 : SignedPerm 3) : ℤ)) = 0 ∧
      (0 : ℤ) ≠ ((SignedPerm.coxeterSystemRev 3).length F.eval : ℤ) := by
  intro F v₂
  have hvalid : F.IsValid := by
    refine ⟨rfl, ?_, ⟨by decide, by decide⟩, ?_, ?_⟩
    · intro u hu; simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> exact Subgroup.one_mem _
    · intro j hj _ q hq; rcases j with _ | _ | j'
      · simp [F] at hq
      · simp [F] at hq
      · dsimp only [F, List.length_cons, List.length_nil] at hj; omega
    · intro j hj0 hju _ q hq; rcases j with _ | _ | _ | j'
      · omega
      · simp [F] at hq
      · simp [F] at hq
      · dsimp only [F, List.length_cons, List.length_nil] at hju; omega
  have hlen_z : ((SignedPerm.coxeterSystemRev 3).length F.eval : ℤ) = 3 := by
    rw [coxeterLength_of_isBnAltFactorization hvalid]
    dsimp only [F, List.length_cons, List.length_nil]; rw [Fin.sum_univ_two]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ, CoxeterSystem.length_one, Nat.cast_zero, sub_zero,
      length_bnGenTau_pow_self (n := 3) (k := 1) (by decide),
      length_bnGenTau_pow_self (n := 3) (k := 2) (by decide)]; norm_num
  have hlen : (SignedPerm.coxeterSystemRev 3).length F.eval = 3 := by omega
  exact ⟨hvalid, hlen, by simp [CoxeterSystem.length_one], by rw [hlen]; decide⟩

/-- Worked Coxeter length calculation in `SignedPerm 5`:
$\pi = \tau_2 \cdot \tau_3 \cdot \tau_4^3 \cdot \tau_5^2$ has canonical alternating factorization
with pivots `[1, 2, 4]` and $\dot{S}_5$-factors
`[1, τ_1^{-1} τ_2, τ_2^{-2} τ_3 τ_4, τ_4^{-2} τ_5^2]`, and Coxeter length $\ell(\pi) = 13$. -/
theorem coxeterLength_altFactorization_example_five :
    let π : SignedPerm 5 :=
      bnGenTau 5 2 * bnGenTau 5 3 * bnGenTau 5 4 ^ (3 : ℤ) * bnGenTau 5 5 ^ (2 : ℤ)
    let F : BnAltFactorization 5 :=
      { uFactors := [1, bnGenTau 5 1 ^ (-1 : ℤ) * bnGenTau 5 2,
          bnGenTau 5 2 ^ (-2 : ℤ) * bnGenTau 5 3 * bnGenTau 5 4,
          bnGenTau 5 4 ^ (-2 : ℤ) * bnGenTau 5 5 ^ (2 : ℤ)]
        pivots := [1, 2, 4] }
    F.IsValid ∧ F.eval = π ∧ bnAltFactorization π = F ∧
      (SignedPerm.coxeterSystemRev 5).length π = 13 := by
  intro π F
  obtain ⟨hm₁, hc₁⟩ := parabolic_word_helper (n := 5) (w := [(1, -1), (2, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hm₂, hc₂⟩ := parabolic_word_helper (n := 5) (w := [(2, -2), (3, 1), (4, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hm₃, hc₃⟩ := parabolic_word_helper (n := 5) (w := [(4, -2), (5, 2)])
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [bnWordEval_cons, bnWordEval_nil, mul_one, zpow_one, ← mul_assoc]
    at hm₁ hc₁ hm₂ hc₂ hm₃ hc₃
  have hvalid : F.IsValid := isValid_three_pivots 1 2 4 ⟨by decide, by decide⟩
    hm₁ hc₁ hm₂ hc₂ hm₃ hc₃ (by decide) (by decide) (by decide)
  have heval : F.eval = π := by
    dsimp only [F, BnAltFactorization.eval, bnAltProd, π]
    have h1 : bnGenTau 5 1 ^ 1 * bnGenTau 5 1 ^ (-1 : ℤ) = 1 := by
      rw [← zpow_natCast, ← zpow_add]; norm_num
    have h2 : bnGenTau 5 2 ^ 2 * bnGenTau 5 2 ^ (-2 : ℤ) = 1 := by
      rw [← zpow_natCast, ← zpow_add]; norm_num
    have h4 : bnGenTau 5 4 * bnGenTau 5 4 ^ 4 * bnGenTau 5 4 ^ (-2 : ℤ) = bnGenTau 5 4 ^ (3 : ℤ) :=
      calc bnGenTau 5 4 * bnGenTau 5 4 ^ 4 * bnGenTau 5 4 ^ (-2 : ℤ)
          = bnGenTau 5 4 ^ (1 : ℤ) * bnGenTau 5 4 ^ ((4 : ℕ) : ℤ) * bnGenTau 5 4 ^ (-2 : ℤ) := by
              rw [zpow_one, zpow_natCast]
        _ = bnGenTau 5 4 ^ (3 : ℤ) := by rw [← zpow_add, ← zpow_add]; norm_num
    calc 1 * bnGenTau 5 1 ^ 1 *
          ((bnGenTau 5 1 ^ (-1 : ℤ) * bnGenTau 5 2) * bnGenTau 5 2 ^ 2 *
            ((bnGenTau 5 2 ^ (-2 : ℤ) * bnGenTau 5 3 * bnGenTau 5 4) * bnGenTau 5 4 ^ 4 *
              (bnGenTau 5 4 ^ (-2 : ℤ) * bnGenTau 5 5 ^ (2 : ℤ))))
        = (bnGenTau 5 1 ^ 1 * bnGenTau 5 1 ^ (-1 : ℤ)) * bnGenTau 5 2 *
            (bnGenTau 5 2 ^ 2 * bnGenTau 5 2 ^ (-2 : ℤ)) * bnGenTau 5 3 *
            (bnGenTau 5 4 * bnGenTau 5 4 ^ 4 * bnGenTau 5 4 ^ (-2 : ℤ)) *
            bnGenTau 5 5 ^ (2 : ℤ) := by rw [one_mul]; simp only [mul_assoc]
      _ = _ := by rw [h1, one_mul, h2, mul_one, h4]
  have hlen₁ : ((SignedPerm.coxeterSystemRev 5).length
      (bnGenTau 5 1 ^ (-1 : ℤ) * bnGenTau 5 2) : ℤ) = 1 := by
    rw [coxeterLength_eq_sum_bnCanonicalWord_of_mem_bnParabolicS hm₁, hc₁]; decide
  have hlen₂ : ((SignedPerm.coxeterSystemRev 5).length
      (bnGenTau 5 2 ^ (-2 : ℤ) * bnGenTau 5 3 * bnGenTau 5 4) : ℤ) = 3 := by
    rw [coxeterLength_eq_sum_bnCanonicalWord_of_mem_bnParabolicS hm₂, hc₂]; decide
  have hlen₃ : ((SignedPerm.coxeterSystemRev 5).length
      (bnGenTau 5 4 ^ (-2 : ℤ) * bnGenTau 5 5 ^ (2 : ℤ)) : ℤ) = 2 := by
    rw [coxeterLength_eq_sum_bnCanonicalWord_of_mem_bnParabolicS hm₃, hc₃]; decide
  have hlen_z : ((SignedPerm.coxeterSystemRev 5).length π : ℤ) = 13 := by
    rw [← heval, coxeterLength_of_isBnAltFactorization hvalid]
    dsimp only [F, List.length_cons, List.length_nil]; rw [Fin.sum_univ_three]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero,
      List.getElem_cons_succ, CoxeterSystem.length_one, Nat.cast_zero, hlen₁, hlen₂, hlen₃,
      length_bnGenTau_pow_self (n := 5) (k := 1) (by decide),
      length_bnGenTau_pow_self (n := 5) (k := 2) (by decide),
      length_bnGenTau_pow_self (n := 5) (k := 4) (by decide)]; norm_num
  exact ⟨hvalid, heval, (eq_bnAltFactorization_iff.mpr ⟨hvalid, heval⟩).symm, by omega⟩

end Papers.arxiv_2205_00596
