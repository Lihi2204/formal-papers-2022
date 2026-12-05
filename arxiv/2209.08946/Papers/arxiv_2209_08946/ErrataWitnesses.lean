module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, "On the Wiener Index of
   Orientations of Graphs", arXiv:2209.08946, https://arxiv.org/abs/2209.08946v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08946.CounterexampleTree

/-!
# Errata Witnesses and Sharp Threshold Comparisons for `arXiv:2209.08946v1`

This module formalizes concrete counterexamples and sharp threshold biconditionals documenting the
two intermediate arithmetic discrepancies in Section 2 of Peter Dankelmann, *On the Wiener Index of
Orientations of Graphs* (`arXiv:2209.08946v1`, `main.tex` lines 470–499):

1. **Claim 4 intermediate upper bound (`main.tex` lines 470–479)**:
   - Exact cut distance sum `wienerMaxBetween_partialDkPrime_tkSetU_tkSetX`:
     $W^{\max}_{D_k'}(U, X) = \frac{25}{9} k^2$.
   - Exact difference `claim4_paper_rhs_eq` and strict inequality
     `claim4_paper_rhs_gt_wienerIndex_orientDk`: for every $k \ge 3$ with $3 \mid k$,
     $W^{\max}(D_k') - W^{\max}_{D_k'}(U, X) - W(D_k) = \frac{1}{6} k^2 + \frac{15}{2} k + 5 > 0$,
     because $\frac{31}{9} = \frac{62}{18} > \frac{59}{18}$.
   - Explicit orientation family `orientDkRevX k` of $T_k$ extending $D_k'$ with
     $\overrightarrow{x_1 w_2} \in E(D)$ (`orientDkRevX_adj_x0_w1`), its exact Wiener polynomial
     `wienerIndex_orientDkRevX`, threshold `wienerIndex_orientDk_lt_orientDkRevX_iff` ($k \le 24$),
     and the concrete $k = 24$ witness `orientDkClaim4Counterexample24` satisfying
     $W(D_{24}) = 23408 < 23417 = W(\text{orientDkClaim4Counterexample24})$.
2. **Claim 5 difference formula (`main.tex` lines 494–498)**:
   - Distinctness of $D_k'''$ from both $D_k$ and its converse (`orientDkTriplePrime_ne_orientDk`,
     `orientDkTriplePrime_ne_orientDk_reverse`).
   - Concrete tie at $k = 30$ (`claim5_tie_at_30`):
     $W(D_{30}) = W(D_{30}''') = 53956$.
   - Strict reversal $W(D_k) < W(D_k''')$ for all $k \in \{3, 6, 9, 12, 15, 18, 21, 24, 27\}$
     (`wienerIndex_orientDk_lt_orientDkTriplePrime`), and sharp biconditionals
     `wienerIndex_orientDk_lt_orientDkTriplePrime_iff`,
     `wienerIndex_orientDk_eq_orientDkTriplePrime_iff`, and
     `wienerIndex_orientDkTriplePrime_lt_orientDk_iff` ($W(D_k''') < W(D_k) \iff 33 \le k$).
-/

@[expose] public section

namespace Papers.arxiv_2209_08946

open Finset Function Relation

/-! ### 1. Claim 4 Intermediate Bound and Concrete $k = 24$ Orientation Witness -/

/-- Exact cut distance sum $W^{\max}_{D_k'}(U, X) = \frac{25}{9} k^2$ (`main.tex` line 474). -/
theorem wienerMaxBetween_partialDkPrime_tkSetU_tkSetX {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    9 * wienerMaxBetween (partialDkPrime k) (tkSetU k) (tkSetX k) = 25 * k ^ 2 := by
  rw [wienerMaxBetween_def, tkSetU_def, tkSetX_def,
    Finset.sum_image (fun _ _ _ _ h ↦ TkVert.u.inj h)]
  have hinner : ∀ i : Fin (k ^ 2 / 9),
      (∑ b ∈ Finset.univ.image TkVert.x,
        max ((partialDkPrime k).dist (.u i) b) ((partialDkPrime k).dist b (.u i))) = 25 :=
    fun i ↦ by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ TkVert.x.inj h)]
      simp_rw [partialDkPrime_dist_u_x hk, partialDkPrime_dist_x_u, max_eq_left (Nat.zero_le _)]
      decide
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨q, rfl⟩ := hdvd
  have hm : (3 * q) ^ 2 / 9 = q ^ 2 := by
    have h9 : (3 * q) ^ 2 = q ^ 2 * 9 := by ring
    rw [h9, Nat.mul_div_cancel _ (by positivity)]
  rw [hm]
  ring

/-- Exact algebraic identity comparing the Claim 4 intermediate subtraction
$W^{\max}(D_k') - W^{\max}_{D_k'}(U, X)$ (`main.tex` lines 472–476) against $W(D_k)$:
$6 (W^{\max}(D_k') - W^{\max}_{D_k'}(U, X)) = 6 W(D_k) + k^2 + 45 k + 30$. -/
theorem claim4_paper_rhs_eq {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    6 * (wienerMax (partialDkPrime k) -
        wienerMaxBetween (partialDkPrime k) (tkSetU k) (tkSetX k)) =
      6 * (orientDk k).wienerIndex + k ^ 2 + 45 * k + 30 := by
  have h1 := wienerMax_partialDkPrime hk hdvd
  have h2 := wienerMaxBetween_partialDkPrime_tkSetU_tkSetX hk hdvd
  have h3 := wienerIndex_orientDk hk hdvd
  omega

/-- For every $k \ge 3$ with $3 \mid k$, the intermediate quantity
$W^{\max}(D_k') - W^{\max}_{D_k'}(U, X)$ in `main.tex` lines 472–478 strictly exceeds $W(D_k)$. -/
theorem claim4_paper_rhs_gt_wienerIndex_orientDk {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    (orientDk k).wienerIndex <
      wienerMax (partialDkPrime k) -
        wienerMaxBetween (partialDkPrime k) (tkSetU k) (tkSetX k) := by
  have h := claim4_paper_rhs_eq hk hdvd
  omega

/-- Adjacency relation of the orientation `orientDkRevX k` of $T_k$, extending $D_k'$ by orienting
$x_5 \to x_4 \to x_3 \to x_2 \to x_1 \to w_2$ (`x 0 → w 1`) and $w_3 \to y_1$ (`w 2 → y`). -/
def orientDkRevXAdj (k : ℕ) (a b : TkVert k) : Prop :=
  match a, b with
  | .u _, .w j => j.1 = 0
  | .w j₁, .w j₂ => j₁.1 + 1 = j₂.1
  | .x r, .w j => r.1 = 0 ∧ j.1 = 1
  | .x r₁, .x r₂ => r₂.1 + 1 = r₁.1
  | .w j, .y => j.1 = 2
  | _, _ => False

lemma orientDkRevXAdj_def (k : ℕ) (a b : TkVert k) :
    orientDkRevXAdj k a b =
      match a, b with
      | .u _, .w j => j.1 = 0
      | .w j₁, .w j₂ => j₁.1 + 1 = j₂.1
      | .x r, .w j => r.1 = 0 ∧ j.1 = 1
      | .x r₁, .x r₂ => r₂.1 + 1 = r₁.1
      | .w j, .y => j.1 = 2
      | _, _ => False := rfl

instance instDecidableRelOrientDkRevXAdj (k : ℕ) : DecidableRel (orientDkRevXAdj k) := fun a b ↦ by
  cases a <;> cases b <;> unfold orientDkRevXAdj <;> infer_instance

/-- Orientation `orientDkRevX k` of $T_k$ extending $D_k'$ with $\overrightarrow{x_1 w_2} \in E(D)$.
-/
def orientDkRevX (k : ℕ) : Digraph (TkVert k) where
  Adj := orientDkRevXAdj k

lemma orientDkRevX_def (k : ℕ) : orientDkRevX k = ⟨orientDkRevXAdj k⟩ := rfl

@[simp] theorem orientDkRevX_adj (k : ℕ) (a b : TkVert k) :
    (orientDkRevX k).Adj a b ↔ orientDkRevXAdj k a b := .rfl

instance instDecidableRelOrientDkRevX (k : ℕ) : DecidableRel (orientDkRevX k).Adj :=
  instDecidableRelOrientDkRevXAdj k

private theorem orientDkRevXAdj_asymm {k : ℕ} {a b : TkVert k} (h : orientDkRevXAdj k a b) :
    ¬ orientDkRevXAdj k b a := by
  cases a <;> cases b <;> simp_all [orientDkRevXAdj] <;> omega

/-- `orientDkRevX k` is an orientation of `treeTk k`. -/
theorem orientDkRevX_isOrientationOf (k : ℕ) : (orientDkRevX k).IsOrientationOf (treeTk k) := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨fun _ _ ↦ orientDkRevXAdj_asymm, ?_⟩
  ext a b
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, treeTk_adj]
  cases a <;> cases b <;>
    simp only [orientDkRevX_adj, orientDkRevXAdj, orientDkAdj_def, ne_eq, TkVert.u.injEq,
      TkVert.w.injEq, TkVert.x.injEq, Fin.ext_iff, reduceCtorEq, not_false_eq_true,
      not_true_eq_false, true_and, false_and, or_false, false_or] <;>
    first | tauto | omega

/-- `orientDkRevX k` embeds as a partial orientation of `partialDkPrime k` ($D_k'$). -/
theorem orientDkRevX_isPartialOrientationOf_prime (k : ℕ) :
    (MixedGraph.ofOrientedDigraph (orientDkRevX k)
      (orientDkRevX_isOrientationOf k).isOriented).IsPartialOrientationOf (partialDkPrime k) := by
  rw [MixedGraph.isPartialOrientationOf_iff, MixedGraph.underlyingGraph_ofOrientedDigraph,
    (orientDkRevX_isOrientationOf k).2, partialDkPrime_underlyingGraph]
  refine ⟨rfl, fun _ _ hd ↦ False.elim hd, fun a b ha ↦ ?_⟩
  cases a <;> cases b <;> simp_all [partialDkPrimeArc_def, orientDkRevXAdj]

/-- `orientDkRevX k` contains the reversed arc $\overrightarrow{x_1 w_2}$ (`x 0 → w 1`) assumed in
Claim 4 (`main.tex` line 469). -/
theorem orientDkRevX_adj_x0_w1 {k : ℕ} (hk : 2 ≤ k) :
    (orientDkRevX k).Adj (.x 0) (.w ⟨1, by omega⟩) := by
  simp [orientDkRevXAdj]

/-- Exact directed reachability relation in `orientDkRevX k` ($k \ge 3$). -/
def orientDkRevXReach (k : ℕ) (a b : TkVert k) : Prop :=
  match a, b with
  | .u i₁, .u i₂ => i₁ = i₂
  | .u _, .w _ => True
  | .u _, .y => True
  | .w j₁, .w j₂ => j₁.1 ≤ j₂.1
  | .w j, .y => j.1 ≤ 2
  | .x r₁, .x r₂ => r₂.1 ≤ r₁.1
  | .x _, .w j => 1 ≤ j.1
  | .x _, .y => True
  | .y, .y => True
  | _, _ => False

lemma orientDkRevXReach_def (k : ℕ) (a b : TkVert k) :
    orientDkRevXReach k a b =
      match a, b with
      | .u i₁, .u i₂ => i₁ = i₂
      | .u _, .w _ => True
      | .u _, .y => True
      | .w j₁, .w j₂ => j₁.1 ≤ j₂.1
      | .w j, .y => j.1 ≤ 2
      | .x r₁, .x r₂ => r₂.1 ≤ r₁.1
      | .x _, .w j => 1 ≤ j.1
      | .x _, .y => True
      | .y, .y => True
      | _, _ => False := rfl

instance instDecidableRelOrientDkRevXReach (k : ℕ) : DecidableRel (orientDkRevXReach k) :=
  fun a b ↦ by cases a <;> cases b <;> unfold orientDkRevXReach <;> infer_instance

private lemma orientDkRevX_w_step {k : ℕ} :
    ∀ (d a : ℕ) (ha : a < k) (hb : a + d < k),
      ReflTransGen (orientDkRevX k).Adj (.w ⟨a, ha⟩) (.w ⟨a + d, hb⟩)
  | 0, _, _, _ => .refl
  | d + 1, a, ha, hb =>
    (orientDkRevX_w_step d a ha (by omega)).tail (by simp [orientDkRevXAdj]; omega)

private lemma orientDkRevX_x_step {k : ℕ} :
    ∀ (d a : ℕ) (hb : a + d < 5),
      ReflTransGen (orientDkRevX k).Adj (.x ⟨a + d, hb⟩) (.x ⟨a, by omega⟩)
  | 0, _, _ => .refl
  | d + 1, a, hb =>
    ReflTransGen.head (by simp [orientDkRevXAdj]; omega) (orientDkRevX_x_step d a (by omega))

/-- Characterization of directed reachability in `orientDkRevX k` for $k \ge 3$. -/
theorem orientDkRevX_reflTransGen_iff {k : ℕ} (hk : 3 ≤ k) (a b : TkVert k) :
    ReflTransGen (orientDkRevX k).Adj a b ↔ orientDkRevXReach k a b := by
  have hw : ∀ {j₁ j₂ : Fin k}, j₁.1 ≤ j₂.1 →
      ReflTransGen (orientDkRevX k).Adj (.w j₁) (.w j₂) := fun {j₁ j₂} h ↦ by
    have heq : (⟨j₁.1 + (j₂.1 - j₁.1), by omega⟩ : Fin k) = j₂ := Fin.ext (by simp; omega)
    exact heq ▸ orientDkRevX_w_step (j₂.1 - j₁.1) j₁.1 j₁.2 (by omega)
  have hx : ∀ {r₁ r₂ : Fin 5}, r₂.1 ≤ r₁.1 →
      ReflTransGen (orientDkRevX k).Adj (.x r₁) (.x r₂) := fun {r₁ r₂} h ↦ by
    have heq : (⟨r₂.1 + (r₁.1 - r₂.1), by omega⟩ : Fin 5) = r₁ := Fin.ext (by simp; omega)
    exact heq ▸ orientDkRevX_x_step (r₁.1 - r₂.1) r₂.1 (by omega)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => cases a <;> simp [orientDkRevXReach]
    | @tail b' c _ hbc ih =>
      rcases b' with i | j | r | _ <;> rcases c with i' | j' | r' | _ <;>
        simp only [orientDkRevX_adj, orientDkRevXAdj] at hbc
      · cases a <;> simp_all [orientDkRevXReach]
      · cases a <;> simp_all [orientDkRevXReach] <;> omega
      · cases a <;> simp_all [orientDkRevXReach]
      · cases a <;> simp_all [orientDkRevXReach]
      · cases a <;> simp_all [orientDkRevXReach]; omega
  · rcases a with i₁ | j₁ | r₁ | _ <;> rcases b with i₂ | j₂ | r₂ | _ <;>
      simp only [orientDkRevXReach] at h
    · subst h; exact .refl
    · exact ReflTransGen.head (b := .w ⟨0, by omega⟩) (by simp [orientDkRevXAdj])
        (hw (Nat.zero_le _))
    · exact ReflTransGen.head (b := .w ⟨0, by omega⟩) (by simp [orientDkRevXAdj])
        ((hw (j₁ := ⟨0, by omega⟩) (j₂ := ⟨2, by omega⟩) (by simp)).trans
          (.single (by simp [orientDkRevXAdj])))
    · exact hw h
    · exact (hw (j₂ := ⟨2, by omega⟩) h).trans (.single (by simp [orientDkRevXAdj]))
    · exact (hx (r₂ := 0) (Nat.zero_le _)).trans
        (ReflTransGen.head (b := .w ⟨1, by omega⟩) (by simp [orientDkRevXAdj]) (hw h))
    · exact hx h
    · exact (hx (r₂ := 0) (Nat.zero_le _)).trans
        (ReflTransGen.head (b := .w ⟨1, by omega⟩) (by simp [orientDkRevXAdj])
          ((hw (j₁ := ⟨1, by omega⟩) (j₂ := ⟨2, by omega⟩) (by simp)).trans
            (.single (by simp [orientDkRevXAdj]))))
    · exact .refl

/-- Exact directed distance formula in `orientDkRevX k` for $k \ge 3$. -/
theorem orientDkRevX_dist_eq {k : ℕ} (hk : 3 ≤ k) (a b : TkVert k) :
    (orientDkRevX k).dist a b =
      if orientDkRevXReach k a b then (treeTk k).dist a b else 0 := by
  by_cases h : orientDkRevXReach k a b
  · simp only [h, ↓reduceIte]
    exact (orientDkRevX_isOrientationOf k).dist_eq_dist_of_reflTransGen (treeTk_isTree hk)
      ((orientDkRevX_reflTransGen_iff hk a b).mpr h)
  · simp only [h, ↓reduceIte]
    exact Digraph.dist_eq_zero_of_not_reflTransGen
      (fun hr ↦ h ((orientDkRevX_reflTransGen_iff hk a b).mp hr))

private lemma two_mul_sum_fin_val_errata (k : ℕ) :
    2 * (∑ j : Fin k, j.1) + k = k ^ 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith [ih]

private lemma sum_fin_ite_eq_errata {k a : ℕ} (ha : a < k) :
    (∑ j : Fin k, if j.1 = a then (1 : ℕ) else 0) = 1 := by
  have heq : (fun j : Fin k ↦ if j.1 = a then (1 : ℕ) else 0) =
      fun j : Fin k ↦ if j = ⟨a, ha⟩ then 1 else 0 := by ext j; simp [Fin.ext_iff]
  rw [heq]; simp

/-- Exact polynomial Wiener index of `orientDkRevX k` for $k \ge 3$ divisible by $3$:
$18 W(\text{orientDkRevX } k) = k^4 + 4 k^3 + 53 k^2 + 132 k + 738$. -/
theorem wienerIndex_orientDkRevX {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    18 * (orientDkRevX k).wienerIndex =
      k ^ 4 + 4 * k ^ 3 + 53 * k ^ 2 + 132 * k + 738 := by
  let nonX (D : Digraph (TkVert k)) : ℕ :=
    ∑ a ∈ Finset.univ.filter (· ∉ tkSetX k), ∑ b ∈ Finset.univ.filter (· ∉ tkSetX k), D.dist a b
  have hsplit : ∀ D : Digraph (TkVert k),
      D.wienerIndex =
        nonX D + (∑ r₁ : Fin 5, ∑ r₂ : Fin 5, D.dist (.x r₁) (.x r₂)) +
          ((∑ i : Fin (k ^ 2 / 9), ∑ r : Fin 5, D.dist (.u i) (.x r)) +
            (∑ j : Fin k, ∑ r : Fin 5, D.dist (.w j) (.x r)) +
            (∑ r : Fin 5, D.dist .y (.x r))) +
          ((∑ r : Fin 5, ∑ i : Fin (k ^ 2 / 9), D.dist (.x r) (.u i)) +
            (∑ r : Fin 5, ∑ j : Fin k, D.dist (.x r) (.w j)) +
            (∑ r : Fin 5, D.dist (.x r) .y)) := by
    intro D
    simp only [nonX, Finset.sum_filter, mem_tkSetX_iff]
    rw [Digraph.wienerIndex_def, sum_tkVert]
    simp_rw [sum_tkVert]
    simp only [reduceCtorEq, exists_false, not_false_eq_true, ↓reduceIte, TkVert.x.injEq,
      exists_eq', not_true_eq_false, Finset.sum_const_zero, Finset.sum_add_distrib, add_zero]
    omega
  have hcore : nonX (orientDkRevX k) = nonX (orientDkTriplePrime k) := by
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have ha' : ∀ r, a ≠ .x r := fun r h ↦ (Finset.mem_filter.mp ha).2 (mem_tkSetX_iff.mpr ⟨r, h⟩)
    have hb' : ∀ r, b ≠ .x r := fun r h ↦ (Finset.mem_filter.mp hb).2 (mem_tkSetX_iff.mpr ⟨r, h⟩)
    rw [orientDkRevX_dist_eq hk, orientDkTriplePrime_dist_eq hk]
    rcases a with i₁ | j₁ | r₁ | _ <;> rcases b with i₂ | j₂ | r₂ | _ <;>
      first | exact absurd rfl (ha' _) | exact absurd rfl (hb' _) | rfl
  have hxx_rev :
      (∑ r₁ : Fin 5, ∑ r₂ : Fin 5, (orientDkRevX k).dist (.x r₁) (.x r₂)) = 20 := by
    simp_rw [orientDkRevX_dist_eq hk, orientDkRevXReach, treeTk_dist_x_x hk]; decide
  have hxx_3 :
      (∑ r₁ : Fin 5, ∑ r₂ : Fin 5, (orientDkTriplePrime k).dist (.x r₁) (.x r₂)) = 20 := by
    simp_rw [orientDkTriplePrime_dist_eq hk, orientDkTriplePrimeReach_def, treeTk_dist_x_x hk]
    decide
  have hin_rev :
      (∑ i : Fin (k ^ 2 / 9), ∑ r : Fin 5, (orientDkRevX k).dist (.u i) (.x r)) +
        (∑ j : Fin k, ∑ r : Fin 5, (orientDkRevX k).dist (.w j) (.x r)) +
        (∑ r : Fin 5, (orientDkRevX k).dist .y (.x r)) = 0 := by
    simp [orientDkRevX_dist_eq hk, orientDkRevXReach]
  have hout_3 :
      (∑ r : Fin 5, ∑ i : Fin (k ^ 2 / 9), (orientDkTriplePrime k).dist (.x r) (.u i)) +
        (∑ r : Fin 5, ∑ j : Fin k, (orientDkTriplePrime k).dist (.x r) (.w j)) +
        (∑ r : Fin 5, (orientDkTriplePrime k).dist (.x r) .y) = 0 := by
    simp [orientDkTriplePrime_dist_eq hk, orientDkTriplePrimeReach_def]
  have hin_3 :
      (∑ i : Fin (k ^ 2 / 9), ∑ r : Fin 5, (orientDkTriplePrime k).dist (.u i) (.x r)) +
        (∑ j : Fin k, ∑ r : Fin 5, (orientDkTriplePrime k).dist (.w j) (.x r)) +
        (∑ r : Fin 5, (orientDkTriplePrime k).dist .y (.x r)) = 25 * (k ^ 2 / 9) + 35 := by
    have hu3 : (∑ _i : Fin (k ^ 2 / 9), ∑ r : Fin 5, (orientDkTriplePrime k).dist (.u _i) (.x r)) =
        25 * (k ^ 2 / 9) := by
      simp_rw [orientDkTriplePrime_dist_eq hk, orientDkTriplePrimeReach_def, ite_true,
        treeTk_dist_u_x hk]
      have h5 : (∑ r : Fin 5, (r.1 + 3)) = 25 := by decide
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h5, mul_comm]
    have hw3 : (∑ j : Fin k, ∑ r : Fin 5, (orientDkTriplePrime k).dist (.w j) (.x r)) = 35 := by
      have hpt : ∀ j : Fin k,
          (∑ r : Fin 5, (orientDkTriplePrime k).dist (.w j) (.x r)) =
            20 * (if j.1 = 0 then 1 else 0) + 15 * (if j.1 = 1 then 1 else 0) := fun j ↦ by
        simp_rw [orientDkTriplePrime_dist_eq hk, orientDkTriplePrimeReach_def, treeTk_dist_w_x hk]
        rw [Fin.sum_univ_five]; simp only [natDist_def]; split_ifs <;> simp <;> omega
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_fin_ite_eq_errata (by omega : 0 < k), sum_fin_ite_eq_errata (by omega : 1 < k)]
      omega
    have hy3 : (∑ r : Fin 5, (orientDkTriplePrime k).dist .y (.x r)) = 0 := by
      simp [orientDkTriplePrime_dist_eq hk, orientDkTriplePrimeReach_def]
    rw [hu3, hw3, hy3, add_zero]
  have hout_rev :
      2 * ((∑ r : Fin 5, ∑ i : Fin (k ^ 2 / 9), (orientDkRevX k).dist (.x r) (.u i)) +
        (∑ r : Fin 5, ∑ j : Fin k, (orientDkRevX k).dist (.x r) (.w j)) +
        (∑ r : Fin 5, (orientDkRevX k).dist (.x r) .y)) = 5 * k ^ 2 + 15 * k + 30 := by
    have hxu : (∑ r : Fin 5, ∑ i : Fin (k ^ 2 / 9), (orientDkRevX k).dist (.x r) (.u i)) = 0 := by
      simp [orientDkRevX_dist_eq hk, orientDkRevXReach]
    have hxy : (∑ r : Fin 5, (orientDkRevX k).dist (.x r) .y) = 25 := by
      simp_rw [orientDkRevX_dist_eq hk, orientDkRevXReach, ite_true, treeTk_dist_x_y hk]; decide
    have hxw_col : (∑ r : Fin 5, ∑ j : Fin k, (orientDkRevX k).dist (.x r) (.w j)) =
        ∑ j : Fin k, if 1 ≤ j.1 then 5 * j.1 + 10 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [orientDkRevX_dist_eq hk, orientDkRevXReach, SimpleGraph.dist_comm,
        treeTk_dist_w_x hk]
      rw [Fin.sum_univ_five]; simp only [natDist_def]; split_ifs <;> simp; omega
    have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
      fun j _ ↦ (by split_ifs <;> omega :
        (if 1 ≤ j.1 then 5 * j.1 + 10 else 0) + 10 * (if j.1 = 0 then 1 else 0) = 5 * j.1 + 10)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_fin_ite_eq_errata (by omega : 0 < k)] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    rw [hxu, hxw_col, hxy, zero_add]
    linarith [two_mul_sum_fin_val_errata k]
  have hw_rev := hsplit (orientDkRevX k)
  have hw_3 := hsplit (orientDkTriplePrime k)
  rw [hcore, hxx_rev, hin_rev, add_zero] at hw_rev
  rw [hxx_3, hin_3, hout_3, add_zero] at hw_3
  have hW3 := wienerIndex_orientDkTriplePrime hk hdvd
  obtain ⟨q, rfl⟩ := hdvd
  have hm : 25 * ((3 * q) ^ 2 / 9) = 25 * q ^ 2 := by
    have h9 : (3 * q) ^ 2 = q ^ 2 * 9 := by ring
    rw [h9, Nat.mul_div_cancel _ (by positivity)]
  nlinarith

/-- Exact difference between `orientDkRevX k` and `orientDk k` for $k \ge 3$ with $3 \mid k$:
$3 W(\text{orientDkRevX } k) + k^2 + 45 = 3 W(D_k) + 27 k$. -/
theorem wienerIndex_orientDkRevX_diff {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    3 * (orientDkRevX k).wienerIndex + k ^ 2 + 45 =
      3 * (orientDk k).wienerIndex + 27 * k := by
  have h1 := wienerIndex_orientDkRevX hk hdvd
  have h2 := wienerIndex_orientDk hk hdvd
  omega

/-- Sharp threshold for $W(D_k) < W(\text{orientDkRevX } k)$ across $k \ge 3$ divisible by $3$:
the reversed-$X$ orientation strictly beats $D_k$ if and only if $k \le 24$. -/
theorem wienerIndex_orientDk_lt_orientDkRevX_iff {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    (orientDk k).wienerIndex < (orientDkRevX k).wienerIndex ↔ k ≤ 24 := by
  have hdiff := wienerIndex_orientDkRevX_diff hk hdvd
  obtain ⟨q, rfl⟩ := hdvd
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hgt; have hq : 9 ≤ q := by omega
    nlinarith
  · have hq1 : 1 ≤ q := by omega
    have hq8 : q ≤ 8 := by omega
    nlinarith

/-- Concrete $k = 24$ orientation counterexample to the intermediate Claim 4 bound in
`main.tex` lines 470–479. -/
def orientDkClaim4Counterexample24 : Digraph (TkVert 24) :=
  orientDkRevX 24

lemma orientDkClaim4Counterexample24_def :
    orientDkClaim4Counterexample24 = orientDkRevX 24 := rfl

/-- `orientDkClaim4Counterexample24` is an orientation of `treeTk 24`. -/
theorem orientDkClaim4Counterexample24_isOrientationOf :
    orientDkClaim4Counterexample24.IsOrientationOf (treeTk 24) :=
  orientDkRevX_isOrientationOf 24

/-- `orientDkClaim4Counterexample24` embeds as a partial orientation of `partialDkPrime 24`. -/
theorem orientDkClaim4Counterexample24_isPartialOrientationOf_prime :
    (MixedGraph.ofOrientedDigraph orientDkClaim4Counterexample24
      orientDkClaim4Counterexample24_isOrientationOf.isOriented).IsPartialOrientationOf
      (partialDkPrime 24) :=
  orientDkRevX_isPartialOrientationOf_prime 24

/-- `orientDkClaim4Counterexample24` contains the arc $\overrightarrow{x_1 w_2}$ (`x 0 → w 1`). -/
theorem orientDkClaim4Counterexample24_adj_x0_w1 :
    orientDkClaim4Counterexample24.Adj (.x 0) (.w ⟨1, by omega⟩) :=
  orientDkRevX_adj_x0_w1 (by omega)

/-- Exact Wiener index of $D_{24}$: $W(D_{24}) = 23408$. -/
theorem wienerIndex_orientDk_24 : (orientDk 24).wienerIndex = 23408 := by
  have h := wienerIndex_orientDk (k := 24) (by omega) ⟨8, rfl⟩
  norm_num at h; omega

/-- Exact Wiener index of `orientDkClaim4Counterexample24`: $W = 23417$. -/
theorem wienerIndex_orientDkClaim4Counterexample24 :
    orientDkClaim4Counterexample24.wienerIndex = 23417 := by
  rw [orientDkClaim4Counterexample24_def]
  have h := wienerIndex_orientDkRevX (k := 24) (by omega) ⟨8, rfl⟩
  norm_num at h; omega

/-- Concrete $k = 24$ strict counterexample: `orientDkClaim4Counterexample24` is an orientation of
`treeTk 24` extending `partialDkPrime 24` with $\overrightarrow{x_1 w_2} \in E(D)$ yet satisfying
$W(D_{24}) = 23408 < 23417 = W(\text{orientDkClaim4Counterexample24})$. -/
theorem wienerIndex_orientDk_lt_claim4Counterexample24 :
    (orientDk 24).wienerIndex < orientDkClaim4Counterexample24.wienerIndex := by
  rw [wienerIndex_orientDk_24, wienerIndex_orientDkClaim4Counterexample24]
  omega

/-! ### 2. Claim 5 Difference Formula, $k = 30$ Tie, and Sharp Thresholds -/

/-- For every $k \ge 3$, $D_k'''$ is distinct from $D_k$. -/
theorem orientDkTriplePrime_ne_orientDk {k : ℕ} (hk : 3 ≤ k) :
    orientDkTriplePrime k ≠ orientDk k := by
  intro h
  have hadj : (orientDkTriplePrime k).Adj (.w ⟨2, by omega⟩) .y := by
    simp [orientDkTriplePrimeAdj_def]
  rw [h] at hadj
  simp [orientDkAdj_def] at hadj

/-- For every $k \ge 3$, $D_k'''$ is also distinct from the converse `(orientDk k).reverse`. -/
theorem orientDkTriplePrime_ne_orientDk_reverse {k : ℕ} (hk : 3 ≤ k) :
    orientDkTriplePrime k ≠ (orientDk k).reverse := by
  intro h
  have hadj : (orientDkTriplePrime k).Adj (.w ⟨0, by omega⟩) (.w ⟨1, by omega⟩) := by
    simp [orientDkTriplePrimeAdj_def]
  rw [h, Digraph.reverse_adj] at hadj
  simp [orientDkAdj_def] at hadj

/-- Exact Wiener index of $D_{30}$: $W(D_{30}) = 53956$. -/
theorem wienerIndex_orientDk_30 : (orientDk 30).wienerIndex = 53956 := by
  have h := wienerIndex_orientDk (k := 30) (by omega) ⟨10, rfl⟩
  norm_num at h; omega

/-- Exact Wiener index of $D_{30}'''$: $W(D_{30}''') = 53956$. -/
theorem wienerIndex_orientDkTriplePrime_30 : (orientDkTriplePrime 30).wienerIndex = 53956 := by
  have h := wienerIndex_orientDkTriplePrime (k := 30) (by omega) ⟨10, rfl⟩
  norm_num at h; omega

/-- At $k = 30$, $D_{30}'''$ is an orientation of $T_{30}$ extending $D_{30}''$, distinct from both
$D_{30}$ and its converse, that achieves the exact same Wiener index $53956$ as $D_{30}$ (refuting
strict inequality $W(D_k) > W(D_k''')$ at $k = 30$ in `main.tex` lines 494–499). -/
theorem claim5_tie_at_30 :
    (orientDkTriplePrime 30).IsOrientationOf (treeTk 30) ∧
      orientDkTriplePrime 30 ≠ orientDk 30 ∧
      orientDkTriplePrime 30 ≠ (orientDk 30).reverse ∧
      (orientDk 30).wienerIndex = 53956 ∧
      (orientDkTriplePrime 30).wienerIndex = 53956 :=
  ⟨orientDkTriplePrime_isOrientationOf 30,
    orientDkTriplePrime_ne_orientDk (by omega),
    orientDkTriplePrime_ne_orientDk_reverse (by omega),
    wienerIndex_orientDk_30,
    wienerIndex_orientDkTriplePrime_30⟩

/-- For every $k \in \{3, 6, 9, 12, 15, 18, 21, 24, 27\}$ ($3 \le k \le 27$ with $3 \mid k$),
$W(D_k) < W(D_k''')$. -/
theorem wienerIndex_orientDk_lt_orientDkTriplePrime {k : ℕ} (hk_lo : 3 ≤ k) (hk_hi : k ≤ 27)
    (hdvd : 3 ∣ k) :
    (orientDk k).wienerIndex < (orientDkTriplePrime k).wienerIndex := by
  have hdiff := wienerIndex_orientDk_diff_triplePrime hk_lo hdvd
  nlinarith

/-- Sharp biconditional for $W(D_k) < W(D_k''')$ across $k \ge 3$ divisible by $3$. -/
theorem wienerIndex_orientDk_lt_orientDkTriplePrime_iff {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    (orientDk k).wienerIndex < (orientDkTriplePrime k).wienerIndex ↔ k ≤ 27 := by
  have hdiff := wienerIndex_orientDk_diff_triplePrime hk hdvd
  obtain ⟨q, rfl⟩ := hdvd
  refine ⟨fun hlt ↦ ?_, fun hle ↦ wienerIndex_orientDk_lt_orientDkTriplePrime hk hle ⟨q, rfl⟩⟩
  by_contra hgt
  have hq : 10 ≤ q := by omega
  nlinarith

/-- Sharp biconditional for $W(D_k) = W(D_k''')$ across $k \ge 3$ divisible by $3$. -/
theorem wienerIndex_orientDk_eq_orientDkTriplePrime_iff {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    (orientDk k).wienerIndex = (orientDkTriplePrime k).wienerIndex ↔ k = 30 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hdiff := wienerIndex_orientDk_diff_triplePrime hk hdvd
    obtain ⟨q, rfl⟩ := hdvd
    have hq_eq : 90 + 27 * (3 * q) = (3 * q) ^ 2 := by omega
    nlinarith
  · rintro rfl
    rw [wienerIndex_orientDk_30, wienerIndex_orientDkTriplePrime_30]

/-- Sharp biconditional for $W(D_k''') < W(D_k)$ across $k \ge 3$ divisible by $3$:
$D_k$ strictly beats $D_k'''$ if and only if $33 \le k$. -/
theorem wienerIndex_orientDkTriplePrime_lt_orientDk_iff {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    (orientDkTriplePrime k).wienerIndex < (orientDk k).wienerIndex ↔ 33 ≤ k := by
  have hdiff := wienerIndex_orientDk_diff_triplePrime hk hdvd
  obtain ⟨q, rfl⟩ := hdvd
  refine ⟨fun hlt ↦ ?_, fun hge ↦ wienerIndex_orientDkTriplePrime_lt_orientDk hge ⟨q, rfl⟩⟩
  by_contra hlt33
  have hq : q ≤ 10 := by omega
  nlinarith

end Papers.arxiv_2209_08946
