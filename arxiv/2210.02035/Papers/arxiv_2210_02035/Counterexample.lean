module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, Shivam Nadimpalli, Bhargav
   Narayanan, "A Counterexample to a Directed KKL Inequality", arXiv:2210.02035 (v1),
   https://arxiv.org/abs/2210.02035. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02035.Bipartite

/-!
# A Counterexample to a Directed KKL Inequality

Complete formalization (under standard Lean axioms) of the main counterexample construction and
conjecture refutations in Dubroff–Nadimpalli–Narayanan (*A Counterexample to a Directed KKL
Inequality*, `arXiv:2210.02035v1`), building on `Papers.arxiv_2210_02035.Defs` and
`Papers.arxiv_2210_02035.Bipartite`:

- Second-moment probabilistic existence proof of a bipartite directed-tribes family `T` on
  $\{0, 1\}^{2n}$ ($n \ge 512$) with zero negative influence on the first $n$ coordinates,
  negative influence at most $1 / n$ on the last $n$ coordinates, and distance at least $1 / 64$ to
  monotonicity.
- Main counterexample theorem (Theorem 5, ) for all $n \ge 1$ and unconditional
  refutations of both the uniform and asymptotic directed Kahn–Kalai–Linial and directed
  Eldan–Gross conjectures.
- Explicit intended-domain non-vacuity witnesses at $n = 512$ and $n = 2$.

## Main declarations

- `Papers.arxiv_2210_02035.exists_directedTribesCube_counterexample`,
  `Papers.arxiv_2210_02035.exists_directed_kkl_counterexample`,
  `Papers.arxiv_2210_02035.not_asymptoticDirectedKKLConjecture`,
  `Papers.arxiv_2210_02035.not_directedKKLConjecture`,
  `Papers.arxiv_2210_02035.not_asymptoticDirectedEldanGrossConjecture`,
  `Papers.arxiv_2210_02035.not_directedEldanGrossConjecture`.
- `Papers.arxiv_2210_02035.exists_intended_domain_directedTribes_witness_512`,
  `Papers.arxiv_2210_02035.smallTribesFamily`,
  `Papers.arxiv_2210_02035.directedTribesCube_smallTribesFamily_nonvacuity`.

## Source correspondence

- `directed-kkl-is-false.tex`:
  -  (Theorem 5, lines 156–163 & 182–188) and Section 2 second-moment proof
    (lines 206–254):
    `Papers.arxiv_2210_02035.exists_directed_kkl_counterexample`,
    `Papers.arxiv_2210_02035.exists_directedTribesCube_counterexample`,
    `Papers.arxiv_2210_02035.not_asymptoticDirectedKKLConjecture`,
    `Papers.arxiv_2210_02035.not_directedKKLConjecture`,
    `Papers.arxiv_2210_02035.not_asymptoticDirectedEldanGrossConjecture`,
    `Papers.arxiv_2210_02035.not_directedEldanGrossConjecture`.
  - Intended-domain non-vacuity witnesses:
    `Papers.arxiv_2210_02035.exists_intended_domain_directedTribes_witness_512`,
    `Papers.arxiv_2210_02035.smallTribesFamily`,
    `Papers.arxiv_2210_02035.directedTribesCube_smallTribesFamily_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02035

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Probabilistic Second-Moment Existence Proof and Main Refutations -/

section ProbabilisticExistence

private lemma sub_mul_pred_le_ite_eq_one (Z : ℕ) :
    (Z : ℝ) - (Z : ℝ) * ((Z : ℝ) - 1) ≤ if Z = 1 then (1 : ℝ) else 0 := by
  match Z with
  | 0 | 1 => norm_num
  | m + 2 =>
    simp only [show m + 2 ≠ 1 by omega, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma sq_sub_eq_sum_erase {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i : Fin n, a i * a i = a i) :
    (∑ i : Fin n, a i) * ((∑ i : Fin n, a i) - 1) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, a i * a j := by
  have hdiag : (∑ i : Fin n, a i) * (∑ j : Fin n, a j) =
      (∑ i : Fin n, a i) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, a i * a j := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ha i]
    rw [Finset.sum_add_distrib]
  linarith

private lemma two_pow_card_inter_eq_sum_powerset {n : ℕ} (U V : Finset (Fin n)) :
    (2 : ℝ) ^ (U ∩ V).card = ∑ R ∈ U.powerset, if R ⊆ V then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, show U.powerset.filter (fun R ↦ R ⊆ V) = (U ∩ V).powerset by
    ext R; simp [Finset.subset_inter_iff], Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]

private lemma card_powersetCard_filter_subset {n w : ℕ} (R : Finset (Fin n)) (hRw : R.card ≤ w) :
    (((Finset.univ : Finset (Fin n)).powersetCard w).filter (fun V ↦ R ⊆ V)).card =
      (n - R.card).choose (w - R.card) := by
  have hbij : (((Finset.univ : Finset (Fin n)).powersetCard w).filter (fun V ↦ R ⊆ V)).card =
      (((Finset.univ : Finset (Fin n)) \ R).powersetCard (w - R.card)).card := by
    refine Finset.card_bij (fun V _ ↦ V \ R) ?_ ?_ ?_
    · intro V hV; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hV ⊢
      refine ⟨Finset.sdiff_subset_sdiff hV.1.1 (Finset.Subset.refl R), ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hV.2, hV.1.2]
    · intro V₁ hV₁ V₂ hV₂ heq; simp only [Finset.mem_filter] at hV₁ hV₂
      rw [← Finset.union_sdiff_of_subset hV₁.2, heq, Finset.union_sdiff_of_subset hV₂.2]
    · intro W hW; simp only [Finset.mem_powersetCard] at hW
      have hdisj : Disjoint R W := Finset.disjoint_of_subset_right hW.1 disjoint_sdiff_self_right
      refine ⟨R ∪ W, ?_, Finset.union_sdiff_cancel_left hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.subset_union_left, and_true]
      rw [Finset.card_union_of_disjoint hdisj, hW.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin]

private lemma choose_sub_mul_pow_le {n w r : ℕ} (hrw : r ≤ w) (hwn : w ≤ n) :
    (n - r).choose (w - r) * n ^ r ≤ n.choose w * w ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrw' : r ≤ w := by omega
    have habsorb : (n - r) * (n - (r + 1)).choose (w - (r + 1)) =
        (n - r).choose (w - r) * (w - r) := by
      rw [show n - r = (n - (r + 1)) + 1 by omega, show w - r = (w - (r + 1)) + 1 by omega]
      exact Nat.add_one_mul_choose_eq (n - (r + 1)) (w - (r + 1))
    have hcross : n * (w - r) ≤ (n - r) * w := by zify [hrw', hrw'.trans hwn]; nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < n - r)
    calc (n - r) * ((n - (r + 1)).choose (w - (r + 1)) * n ^ (r + 1))
        = ((n - r) * (n - (r + 1)).choose (w - (r + 1))) * (n * n ^ r) := by rw [pow_succ']; ring
      _ = (n - r).choose (w - r) * (n * (w - r)) * n ^ r := by rw [habsorb]; ring
      _ ≤ (n - r) * ((n - r).choose (w - r) * n ^ r * w) := by
          linarith [Nat.mul_le_mul_right (n ^ r) (Nat.mul_le_mul_left ((n - r).choose (w - r))
            hcross), show (n - r).choose (w - r) * ((n - r) * w) * n ^ r =
              (n - r) * ((n - r).choose (w - r) * n ^ r * w) by ring]
      _ ≤ (n - r) * (n.choose w * w ^ (r + 1)) :=
          (Nat.mul_le_mul_left (n - r) (Nat.mul_le_mul_right w (ih hrw'))).trans_eq
            (by rw [pow_succ]; ring)

private lemma sum_powerset_pow_card {α : Type*} (U : Finset α) (t : ℝ) :
    ∑ R ∈ U.powerset, t ^ R.card = (1 + t) ^ U.card := by
  classical
  induction U using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hins : ∀ R ∈ s.powerset, t ^ (insert a R).card = t * t ^ R.card := fun R hR ↦ by
        rw [Finset.card_insert_of_notMem (fun hm ↦ ha (Finset.mem_powerset.mp hR hm)), pow_succ']
      rw [Finset.sum_congr rfl hins, ← Finset.mul_sum, ih, Finset.card_insert_of_notMem ha,
        pow_succ']
      ring
    · intro R₁ hR₁ R₂ hR₂ heq
      rw [← Finset.erase_insert (fun hm ↦ ha (Finset.mem_powerset.mp hR₁ hm)), heq,
        Finset.erase_insert (fun hm ↦ ha (Finset.mem_powerset.mp hR₂ hm))]
    · rw [Finset.disjoint_left]; intro R hR himg; obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp himg
      exact ha (Finset.mem_powerset.mp hR (Finset.mem_insert_self a Q))

private lemma one_sub_mul_mul_one_add_pow_le_one {t : ℝ} (ht : 0 ≤ t) :
    ∀ m : ℕ, (m : ℝ) * t ≤ 1 → (1 - (m : ℝ) * t) * (1 + t) ^ m ≤ 1
  | 0, _ => by simp
  | m + 1, hm1 => by
    have hm : (m : ℝ) * t ≤ 1 := by push_cast at hm1; nlinarith
    have hstep : (1 - ((m + 1 : ℕ) : ℝ) * t) * (1 + t) ≤ 1 - (m : ℝ) * t := by
      push_cast; nlinarith [sq_nonneg t]
    calc (1 - ((m + 1 : ℕ) : ℝ) * t) * (1 + t) ^ (m + 1)
        = ((1 - ((m + 1 : ℕ) : ℝ) * t) * (1 + t)) * (1 + t) ^ m := by rw [pow_succ']; ring
      _ ≤ (1 - (m : ℝ) * t) * (1 + t) ^ m := mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ 1 := one_sub_mul_mul_one_add_pow_le_one ht m hm

private lemma sum_two_pow_card_inter_le {n w : ℕ} (hn1 : 1 ≤ n) (hw2 : 2 * w ^ 2 ≤ n)
    {U : Finset (Fin n)} (hU : U.card = w) :
    ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard w, (2 : ℝ) ^ (U ∩ V).card ≤
      2 * (n.choose w : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  simp_rw [two_pow_card_inter_eq_sum_powerset U]; rw [Finset.sum_comm]
  have hinner : ∀ R ∈ U.powerset,
      (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard w, if R ⊆ V then (1 : ℝ) else 0) ≤
        (n.choose w : ℝ) * ((w : ℝ) / (n : ℝ)) ^ R.card := fun R hR ↦ by
    have hRw : R.card ≤ w := hU ▸ Finset.card_le_card (Finset.mem_powerset.mp hR)
    rw [Finset.sum_boole, card_powersetCard_filter_subset R hRw, div_pow, ← mul_div_assoc,
      le_div_iff₀ (pow_pos hn_pos R.card)]
    exact_mod_cast choose_sub_mul_pow_le hRw (by nlinarith)
  have hsum_eq : (∑ R ∈ U.powerset, (n.choose w : ℝ) * ((w : ℝ) / (n : ℝ)) ^ R.card) =
      (n.choose w : ℝ) * (1 + (w : ℝ) / (n : ℝ)) ^ w := by
    rw [← Finset.mul_sum, sum_powerset_pow_card, hU]
  calc ∑ R ∈ U.powerset,
          ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
            (if R ⊆ V then (1 : ℝ) else 0)
      ≤ (n.choose w : ℝ) * (1 + (w : ℝ) / (n : ℝ)) ^ w :=
        (Finset.sum_le_sum hinner).trans_eq hsum_eq
    _ ≤ 2 * (n.choose w : ℝ) := by
        rw [mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hwt_half : (w : ℝ) * ((w : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
          rw [← mul_div_assoc, div_le_iff₀ hn_pos]
          nlinarith [show 2 * (w : ℝ) ^ 2 ≤ (n : ℝ) by exact_mod_cast hw2]
        have hle := one_sub_mul_mul_one_add_pow_le_one
          (by positivity : 0 ≤ (w : ℝ) / (n : ℝ)) w (by linarith)
        nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + (w : ℝ) / (n : ℝ)) w]

private lemma card_subtype_ne {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ) :
    Fintype.card {k : κ // k ≠ k₀} = Fintype.card κ - 1 := by
  rw [← Finset.card_univ (α := κ), ← Finset.card_erase_of_mem (Finset.mem_univ k₀),
    ← Fintype.card_coe]
  exact Fintype.card_congr
    ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
      fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma sum_pi_eval_single {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α]
    (k₀ : κ) (g : α → ℝ) :
    (∑ T : κ → α, g (T k₀)) = (Fintype.card α : ℝ) ^ (Fintype.card κ - 1) * ∑ u : α, g u := by
  let e : (κ → α) ≃ α × ({k : κ // k ≠ k₀} → α) := Equiv.piSplitAt k₀ (fun _ ↦ α)
  rw [← e.symm.sum_comp (fun T ↦ g (T k₀)), Fintype.sum_prod_type]
  have heval : ∀ (u : α) (T' : {k : κ // k ≠ k₀} → α), e.symm (u, T') k₀ = u := fun u T' ↦
    congr_arg Prod.fst (e.apply_symm_apply (u, T'))
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_subtype_ne,
    nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]

private lemma sum_pi_eval_pair {n : ℕ} {α : Type*} [Fintype α] (hn2 : 2 ≤ n)
    {i j : Fin n} (hij : j ≠ i) (h : α → α → ℝ) :
    (∑ T : Fin n → α, h (T i) (T j)) =
      (Fintype.card α : ℝ) ^ (n - 2) * ∑ u : α, ∑ v : α, h u v := by
  let e : (Fin n → α) ≃ α × ({k : Fin n // k ≠ i} → α) := Equiv.piSplitAt i (fun _ ↦ α)
  rw [← e.symm.sum_comp (fun T ↦ h (T i) (T j)), Fintype.sum_prod_type]
  have heval1 : ∀ (u : α) (T' : {k : Fin n // k ≠ i} → α), e.symm (u, T') i = u := fun u T' ↦
    congr_arg Prod.fst (e.apply_symm_apply (u, T'))
  have heval2 : ∀ (u : α) (T' : {k : Fin n // k ≠ i} → α),
      e.symm (u, T') j = T' ⟨j, hij⟩ := fun u T' ↦
    congr_fun (congr_arg Prod.snd (e.apply_symm_apply (u, T'))) ⟨j, hij⟩
  simp_rw [heval1, heval2]
  have hinner : ∀ u : α, (∑ T' : {k : Fin n // k ≠ i} → α, h u (T' ⟨j, hij⟩)) =
      (Fintype.card α : ℝ) ^ (n - 2) * ∑ v : α, h u v := fun u ↦ by
    rw [sum_pi_eval_single (⟨j, hij⟩ : {k : Fin n // k ≠ i}) (h u), card_subtype_ne,
      Fintype.card_fin, show n - 1 - 1 = n - 2 by omega]
  simp_rw [hinner, ← Finset.mul_sum]

private lemma two_mul_sq_add_three_le_two_pow {k : ℕ} (hk : 9 ≤ k) :
    2 * (k + 3) ^ 2 ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hstep : 2 * (9 + (m + 1) + 3) ^ 2 ≤ 2 * (2 * (9 + m + 3) ^ 2) := by
      have hid : 2 * (9 + (m + 1) + 3) ^ 2 + (2 * m ^ 2 + 44 * m + 238) =
          2 * (2 * (9 + m + 3) ^ 2) := by ring
      omega
    exact hstep.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by rw [← pow_succ', Nat.add_assoc]))

/-- **Probabilistic Existence of the Directed-Tribes Counterexample**: for every $n \ge 512$,
there exists a family $T : \mathrm{Fin}\,n \to \mathrm{Finset}(\mathrm{Fin}\,n)$ of clauses of
uniform width $\lfloor \log_2 n \rfloor + 3$ such that
`Papers.arxiv_2210_02035.directedTribesCube` $T$ has zero negative influence on all $i < n$,
negative influence at most $1 / n$ on all $i \ge n$, and distance at least $1 / 64$ to
monotonicity. -/
theorem exists_directedTribesCube_counterexample (n : ℕ) (hn : 512 ≤ n) :
    ∃ T : Fin n → Finset (Fin n),
      (∀ j : Fin n, (T j).card = Nat.log 2 n + 3) ∧
      (∀ i : Fin (2 * n), i.val < n → negCoordInf i (directedTribesCube T) = 0) ∧
      (∀ i : Fin (2 * n), n ≤ i.val → negCoordInf i (directedTribesCube T) ≤ 1 / (n : ℝ)) ∧
      (1 / 64 : ℝ) ≤ monoDist (directedTribesCube T) := by
  set k : ℕ := Nat.log 2 n; set w : ℕ := k + 3
  have hk9 : 9 ≤ k := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 9 ≤ n)
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hn_lt_2k1 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hw2 : 2 * w ^ 2 ≤ n := (two_mul_sq_add_three_le_two_pow hk9).trans h2k_le
  set 𝒲 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard w
  have hcard_W : Fintype.card ↥𝒲 = n.choose w := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hW_pos : 0 < Fintype.card ↥𝒲 := hcard_W ▸ Nat.choose_pos (by nlinarith : w ≤ n)
  set M : ℝ := (Fintype.card ↥𝒲 : ℝ) ^ n
  have hM_pos : 0 < M := pow_pos (Nat.cast_pos.mpr hW_pos) n
  set μ : ℝ := (n : ℝ) * ((2 : ℝ) ^ w)⁻¹
  have h2w_eq : (2 : ℝ) ^ w = 8 * (2 : ℝ) ^ k := by dsimp [w]; rw [pow_add]; ring
  have hμ_ge : (1 / 8 : ℝ) ≤ μ := by
    dsimp [μ]; rw [h2w_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith [show (2 : ℝ) ^ k ≤ (n : ℝ) by exact_mod_cast h2k_le]
  have hlt_real : (n : ℝ) < 2 * (2 : ℝ) ^ k := by
    have hlt : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn_lt_2k1
    rwa [pow_succ'] at hlt
  have hμ_le : μ ≤ 1 / 4 := by
    dsimp [μ]; rw [h2w_eq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  have h2w_inv_le : ((2 : ℝ) ^ w)⁻¹ ≤ 1 / (n : ℝ) := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by rw [h2w_eq]; linarith)
  let p₁ : (Fin n → ↥𝒲) → ℝ := fun T ↦ cubeExpect (fun x : Fin n → Bool ↦
    if (activeTribes (fun i ↦ (T i).1) x).card = 1 then (1 : ℝ) else 0)
  have hp1_lower : ∀ T : Fin n → ↥𝒲,
      μ - ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ((2 : ℝ) ^ w)⁻¹ ^ 2 * (2 : ℝ) ^ ((T i).1 ∩ (T j).1).card ≤ p₁ T := fun T ↦ by
    have hwT : ∀ i : Fin n, ((T i).1).card = w :=
      fun i ↦ (Finset.mem_powersetCard.mp (T i).2).2
    have hpt : ∀ x : Fin n → Bool,
        ((activeTribes (fun i ↦ (T i).1) x).card : ℝ) -
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (tribeClause (T i).1 x).toReal * (tribeClause (T j).1 x).toReal ≤
          if (activeTribes (fun i ↦ (T i).1) x).card = 1 then (1 : ℝ) else 0 := fun x ↦ by
      have hidem : ∀ i : Fin n, (tribeClause (T i).1 x).toReal * (tribeClause (T i).1 x).toReal =
          (tribeClause (T i).1 x).toReal := fun i ↦ by cases tribeClause (T i).1 x <;> simp
      have hsq := sq_sub_eq_sum_erase (fun i : Fin n ↦ (tribeClause (T i).1 x).toReal) hidem
      rw [← card_activeTribes_eq_sum] at hsq; rw [← hsq]
      exact sub_mul_pred_le_ite_eq_one (activeTribes (fun i ↦ (T i).1) x).card
    have hexp := cubeExpect_mono hpt
    rw [cubeExpect_sub, cubeExpect_card_activeTribes hwT] at hexp
    simp_rw [cubeExpect_sum, toReal_tribeClause_mul, ← boolProb_def, boolProb_tribeClause] at hexp
    have hpair : ∀ (i j : Fin n), ((2 : ℝ) ^ ((T i).1 ∪ (T j).1).card)⁻¹ =
        ((2 : ℝ) ^ w)⁻¹ ^ 2 * (2 : ℝ) ^ ((T i).1 ∩ (T j).1).card := fun i j ↦ by
      have hcard := Finset.card_union_add_card_inter (T i).1 (T j).1
      rw [hwT i, hwT j] at hcard
      have hpow : (2 : ℝ) ^ ((T i).1 ∪ (T j).1).card * (2 : ℝ) ^ ((T i).1 ∩ (T j).1).card =
          ((2 : ℝ) ^ w) ^ 2 := by rw [← pow_add, hcard, ← pow_mul]; ring_nf
      rw [inv_pow]; field_simp; linarith
    simp_rw [hpair] at hexp; exact hexp
  have hsum_pair : ∀ (i j : Fin n), j ∈ Finset.univ.erase i →
      (∑ T : Fin n → ↥𝒲, (((2 : ℝ) ^ w)⁻¹ ^ 2 * (2 : ℝ) ^ ((T i).1 ∩ (T j).1).card)) ≤
        2 * ((2 : ℝ) ^ w)⁻¹ ^ 2 * M := fun i j hj ↦ by
    rw [← Finset.mul_sum, sum_pi_eval_pair (by omega : 2 ≤ n) (Finset.ne_of_mem_erase hj)
      (fun u v : ↥𝒲 ↦ (2 : ℝ) ^ (u.1 ∩ v.1).card)]
    have hdouble : (∑ u : ↥𝒲, ∑ v : ↥𝒲, (2 : ℝ) ^ (u.1 ∩ v.1).card) ≤
        2 * (Fintype.card ↥𝒲 : ℝ) ^ 2 := by
      have hv_bound : ∀ u : ↥𝒲, (∑ v : ↥𝒲, (2 : ℝ) ^ (u.1 ∩ v.1).card) ≤
          2 * (Fintype.card ↥𝒲 : ℝ) := fun u ↦ by
        rw [Finset.univ_eq_attach,
          Finset.sum_attach 𝒲 (fun V ↦ (2 : ℝ) ^ (u.1 ∩ V).card), hcard_W]
        exact sum_two_pow_card_inter_le (by omega) hw2 (Finset.mem_powersetCard.mp u.2).2
      exact (Finset.sum_le_sum fun u _ ↦ hv_bound u).trans_eq (by simp; ring)
    have hM_split : (Fintype.card ↥𝒲 : ℝ) ^ (n - 2) * (2 * (Fintype.card ↥𝒲 : ℝ) ^ 2) = 2 * M := by
      rw [show (Fintype.card ↥𝒲 : ℝ) ^ (n - 2) * (2 * (Fintype.card ↥𝒲 : ℝ) ^ 2) =
        2 * ((Fintype.card ↥𝒲 : ℝ) ^ (n - 2) * (Fintype.card ↥𝒲 : ℝ) ^ 2) by ring,
        ← pow_add, show n - 2 + 2 = n by omega]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdouble (by positivity))
      (by positivity)).trans_eq (by rw [hM_split]; ring)
  have hsum_p1 : (1 / 16 : ℝ) * M ≤ ∑ T : Fin n → ↥𝒲, p₁ T := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun (T : Fin n → ↥𝒲) _ ↦ hp1_lower T
    rw [Finset.sum_sub_distrib] at h1
    have hconst : (∑ _ : Fin n → ↥𝒲, μ) = μ * M := by simp [M]; ring
    have hoff : (∑ T : Fin n → ↥𝒲, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ((2 : ℝ) ^ w)⁻¹ ^ 2 * (2 : ℝ) ^ ((T i).1 ∩ (T j).1).card) ≤ 2 * μ ^ 2 * M := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → ↥𝒲)))]
      calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              ∑ T : Fin n → ↥𝒲, ((2 : ℝ) ^ w)⁻¹ ^ 2 * (2 : ℝ) ^ ((T i).1 ∩ (T j).1).card
          ≤ ∑ i : Fin n, ∑ _ ∈ Finset.univ.erase i, 2 * ((2 : ℝ) ^ w)⁻¹ ^ 2 * M :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hsum_pair i j hj
        _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (2 * ((2 : ℝ) ^ w)⁻¹ ^ 2 * M) := by
            simp [Finset.card_erase_of_mem]; ring
        _ ≤ (n : ℝ) * (n : ℝ) * (2 * ((2 : ℝ) ^ w)⁻¹ ^ 2 * M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (by exact_mod_cast Nat.sub_le n 1) (Nat.cast_nonneg n)) (by positivity)
        _ = 2 * μ ^ 2 * M := by dsimp [μ]; ring
    nlinarith [show (1 / 16 : ℝ) ≤ μ - 2 * μ ^ 2 by nlinarith]
  have hexists_T : ∃ T : Fin n → ↥𝒲, (1 / 16 : ℝ) ≤ p₁ T := by
    by_contra! hall
    have hne : (Finset.univ : Finset (Fin n → ↥𝒲)).Nonempty := by
      have : Nonempty ↥𝒲 := Fintype.card_pos_iff.mp hW_pos; exact Finset.univ_nonempty
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun T _ ↦ hall T
    linarith [show (∑ _ : Fin n → ↥𝒲, (1 / 16 : ℝ)) = (1 / 16 : ℝ) * M by simp [M]; ring]
  obtain ⟨T₀, hT₀⟩ := hexists_T
  refine ⟨fun j ↦ (T₀ j).1, fun j ↦ (Finset.mem_powersetCard.mp (T₀ j).2).2,
    fun i hi ↦ negCoordInf_directedTribesCube_eq_zero_of_lt _ hi,
    fun i hi ↦ (negCoordInf_directedTribesCube_le_of_ge _ hi).trans ?_, ?_⟩
  · rw [(Finset.mem_powersetCard.mp (T₀ ⟨i.val - n, by omega⟩).2).2]; exact h2w_inv_le
  · linarith [quarter_prob_activeTribes_eq_one_le_monoDist (fun j ↦ (T₀ j).1)]

/-- **Counterexample to Directed KKL** (Theorem 5, ): there exist absolute
constants $C > 0$ and $c > 0$ such that for every $n \ge 1$, there exists a Boolean function
$f : \{0, 1\}^{2n} \to \{0, 1\}$ with $\mathrm{Inf}^-_i(f) = 0$ for all $i < n$,
$\mathrm{Inf}^-_i(f) \le C / n$ for all $i \ge n$, and $\varepsilon(f) \ge c$. -/
theorem exists_directed_kkl_counterexample :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∃ f : (Fin (2 * n) → Bool) → Bool,
      (∀ i : Fin (2 * n), i.val < n → negCoordInf i f = 0) ∧
      (∀ i : Fin (2 * n), n ≤ i.val → negCoordInf i f ≤ C / (n : ℝ)) ∧ c ≤ monoDist f := by
  refine ⟨512, 1 / 64, by norm_num, by norm_num, fun n hn ↦ ?_⟩
  by_cases hn512 : 512 ≤ n
  · obtain ⟨T, -, hzero, hsmall, hdist⟩ := exists_directedTribesCube_counterexample n hn512
    refine ⟨directedTribesCube T, hzero, fun i hi ↦ (hsmall i hi).trans ?_, hdist⟩
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
  · let i₀ : Fin (2 * n) := ⟨n, by omega⟩
    let f : (Fin (2 * n) → Bool) → Bool := fun z ↦ !(z i₀)
    refine ⟨f, fun i hi ↦ ?_, fun i _ ↦ ?_, ?_⟩
    · have hne : i₀ ≠ i := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [i₀] at hv; omega
      have hnot : ∀ z : Fin (2 * n) → Bool, i ∉ negSensitiveCoords f z := fun z hm ↦ by
        rw [mem_negSensitiveCoords_iff_eq] at hm
        have heq : f (flipCoord i z) = f z := by dsimp [f]; rw [flipCoord_of_ne z hne]
        rw [heq, hm.2.1] at hm; exact Bool.false_ne_true hm.2.2.symm
      rw [negCoordInf_eq_two_mul_cubeExpect,
        (cubeExpect_eq_zero_iff_of_nonneg fun _ ↦ by split_ifs <;> norm_num).mpr
          fun z ↦ by simp [hnot z], mul_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_le : (n : ℝ) ≤ 512 := by exact_mod_cast (by omega : n ≤ 512)
      exact (negCoordInf_le_boolCoordInf i f).trans
        ((boolCoordInf_le_one i f).trans ((le_div_iff₀ hn_pos).mpr (by linarith)))
    · dsimp [f]; rw [monoDist_antiDictator i₀]; norm_num

private lemma not_eventually_exists_negCoordInf_ge_pow_monoDist (p : ℕ) :
    ¬ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ m in Filter.atTop, ∀ f : (Fin m → Bool) → Bool,
        ∃ i : Fin m, c₀ * (monoDist f ^ p * (Real.log (m : ℝ) / (m : ℝ))) ≤ negCoordInf i f := by
  rintro ⟨c₀, hc₀, hev⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨C, c, hC, hc, hce⟩ := exists_directed_kkl_counterexample
  have hcp_pos : 0 < c ^ p := pow_pos hc p
  let B : ℝ := (2 * C) / (c₀ * c ^ p)
  let M : ℕ := Nat.ceil (Real.exp (max 0 B)) + max 1 N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hexp_lt : Real.exp B < ((2 * M : ℕ) : ℝ) := by
    have hM_gt : (Nat.ceil (Real.exp (max 0 B)) : ℝ) < ((2 * M : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp (max 0 B)) < 2 * M)
    linarith [Nat.le_ceil (Real.exp (max 0 B)), Real.exp_le_exp.mpr (le_max_right 0 B)]
  have hlog_gt : B < Real.log ((2 * M : ℕ) : ℝ) := by
    rw [← Real.log_exp B]; exact Real.log_lt_log (Real.exp_pos B) hexp_lt
  obtain ⟨f, hzero, hsmall, hdist⟩ := hce M (by omega)
  obtain ⟨i, hi⟩ := hN (2 * M) (by omega) f
  have hinf_le : negCoordInf i f ≤ C / (M : ℝ) := by
    by_cases hlt : i.val < M <;> [(rw [hzero i hlt]; positivity); exact hsmall i (by omega)]
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hlog_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) := (hB_pos.trans hlog_gt).le
  have hlhs :
      c₀ * (c ^ p * (Real.log ((2 * M : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))) ≤ C / (M : ℝ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hdist p)
      (by positivity)) hc₀.le).trans (hi.trans hinf_le)
  have hcast2M : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  rw [hcast2M] at hlhs hlog_gt
  have hmul := mul_le_mul_of_nonneg_left hlhs (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))
  field_simp [hM_pos.ne'] at hmul
  linarith [show Real.log (2 * (M : ℝ)) ≤ B by
    dsimp [B]; rw [le_div_iff₀ (mul_pos hc₀ hcp_pos)]; linarith]

/-- **Refutation of the Asymptotic Directed KKL Conjecture**:
`Papers.arxiv_2210_02035.AsymptoticDirectedKKLConjecture` is false. -/
theorem not_asymptoticDirectedKKLConjecture : ¬ AsymptoticDirectedKKLConjecture := by
  intro h; obtain ⟨c₀, hc₀, hev⟩ := asymptoticDirectedKKLConjecture_iff.mp h
  refine not_eventually_exists_negCoordInf_ge_pow_monoDist 1 ⟨c₀, hc₀, hev.mono fun m hm f ↦ ?_⟩
  simpa only [pow_one] using hm f

/-- **Refutation of the Directed KKL Conjecture**:
`Papers.arxiv_2210_02035.DirectedKKLConjecture` is false. -/
theorem not_directedKKLConjecture : ¬ DirectedKKLConjecture :=
  fun h ↦ not_asymptoticDirectedKKLConjecture
    (asymptoticDirectedKKLConjecture_of_directedKKLConjecture h)

/-- **Refutation of the Asymptotic Directed Eldan–Gross Conjecture**:
`Papers.arxiv_2210_02035.AsymptoticDirectedEldanGrossConjecture` is false. -/
theorem not_asymptoticDirectedEldanGrossConjecture :
    ¬ AsymptoticDirectedEldanGrossConjecture :=
  fun h ↦ not_eventually_exists_negCoordInf_ge_pow_monoDist 2
    (exists_eventually_negCoordInf_ge_of_asymptoticDirectedEldanGrossConjecture h)

/-- **Refutation of the Directed Eldan–Gross Conjecture**:
`Papers.arxiv_2210_02035.DirectedEldanGrossConjecture` is false. -/
theorem not_directedEldanGrossConjecture : ¬ DirectedEldanGrossConjecture :=
  fun h ↦ not_asymptoticDirectedEldanGrossConjecture
    (asymptoticDirectedEldanGrossConjecture_of_directedEldanGrossConjecture h)

end ProbabilisticExistence

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Intended-domain directed-tribes witness at $n = 512$ ($\mathrm{Fin}\,1024 \to \mathrm{Bool}$),
exhibiting $512$ clauses of width $12$ with zero negative influence on coordinates $< 512$,
negative influence at most $1 / 512$ on coordinates $\ge 512$, and distance at least $1 / 64$ to
monotonicity. -/
theorem exists_intended_domain_directedTribes_witness_512 :
    ∃ T : Fin 512 → Finset (Fin 512),
      (∀ j : Fin 512, (T j).card = 12) ∧
      (∀ i : Fin 1024, i.val < 512 → negCoordInf i (directedTribesCube T) = 0) ∧
      (∀ i : Fin 1024, 512 ≤ i.val →
        negCoordInf i (directedTribesCube T) ≤ (1 / 512 : ℝ)) ∧
      (1 / 64 : ℝ) ≤ monoDist (directedTribesCube T) := by
  have hlog : Nat.log 2 512 = 9 :=
    (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨T, hcard, hzero, hsmall, hdist⟩ := exists_directedTribesCube_counterexample 512 le_rfl
  rw [hlog] at hcard
  exact ⟨T, hcard, hzero, fun i hi ↦ by simpa using hsmall i hi, hdist⟩

/-- Explicit deterministic singleton-clause family $T_0 = \{0\}$, $T_1 = \{1\}$ on
$\mathrm{Fin}\,2$. -/
def smallTribesFamily (j : Fin 2) : Finset (Fin 2) := {j}

lemma smallTribesFamily_def (j : Fin 2) : smallTribesFamily j = {j} := by
  rw [smallTribesFamily]

@[simp, grind =] lemma card_smallTribesFamily (j : Fin 2) :
    (smallTribesFamily j).card = 1 := by
  rw [smallTribesFamily_def, Finset.card_singleton]

/-- Explicit non-vacuity verification on $\mathrm{Fin}\,4 \to \mathrm{Bool}$ ($n = 2$) for
`Papers.arxiv_2210_02035.directedTribesCube` `Papers.arxiv_2210_02035.smallTribesFamily`,
confirming strictly positive distance to monotonicity, vanishing negative influence alongside
strictly positive undirected influence on the first $n$ coordinates, and strictly positive negative
influence on the last $n$ coordinates. -/
theorem directedTribesCube_smallTribesFamily_nonvacuity :
    0 < monoDist (directedTribesCube smallTribesFamily) ∧
      (∀ i : Fin 4, i.val < 2 →
        negCoordInf i (directedTribesCube smallTribesFamily) = 0 ∧
          0 < boolCoordInf i (directedTribesCube smallTribesFamily)) ∧
      (∀ i : Fin 4, 2 ≤ i.val →
        0 < negCoordInf i (directedTribesCube smallTribesFamily)) := by
  set F : (Fin 4 → Bool) → Bool := directedTribesCube smallTribesFamily
  have hF_eval : ∀ z : Fin 4 → Bool, F z = ((z 0 && !(z 2)) || (z 1 && !(z 3))) := fun z ↦ by
    dsimp [F]
    rw [directedTribesCube_apply]
    have h0l : finTwoMulSumEquiv 2 (Sum.inl 0) = 0 :=
      Fin.ext (by rw [val_finTwoMulSumEquiv_inl]; rfl)
    have h1l : finTwoMulSumEquiv 2 (Sum.inl 1) = 1 :=
      Fin.ext (by rw [val_finTwoMulSumEquiv_inl]; rfl)
    have h0r : finTwoMulSumEquiv 2 (Sum.inr 0) = 2 :=
      Fin.ext (by rw [val_finTwoMulSumEquiv_inr]; rfl)
    have h1r : finTwoMulSumEquiv 2 (Sum.inr 1) = 3 :=
      Fin.ext (by rw [val_finTwoMulSumEquiv_inr]; rfl)
    exact Bool.eq_iff_iff.mpr (by
      simp only [directedTribes_eq_true_iff, smallTribesFamily_def, tribeClause_eq_true_iff,
        Finset.mem_singleton, forall_eq, Fin.exists_fin_two, h0l, h1l, h0r, h1r,
        Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'])
  have hnot_mono : ¬ Monotone F := fun hmono ↦ by
    have hbad := hmono (fun k ↦ by fin_cases k <;> decide :
      (![true, false, false, true] : Fin 4 → Bool) ≤ ![true, false, true, true])
    rw [show F ![true, false, false, true] = true by rw [hF_eval]; decide,
      show F ![true, false, true, true] = false by rw [hF_eval]; decide] at hbad
    exact (by decide : ¬ (true ≤ false)) hbad
  refine ⟨monoDist_pos_iff.mpr hnot_mono, fun i hi ↦ ⟨
    negCoordInf_directedTribesCube_eq_zero_of_lt smallTribesFamily hi, ?_⟩, fun i hi ↦ ?_⟩
  · rw [boolCoordInf_eq_cubeExpect_ne]; by_contra hle
    have h0 := (cubeExpect_eq_zero_iff_of_nonneg (fun _ ↦ by split_ifs <;> norm_num)).mp
      (le_antisymm (le_of_not_gt hle) (cubeExpect_nonneg fun _ ↦ by split_ifs <;> norm_num))
    let z : Fin 4 → Bool := ![false, false, false, false]
    have hfflip : F (flipCoord i z) = true := by
      rw [hF_eval]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [z, flipCoord_same, flipCoord_of_ne]
    have hzi := h0 z; rw [show F z = false by rw [hF_eval]; decide, hfflip] at hzi
    norm_num at hzi
  · rw [negCoordInf_eq_two_mul_cubeExpect]; refine mul_pos zero_lt_two ?_; by_contra hle
    have h0 := (cubeExpect_eq_zero_iff_of_nonneg (fun _ ↦ by split_ifs <;> norm_num)).mp
      (le_antisymm (le_of_not_gt hle) (cubeExpect_nonneg fun _ ↦ by split_ifs <;> norm_num))
    let z : Fin 4 → Bool :=
      if i = 2 then ![true, false, false, false] else ![false, true, false, false]
    have hzi := h0 z
    have hmem : i ∈ negSensitiveCoords F z := by
      rw [mem_negSensitiveCoords_iff_eq]
      rcases (by omega : i = 2 ∨ i = 3) with rfl | rfl <;>
        refine ⟨by decide, by rw [hF_eval]; decide, ?_⟩ <;>
        (rw [hF_eval]; simp [z, flipCoord_same, flipCoord_of_ne])
    simp [hmem] at hzi

end NonVacuity

end Papers.arxiv_2210_02035
