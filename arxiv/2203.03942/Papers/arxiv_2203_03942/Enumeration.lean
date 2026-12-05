module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Maciej Ulas, "On the
   Diophantine equation $\sigma_{2}(\overline{X}_{n})=\sigma_{n}(\overline{X}_{n})$",
   arXiv:2203.03942, https://arxiv.org/abs/2203.03942. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2203_03942.Boundedness
public import Papers.arxiv_2203_03942.Defs

/-!
# Enumeration of Small Solutions for $n \leq 16$ and Asymptotic Ratio Growth

This module formalizes the explicit enumeration of $S(n)$ for $3 \leq n \leq 16$ (Theorem 2.14 and
Table 1 of Miska and Ulas, arXiv:2203.03942) together with the divergence of the maximal ratio
$\max_{\overline{X}_n \in S(n)} x_n / x_{n-1}$ as $n \to +\infty$.

## Main declarations

* `solutionSet_three_eq` through `solutionSet_sixteen_eq`: explicit set equalities enumerating all
  elements of $S(n)$ for every $3 \leq n \leq 16$.
* `ncard_solutionSet_three` through `ncard_solutionSet_sixteen`: exact cardinalities $|S(n)|$ for
  $3 \leq n \leq 16$, namely `3, 2, 7, 4, 7, 5, 5, 10, 26, 10, 9, 10, 13, 9`.
* `maxLastRatio`: the maximal ratio $\max_{\overline{X}_n \in S(n)} x_n / x_{n-1}$ for
  $n \geq 3$.
* `tendsto_sup_ratio_atTop` and `limsup_sup_ratio_eq_top`: proofs that
  $\max_{\overline{X}_n \in S(n)} x_n / x_{n-1} \to +\infty$ and
  $\limsup_{n \to +\infty} \max_{\overline{X}_n \in S(n)} x_n / x_{n-1} = +\infty$.

## Source correspondence

* Section 2: Theorem , Table 1 (`|S(n)|` for
  $3 \leq n \leq 16$), and the Corollary on
  $\limsup_{n \to +\infty} \max_{\overline{X}_n \in S(n)} x_n / x_{n-1} = +\infty$ in
  `main.tex` (arXiv:2203.03942).

## Formalization Notes

Two minor typographic misprints in the printed lists of Theorem
(`main.tex` lines 474–475) are corrected in the formal statements: in $S(9)$,
$(\overline{1}_{67}, 3, 6, 29)$ is the $9$-tuple $(\overline{1}_6, 3, 6, 29)$, and in $S(10)$,
$(\overline{1}_8, 2, 13, 38)$ is the $10$-tuple $(\overline{1}_7, 2, 13, 38)$.
-/

@[expose] public section

namespace Papers.arxiv_2203_03942

open Filter Finset

/-! ### Elementary symmetric polynomials on lists and tuple reconstruction -/

private def listEsymmTwo : List ℕ → ℕ
  | [] => 0
  | a :: t => a * t.sum + listEsymmTwo t

private theorem listEsymmTwo_eq_multiset_esymm (l : List ℕ) :
    listEsymmTwo l = ((l : Multiset ℕ)).esymm 2 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [listEsymmTwo, ← Multiset.cons_coe, Multiset.esymm_cons, Multiset.esymm_one,
      Multiset.sum_coe, ih]
    ring

private theorem multiset_univ_eq_ofFn {m : ℕ} (y : Fin m → ℕ) :
    (Finset.univ : Finset (Fin m)).val.map y = (List.ofFn y : Multiset ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcons : (Finset.univ : Finset (Fin (m + 1))).val.map y =
        y 0 ::ₘ (Finset.univ : Finset (Fin m)).val.map (Fin.tail y) := by
      have huniv : (Finset.univ : Finset (Fin (m + 1))) =
          insert 0 ((Finset.univ : Finset (Fin m)).map (Fin.succEmb m)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_iff]
        exact Fin.cases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, trivial, rfl⟩) j
      have hnotmem : (0 : Fin (m + 1)) ∉ (Finset.univ : Finset (Fin m)).map (Fin.succEmb m) := by
        simp
      rw [huniv, Finset.insert_val_of_notMem hnotmem, Multiset.map_cons, Finset.map_val,
        Multiset.map_map]
      rfl
    rw [hcons, ih (Fin.tail y), List.ofFn_succ, Multiset.cons_coe]
    rfl

private theorem list_sum_ofFn_eq {m : ℕ} (y : Fin m → ℕ) :
    (List.ofFn y).sum = esymmTuple y 1 := by
  rw [esymmTuple_def, multiset_univ_eq_ofFn, Multiset.esymm_one, Multiset.sum_coe]

private theorem listEsymmTwo_ofFn_eq {m : ℕ} (y : Fin m → ℕ) :
    listEsymmTwo (List.ofFn y) = esymmTuple y 2 := by
  rw [listEsymmTwo_eq_multiset_esymm, esymmTuple_def, multiset_univ_eq_ofFn]

private theorem list_prod_ofFn_eq {m : ℕ} (y : Fin m → ℕ) :
    (List.ofFn y).prod = esymmTuple y m := by
  rw [esymmTuple_self]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih (fun i ↦ y i.succ)]

private def buildTuple {n i : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n) (y : Fin (i - 2) → ℕ)
    (a b : ℕ) : Fin n → ℕ :=
  fun j ↦
    if h1 : j.1 < n - i then 1
    else if h2 : j.1 < n - 2 then y ⟨j.1 - (n - i), by omega⟩
    else if j.1 = n - 2 then a
    else b

private theorem ofFn_buildTuple {n i : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n) (y : Fin (i - 2) → ℕ)
    (a b : ℕ) :
    List.ofFn (buildTuple hi3 hin y a b) =
      List.replicate (n - i) 1 ++ List.ofFn y ++ [a, b] := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    simp only [List.length_ofFn] at hk1
    rw [List.getElem_ofFn]
    dsimp only [buildTuple]
    split_ifs with h1 h2 h3
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_replicate, List.length_ofFn]
      have hidx : k - (n - i + (i - 2)) = 0 := by omega
      simp [hidx]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_replicate, List.length_ofFn]
      have hidx : k - (n - i + (i - 2)) = 1 := by omega
      simp [hidx]

private theorem initTuple_buildTuple {n i : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n) (y : Fin (i - 2) → ℕ)
    (a b : ℕ) :
    initTuple (buildTuple hi3 hin y a b) = onesPrefix (n - 2) (i - 2) y := by
  ext j
  dsimp only [initTuple_apply, buildTuple]
  split_ifs with h1 h2 h3
  · exact (onesPrefix_apply_of_lt y (show j.1 < (n - 2) - (i - 2) by omega)).symm
  · rw [onesPrefix_apply_of_le y (show (n - 2) - (i - 2) ≤ j.1 by omega)]
    congr 1; ext; dsimp; omega
  · omega
  · omega

private theorem buildTuple_second_last {n i : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n)
    (y : Fin (i - 2) → ℕ) (a b : ℕ) :
    buildTuple hi3 hin y a b ⟨n - 2, by omega⟩ = a := by
  simp only [buildTuple]
  split_ifs <;> omega

private theorem buildTuple_last {n i : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n)
    (y : Fin (i - 2) → ℕ) (a b : ℕ) :
    buildTuple hi3 hin y a b ⟨n - 1, by omega⟩ = b := by
  simp only [buildTuple]
  split_ifs <;> omega

private theorem buildTuple_pos {n i : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n) {y : Fin (i - 2) → ℕ}
    (hy : ∀ j, 2 ≤ y j) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (j : Fin n) :
    0 < buildTuple hi3 hin y a b j := by
  dsimp only [buildTuple]
  split_ifs with h1 h2 h3
  · omega
  · have := hy ⟨j.1 - (n - i), by omega⟩; omega
  · omega
  · omega

private theorem buildTuple_apply_of_lt {n i : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n)
    (y : Fin (i - 2) → ℕ) (a b : ℕ) {j : Fin n} (hj : j.1 < n - i) :
    buildTuple hi3 hin y a b j = 1 := by
  simp only [buildTuple]
  split_ifs
  rfl

private theorem buildTuple_apply_mid {n i : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n)
    (y : Fin (i - 2) → ℕ) (a b : ℕ) {j : Fin n} (hj1 : n - i ≤ j.1) (hj2 : j.1 < n - 2) :
    buildTuple hi3 hin y a b j = y ⟨j.1 - (n - i), by omega⟩ := by
  simp only [buildTuple]
  split_ifs <;> omega

private theorem buildTuple_monotone {n i : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n) {y : Fin (i - 2) → ℕ}
    (hy : ∀ j, 2 ≤ y j) (hmono : Monotone y) {a b : ℕ}
    (hya : y ⟨i - 3, by omega⟩ ≤ a) (hab : a ≤ b) :
    Monotone (buildTuple hi3 hin y a b) := by
  intro j k hjk
  have hjk' : j.1 ≤ k.1 := hjk
  by_cases hj1 : j.1 < n - i
  · rw [buildTuple_apply_of_lt hi3 hin y a b hj1]
    exact buildTuple_pos hi3 hin hy ((by omega : 1 ≤ 2).trans ((hy _).trans hya))
      (((by omega : 1 ≤ 2).trans ((hy _).trans hya)).trans hab) k
  · by_cases hj2 : j.1 < n - 2
    · rw [buildTuple_apply_mid hi3 hin y a b (Nat.not_lt.mp hj1) hj2]
      by_cases hk2 : k.1 < n - 2
      · rw [buildTuple_apply_mid hi3 hin y a b (by omega) hk2]
        exact hmono (show (⟨j.1 - (n - i), by omega⟩ : Fin (i - 2)) ≤ ⟨k.1 - (n - i), by omega⟩ by
          simp only [Fin.le_def]; omega)
      · have hle : (⟨j.1 - (n - i), by omega⟩ : Fin (i - 2)) ≤ ⟨i - 3, by omega⟩ := by
          simp only [Fin.le_def]; omega
        by_cases hk3 : k.1 = n - 2
        · have hk_eq : k = ⟨n - 2, by omega⟩ := by ext; exact hk3
          rw [hk_eq, buildTuple_second_last]
          exact (hmono hle).trans hya
        · have hk_eq : k = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
          rw [hk_eq, buildTuple_last]
          exact ((hmono hle).trans hya).trans hab
    · by_cases hj3 : j.1 = n - 2
      · have hj_eq : j = ⟨n - 2, by omega⟩ := by ext; exact hj3
        rw [hj_eq, buildTuple_second_last]
        by_cases hk3 : k.1 = n - 2
        · have hk_eq : k = ⟨n - 2, by omega⟩ := by ext; exact hk3
          rw [hk_eq, buildTuple_second_last]
        · have hk_eq : k = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
          rw [hk_eq, buildTuple_last]; exact hab
      · have hj_eq : j = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
        have hk_eq : k = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
        rw [hj_eq, hk_eq]

/-! ### Computable search and correctness for $3 \leq n \leq 16$ -/

private def searchStrictlyGeTwo : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _, maxProd => if 1 ≤ maxProd then [[]] else []
  | len + 1, minVal, maxVal, maxProd =>
    if maxProd < minVal ^ (len + 1) then []
    else
      (List.range (maxVal + 1 - minVal)).flatMap fun k ↦
        let v := minVal + k
        if maxProd < v ^ (len + 1) then []
        else (searchStrictlyGeTwo len v maxVal (maxProd / v)).map (v :: ·)

private def divisorsUpToSqrtChunk (f : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, base =>
    if f < base * base then []
    else
      ((List.range 64).filterMap fun r ↦
        let d := base + r
        if d * d ≤ f ∧ d ∣ f then some d else none) ++
        divisorsUpToSqrtChunk f fuel (base + 64)

private def completionsOfTail (n i : ℕ) (y : List ℕ) : List (List ℕ) :=
  let sn2 := y.prod
  if sn2 < 2 then []
  else
    let ones := n - i
    let s1 := ones + y.sum
    let s2 := ones * (ones - 1) / 2 + ones * y.sum + listEsymmTwo y
    let f := s1 ^ 2 + s2 * (sn2 - 1)
    let q := sn2 - 1
    let lastP := y.getLastD 2
    (divisorsUpToSqrtChunk f ((s1 * sn2) / 64 + 1) 1).flatMap fun d1 ↦
      let d2 := f / d1
      if q ∣ (s1 + d1) ∧ q ∣ (s1 + d2) then
        let a := (s1 + d1) / q
        let b := (s1 + d2) / q
        if lastP ≤ a ∧ a ≤ b then [List.replicate ones 1 ++ y ++ [a, b]] else []
      else []

private def searchSolutionsWith (n i : ℕ) : List (List ℕ) :=
  if i < 3 ∨ n < i ∨ n.choose 2 < 2 ^ (i - 2) then []
  else
    let maxVal := if n ≤ 11 then n.choose 2 else 13
    (searchStrictlyGeTwo (i - 2) 2 maxVal (n.choose 2)).flatMap (completionsOfTail n i)

private def searchSolutions (n : ℕ) : List (List ℕ) :=
  (List.range (n + 1)).flatMap (searchSolutionsWith n)

private theorem pow_le_prod_of_ge {l : List ℕ} {v : ℕ} (hl : ∀ u ∈ l, v ≤ u) :
    v ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (hl a (List.mem_cons_self ..))
      (ih fun u hu ↦ hl u (List.mem_cons_of_mem a hu))

private theorem getLastD_eq_getElem_sub_one (l : List ℕ) (hl : 0 < l.length) (d : ℕ) :
    l.getLastD d = l[l.length - 1] := by
  induction l with
  | nil => simp at hl
  | cons u t ih =>
    cases t with
    | nil => rfl
    | cons v t' => exact ih (by simp)

private theorem mem_searchStrictlyGeTwo_iff (len minVal maxVal maxProd : ℕ)
    (hmin : 2 ≤ minVal) (l : List ℕ) :
    l ∈ searchStrictlyGeTwo len minVal maxVal maxProd ↔
      l.length = len ∧ (∀ v ∈ l, minVal ≤ v ∧ v ≤ maxVal) ∧
        l.Pairwise (· ≤ ·) ∧ l.prod ≤ maxProd := by
  induction len generalizing minVal maxProd l with
  | zero =>
    simp only [searchStrictlyGeTwo, List.length_eq_zero_iff]
    constructor
    · intro hl
      split_ifs at hl with h1
      · rw [List.mem_singleton] at hl
        subst hl
        simp [h1]
      · simp at hl
    · rintro ⟨rfl, _, _, hprod⟩
      simp at hprod
      simp [hprod]
  | succ len ih =>
    simp only [searchStrictlyGeTwo]
    split_ifs with hlt
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro hlen hbounds _ hprod
      have hpow : minVal ^ (len + 1) ≤ l.prod := by
        rw [← hlen]
        exact pow_le_prod_of_ge fun u hu ↦ (hbounds u hu).1
      omega
    · simp only [List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨k, hk, hmem⟩
        split_ifs at hmem with hvpow
        · simp at hmem
        · rw [List.mem_map] at hmem
          rcases hmem with ⟨q, hq, rfl⟩
          rw [ih (minVal + k) (maxProd / (minVal + k)) (by omega) q] at hq
          rcases hq with ⟨hqlen, hqbounds, hqpair, hqprod⟩
          refine ⟨by simp [hqlen], ?_, ?_, ?_⟩
          · intro u hu
            rw [List.mem_cons] at hu
            rcases hu with rfl | hu
            · omega
            · have := hqbounds u hu
              omega
          · rw [List.pairwise_cons]
            exact ⟨fun u hu ↦ (hqbounds u hu).1, hqpair⟩
          · rw [List.prod_cons]
            exact (Nat.mul_le_mul_left _ hqprod).trans (Nat.mul_div_le maxProd (minVal + k))
      · rintro ⟨hlen, hbounds, hpair, hprod⟩
        cases l with
        | nil => simp at hlen
        | cons v q =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [List.pairwise_cons] at hpair
          have hv_bounds := hbounds v (List.mem_cons_self ..)
          have hq_bounds : ∀ u ∈ q, v ≤ u ∧ u ≤ maxVal := fun u hu ↦
            ⟨hpair.1 u hu, (hbounds u (List.mem_cons_of_mem v hu)).2⟩
          have hv_pow : v ^ (len + 1) ≤ (v :: q).prod := by
            rw [← hlen]
            exact pow_le_prod_of_ge (l := v :: q) (v := v) fun u hu ↦ by
              rw [List.mem_cons] at hu
              rcases hu with rfl | hu
              · exact le_rfl
              · exact hpair.1 u hu
          refine ⟨v - minVal, by omega, ?_⟩
          have hv_eq : minVal + (v - minVal) = v := by omega
          rw [hv_eq]
          split_ifs with hvpow'
          · omega
          · rw [List.mem_map]
            refine ⟨q, (ih v (maxProd / v) (by omega) q).mpr ⟨hlen, hq_bounds, hpair.2, ?_⟩, rfl⟩
            rw [List.prod_cons] at hprod
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hprod)

private theorem mem_divisorsUpToSqrtChunk_sound {f fuel base d : ℕ} (hbase : 1 ≤ base)
    (hd : d ∈ divisorsUpToSqrtChunk f fuel base) :
    1 ≤ d ∧ d * d ≤ f ∧ d ∣ f := by
  induction fuel generalizing base with
  | zero => simp [divisorsUpToSqrtChunk] at hd
  | succ fuel ih =>
    simp only [divisorsUpToSqrtChunk] at hd
    split_ifs at hd with hlt
    · simp at hd
    · rw [List.mem_append] at hd
      rcases hd with hd1 | hd2
      · rw [List.mem_filterMap] at hd1
        rcases hd1 with ⟨r, _, hr⟩
        split_ifs at hr with hcond
        · cases hr
          exact ⟨by omega, hcond.1, hcond.2⟩
      · exact ih (by omega) hd2

private theorem mem_divisorsUpToSqrtChunk_complete {f fuel base d : ℕ} (hbase : base ≤ d)
    (hsq : d * d ≤ f) (hdvd : d ∣ f) (hfuel : d < 64 * fuel + base) :
    d ∈ divisorsUpToSqrtChunk f fuel base := by
  induction fuel generalizing base with
  | zero => omega
  | succ fuel ih =>
    simp only [divisorsUpToSqrtChunk]
    have hnotlt : ¬ f < base * base := by
      have : base * base ≤ d * d := Nat.mul_le_mul hbase hbase
      omega
    rw [ite_eq_right hnotlt, List.mem_append]
    by_cases hr : d - base < 64
    · left
      rw [List.mem_filterMap]
      refine ⟨d - base, List.mem_range.mpr hr, ?_⟩
      have heq : base + (d - base) = d := by omega
      simp [heq, hsq, hdvd]
    · right
      exact ih (by omega) (by omega)

private theorem third_last_le_thirteen_of_le_sixteen {n : ℕ} (hn3 : 3 ≤ n) (hn16 : n ≤ 16)
    {x : Fin n → ℕ} (hx : x ∈ solutionSet n) :
    x ⟨n - 3, by omega⟩ ≤ 13 := by
  by_contra hgt
  have ha : 14 ≤ x ⟨n - 3, by omega⟩ := by omega
  set p := esymmTuple (initTuple x) (n - 2)
  set s1 := esymmTuple (initTuple x) 1
  set s2 := esymmTuple (initTuple x) 2
  have ha_le_p : x ⟨n - 3, by omega⟩ ≤ p := by
    dsimp only [p]
    rw [esymmTuple_self]
    exact Finset.single_le_prod (f := initTuple x) (fun j _ ↦ hx.1 _)
      (Finset.mem_univ (⟨n - 3, by omega⟩ : Fin (n - 2)))
  have hp : 14 ≤ p := ha.trans ha_le_p
  rcases esymm_init_le_of_mem_solutionSet hn3 hx with ⟨hs1_le, hs2_le⟩
  rcases exists_divisors_of_mem_solutionSet hn3 hx with
    ⟨d1, d2, _, _, hd12, hdprod, heq1, _⟩
  have hmono : x ⟨n - 3, by omega⟩ ≤ x ⟨n - 2, by omega⟩ :=
    hx.2.1 (show (⟨n - 3, by omega⟩ : Fin n) ≤ ⟨n - 2, by omega⟩ by simp [Fin.le_def]; omega)
  have hmul_le : 14 * (p - 1) ≤ s1 + d1 := by
    have h1 : 14 * (p - 1) ≤ x ⟨n - 2, by omega⟩ * (p - 1) :=
      Nat.mul_le_mul_right _ (ha.trans hmono)
    have h2 : x ⟨n - 2, by omega⟩ * (p - 1) = s1 + d1 := heq1
    omega
  have hs1_small : s1 ≤ 13 + p := by
    have : s1 ≤ (n - 3) + p := hs1_le
    omega
  have hs2_small : s2 ≤ 78 + 13 * p := by
    have h13 : (13 : ℕ).choose 2 = 78 := by decide
    have hchoose : (n - 3).choose 2 ≤ (13 : ℕ).choose 2 := Nat.choose_le_choose 2 (by omega)
    have hmul : (n - 3) * p ≤ 13 * p := Nat.mul_le_mul_right p (by omega)
    have h2 : s2 ≤ (n - 3).choose 2 + (n - 3) * p := hs2_le
    omega
  have hd1_ge : 10 * p ≤ d1 := by
    have h14 : 14 * (p - 1) + 14 = 14 * p := by omega
    omega
  have hd1_sq : d1 * d1 ≤ s1 ^ 2 + s2 * (p - 1) := by
    have h1 : d1 * d1 ≤ rhsFactor n (initTuple x) :=
      (Nat.mul_le_mul_left d1 hd12).trans (le_of_eq hdprod)
    rwa [rhsFactor_def] at h1
  have hprod_le : s2 * (p - 1) ≤ (78 + 13 * p) * p :=
    (Nat.mul_le_mul_right _ hs2_small).trans (Nat.mul_le_mul_left _ (by omega))
  nlinarith

private theorem ofFn_mem_searchSolutions_of_mem_solutionSet {n : ℕ} (hn3 : 3 ≤ n)
    (hn16 : n ≤ 16) {x : Fin n → ℕ} (hx : x ∈ solutionSet n) :
    List.ofFn x ∈ searchSolutions n := by
  have hx' := hx
  rw [solutionSet_eq_iUnion, Set.mem_iUnion] at hx'
  rcases hx' with ⟨i, hi⟩
  rw [Set.mem_iUnion, Finset.mem_range] at hi
  rcases hi with ⟨hin_lt, hxi⟩
  have hin : i ≤ n := by omega
  have hi3 : 3 ≤ i := by
    by_contra hlt
    have hemp := solutionSetWith_eq_empty_of_le_two hn3 (by omega : i ≤ 2)
    rw [hemp] at hxi
    exact Set.notMem_empty _ hxi
  have hpow2 : 2 ^ (i - 2) ≤ n.choose 2 :=
    two_pow_sub_two_le_choose_two_of_nonempty hn3 hin ⟨x, hxi⟩
  let y : Fin (i - 2) → ℕ := fun j ↦ x ⟨(n - i) + j.1, by omega⟩
  let a := x ⟨n - 2, by omega⟩
  let b := x ⟨n - 1, by omega⟩
  have hx_eq : x = buildTuple hi3 hin y a b := by
    ext j
    dsimp only [buildTuple]
    split_ifs with h1 h2 h3
    · exact hxi.2.1 j h1
    · dsimp only [y]; congr 1; ext; dsimp; omega
    · dsimp only [a]; congr 1; ext; dsimp; omega
    · dsimp only [b]; congr 1; ext; dsimp; omega
  have hy2 : ∀ j, 2 ≤ y j := fun j ↦ hxi.2.2 ⟨(n - i) + j.1, by omega⟩ (by dsimp; omega)
  have hthird := third_last_le_thirteen_of_le_sixteen hn3 hn16 hx
  have hy_max : ∀ j, y j ≤ (if n ≤ 11 then n.choose 2 else 13) := by
    intro j
    have hj_le : y j ≤ x ⟨n - 3, by omega⟩ :=
      hx.2.1 (show (⟨(n - i) + j.1, by omega⟩ : Fin n) ≤ ⟨n - 3, by omega⟩ by
        simp only [Fin.le_def]; omega)
    split_ifs with hn11
    · exact hj_le.trans (third_last_le_choose_two hn3 hx)
    · exact hj_le.trans hthird
  have hy_mono : Monotone y := fun j k hjk ↦
    hx.2.1 (show (⟨(n - i) + j.1, by omega⟩ : Fin n) ≤ ⟨(n - i) + k.1, by omega⟩ by
      simp only [Fin.le_def]; exact Nat.add_le_add_left hjk _)
  have hinit_eq : initTuple x = onesPrefix (n - 2) (i - 2) y := by
    rw [hx_eq, initTuple_buildTuple]
  have hsub_len : i - 2 ≤ n - 2 := by omega
  have hsub_eq : (n - 2) - (i - 2) = n - i := by omega
  have hy_prod : (List.ofFn y).prod ≤ n.choose 2 := by
    rw [list_prod_ofFn_eq, ← esymmTuple_onesPrefix_self hsub_len y, ← hinit_eq, esymmTuple_self]
    exact prod_init_le_choose_two hn3 hx
  have hy_mem : List.ofFn y ∈
      searchStrictlyGeTwo (i - 2) 2 (if n ≤ 11 then n.choose 2 else 13) (n.choose 2) := by
    rw [mem_searchStrictlyGeTwo_iff (i - 2) 2 _ (n.choose 2) (le_refl 2)]
    refine ⟨by simp, ?_, ?_, hy_prod⟩
    · intro v hv
      rw [List.mem_ofFn] at hv
      rcases hv with ⟨j, rfl⟩
      exact ⟨hy2 j, hy_max j⟩
    · rw [List.pairwise_ofFn]
      exact fun j k hjk ↦ hy_mono (le_of_lt hjk)
  rcases exists_divisors_of_mem_solutionSet hn3 hx with
    ⟨d1, d2, hd1_pos, _, hd12, hdprod, heq1, heq2⟩
  set s1 := (n - i) + (List.ofFn y).sum
  set s2 := (n - i) * (n - i - 1) / 2 + (n - i) * (List.ofFn y).sum + listEsymmTwo (List.ofFn y)
  set sn2 := (List.ofFn y).prod
  set f := s1 ^ 2 + s2 * (sn2 - 1)
  have hs1 : esymmTuple (initTuple x) 1 = s1 := by
    rw [hinit_eq, esymmTuple_onesPrefix_one hsub_len, hsub_eq, ← list_sum_ofFn_eq]
  have hs2 : esymmTuple (initTuple x) 2 = s2 := by
    rw [hinit_eq, esymmTuple_onesPrefix_two hsub_len, hsub_eq, ← list_sum_ofFn_eq,
      ← listEsymmTwo_ofFn_eq, Nat.choose_two_right]
  have hsn2 : esymmTuple (initTuple x) (n - 2) = sn2 := by
    rw [hinit_eq, esymmTuple_onesPrefix_self hsub_len, ← list_prod_ofFn_eq]
  have hsn2_ge : 2 ≤ sn2 := by
    rw [← hsn2]
    exact two_le_esymmTuple_init_of_mem_solutionSet hn3 hx
  have hf_eq : rhsFactor n (initTuple x) = f := by
    rw [rhsFactor_def, hs1, hs2, hsn2]
  have hd1_sq : d1 * d1 ≤ f := by
    rw [← hf_eq]
    exact (Nat.mul_le_mul_left d1 hd12).trans (le_of_eq hdprod)
  have hs2_le_sq : s2 ≤ s1 ^ 2 := by
    have hsq := sq_sum_eq_sum_sq_add_two_mul_esymmTuple_two (initTuple x)
    rw [← esymmTuple_one, hs1, hs2] at hsq
    omega
  have hf_le_sq : f ≤ (s1 * sn2) * (s1 * sn2) := by
    have hmul1 : s2 * (sn2 - 1) ≤ s1 ^ 2 * (sn2 - 1) := Nat.mul_le_mul_right _ hs2_le_sq
    have hprod_id : s1 ^ 2 + s1 ^ 2 * (sn2 - 1) = s1 ^ 2 * sn2 := by
      calc
        s1 ^ 2 + s1 ^ 2 * (sn2 - 1) = s1 ^ 2 * (1 + (sn2 - 1)) := by ring
        _ = s1 ^ 2 * sn2 := by rw [Nat.add_sub_of_le (by omega : 1 ≤ sn2)]
    have hle_sn2 : sn2 ≤ sn2 * sn2 := by nlinarith
    calc
      f ≤ s1 ^ 2 * sn2 := by dsimp only [f]; omega
      _ ≤ s1 ^ 2 * (sn2 * sn2) := Nat.mul_le_mul_left _ hle_sn2
      _ = (s1 * sn2) * (s1 * sn2) := by ring
  have hd1_le_prod : d1 ≤ s1 * sn2 :=
    Nat.mul_self_le_mul_self_iff.mp (hd1_sq.trans hf_le_sq)
  have hd1_mem : d1 ∈ divisorsUpToSqrtChunk f ((s1 * sn2) / 64 + 1) 1 :=
    mem_divisorsUpToSqrtChunk_complete hd1_pos hd1_sq ⟨d2, by rw [← hf_eq]; exact hdprod.symm⟩
      (by omega)
  have hd2_eq : f / d1 = d2 := by
    rw [← hf_eq, ← hdprod, Nat.mul_div_cancel_left d2 hd1_pos]
  have hq_pos : 0 < sn2 - 1 := by omega
  have hdvd1 : (sn2 - 1) ∣ (s1 + d1) := by
    refine ⟨a, ?_⟩
    rw [← hs1, ← hsn2, mul_comm]; exact heq1.symm
  have hdvd2 : (sn2 - 1) ∣ (s1 + f / d1) := by
    refine ⟨b, ?_⟩
    rw [hd2_eq, ← hs1, ← hsn2, mul_comm]; exact heq2.symm
  have ha_div : (s1 + d1) / (sn2 - 1) = a := by
    have heq1' : a * (sn2 - 1) = s1 + d1 := by rw [← hs1, ← hsn2]; exact heq1
    rw [← heq1', Nat.mul_div_cancel a hq_pos]
  have hb_div : (s1 + f / d1) / (sn2 - 1) = b := by
    have heq2' : b * (sn2 - 1) = s1 + d2 := by rw [← hs1, ← hsn2]; exact heq2
    rw [hd2_eq, ← heq2', Nat.mul_div_cancel b hq_pos]
  have hlast_le_a : (List.ofFn y).getLastD 2 ≤ a := by
    have hlen_y : (List.ofFn y).length = i - 2 := List.length_ofFn
    rw [getLastD_eq_getElem_sub_one (List.ofFn y) (by omega) 2, List.getElem_ofFn]
    exact hx.2.1 (show (⟨(n - i) + ((List.ofFn y).length - 1), by omega⟩ : Fin n) ≤
      ⟨n - 2, by omega⟩ by simp only [Fin.le_def]; omega)
  have ha_le_b : a ≤ b :=
    hx.2.1 (show (⟨n - 2, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by simp [Fin.le_def]; omega)
  rw [searchSolutions, List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
  rw [searchSolutionsWith, ite_eq_right (by omega), List.mem_flatMap]
  refine ⟨List.ofFn y, hy_mem, ?_⟩
  dsimp only [completionsOfTail]
  split_ifs
  · omega
  · rw [List.mem_flatMap]
    refine ⟨d1, hd1_mem, ?_⟩
    split_ifs with h1 h2
    · rw [List.mem_singleton, hx_eq, ofFn_buildTuple, ha_div, hb_div]
    · have hord : (List.ofFn y).getLastD 2 ≤
          ((n - i) + (List.ofFn y).sum + d1) / ((List.ofFn y).prod - 1) ∧
          ((n - i) + (List.ofFn y).sum + d1) / ((List.ofFn y).prod - 1) ≤
            ((n - i) + (List.ofFn y).sum +
              (((n - i) + (List.ofFn y).sum) ^ 2 +
                ((n - i) * (n - i - 1) / 2 + (n - i) * (List.ofFn y).sum +
                  listEsymmTwo (List.ofFn y)) * ((List.ofFn y).prod - 1)) / d1) /
              ((List.ofFn y).prod - 1) := by
        rw [ha_div, hb_div]
        exact ⟨hlast_le_a, ha_le_b⟩
      exact absurd hord h2
    · exact absurd ⟨hdvd1, hdvd2⟩ h1

private theorem mem_solutionSet_of_ofFn_mem_searchSolutions {n : ℕ} (hn3 : 3 ≤ n)
    {x : Fin n → ℕ} (hmem : List.ofFn x ∈ searchSolutions n) :
    x ∈ solutionSet n := by
  rw [searchSolutions, List.mem_flatMap] at hmem
  rcases hmem with ⟨i, hi_range, hmem_i⟩
  rw [List.mem_range] at hi_range
  rw [searchSolutionsWith] at hmem_i
  by_cases hcond : i < 3 ∨ n < i ∨ n.choose 2 < 2 ^ (i - 2)
  · simp [hcond] at hmem_i
  · rw [ite_eq_right hcond, List.mem_flatMap] at hmem_i
    rcases hmem_i with ⟨yL, hyL_mem, hcomp⟩
    rw [mem_searchStrictlyGeTwo_iff (i - 2) 2 _ (n.choose 2) (le_refl 2)] at hyL_mem
    rcases hyL_mem with ⟨hyL_len, hyL_bounds, hyL_pair, _⟩
    simp only [completionsOfTail] at hcomp
    split_ifs at hcomp with hsn2_lt
    · simp at hcomp
    · rw [List.mem_flatMap] at hcomp
      rcases hcomp with ⟨d1, hd1_mem, hbranch⟩
      have hd1_info := mem_divisorsUpToSqrtChunk_sound (le_refl 1) hd1_mem
      split_ifs at hbranch with hdvd_cond hord_cond
      · rw [List.mem_singleton] at hbranch
        have hi3 : 3 ≤ i := by omega
        have hin : i ≤ n := by omega
        let y : Fin (i - 2) → ℕ := fun j ↦ yL[j.1]'(by omega)
        have hyL_eq : yL = List.ofFn y := by
          apply List.ext_getElem (by simp [hyL_len])
          intro k hk1 hk2
          rw [List.getElem_ofFn]
        set a := ((n - i) + yL.sum + d1) / (yL.prod - 1)
        set b := ((n - i) + yL.sum +
            (((n - i) + yL.sum) ^ 2 +
              ((n - i) * (n - i - 1) / 2 + (n - i) * yL.sum + listEsymmTwo yL) *
                (yL.prod - 1)) / d1) / (yL.prod - 1)
        have hx_ofFn : List.ofFn x = List.ofFn (buildTuple hi3 hin y a b) := by
          rw [ofFn_buildTuple, ← hyL_eq]
          exact hbranch
        have hx_eq : x = buildTuple hi3 hin y a b := List.ofFn_injective hx_ofFn
        have hy2 : ∀ j, 2 ≤ y j := fun j ↦ (hyL_bounds (y j) (List.getElem_mem _)).1
        have hy_mono : Monotone y := fun j k hjk ↦ by
          rw [List.pairwise_iff_getElem] at hyL_pair
          rcases eq_or_lt_of_le hjk with rfl | hlt
          · exact le_rfl
          · exact hyL_pair j.1 k.1 (by omega) (by omega) hlt
        have hlast_eq : yL.getLastD 2 = y ⟨i - 3, by omega⟩ := by
          rw [getLastD_eq_getElem_sub_one yL (by omega) 2]
          dsimp only [y]
          congr 1; omega
        have hya : y ⟨i - 3, by omega⟩ ≤ a := by
          rw [← hlast_eq]; exact hord_cond.1
        have hab : a ≤ b := hord_cond.2
        have ha_pos : 1 ≤ a := ((by omega : 1 ≤ 2).trans (hy2 ⟨i - 3, by omega⟩)).trans hya
        have hb_pos : 1 ≤ b := ha_pos.trans hab
        rw [hx_eq, mem_solutionSet_iff_divisors hn3]
        have hsub_len : i - 2 ≤ n - 2 := by omega
        have hsub_eq : (n - 2) - (i - 2) = n - i := by omega
        have hinit_eq : initTuple (buildTuple hi3 hin y a b) = onesPrefix (n - 2) (i - 2) y :=
          initTuple_buildTuple hi3 hin y a b
        have hs1 : esymmTuple (initTuple (buildTuple hi3 hin y a b)) 1 = (n - i) + yL.sum := by
          rw [hinit_eq, esymmTuple_onesPrefix_one hsub_len, hsub_eq, ← list_sum_ofFn_eq, ← hyL_eq]
        have hs2 : esymmTuple (initTuple (buildTuple hi3 hin y a b)) 2 =
            (n - i) * (n - i - 1) / 2 + (n - i) * yL.sum + listEsymmTwo yL := by
          rw [hinit_eq, esymmTuple_onesPrefix_two hsub_len, hsub_eq, ← list_sum_ofFn_eq,
            ← listEsymmTwo_ofFn_eq, ← hyL_eq, Nat.choose_two_right]
        have hsn2 : esymmTuple (initTuple (buildTuple hi3 hin y a b)) (n - 2) = yL.prod := by
          rw [hinit_eq, esymmTuple_onesPrefix_self hsub_len, ← list_prod_ofFn_eq, ← hyL_eq]
        let f := ((n - i) + yL.sum) ^ 2 +
          ((n - i) * (n - i - 1) / 2 + (n - i) * yL.sum + listEsymmTwo yL) * (yL.prod - 1)
        let d2 := f / d1
        have hdprod : d1 * d2 = f := Nat.mul_div_cancel' hd1_info.2.2
        have hd12 : d1 ≤ d2 := by
          have : d1 * d1 ≤ d1 * d2 := hd1_info.2.1.trans (le_of_eq hdprod.symm)
          exact Nat.le_of_mul_le_mul_left this hd1_info.1
        have hd2_pos : 0 < d2 := lt_of_lt_of_le hd1_info.1 hd12
        refine ⟨buildTuple_pos hi3 hin hy2 ha_pos hb_pos,
          buildTuple_monotone hi3 hin hy2 hy_mono hya hab, by rw [hsn2]; omega,
          d1, d2, hd1_info.1, hd2_pos, hd12, ?_, ?_, ?_⟩
        · rw [rhsFactor_def, hs1, hs2, hsn2]; exact hdprod
        · rw [buildTuple_second_last, hs1, hsn2]
          exact Nat.div_mul_cancel hdvd_cond.1
        · rw [buildTuple_last, hs1, hsn2]
          exact Nat.div_mul_cancel hdvd_cond.2
      · simp at hbranch
      · simp at hbranch

private theorem mem_solutionSet_iff_ofFn_mem_searchSolutions {n : ℕ} (hn3 : 3 ≤ n)
    (hn16 : n ≤ 16) (x : Fin n → ℕ) :
    x ∈ solutionSet n ↔ List.ofFn x ∈ searchSolutions n :=
  ⟨ofFn_mem_searchSolutions_of_mem_solutionSet hn3 hn16,
   mem_solutionSet_of_ofFn_mem_searchSolutions hn3⟩

private theorem solutionSet_eq_of_searchSolutions {n : ℕ} (hn3 : 3 ≤ n) (hn16 : n ≤ 16)
    (T : List (Fin n → ℕ)) (hT : searchSolutions n = T.map List.ofFn) :
    solutionSet n = {x | x ∈ T} := by
  ext x
  rw [Set.mem_ofPred_eq]
  change x ∈ solutionSet n ↔ x ∈ T
  rw [mem_solutionSet_iff_ofFn_mem_searchSolutions hn3 hn16 x, hT, List.mem_map]
  constructor
  · rintro ⟨t, ht, hxt⟩
    rw [List.ofFn_injective.eq_iff] at hxt
    rwa [← hxt]
  · intro hx
    exact ⟨x, hx, rfl⟩

private theorem ncard_solutionSet_eq_of_searchSolutions {n : ℕ} (hn3 : 3 ≤ n) (hn16 : n ≤ 16)
    (T : List (Fin n → ℕ)) (hT : searchSolutions n = T.map List.ofFn)
    (hnodup : (T.map List.ofFn).Nodup) :
    (solutionSet n).ncard = T.length := by
  have himg : List.ofFn '' solutionSet n = ((T.map List.ofFn).toFinset : Set (List ℕ)) := by
    ext l
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_solutionSet_iff_ofFn_mem_searchSolutions hn3 hn16 x, hT] at hx
      exact hx
    · intro hl
      rw [List.mem_map] at hl
      rcases hl with ⟨t, ht, rfl⟩
      refine ⟨t, ?_, rfl⟩
      rw [mem_solutionSet_iff_ofFn_mem_searchSolutions hn3 hn16 t, hT]
      exact List.mem_map_of_mem ht
  rw [← Set.ncard_image_of_injective (solutionSet n) List.ofFn_injective, himg,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, List.length_map]

/-! ### Explicit solution lists and cardinalities for $3 \leq n \leq 16$ -/

private def tuples3 : List (Fin 3 → ℕ) :=
  [tuple3 3 2 3 6, tuple3 3 2 4 4, tuple3 3 3 3 3]

private def tuples4 : List (Fin 4 → ℕ) :=
  [tuple3 4 2 4 14, onesPrefix 4 4 ![2, 2, 2, 6]]

private def tuples5 : List (Fin 5 → ℕ) :=
  [tuple3 5 2 5 25, tuple3 5 2 7 11, tuple3 5 3 3 22, tuple3 5 3 4 9,
   onesPrefix 5 4 ![2, 2, 2, 18], onesPrefix 5 4 ![2, 2, 4, 4], onesPrefix 5 5 ![2, 2, 2, 2, 3]]

private def tuples6 : List (Fin 6 → ℕ) :=
  [tuple3 6 2 6 39, tuple3 6 2 7 22, tuple3 6 3 4 18, tuple3 6 3 6 8]

private def tuples7 : List (Fin 7 → ℕ) :=
  [tuple3 7 2 7 56, tuple3 7 2 8 31, tuple3 7 2 11 16, tuple3 7 3 4 46,
   tuple3 7 3 6 12, tuple3 7 4 6 7, onesPrefix 7 4 ![2, 2, 3, 20]]

private def tuples8 : List (Fin 8 → ℕ) :=
  [tuple3 8 2 8 76, tuple3 8 2 10 30, tuple3 8 4 4 22,
   onesPrefix 8 4 ![2, 2, 3, 50], onesPrefix 8 5 ![2, 2, 2, 3, 5]]

private def tuples9 : List (Fin 9 → ℕ) :=
  [tuple3 9 2 9 99, tuple3 9 2 15 21, tuple3 9 3 5 78, tuple3 9 3 6 29, tuple3 9 3 8 15]

private def tuples10 : List (Fin 10 → ℕ) :=
  [tuple3 10 2 10 125, tuple3 10 2 11 67, tuple3 10 2 13 38, tuple3 10 3 6 51,
   tuple3 10 3 7 28, tuple3 10 4 4 93, tuple3 10 4 5 26, tuple3 10 6 7 7,
   onesPrefix 10 4 ![2, 3, 3, 21], onesPrefix 10 4 ![3, 3, 3, 8]]

private def tuples11 : List (Fin 11 → ℕ) :=
  [tuple3 11 2 11 154, tuple3 11 2 12 82, tuple3 11 2 13 58, tuple3 11 2 14 46,
   tuple3 11 2 16 34, tuple3 11 2 18 28, tuple3 11 2 19 26, tuple3 11 2 22 22,
   tuple3 11 3 6 118, tuple3 11 3 7 43, tuple3 11 3 8 28, tuple3 11 3 10 18,
   tuple3 11 3 13 13, tuple3 11 4 5 40, tuple3 11 4 6 22, tuple3 11 4 7 16,
   tuple3 11 4 8 13, tuple3 11 4 10 10, tuple3 11 5 5 19, tuple3 11 6 6 10,
   tuple3 11 7 7 7, onesPrefix 11 4 ![2, 2, 4, 97], onesPrefix 11 4 ![2, 2, 5, 27],
   onesPrefix 11 4 ![2, 2, 6, 17], onesPrefix 11 4 ![2, 2, 7, 13],
   onesPrefix 11 5 ![2, 2, 2, 3, 11]]

private def tuples12 : List (Fin 12 → ℕ) :=
  [tuple3 12 2 12 186, tuple3 12 2 16 46, tuple3 12 2 18 36, tuple3 12 4 6 30,
   tuple3 12 4 8 16, tuple3 12 6 6 12, onesPrefix 12 4 ![2, 3, 4, 18],
   onesPrefix 12 4 ![2, 4, 4, 10], onesPrefix 12 4 ![2, 4, 6, 6],
   onesPrefix 12 5 ![2, 2, 2, 2, 101]]

private def tuples13 : List (Fin 13 → ℕ) :=
  [tuple3 13 2 13 221, tuple3 13 2 23 31, tuple3 13 3 7 166, tuple3 13 3 12 21,
   tuple3 13 4 5 155, tuple3 13 5 5 34, onesPrefix 13 4 ![2, 3, 3, 129],
   onesPrefix 13 4 ![3, 3, 3, 16], onesPrefix 13 5 ![2, 2, 4, 4, 4]]

private def tuples14 : List (Fin 14 → ℕ) :=
  [tuple3 14 2 14 259, tuple3 14 2 15 136, tuple3 14 2 16 95, tuple3 14 2 19 54,
   tuple3 14 3 8 100, tuple3 14 3 10 38, tuple3 14 4 6 63, tuple3 14 4 7 34,
   onesPrefix 14 4 ![2, 2, 5, 159], onesPrefix 14 5 ![2, 2, 3, 5, 5]]

private def tuples15 : List (Fin 15 → ℕ) :=
  [tuple3 15 2 15 300, tuple3 15 2 16 157, tuple3 15 2 25 40, tuple3 15 2 27 36,
   tuple3 15 3 8 222, tuple3 15 3 9 79, tuple3 15 3 13 27, tuple3 15 3 14 24,
   tuple3 15 4 6 105, tuple3 15 4 13 14, onesPrefix 15 4 ![2, 3, 4, 45],
   onesPrefix 15 4 ![2, 3, 7, 12], onesPrefix 15 5 ![2, 2, 2, 3, 33]]

private def tuples16 : List (Fin 16 → ℕ) :=
  [tuple3 16 2 16 344, tuple3 16 2 22 62, tuple3 16 4 6 232, tuple3 16 4 8 38,
   tuple3 16 8 8 10, onesPrefix 16 4 ![2, 2, 6, 107], onesPrefix 16 4 ![2, 2, 7, 46],
   onesPrefix 16 4 ![2, 3, 6, 18], onesPrefix 16 5 ![2, 2, 2, 3, 46]]

private theorem searchSolutions_3 : searchSolutions 3 = tuples3.map List.ofFn := by decide
private theorem searchSolutions_4 : searchSolutions 4 = tuples4.map List.ofFn := by decide
private theorem searchSolutions_5 : searchSolutions 5 = tuples5.map List.ofFn := by decide
private theorem searchSolutions_6 : searchSolutions 6 = tuples6.map List.ofFn := by decide
private theorem searchSolutions_7 : searchSolutions 7 = tuples7.map List.ofFn := by decide
private theorem searchSolutions_8 : searchSolutions 8 = tuples8.map List.ofFn := by decide
private theorem searchSolutions_9 : searchSolutions 9 = tuples9.map List.ofFn := by decide
private theorem searchSolutions_10 : searchSolutions 10 = tuples10.map List.ofFn := by decide
private theorem searchSolutions_11 : searchSolutions 11 = tuples11.map List.ofFn := by decide
private theorem searchSolutions_12 : searchSolutions 12 = tuples12.map List.ofFn := by decide
private theorem searchSolutions_13 : searchSolutions 13 = tuples13.map List.ofFn := by decide
private theorem searchSolutions_14 : searchSolutions 14 = tuples14.map List.ofFn := by decide
private theorem searchSolutions_15 : searchSolutions 15 = tuples15.map List.ofFn := by decide
private theorem searchSolutions_16 : searchSolutions 16 = tuples16.map List.ofFn := by decide

/-- Explicit enumeration of $S(3)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_three_eq :
    solutionSet 3 = {tuple3 3 2 3 6, tuple3 3 2 4 4, tuple3 3 3 3 3} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples3 searchSolutions_3]
  ext x
  simp only [tuples3, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(4)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_four_eq :
    solutionSet 4 = {tuple3 4 2 4 14, onesPrefix 4 4 ![2, 2, 2, 6]} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples4 searchSolutions_4]
  ext x
  simp only [tuples4, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(5)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_five_eq :
    solutionSet 5 =
      {tuple3 5 2 5 25, tuple3 5 2 7 11, tuple3 5 3 3 22, tuple3 5 3 4 9,
       onesPrefix 5 4 ![2, 2, 2, 18], onesPrefix 5 4 ![2, 2, 4, 4],
       onesPrefix 5 5 ![2, 2, 2, 2, 3]} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples5 searchSolutions_5]
  ext x
  simp only [tuples5, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(6)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_six_eq :
    solutionSet 6 =
      {tuple3 6 2 6 39, tuple3 6 2 7 22, tuple3 6 3 4 18, tuple3 6 3 6 8} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples6 searchSolutions_6]
  ext x
  simp only [tuples6, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(7)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_seven_eq :
    solutionSet 7 =
      {tuple3 7 2 7 56, tuple3 7 2 8 31, tuple3 7 2 11 16, tuple3 7 3 4 46,
       tuple3 7 3 6 12, tuple3 7 4 6 7, onesPrefix 7 4 ![2, 2, 3, 20]} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples7 searchSolutions_7]
  ext x
  simp only [tuples7, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(8)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_eight_eq :
    solutionSet 8 =
      {tuple3 8 2 8 76, tuple3 8 2 10 30, tuple3 8 4 4 22,
       onesPrefix 8 4 ![2, 2, 3, 50], onesPrefix 8 5 ![2, 2, 2, 3, 5]} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples8 searchSolutions_8]
  ext x
  simp only [tuples8, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(9)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_nine_eq :
    solutionSet 9 =
      {tuple3 9 2 9 99, tuple3 9 2 15 21, tuple3 9 3 5 78, tuple3 9 3 6 29,
       tuple3 9 3 8 15} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples9 searchSolutions_9]
  ext x
  simp only [tuples9, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(10)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_ten_eq :
    solutionSet 10 =
      {tuple3 10 2 10 125, tuple3 10 2 11 67, tuple3 10 2 13 38, tuple3 10 3 6 51,
       tuple3 10 3 7 28, tuple3 10 4 4 93, tuple3 10 4 5 26, tuple3 10 6 7 7,
       onesPrefix 10 4 ![2, 3, 3, 21], onesPrefix 10 4 ![3, 3, 3, 8]} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples10 searchSolutions_10]
  ext x
  simp only [tuples10, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(11)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_eleven_eq :
    solutionSet 11 =
      {tuple3 11 2 11 154, tuple3 11 2 12 82, tuple3 11 2 13 58, tuple3 11 2 14 46,
       tuple3 11 2 16 34, tuple3 11 2 18 28, tuple3 11 2 19 26, tuple3 11 2 22 22,
       tuple3 11 3 6 118, tuple3 11 3 7 43, tuple3 11 3 8 28, tuple3 11 3 10 18,
       tuple3 11 3 13 13, tuple3 11 4 5 40, tuple3 11 4 6 22, tuple3 11 4 7 16,
       tuple3 11 4 8 13, tuple3 11 4 10 10, tuple3 11 5 5 19, tuple3 11 6 6 10,
       tuple3 11 7 7 7, onesPrefix 11 4 ![2, 2, 4, 97], onesPrefix 11 4 ![2, 2, 5, 27],
       onesPrefix 11 4 ![2, 2, 6, 17], onesPrefix 11 4 ![2, 2, 7, 13],
       onesPrefix 11 5 ![2, 2, 2, 3, 11]} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples11 searchSolutions_11]
  ext x
  simp only [tuples11, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(12)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_twelve_eq :
    solutionSet 12 =
      {tuple3 12 2 12 186, tuple3 12 2 16 46, tuple3 12 2 18 36, tuple3 12 4 6 30,
       tuple3 12 4 8 16, tuple3 12 6 6 12, onesPrefix 12 4 ![2, 3, 4, 18],
       onesPrefix 12 4 ![2, 4, 4, 10], onesPrefix 12 4 ![2, 4, 6, 6],
       onesPrefix 12 5 ![2, 2, 2, 2, 101]} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples12 searchSolutions_12]
  ext x
  simp only [tuples12, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(13)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_thirteen_eq :
    solutionSet 13 =
      {tuple3 13 2 13 221, tuple3 13 2 23 31, tuple3 13 3 7 166, tuple3 13 3 12 21,
       tuple3 13 4 5 155, tuple3 13 5 5 34, onesPrefix 13 4 ![2, 3, 3, 129],
       onesPrefix 13 4 ![3, 3, 3, 16], onesPrefix 13 5 ![2, 2, 4, 4, 4]} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples13 searchSolutions_13]
  ext x
  simp only [tuples13, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(14)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_fourteen_eq :
    solutionSet 14 =
      {tuple3 14 2 14 259, tuple3 14 2 15 136, tuple3 14 2 16 95, tuple3 14 2 19 54,
       tuple3 14 3 8 100, tuple3 14 3 10 38, tuple3 14 4 6 63, tuple3 14 4 7 34,
       onesPrefix 14 4 ![2, 2, 5, 159], onesPrefix 14 5 ![2, 2, 3, 5, 5]} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples14 searchSolutions_14]
  ext x
  simp only [tuples14, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(15)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_fifteen_eq :
    solutionSet 15 =
      {tuple3 15 2 15 300, tuple3 15 2 16 157, tuple3 15 2 25 40, tuple3 15 2 27 36,
       tuple3 15 3 8 222, tuple3 15 3 9 79, tuple3 15 3 13 27, tuple3 15 3 14 24,
       tuple3 15 4 6 105, tuple3 15 4 13 14, onesPrefix 15 4 ![2, 3, 4, 45],
       onesPrefix 15 4 ![2, 3, 7, 12], onesPrefix 15 5 ![2, 2, 2, 3, 33]} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples15 searchSolutions_15]
  ext x
  simp only [tuples15, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit enumeration of $S(16)$ (`Theorem \ref{smallsolutions}`). -/
theorem solutionSet_sixteen_eq :
    solutionSet 16 =
      {tuple3 16 2 16 344, tuple3 16 2 22 62, tuple3 16 4 6 232, tuple3 16 4 8 38,
       tuple3 16 8 8 10, onesPrefix 16 4 ![2, 2, 6, 107], onesPrefix 16 4 ![2, 2, 7, 46],
       onesPrefix 16 4 ![2, 3, 6, 18], onesPrefix 16 5 ![2, 2, 2, 3, 46]} := by
  rw [solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples16 searchSolutions_16]
  ext x
  simp only [tuples16, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Exact cardinality $|S(3)| = 3$ (Table 1). -/
theorem ncard_solutionSet_three : (solutionSet 3).ncard = 3 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples3 searchSolutions_3
    (by decide)

/-- Exact cardinality $|S(4)| = 2$ (Table 1). -/
theorem ncard_solutionSet_four : (solutionSet 4).ncard = 2 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples4 searchSolutions_4
    (by decide)

/-- Exact cardinality $|S(5)| = 7$ (Table 1). -/
theorem ncard_solutionSet_five : (solutionSet 5).ncard = 7 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples5 searchSolutions_5
    (by decide)

/-- Exact cardinality $|S(6)| = 4$ (Table 1). -/
theorem ncard_solutionSet_six : (solutionSet 6).ncard = 4 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples6 searchSolutions_6
    (by decide)

/-- Exact cardinality $|S(7)| = 7$ (Table 1). -/
theorem ncard_solutionSet_seven : (solutionSet 7).ncard = 7 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples7 searchSolutions_7
    (by decide)

/-- Exact cardinality $|S(8)| = 5$ (Table 1). -/
theorem ncard_solutionSet_eight : (solutionSet 8).ncard = 5 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples8 searchSolutions_8
    (by decide)

/-- Exact cardinality $|S(9)| = 5$ (Table 1). -/
theorem ncard_solutionSet_nine : (solutionSet 9).ncard = 5 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples9 searchSolutions_9
    (by decide)

/-- Exact cardinality $|S(10)| = 10$ (Table 1). -/
theorem ncard_solutionSet_ten : (solutionSet 10).ncard = 10 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples10 searchSolutions_10
    (by decide)

/-- Exact cardinality $|S(11)| = 26$ (Table 1). -/
theorem ncard_solutionSet_eleven : (solutionSet 11).ncard = 26 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples11 searchSolutions_11
    (by decide)

/-- Exact cardinality $|S(12)| = 10$ (Table 1). -/
theorem ncard_solutionSet_twelve : (solutionSet 12).ncard = 10 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples12 searchSolutions_12
    (by decide)

/-- Exact cardinality $|S(13)| = 9$ (Table 1). -/
theorem ncard_solutionSet_thirteen : (solutionSet 13).ncard = 9 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples13 searchSolutions_13
    (by decide)

/-- Exact cardinality $|S(14)| = 10$ (Table 1). -/
theorem ncard_solutionSet_fourteen : (solutionSet 14).ncard = 10 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples14 searchSolutions_14
    (by decide)

/-- Exact cardinality $|S(15)| = 13$ (Table 1). -/
theorem ncard_solutionSet_fifteen : (solutionSet 15).ncard = 13 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples15 searchSolutions_15
    (by decide)

/-- Exact cardinality $|S(16)| = 9$ (Table 1). -/
theorem ncard_solutionSet_sixteen : (solutionSet 16).ncard = 9 :=
  ncard_solutionSet_eq_of_searchSolutions (by omega) (by omega) tuples16 searchSolutions_16
    (by decide)

/-! ### Asymptotic growth of $\max_{\overline{X}_n \in S(n)} x_n / x_{n-1}$ -/

/-- The maximum ratio $\max_{\overline{X}_n \in S(n)} x_n / x_{n-1}$ for $n \geq 3$ (and `0`
for $n < 3$). -/
noncomputable def maxLastRatio (n : ℕ) : ℝ :=
  if hn : 3 ≤ n then
    sSup ((fun x : Fin n → ℕ ↦ (x ⟨n - 1, by omega⟩ : ℝ) / (x ⟨n - 2, by omega⟩ : ℝ)) ''
      solutionSet n)
  else 0

theorem maxLastRatio_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    maxLastRatio n =
      sSup ((fun x : Fin n → ℕ ↦ (x ⟨n - 1, by omega⟩ : ℝ) / (x ⟨n - 2, by omega⟩ : ℝ)) ''
        solutionSet n) := by
  dsimp only [maxLastRatio]
  split_ifs
  rfl

private theorem canonical_last_ratio_eq {n : ℕ} (hn : 3 ≤ n) :
    let x := tuple3 n 2 n (n * (3 * n - 5) / 2)
    (x ⟨n - 1, by omega⟩ : ℝ) / (x ⟨n - 2, by omega⟩ : ℝ) = (3 * (n : ℝ) - 5) / 2 := by
  dsimp only
  rw [tuple3_apply_last hn, tuple3_apply_second_last hn]
  have hdvd : 2 ∣ n * (3 * n - 5) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) - 5), by ring⟩
    · refine ⟨(2 * k + 1) * (3 * k - 1), ?_⟩
      have hsub : 3 * (2 * k + 1) - 5 = 2 * (3 * k - 1) := by omega
      rw [hsub]
      ring
  have hcast : (2 : ℝ) * ((n * (3 * n - 5) / 2 : ℕ) : ℝ) = (n : ℝ) * (3 * (n : ℝ) - 5) := by
    have hnat : ((2 * (n * (3 * n - 5) / 2) : ℕ) : ℝ) = ((n * (3 * n - 5) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    push_cast [show 5 ≤ 3 * n by omega] at hnat
    exact hnat
  have hnpos : (n : ℝ) ≠ 0 := by positivity
  field_simp [hnpos]
  linarith

theorem linear_le_maxLastRatio {n : ℕ} (hn : 3 ≤ n) :
    (3 * (n : ℝ) - 5) / 2 ≤ maxLastRatio n := by
  rw [maxLastRatio_of_three_le hn, ← canonical_last_ratio_eq hn]
  refine le_csSup ((finite_solutionSet hn).image _).bddAbove ?_
  exact ⟨tuple3 n 2 n (n * (3 * n - 5) / 2),
    (canonical_solution_mem_solutionSetWith_three hn).1, rfl⟩

/-- Divergence $\max_{\overline{X}_n \in S(n)} x_n / x_{n-1} \to +\infty$ as $n \to +\infty$
(Corollary after Theorem ). -/
theorem tendsto_sup_ratio_atTop :
    Tendsto maxLastRatio atTop atTop := by
  have hlin : Tendsto (fun n : ℕ ↦ (3 * (n : ℝ) - 5) / 2) atTop atTop := by
    refine Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) ?_
    refine Tendsto.atTop_add ?_ tendsto_const_nhds
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact linear_le_maxLastRatio hn

/-- $\limsup_{n \to +\infty} \max_{\overline{X}_n \in S(n)} x_n / x_{n-1} = +\infty$
(Corollary after Theorem ). -/
theorem limsup_sup_ratio_eq_top :
    limsup (fun n ↦ (maxLastRatio n : EReal)) atTop = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun B hB ↦ ?_
  obtain ⟨N, hNB⟩ : ∃ N : ℕ, B < (N : EReal) := by
    cases B with
    | bot => exact ⟨0, by simp⟩
    | top => exact absurd hB (lt_irrefl ⊤)
    | coe r =>
      obtain ⟨N, hN⟩ := exists_nat_gt r
      exact ⟨N, EReal.coe_lt_coe_iff.mpr hN⟩
  refine hNB.trans_le (le_limsup_of_frequently_le ?_)
  rw [frequently_atTop]
  intro N₀
  let n := max (max N 5) N₀
  refine ⟨n, le_max_right _ _, ?_⟩
  have hn5 : 5 ≤ n := le_trans (le_max_right N 5) (le_max_left _ N₀)
  have hn5r : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  have hNn : (N : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_max_left N 5) (le_max_left _ N₀)
  have hlin := linear_le_maxLastRatio (by omega : 3 ≤ n)
  have hge : (n : ℝ) ≤ (3 * (n : ℝ) - 5) / 2 := by linarith
  exact_mod_cast (show (N : ℝ) ≤ maxLastRatio n by linarith)

end Papers.arxiv_2203_03942
