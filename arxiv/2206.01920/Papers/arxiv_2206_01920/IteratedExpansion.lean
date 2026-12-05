module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Prasad, S. Verma, "Fractal
   Interpolation Function On Products of the Sierpi\'nski Gaskets", arXiv:2206.01920,
   https://arxiv.org/abs/2206.01920, DOI: https://doi.org/10.1016/j.chaos.2022.112988. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01920.GasketBarycentric
public import Papers.arxiv_2206_01920.SierpinskiGasket

/-!
# Block-Word Shifts, Affine Expansions, Product Telescoping, and Barycentric Cell Bridges

This module develops the symbolic, algebraic, barycentric, and analytic preliminaries for the
smoothness and Hölder regularity analysis of fractal interpolation functions on the product of two
Sierpiński gaskets ($SG(p) \times SG(q)$):

1. **Block-word concatenation, shift operators, and affine word expansions**: concatenation
   `Papers.arxiv_2206_01920.concatWordBlocks` of $m$-tuples of length-$N$ ternary words, tuple
   shift `Papers.arxiv_2206_01920.shiftWordTuple` ($\sigma$) and $k$-fold block shift
   `Papers.arxiv_2206_01920.shiftWordBlocks` ($\sigma^k$), exact affine expansion formulas
   `Papers.arxiv_2206_01920.wordGasketMap_concatWordBlocks_eq_affine` and
   `Papers.arxiv_2206_01920.wordGasketMap_shiftWordBlocks_eq_affine`, and shift-iterated product
   contractions `Papers.arxiv_2206_01920.prodShiftMap` with step recursion and pullback distance
   scaling `Papers.arxiv_2206_01920.dist_prodShiftMap_pullback`.
2. **Product telescoping identity and uniform bound**: exact prefix-suffix telescoping
   `Papers.arxiv_2206_01920.prod_sub_prod_eq_sum`, factor-set representation
   `Papers.arxiv_2206_01920.exists_factors_prod_sub_prod`, and uniform absolute-value bound
   `Papers.arxiv_2206_01920.abs_prod_sub_prod_le_sum`.
3. **Adjacent-cell barycentric bridges**: vertex distance bound
   `Papers.arxiv_2206_01920.dist_vertex_le_mul_one_sub_baryCoord`, shared-boundary bridge on
   $SG(p)$ `Papers.arxiv_2206_01920.exists_gasketCell_inter_dist_le`, and product-cell bridge on
   $SG(p) \times SG(q)$ `Papers.arxiv_2206_01920.exists_prodCell_bridge_of_dist_lt`.
4. **Logarithmic-power and geometric-sum bounds**: uniform bound on $-x^\mu \log x$ over $(0, 1]$
   `Papers.arxiv_2206_01920.rpow_mul_neg_log_le`, together with subcritical, critical, and
   supercritical finite geometric sum bounds `Papers.arxiv_2206_01920.sum_pow_le_of_lt_one`,
   `Papers.arxiv_2206_01920.sum_pow_eq_of_eq_one`, and
   `Papers.arxiv_2206_01920.sum_pow_le_of_one_lt`.

## Main declarations

- `Papers.arxiv_2206_01920.concatWordBlocks`, `Papers.arxiv_2206_01920.length_concatWordBlocks`,
  `Papers.arxiv_2206_01920.exists_concatWordBlocks_of_length_eq`,
  `Papers.arxiv_2206_01920.exists_mem_gasketCell_concatWordBlocks`,
  `Papers.arxiv_2206_01920.exists_mem_prodCell_concatWordBlocks`
- `Papers.arxiv_2206_01920.shiftWordTuple`, `Papers.arxiv_2206_01920.shiftWordBlocks`,
  `Papers.arxiv_2206_01920.shiftWordBlocks_of_le`,
  `Papers.arxiv_2206_01920.shiftWordBlocks_step`,
  `Papers.arxiv_2206_01920.length_shiftWordBlocks`,
  `Papers.arxiv_2206_01920.shiftWordBlocks_eq_concatWordBlocks`
- `Papers.arxiv_2206_01920.wordGasketMap_concatWordBlocks_eq_affine`,
  `Papers.arxiv_2206_01920.wordGasketMap_shiftWordBlocks_eq_affine`,
  `Papers.arxiv_2206_01920.wordGasketMap_shiftWordBlocks_of_le`,
  `Papers.arxiv_2206_01920.wordGasketMap_shiftWordBlocks_step`,
  `Papers.arxiv_2206_01920.dist_wordGasketMap_shiftWordBlocks_of_le`,
  `Papers.arxiv_2206_01920.dist_wordGasketMap_shiftWordBlocks_pullback`
- `Papers.arxiv_2206_01920.prodShiftMap`, `Papers.arxiv_2206_01920.prodShiftMap_zero`,
  `Papers.arxiv_2206_01920.prodShiftMap_of_le`, `Papers.arxiv_2206_01920.prodShiftMap_step`,
  `Papers.arxiv_2206_01920.prodShiftMap_mem_sierpinskiProd`,
  `Papers.arxiv_2206_01920.dist_prodShiftMap_of_le`,
  `Papers.arxiv_2206_01920.dist_prodShiftMap_pullback`
- `Papers.arxiv_2206_01920.prod_sub_prod_eq_sum`,
  `Papers.arxiv_2206_01920.exists_factors_prod_sub_prod`,
  `Papers.arxiv_2206_01920.abs_prod_sub_prod_le_sum`
- `Papers.arxiv_2206_01920.dist_vertex_le_mul_one_sub_baryCoord`,
  `Papers.arxiv_2206_01920.exists_gasketCell_inter_dist_le`,
  `Papers.arxiv_2206_01920.exists_prodCell_bridge_of_dist_lt`
- `Papers.arxiv_2206_01920.rpow_mul_neg_log_le`,
  `Papers.arxiv_2206_01920.sum_pow_le_of_lt_one`,
  `Papers.arxiv_2206_01920.sum_pow_eq_of_eq_one`,
  `Papers.arxiv_2206_01920.sum_pow_le_of_one_lt`

## Source correspondence

Formalizes the symbolic, algebraic, geometric, and elementary analytic lemmas from Section
`sec:sm` (`\label{sec:sm}`, lines 208–345) of `arXiv:2206.01920v1`
(`main.tex`):
- `\label{Smoothlem}` (lines 215–236, geometric part) and pullback scaling (lines 275–283, 294):
  `concatWordBlocks`, `shiftWordTuple`, `shiftWordBlocks`,
  `wordGasketMap_concatWordBlocks_eq_affine`, `wordGasketMap_shiftWordBlocks_eq_affine`,
  `prodShiftMap`, `dist_prodShiftMap_of_le`, `dist_prodShiftMap_pullback`.
- `\label{Inequality}` (lines 239–242) and product estimate (lines 302–310):
  `prod_sub_prod_eq_sum`, `exists_factors_prod_sub_prod`, `abs_prod_sub_prod_le_sum`.
- Cross-cell Hölder geometry and three-regime estimates in `\label{Holder}` (lines 254, 328–343):
  `dist_vertex_le_mul_one_sub_baryCoord`, `exists_gasketCell_inter_dist_le`,
  `exists_prodCell_bridge_of_dist_lt`, `rpow_mul_neg_log_le`, `sum_pow_le_of_lt_one`,
  `sum_pow_eq_of_eq_one`, `sum_pow_le_of_one_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_01920

section BlockWordsAndShifts

open Set

/-- Concatenation $\boldsymbol{\omega}_0 \boldsymbol{\omega}_1 \cdots \boldsymbol{\omega}_{m-1}$
of an $m$-tuple of length-$N$ ternary words into a single word in `Dynamics.Word (Fin 3)`. -/
def concatWordBlocks : ∀ {N m : ℕ}, (Fin m → WordN N) → Dynamics.Word (Fin 3)
  | _, 0, _ => []
  | _, _ + 1, ωs => (ωs 0).1 ++ concatWordBlocks (fun i ↦ ωs i.succ)

lemma concatWordBlocks_def {N m : ℕ} (ωs : Fin m → WordN N) :
    concatWordBlocks ωs = match m, ωs with
      | 0, _ => []
      | _ + 1, ωs => (ωs 0).1 ++ concatWordBlocks (fun i ↦ ωs i.succ) := by
  cases m <;> rfl

@[simp, grind =]
lemma concatWordBlocks_zero {N : ℕ} (ωs : Fin 0 → WordN N) : concatWordBlocks ωs = [] := rfl

@[simp, grind =]
lemma concatWordBlocks_succ {N m : ℕ} (ωs : Fin (m + 1) → WordN N) :
    concatWordBlocks ωs = (ωs 0).1 ++ concatWordBlocks (fun i ↦ ωs i.succ) := rfl

/-- The concatenation of $m$ blocks of length $N$ has exact length $m N$. -/
@[simp, grind =]
theorem length_concatWordBlocks {N m : ℕ} (ωs : Fin m → WordN N) :
    (concatWordBlocks ωs).length = m * N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [concatWordBlocks_succ, List.length_append, (ωs 0).2, ih, Nat.succ_mul, add_comm]

/-- Every ternary word of length $m N$ decomposes as the concatenation of $m$ blocks of length
$N$. -/
theorem exists_concatWordBlocks_of_length_eq {N m : ℕ} {ω : Dynamics.Word (Fin 3)}
    (hω : ω.length = m * N) : ∃ ωs : Fin m → WordN N, concatWordBlocks ωs = ω := by
  induction m generalizing ω with
  | zero =>
    have hnil : ω = [] := List.length_eq_zero_iff.mp (by simpa using hω)
    exact ⟨Fin.elim0, hnil.symm⟩
  | succ m ih =>
    have hlen : ω.length = N + m * N := by rw [hω, Nat.succ_mul, add_comm]
    have htake : (ω.take N).length = N := by rw [List.length_take, hlen]; omega
    have hdrop : (ω.drop N).length = m * N := by rw [List.length_drop, hlen]; omega
    obtain ⟨tail, htail⟩ := ih hdrop
    refine ⟨Fin.cases (motive := fun _ ↦ WordN N) ⟨ω.take N, htake⟩ tail, ?_⟩
    rw [concatWordBlocks_succ]
    simp [htail]

/-- Every point of $SG(p)$ lies in a symbolic cell indexed by the concatenation of $m$ blocks of
length $N$. -/
theorem exists_mem_gasketCell_concatWordBlocks (p : Fin 3 → Plane) (N m : ℕ) {x : Plane}
    (hx : x ∈ sierpinskiGasket p) :
    ∃ ωs : Fin m → WordN N, x ∈ gasketCell p (concatWordBlocks ωs) := by
  rw [sierpinskiGasket_eq_biUnion_gasketCell p (m * N)] at hx
  rcases mem_iUnion₂.mp hx with ⟨ω, hω, hxω⟩
  obtain ⟨ωs, rfl⟩ := exists_concatWordBlocks_of_length_eq (Dynamics.mem_wordsOfLength_iff.mp hω)
  exact ⟨ωs, hxω⟩

/-- Every point of $SG(p) \times SG(q)$ lies in a product symbolic cell indexed by block
concatenations of $m$ words of length $N$. -/
theorem exists_mem_prodCell_concatWordBlocks (p q : Fin 3 → Plane) (N m : ℕ) {u : PlaneProd}
    (hu : u ∈ sierpinskiProd p q) :
    ∃ ωs ηs : Fin m → WordN N, u ∈ prodCell p q (concatWordBlocks ωs) (concatWordBlocks ηs) := by
  rw [mem_sierpinskiProd_iff] at hu
  obtain ⟨ωs, hωs⟩ := exists_mem_gasketCell_concatWordBlocks p N m hu.1
  obtain ⟨ηs, hηs⟩ := exists_mem_gasketCell_concatWordBlocks q N m hu.2
  exact ⟨ωs, ηs, mem_prodCell_iff.mpr ⟨hωs, hηs⟩⟩

/-- One-step shift operator $\sigma(\boldsymbol{\omega}_0, \dots, \boldsymbol{\omega}_m) =
(\boldsymbol{\omega}_1, \dots, \boldsymbol{\omega}_m)$ on tuples of length-$N$ words. -/
def shiftWordTuple {N m : ℕ} (ωs : Fin (m + 1) → WordN N) : Fin m → WordN N :=
  fun i ↦ ωs i.succ

lemma shiftWordTuple_def {N m : ℕ} (ωs : Fin (m + 1) → WordN N) :
    shiftWordTuple ωs = fun i ↦ ωs i.succ := rfl

@[simp, grind =]
lemma shiftWordTuple_apply {N m : ℕ} (ωs : Fin (m + 1) → WordN N) (i : Fin m) :
    shiftWordTuple ωs i = ωs i.succ := rfl

/-- Iterated block-shift $\sigma^k(\boldsymbol{\omega}_0 \cdots \boldsymbol{\omega}_{m-1})$
dropping the first $k$ length-$N$ blocks and concatenating the remaining blocks. -/
def shiftWordBlocks : ℕ → ∀ {N m : ℕ}, (Fin m → WordN N) → Dynamics.Word (Fin 3)
  | 0, _, _, ωs => concatWordBlocks ωs
  | _ + 1, _, 0, _ => []
  | k + 1, _, _ + 1, ωs => shiftWordBlocks k (shiftWordTuple ωs)

lemma shiftWordBlocks_def (k : ℕ) {N m : ℕ} (ωs : Fin m → WordN N) :
    shiftWordBlocks k ωs = match k, m, ωs with
      | 0, _, ωs => concatWordBlocks ωs
      | _ + 1, 0, _ => []
      | k + 1, _ + 1, ωs => shiftWordBlocks k (shiftWordTuple ωs) := by
  cases k <;> cases m <;> rfl

@[simp, grind =]
lemma shiftWordBlocks_zero {N m : ℕ} (ωs : Fin m → WordN N) :
    shiftWordBlocks 0 ωs = concatWordBlocks ωs := rfl

@[simp, grind =]
lemma shiftWordBlocks_succ_zero (k : ℕ) {N : ℕ} (ωs : Fin 0 → WordN N) :
    shiftWordBlocks (k + 1) ωs = [] := rfl

@[simp, grind =]
lemma shiftWordBlocks_succ_succ (k : ℕ) {N m : ℕ} (ωs : Fin (m + 1) → WordN N) :
    shiftWordBlocks (k + 1) ωs = shiftWordBlocks k (shiftWordTuple ωs) := rfl

/-- Shifting an $m$-block tuple by $k \ge m$ blocks yields the empty word. -/
theorem shiftWordBlocks_of_le {k N m : ℕ} (ωs : Fin m → WordN N) (hk : m ≤ k) :
    shiftWordBlocks k ωs = [] := by
  induction k generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hk
    rfl
  | succ k ih =>
    cases m with
    | zero => rfl
    | succ m => exact ih (shiftWordTuple ωs) (Nat.le_of_succ_le_succ hk)

/-- Step decomposition of `Papers.arxiv_2206_01920.shiftWordBlocks` at block index $r < m$.
-/
theorem shiftWordBlocks_step {N m : ℕ} (ωs : Fin m → WordN N) (r : Fin m) :
    shiftWordBlocks r.1 ωs = (ωs r).1 ++ shiftWordBlocks (r.1 + 1) ωs := by
  induction m with
  | zero => exact r.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) r
    · rfl
    · simp only [Fin.val_succ, shiftWordBlocks_succ_succ]
      simpa using ih (shiftWordTuple ωs) i

/-- Exact word length of `Papers.arxiv_2206_01920.shiftWordBlocks`:
$|\sigma^k(\boldsymbol{\omega})| = (m - k) N$. -/
@[simp, grind =]
theorem length_shiftWordBlocks (k : ℕ) {N m : ℕ} (ωs : Fin m → WordN N) :
    (shiftWordBlocks k ωs).length = (m - k) * N := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero => simp
    | succ m => simpa [Nat.succ_sub_succ_eq_sub] using ih (shiftWordTuple ωs)

private lemma concatWordBlocks_congr_len {N m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (ωs₁ : Fin m₁ → WordN N) (ωs₂ : Fin m₂ → WordN N)
    (h : ∀ l : Fin m₁, ωs₁ l = ωs₂ ⟨l.1, hm ▸ l.2⟩) :
    concatWordBlocks ωs₁ = concatWordBlocks ωs₂ := by
  subst hm
  exact congrArg concatWordBlocks (funext h)

/-- Representation of `Papers.arxiv_2206_01920.shiftWordBlocks` for $k \le m$ as the
concatenation of the trailing $m - k$ blocks. -/
theorem shiftWordBlocks_eq_concatWordBlocks {k N m : ℕ} (hk : k ≤ m) (ωs : Fin m → WordN N) :
    shiftWordBlocks k ωs = concatWordBlocks (fun l : Fin (m - k) ↦ ωs ⟨k + l.1, by omega⟩) := by
  induction k generalizing m with
  | zero =>
    rw [shiftWordBlocks_zero]
    refine congrArg concatWordBlocks (funext fun l ↦ ?_)
    congr 1
    ext
    simp
  | succ k ih =>
    cases m with
    | zero => nomatch hk
    | succ m =>
      rw [shiftWordBlocks_succ_succ, ih (Nat.le_of_succ_le_succ hk) (shiftWordTuple ωs)]
      refine concatWordBlocks_congr_len (Nat.succ_sub_succ_eq_sub m k).symm _ _ fun l ↦ ?_
      rw [shiftWordTuple_apply]
      congr 1
      ext
      simp only [Fin.val_succ]
      omega

/-- Exact affine expansion of an $m$-block word contraction:
$L_{\boldsymbol{\omega}_0 \cdots \boldsymbol{\omega}_{m-1}}(t) = a^m t + \sum_{k=0}^{m-1} a^k
a_{\boldsymbol{\omega}_k}$ where $a = 2^{-N}$. -/
theorem wordGasketMap_concatWordBlocks_eq_affine (p : Fin 3 → Plane) {N m : ℕ}
    (ωs : Fin m → WordN N) (t : Plane) :
    wordGasketMap p (concatWordBlocks ωs) t =
      (((1 / 2 : ℝ) ^ N) ^ m) • t +
        ∑ k : Fin m, (((1 / 2 : ℝ) ^ N) ^ k.1) • wordTranslation p (ωs k).1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [concatWordBlocks_succ, wordGasketMap_append, Function.comp_apply,
      wordGasketMap_eq_affine, (ωs 0).2, ih (fun i ↦ ωs i.succ), smul_add, smul_smul,
      ← pow_succ', Finset.smul_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ', smul_smul]
    abel

/-- Exact affine expansion of a shifted block-word contraction for $k \le m$:
$L_{\sigma^k(\boldsymbol{\omega})}(t) = a^{m-k} t + \sum_{l=0}^{m-k-1} a^l
a_{\boldsymbol{\omega}_{k+l}}$ where $a = 2^{-N}$. -/
theorem wordGasketMap_shiftWordBlocks_eq_affine (p : Fin 3 → Plane) {k N m : ℕ} (hk : k ≤ m)
    (ωs : Fin m → WordN N) (t : Plane) :
    wordGasketMap p (shiftWordBlocks k ωs) t =
      (((1 / 2 : ℝ) ^ N) ^ (m - k)) • t +
        ∑ l : Fin (m - k),
          (((1 / 2 : ℝ) ^ N) ^ l.1) • wordTranslation p (ωs ⟨k + l.1, by omega⟩).1 := by
  rw [shiftWordBlocks_eq_concatWordBlocks hk ωs, wordGasketMap_concatWordBlocks_eq_affine]

/-- For $m \le k$, the shifted block-word contraction acts as the identity on `Plane`. -/
theorem wordGasketMap_shiftWordBlocks_of_le (p : Fin 3 → Plane) {k N m : ℕ}
    (ωs : Fin m → WordN N) (t : Plane) (hk : m ≤ k) :
    wordGasketMap p (shiftWordBlocks k ωs) t = t := by
  rw [shiftWordBlocks_of_le ωs hk, wordGasketMap_nil, id_eq]

/-- Step recursion $L_{\sigma^r(\boldsymbol{\omega})}(t) =
L_{\boldsymbol{\omega}_r}(L_{\sigma^{r+1}(\boldsymbol{\omega})}(t))$ for $r < m$. -/
theorem wordGasketMap_shiftWordBlocks_step (p : Fin 3 → Plane) {N m : ℕ}
    (ωs : Fin m → WordN N) (r : Fin m) (t : Plane) :
    wordGasketMap p (shiftWordBlocks r.1 ωs) t =
      wordGasketMap p (ωs r).1 (wordGasketMap p (shiftWordBlocks (r.1 + 1) ωs) t) := by
  rw [shiftWordBlocks_step ωs r, wordGasketMap_append, Function.comp_apply]

/-- Exact distance scaling of `wordGasketMap p (shiftWordBlocks k ωs)` for $k \le m$. -/
theorem dist_wordGasketMap_shiftWordBlocks_of_le (p : Fin 3 → Plane) {k N m : ℕ} (hk : k ≤ m)
    (ωs : Fin m → WordN N) (t₁ t₂ : Plane) :
    dist (wordGasketMap p (shiftWordBlocks k ωs) t₁)
        (wordGasketMap p (shiftWordBlocks k ωs) t₂) =
      ((1 / 2 : ℝ) ^ N) ^ (m - k) * dist t₁ t₂ := by
  rw [shiftWordBlocks_eq_concatWordBlocks hk ωs, dist_wordGasketMap, length_concatWordBlocks,
    mul_comm (m - k) N, pow_mul]

/-- Pullback distance scaling on `Plane`: if $t_1 = L_{\boldsymbol{\omega}}(t_{1,0})$ and
$t_2 = L_{\boldsymbol{\omega}}(t_{2,0})$, then $\mathrm{dist}(L_{\sigma^k(\boldsymbol{\omega})}
(t_{1,0}), L_{\sigma^k(\boldsymbol{\omega})}(t_{2,0})) = (2^{-N})^{-k} \mathrm{dist}(t_1, t_2)$
for $k \le m$. -/
theorem dist_wordGasketMap_shiftWordBlocks_pullback (p : Fin 3 → Plane) {k N m : ℕ} (hk : k ≤ m)
    (ωs : Fin m → WordN N) {t₁ t₂ t₁₀ t₂₀ : Plane}
    (ht₁ : t₁ = wordGasketMap p (concatWordBlocks ωs) t₁₀)
    (ht₂ : t₂ = wordGasketMap p (concatWordBlocks ωs) t₂₀) :
    dist (wordGasketMap p (shiftWordBlocks k ωs) t₁₀)
        (wordGasketMap p (shiftWordBlocks k ωs) t₂₀) =
      (((1 / 2 : ℝ) ^ N)⁻¹) ^ k * dist t₁ t₂ := by
  let a : ℝ := (1 / 2 : ℝ) ^ N
  have ha : a ≠ 0 := by positivity
  rw [dist_wordGasketMap_shiftWordBlocks_of_le p hk ωs t₁₀ t₂₀, ht₁, ht₂, dist_wordGasketMap,
    length_concatWordBlocks, mul_comm m N, pow_mul]
  change a ^ (m - k) * dist t₁₀ t₂₀ = a⁻¹ ^ k * (a ^ m * dist t₁₀ t₂₀)
  have hm : a ^ m = a ^ (m - k) * a ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hinv : a⁻¹ ^ k * a ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha, one_pow]
  rw [hm]
  calc a ^ (m - k) * dist t₁₀ t₂₀
      = a ^ (m - k) * ((a⁻¹ ^ k * a ^ k) * dist t₁₀ t₂₀) := by rw [hinv, one_mul]
    _ = a⁻¹ ^ k * ((a ^ (m - k) * a ^ k) * dist t₁₀ t₂₀) := by ring

/-- Shift-iterated product contraction $(t, s) \mapsto (L_{\sigma^k(\boldsymbol{\omega})}(t),
K_{\sigma^k(\boldsymbol{\eta})}(s))$ on `Papers.arxiv_2206_01920.PlaneProd`. -/
noncomputable def prodShiftMap (p q : Fin 3 → Plane) (k : ℕ) {N m : ℕ}
    (ωs ηs : Fin m → WordN N) (u : PlaneProd) : PlaneProd :=
  prodWordMap p q (shiftWordBlocks k ωs) (shiftWordBlocks k ηs) u

lemma prodShiftMap_def (p q : Fin 3 → Plane) (k : ℕ) {N m : ℕ} (ωs ηs : Fin m → WordN N) :
    prodShiftMap p q k ωs ηs =
      prodWordMap p q (shiftWordBlocks k ωs) (shiftWordBlocks k ηs) := rfl

lemma prodShiftMap_apply (p q : Fin 3 → Plane) (k : ℕ) {N m : ℕ}
    (ωs ηs : Fin m → WordN N) (u : PlaneProd) :
    prodShiftMap p q k ωs ηs u =
      prodWordMap p q (shiftWordBlocks k ωs) (shiftWordBlocks k ηs) u := rfl

@[simp, grind =]
lemma prodShiftMap_fst (p q : Fin 3 → Plane) (k : ℕ) {N m : ℕ}
    (ωs ηs : Fin m → WordN N) (u : PlaneProd) :
    (prodShiftMap p q k ωs ηs u).fst = wordGasketMap p (shiftWordBlocks k ωs) u.fst := rfl

@[simp, grind =]
lemma prodShiftMap_snd (p q : Fin 3 → Plane) (k : ℕ) {N m : ℕ}
    (ωs ηs : Fin m → WordN N) (u : PlaneProd) :
    (prodShiftMap p q k ωs ηs u).snd = wordGasketMap q (shiftWordBlocks k ηs) u.snd := rfl

/-- At shift $k = 0$, `Papers.arxiv_2206_01920.prodShiftMap` agrees with the full $m$-block
product contraction. -/
@[simp, grind =]
theorem prodShiftMap_zero (p q : Fin 3 → Plane) {N m : ℕ}
    (ωs ηs : Fin m → WordN N) (u : PlaneProd) :
    prodShiftMap p q 0 ωs ηs u =
      prodWordMap p q (concatWordBlocks ωs) (concatWordBlocks ηs) u := rfl

/-- For $m \le k$, `Papers.arxiv_2206_01920.prodShiftMap` acts as the identity on `PlaneProd`.
-/
theorem prodShiftMap_of_le (p q : Fin 3 → Plane) {k N m : ℕ}
    (ωs ηs : Fin m → WordN N) (u : PlaneProd) (hk : m ≤ k) :
    prodShiftMap p q k ωs ηs u = u := by
  rw [prodShiftMap_apply, prodWordMap_apply, shiftWordBlocks_of_le ωs hk,
    shiftWordBlocks_of_le ηs hk, wordGasketMap_nil, wordGasketMap_nil, id_eq, id_eq,
    mkPlaneProd_eta]

/-- Step decomposition of `Papers.arxiv_2206_01920.prodShiftMap` at block index $r < m$. -/
theorem prodShiftMap_step (p q : Fin 3 → Plane) {N m : ℕ}
    (ωs ηs : Fin m → WordN N) (r : Fin m) (u : PlaneProd) :
    prodShiftMap p q r.1 ωs ηs u =
      prodWordMap p q (ωs r).1 (ηs r).1 (prodShiftMap p q (r.1 + 1) ωs ηs u) := by
  rw [prodShiftMap_apply, prodWordMap_apply, prodWordMap_apply, prodShiftMap_fst, prodShiftMap_snd,
    wordGasketMap_shiftWordBlocks_step, wordGasketMap_shiftWordBlocks_step]

/-- `Papers.arxiv_2206_01920.prodShiftMap` preserves `Papers.arxiv_2206_01920.sierpinskiProd p
q`. -/
theorem prodShiftMap_mem_sierpinskiProd (p q : Fin 3 → Plane) (k : ℕ) {N m : ℕ}
    (ωs ηs : Fin m → WordN N) {u : PlaneProd} (hu : u ∈ sierpinskiProd p q) :
    prodShiftMap p q k ωs ηs u ∈ sierpinskiProd p q := by
  rw [mem_sierpinskiProd_iff] at hu ⊢
  exact ⟨wordGasketMap_mem_sierpinskiGasket p _ hu.1, wordGasketMap_mem_sierpinskiGasket q _ hu.2⟩

/-- Exact Euclidean distance scaling of `Papers.arxiv_2206_01920.prodShiftMap` for $k \le m$
with ratio $(2^{-N})^{m-k}$. -/
theorem dist_prodShiftMap_of_le (p q : Fin 3 → Plane) {k N m : ℕ} (hk : k ≤ m)
    (ωs ηs : Fin m → WordN N) (u v : PlaneProd) :
    dist (prodShiftMap p q k ωs ηs u) (prodShiftMap p q k ωs ηs v) =
      ((1 / 2 : ℝ) ^ N) ^ (m - k) * dist u v := by
  rw [prodShiftMap_apply, prodShiftMap_apply, shiftWordBlocks_eq_concatWordBlocks hk ωs,
    shiftWordBlocks_eq_concatWordBlocks hk ηs,
    dist_prodWordMap_same_length (length_concatWordBlocks _) (length_concatWordBlocks _),
    mul_comm (m - k) N, pow_mul]

/-- Pullback distance scaling on `PlaneProd`: if $u$ and $v$ are the $m$-block images of $u_0$ and
$v_0$, then their $k$-shifted images have distance $((2^{-N})^{-1})^k \mathrm{dist}(u, v)$ for
$k \le m$. -/
theorem dist_prodShiftMap_pullback (p q : Fin 3 → Plane) {k N m : ℕ} (hk : k ≤ m)
    (ωs ηs : Fin m → WordN N) {u v u₀ v₀ : PlaneProd}
    (hu : u = prodShiftMap p q 0 ωs ηs u₀) (hv : v = prodShiftMap p q 0 ωs ηs v₀) :
    dist (prodShiftMap p q k ωs ηs u₀) (prodShiftMap p q k ωs ηs v₀) =
      (((1 / 2 : ℝ) ^ N)⁻¹) ^ k * dist u v := by
  let a : ℝ := (1 / 2 : ℝ) ^ N
  have ha : a ≠ 0 := by positivity
  have h0 : dist u v = a ^ m * dist u₀ v₀ := by
    rw [hu, hv]
    simpa [a] using dist_prodShiftMap_of_le p q (Nat.zero_le m) ωs ηs u₀ v₀
  rw [dist_prodShiftMap_of_le p q hk ωs ηs u₀ v₀, h0]
  change a ^ (m - k) * dist u₀ v₀ = a⁻¹ ^ k * (a ^ m * dist u₀ v₀)
  have hm : a ^ m = a ^ (m - k) * a ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hinv : a⁻¹ ^ k * a ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha, one_pow]
  rw [hm]
  calc a ^ (m - k) * dist u₀ v₀
      = a ^ (m - k) * ((a⁻¹ ^ k * a ^ k) * dist u₀ v₀) := by rw [hinv, one_mul]
    _ = a⁻¹ ^ k * ((a ^ (m - k) * a ^ k) * dist u₀ v₀) := by ring

end BlockWordsAndShifts

section ProductTelescoping

private lemma erase_eq_union_filter_lt_gt {m : ℕ} (i : Fin m) :
    Finset.univ.erase i =
      Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
    true_and]
  exact ne_iff_lt_or_gt

private lemma disjoint_filter_lt_gt {m : ℕ} (i : Fin m) :
    Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

private lemma prod_erase_ite_eq_mul {m : ℕ} (r q : Fin m → ℝ) (i : Fin m) :
    (∏ j ∈ Finset.univ.erase i, if j < i then q j else r j) =
      (∏ j ∈ Finset.univ.filter (· < i), q j) *
        (∏ j ∈ Finset.univ.filter (i < ·), r j) := by
  rw [erase_eq_union_filter_lt_gt i, Finset.prod_union (disjoint_filter_lt_gt i)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j < i := (Finset.mem_filter.mp hj).2
    simp [hji]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : ¬ j < i := not_lt_of_gt (Finset.mem_filter.mp hj).2
    simp [hij]

/-- Telescoping identity expressing a difference of finite products over `Fin m` as a sum of
coordinate differences weighted by prefix products of $q$ and suffix products of $r$. -/
theorem prod_sub_prod_eq_sum (m : ℕ) (r q : Fin m → ℝ) :
    (∏ i : Fin m, r i) - (∏ i : Fin m, q i) =
      ∑ i : Fin m,
        ((∏ j ∈ Finset.univ.filter (· < i), q j) *
          (∏ j ∈ Finset.univ.filter (i < ·), r j)) * (r i - q i) := by
  let F : ℕ → ℝ := fun k ↦ ∏ j : Fin m, if j.1 < k then q j else r j
  have hF0 : F 0 = ∏ j : Fin m, r j := by simp [F]
  have hFm : F m = ∏ j : Fin m, q j :=
    Finset.prod_congr rfl fun j _ ↦ by simp [j.2]
  have hstep : ∀ i : Fin m,
      F i.1 - F (i.1 + 1) =
        ((∏ j ∈ Finset.univ.filter (· < i), q j) *
          (∏ j ∈ Finset.univ.filter (i < ·), r j)) * (r i - q i) := fun i ↦ by
    have hi1 : F i.1 =
        r i * ∏ j ∈ Finset.univ.erase i, if j < i then q j else r j := by
      dsimp only [F]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [lt_irrefl, ↓reduceIte]
      congr 1
    have hi2 : F (i.1 + 1) =
        q i * ∏ j ∈ Finset.univ.erase i, if j < i then q j else r j := by
      dsimp only [F]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Nat.lt_succ_self, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjne : j.1 ≠ i.1 := mt Fin.ext (Finset.mem_erase.mp hj).1
      have hlt_iff : j.1 < i.1 + 1 ↔ j < i := ⟨fun h ↦ Fin.lt_def.mpr (by omega),
        fun h ↦ Nat.lt_succ_of_lt (Fin.lt_def.mp h)⟩
      simp [hlt_iff]
    rw [hi1, hi2, ← prod_erase_ite_eq_mul r q i]
    ring
  rw [← hF0, ← hFm, ← Finset.sum_range_sub' F m, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ hstep i

/-- Factor-set representation of a difference of finite products: for every $r, q : \mathrm{Fin}\,m
\to \mathbb{R}$, there exist factors $c_{i, k}$ drawn from $\{r_j : j \ne i\} \cup \{q_j : j \ne
i\}$ such that $\prod_i r_i - \prod_i q_i = \sum_i (\prod_{k=1}^{m-1} c_{i,k})(r_i - q_i)$. -/
theorem exists_factors_prod_sub_prod {m : ℕ} (r q : Fin m → ℝ) :
    ∃ c : Fin m → Fin (m - 1) → ℝ,
      (∀ (i : Fin m) (k : Fin (m - 1)),
        c i k ∈ (Finset.univ.erase i).image r ∪ (Finset.univ.erase i).image q) ∧
        (∏ i : Fin m, r i) - (∏ i : Fin m, q i) =
          ∑ i : Fin m, (∏ k : Fin (m - 1), c i k) * (r i - q i) := by
  have hcard : ∀ i : Fin m, (Finset.univ.erase i).card = m - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  let emb : ∀ i : Fin m, Fin (m - 1) ↪o Fin m :=
    fun i ↦ (Finset.univ.erase i).orderEmbOfFin (hcard i)
  refine ⟨fun i k ↦ if emb i k < i then q (emb i k) else r (emb i k), ⟨fun i k ↦ ?_, ?_⟩⟩
  · have hmem : emb i k ∈ Finset.univ.erase i := Finset.orderEmbOfFin_mem _ (hcard i) k
    dsimp only
    split_ifs
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem q hmem)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem r hmem)
  · rw [prod_sub_prod_eq_sum m r q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← prod_erase_ite_eq_mul r q i]
    congr 1
    have himg : Finset.univ.map (emb i).toEmbedding = Finset.univ.erase i := by
      rw [← Finset.coe_inj, Finset.coe_map, Finset.coe_univ, Set.image_univ,
        RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin]
    rw [← himg, Finset.prod_map]
    rfl

private lemma abs_prod_le_pow {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {f : Fin n → ℝ}
    (hf : ∀ k, |f k| ≤ M) : |∏ k : Fin n, f k| ≤ M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, abs_mul, pow_succ']
    exact mul_le_mul (hf 0) (ih fun k ↦ hf k.succ) (abs_nonneg _) hM

/-- Uniform upper bound on $|\prod_{i=0}^{m-1} r_i - \prod_{i=0}^{m-1} q_i|$ when $|r_i| \le M$ and
$|q_i| \le M$ for all $i$. -/
theorem abs_prod_sub_prod_le_sum {m : ℕ} {M : ℝ} (hM : 0 ≤ M) {r q : Fin m → ℝ}
    (hr : ∀ i, |r i| ≤ M) (hq : ∀ i, |q i| ≤ M) :
    |(∏ i : Fin m, r i) - (∏ i : Fin m, q i)| ≤
      ∑ i : Fin m, M ^ (m - 1) * |r i - q i| := by
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_factors_prod_sub_prod r q
  have hc_le : ∀ (i : Fin m) (k : Fin (m - 1)), |c i k| ≤ M := fun i k ↦ by
    rcases Finset.mem_union.mp (hc_mem i k) with h | h
    · rcases Finset.mem_image.mp h with ⟨j, _, hjeq⟩; rw [← hjeq]; exact hr j
    · rcases Finset.mem_image.mp h with ⟨j, _, hjeq⟩; rw [← hjeq]; exact hq j
  rw [hc_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_prod_le_pow hM (hc_le i)) (abs_nonneg _)

end ProductTelescoping

section BarycentricBridge

open Set

/-- For any point $y \in SG(p)$ of an equilateral triangle of side length $\ell$, the distance to
vertex $p_j$ satisfies $\mathrm{dist}(y, p_j) \le \ell (1 - b_j(y))$. -/
theorem dist_vertex_le_mul_one_sub_baryCoord {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {y : Plane} (hy : y ∈ sierpinskiGasket p) (j : Fin 3) :
    dist y (p j) ≤ ℓ * (1 - baryCoord p ℓ y j) := by
  obtain ⟨hy_eq, hy_b⟩ := sierpinskiGasket_subset_barySimplex hp y hy
  have hsum := sum_baryCoord p ℓ y
  have hsub : y - p j = ∑ i : Fin 3, baryCoord p ℓ y i • (p i - p j) := by
    have hpj : p j = ∑ i : Fin 3, baryCoord p ℓ y i • p j := by
      rw [← Finset.sum_smul, hsum, one_smul]
    calc y - p j
        = (∑ i : Fin 3, baryCoord p ℓ y i • p i) - ∑ i : Fin 3, baryCoord p ℓ y i • p j := by
          nth_rw 1 [hy_eq]; rw [← hpj]
      _ = ∑ i : Fin 3, baryCoord p ℓ y i • (p i - p j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  rw [dist_eq_norm, hsub]
  calc ‖∑ i : Fin 3, baryCoord p ℓ y i • (p i - p j)‖
      ≤ ∑ i : Fin 3, ‖baryCoord p ℓ y i • (p i - p j)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 3, baryCoord p ℓ y i * dist (p i) (p j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hy_b i).1, ← dist_eq_norm]
    _ = ℓ * (1 - baryCoord p ℓ y j) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), dist_self, mul_zero,
          zero_add]
        have herase :
            ∑ i ∈ Finset.univ.erase j, baryCoord p ℓ y i * dist (p i) (p j) =
              (∑ i ∈ Finset.univ.erase j, baryCoord p ℓ y i) * ℓ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hp.dist_eq (Finset.mem_erase.mp hi).1]
        rw [herase]
        have hsum_erase := Finset.add_sum_erase Finset.univ (baryCoord p ℓ y) (Finset.mem_univ j)
        have hsub_sum : ∑ i ∈ Finset.univ.erase j, baryCoord p ℓ y i = 1 - baryCoord p ℓ y j := by
          linarith
        rw [hsub_sum, mul_comm]

private lemma dist_shared_vertex_le_of_inter {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {n : ℕ} {u v : Dynamics.Word (Fin 3)}
    (hu : u.length = n) (hv : v.length = n) {i j : Fin 3} (hij : i ≠ j)
    {x y z : Plane} (hx : x ∈ gasketCell p u) (hy : y ∈ gasketCell p v)
    (hzu : z = wordGasketMap p u (p j)) (hzv : z = wordGasketMap p v (p i)) :
    dist x z ≤ (2 / Real.sqrt 3) * dist x y := by
  have hx_sg : x ∈ sierpinskiGasket p := gasketCell_subset_sierpinskiGasket p u hx
  have hy_sg : y ∈ sierpinskiGasket p := gasketCell_subset_sierpinskiGasket p v hy
  rcases mem_gasketCell_iff.mp hx with ⟨x', hx', rfl⟩
  rcases mem_gasketCell_iff.mp hy with ⟨y', hy', rfl⟩
  have hxz : dist (wordGasketMap p u x') z ≤
      ℓ * ((1 / 2 : ℝ) ^ n * (1 - baryCoord p ℓ x' j)) := by
    rw [hzu, dist_wordGasketMap, hu]
    calc (1 / 2 : ℝ) ^ n * dist x' (p j)
        ≤ (1 / 2 : ℝ) ^ n * (ℓ * (1 - baryCoord p ℓ x' j)) :=
          mul_le_mul_of_nonneg_left (dist_vertex_le_mul_one_sub_baryCoord hp hx' j) (by positivity)
      _ = ℓ * ((1 / 2 : ℝ) ^ n * (1 - baryCoord p ℓ x' j)) := by ring
  have hbz_u : baryCoord p ℓ z j - baryCoord p ℓ (wordGasketMap p u x') j =
      (1 / 2 : ℝ) ^ n * (1 - baryCoord p ℓ x' j) := by
    rw [hzu, baryCoord_wordGasketMap hp u (p j) j, baryCoord_wordGasketMap hp u x' j,
      baryCoord_vertex hp j j, hu]
    simp only [↓reduceIte]
    ring
  have hbz_le_y : baryCoord p ℓ z j ≤ baryCoord p ℓ (wordGasketMap p v y') j := by
    rw [hzv, baryCoord_wordGasketMap hp v (p i) j, baryCoord_wordGasketMap hp v y' j,
      baryCoord_vertex hp i j, hv]
    simp only [hij.symm, ↓reduceIte, add_zero]
    exact mul_le_mul_of_nonneg_left
      (by linarith [(sierpinskiGasket_subset_barySimplex hp y' hy').2 j]) (by positivity)
  have hcoord_le : (1 / 2 : ℝ) ^ n * (1 - baryCoord p ℓ x' j) ≤
      |baryCoord p ℓ (wordGasketMap p u x') j - baryCoord p ℓ (wordGasketMap p v y') j| := by
    have hle : (1 / 2 : ℝ) ^ n * (1 - baryCoord p ℓ x' j) ≤
        baryCoord p ℓ (wordGasketMap p v y') j - baryCoord p ℓ (wordGasketMap p u x') j := by
      linarith
    exact hle.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  have hbary_dist := baryCoord_sub_le_dist hp hx_sg hy_sg j
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  calc dist (wordGasketMap p u x') z
      ≤ ℓ * |baryCoord p ℓ (wordGasketMap p u x') j -
          baryCoord p ℓ (wordGasketMap p v y') j| :=
        hxz.trans (mul_le_mul_of_nonneg_left hcoord_le hp.pos.le)
    _ = (2 / Real.sqrt 3) * ((Real.sqrt 3 / 2) * ℓ *
          |baryCoord p ℓ (wordGasketMap p u x') j -
            baryCoord p ℓ (wordGasketMap p v y') j|) := by
        field_simp [hsqrt3_pos.ne']
    _ ≤ (2 / Real.sqrt 3) * dist (wordGasketMap p u x') (wordGasketMap p v y') :=
        mul_le_mul_of_nonneg_left hbary_dist (by positivity)

/-- Adjacent-cell barycentric bridge on $SG(p)$: if two level-$n$ cells contain points $x, y$ at
distance strictly less than $\frac{\sqrt{3}}{2} \ell \cdot 2^{-n}$, they share a point $z$ with
$\mathrm{dist}(x, z) \le \frac{2}{\sqrt{3}} \mathrm{dist}(x, y)$ and
$\mathrm{dist}(z, y) \le \frac{2}{\sqrt{3}} \mathrm{dist}(x, y)$. -/
theorem exists_gasketCell_inter_dist_le {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {n : ℕ} {u v : Dynamics.Word (Fin 3)}
    (hu : u.length = n) (hv : v.length = n) {x y : Plane}
    (hx : x ∈ gasketCell p u) (hy : y ∈ gasketCell p v)
    (hlt : dist x y < (Real.sqrt 3 / 2) * ℓ * (1 / 2 : ℝ) ^ n) :
    ∃ z ∈ gasketCell p u ∩ gasketCell p v,
      dist x z ≤ (2 / Real.sqrt 3) * dist x y ∧ dist z y ≤ (2 / Real.sqrt 3) * dist x y := by
  by_cases huv : u = v
  · subst huv
    have hsqrt_le : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hone_le : 1 ≤ 2 / Real.sqrt 3 :=
      (one_le_div (Real.sqrt_pos.mpr (by norm_num))).mpr hsqrt_le
    refine ⟨x, ⟨hx, hx⟩, by rw [dist_self]; positivity, ?_⟩
    calc dist x y = 1 * dist x y := (one_mul _).symm
      _ ≤ (2 / Real.sqrt 3) * dist x y := mul_le_mul_of_nonneg_right hone_le dist_nonneg
  · obtain ⟨z, hzu, hzv⟩ := nonempty_gasketCell_inter_of_dist_lt hp hu hv hx hy hlt
    obtain ⟨i, j, hij, hzu_eq, hzv_eq⟩ :=
      mem_gasketCell_inter_exists_vertices hp (hu.trans hv.symm) huv hzu hzv
    refine ⟨z, ⟨hzu, hzv⟩,
      dist_shared_vertex_le_of_inter hp hu hv hij hx hy hzu_eq hzv_eq, ?_⟩
    rw [dist_comm z y, dist_comm x y]
    exact dist_shared_vertex_le_of_inter hp hv hu hij.symm hy hx hzv_eq hzu_eq

private lemma planeProd_dist_le_of_coord_le {a b u v : PlaneProd} {c : ℝ} (hc : 0 ≤ c)
    (h1 : dist a.fst b.fst ≤ c * dist u.fst v.fst)
    (h2 : dist a.snd b.snd ≤ c * dist u.snd v.snd) :
    dist a b ≤ c * dist u v := by
  have hsq : dist a b ^ 2 ≤ (c * dist u v) ^ 2 := by
    rw [dist_planeProd_sq, mul_pow, dist_planeProd_sq]
    have h1' : dist a.fst b.fst ^ 2 ≤ (c * dist u.fst v.fst) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h1 2
    have h2' : dist a.snd b.snd ^ 2 ≤ (c * dist u.snd v.snd) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h2 2
    linarith [show (c * dist u.fst v.fst) ^ 2 + (c * dist u.snd v.snd) ^ 2 =
        c ^ 2 * (dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2) by ring]
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg hc dist_nonneg)).mp hsq

/-- Product-cell barycentric bridge on $SG(p) \times SG(q)$: any two points $u, v \in SG(p) \times
SG(q)$ at distance strictly less than $\frac{\sqrt{3}}{2} \min(\ell_1, \ell_2) (2^{-N})^m$ are
joined through a shared corner point $w$ across two $m$-block product cells, each step bounded by
$\frac{2}{\sqrt{3}} \mathrm{dist}(u, v)$. -/
theorem exists_prodCell_bridge_of_dist_lt {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N m : ℕ}
    {u v : PlaneProd} (hu : u ∈ sierpinskiProd p q) (hv : v ∈ sierpinskiProd p q)
    (hlt : dist u v < (Real.sqrt 3 / 2) * min ℓ₁ ℓ₂ * ((1 / 2 : ℝ) ^ N) ^ m) :
    ∃ (ωs ωs' ηs ηs' : Fin m → WordN N) (w : PlaneProd),
      u ∈ prodCell p q (concatWordBlocks ωs) (concatWordBlocks ηs) ∧
        w ∈ prodCell p q (concatWordBlocks ωs) (concatWordBlocks ηs) ∧
        w ∈ prodCell p q (concatWordBlocks ωs') (concatWordBlocks ηs') ∧
        v ∈ prodCell p q (concatWordBlocks ωs') (concatWordBlocks ηs') ∧
        dist u w ≤ (2 / Real.sqrt 3) * dist u v ∧
        dist w v ≤ (2 / Real.sqrt 3) * dist u v := by
  obtain ⟨ωs, ηs, hu_cell⟩ := exists_mem_prodCell_concatWordBlocks p q N m hu
  obtain ⟨ωs', ηs', hv_cell⟩ := exists_mem_prodCell_concatWordBlocks p q N m hv
  rw [mem_prodCell_iff] at hu_cell hv_cell
  have hpow : ((1 / 2 : ℝ) ^ N) ^ m = (1 / 2 : ℝ) ^ (m * N) := by rw [← pow_mul, mul_comm]
  have hlt1 : dist u.fst v.fst < (Real.sqrt 3 / 2) * ℓ₁ * (1 / 2 : ℝ) ^ (m * N) := by
    calc dist u.fst v.fst ≤ dist u v := dist_fst_le_dist_planeProd u v
      _ < (Real.sqrt 3 / 2) * min ℓ₁ ℓ₂ * ((1 / 2 : ℝ) ^ N) ^ m := hlt
      _ ≤ (Real.sqrt 3 / 2) * ℓ₁ * ((1 / 2 : ℝ) ^ N) ^ m := by
          gcongr; exact min_le_left ℓ₁ ℓ₂
      _ = (Real.sqrt 3 / 2) * ℓ₁ * (1 / 2 : ℝ) ^ (m * N) := by rw [hpow]
  have hlt2 : dist u.snd v.snd < (Real.sqrt 3 / 2) * ℓ₂ * (1 / 2 : ℝ) ^ (m * N) := by
    calc dist u.snd v.snd ≤ dist u v := dist_snd_le_dist_planeProd u v
      _ < (Real.sqrt 3 / 2) * min ℓ₁ ℓ₂ * ((1 / 2 : ℝ) ^ N) ^ m := hlt
      _ ≤ (Real.sqrt 3 / 2) * ℓ₂ * ((1 / 2 : ℝ) ^ N) ^ m := by
          gcongr; exact min_le_right ℓ₁ ℓ₂
      _ = (Real.sqrt 3 / 2) * ℓ₂ * (1 / 2 : ℝ) ^ (m * N) := by rw [hpow]
  obtain ⟨z₁, ⟨hz₁_u, hz₁_v⟩, hxz₁, hz₁y⟩ :=
    exists_gasketCell_inter_dist_le hp (length_concatWordBlocks ωs) (length_concatWordBlocks ωs')
      hu_cell.1 hv_cell.1 hlt1
  obtain ⟨z₂, ⟨hz₂_u, hz₂_v⟩, hxz₂, hz₂y⟩ :=
    exists_gasketCell_inter_dist_le hq (length_concatWordBlocks ηs) (length_concatWordBlocks ηs')
      hu_cell.2 hv_cell.2 hlt2
  exact ⟨ωs, ωs', ηs, ηs', mkPlaneProd z₁ z₂, hu_cell, ⟨hz₁_u, hz₂_u⟩, ⟨hz₁_v, hz₂_v⟩, hv_cell,
    planeProd_dist_le_of_coord_le (by positivity) hxz₁ hxz₂,
    planeProd_dist_le_of_coord_le (by positivity) hz₁y hz₂y⟩

end BarycentricBridge

section AnalyticEstimates

/-- Uniform bound $0 \le -x^\mu \log x \le \frac{1}{\mu e}$ for $0 < x \le 1$ and $\mu > 0$. -/
theorem rpow_mul_neg_log_le {x μ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hμ : 0 < μ) :
    0 ≤ -x ^ μ * Real.log x ∧ -x ^ μ * Real.log x ≤ 1 / (μ * Real.exp 1) := by
  have hxμ : 0 < x ^ μ := Real.rpow_pos_of_pos hx0 μ
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨?_, ?_⟩
  · have hlog : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1)
    linarith [mul_nonneg hxμ.le hlog]
  · have hpos : 0 < (Real.exp 1 * x ^ μ)⁻¹ := by positivity
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_inv, Real.log_mul hexp.ne' hxμ.ne', Real.log_exp,
      Real.log_rpow hx0 μ] at hle
    have hmul : (-μ * Real.log x) * (x ^ μ / μ) ≤
        (Real.exp 1 * x ^ μ)⁻¹ * (x ^ μ / μ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hlhs : (-μ * Real.log x) * (x ^ μ / μ) = -x ^ μ * Real.log x := by
      field_simp [hμ.ne']
    have hrhs : (Real.exp 1 * x ^ μ)⁻¹ * (x ^ μ / μ) = 1 / (μ * Real.exp 1) := by
      field_simp [hμ.ne', hxμ.ne', hexp.ne']
    linarith

/-- Subcritical finite geometric sum bound: for $0 \le \delta < 1$ and $n \in \mathbb{N}$,
$\sum_{r=0}^{n-1} \delta^r \le \frac{1}{1 - \delta}$. -/
theorem sum_pow_le_of_lt_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (n : ℕ) :
    ∑ r : Fin n, δ ^ r.1 ≤ 1 / (1 - δ) := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ δ ^ r) n, le_div_iff₀ (sub_pos.mpr hδ1),
    geom_sum_mul_neg]
  exact sub_le_self 1 (pow_nonneg hδ0 n)

/-- Critical finite geometric sum evaluation: $\sum_{r=0}^{n-1} 1^r = n$. -/
theorem sum_pow_eq_of_eq_one (n : ℕ) : ∑ r : Fin n, (1 : ℝ) ^ r.1 = n := by
  simp

/-- Supercritical finite geometric sum bound: for $\delta > 1$ and $n \in \mathbb{N}$,
$\sum_{r=0}^{n-1} \delta^r \le \frac{\delta^n}{\delta - 1}$. -/
theorem sum_pow_le_of_one_lt {δ : ℝ} (hδ : 1 < δ) (n : ℕ) :
    ∑ r : Fin n, δ ^ r.1 ≤ δ ^ n / (δ - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ δ ^ r) n, le_div_iff₀ (sub_pos.mpr hδ), geom_sum_mul]
  linarith

end AnalyticEstimates

end Papers.arxiv_2206_01920
