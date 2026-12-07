module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Xu, Zixiang Xu, Gennian Ge, Min-Qian
   Liu, "A generic framework for coded caching and distributed computation schemes",
   arXiv:2209.04647 (v1), https://arxiv.org/abs/2209.04647. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04647.ExistingSchemes

/-!
# New Rainbow Schemes for Centralized Coded Caching

This module formalizes Section V of Min Xu, Zixiang Xu, Gennian Ge, and
Min-Qian Liu, *"A generic framework for coded caching and distributed computation schemes"*
(`arXiv:2209.04647v1`), under standard Lean axioms:

1. **Sumset rainbow coded caching scheme from only rainbow $3$-APs sets**
   (Section V.A, Definition V.2, Remark V.1, Claim 1, and Theorem V.1):
   - Given $K = m$, a subset $A \subseteq [2m]$, and a coloring $\chi : \mathbb{N} \to \kappa$,
     `sumsetRainbowScheme m A χ` models the sumset $A_1 + A_2$ ($A_1 = A_2 = [m]$) with uncached
     subset $A$ and pair coloring $\Psi(x, y) = (x - y, \chi(x + y))$ (`sumsetRainbowColor χ`);
   - **Claim 1 (lines 473--486)**: for any two pairs $(x_s, y_s)$ and
     $(x_t, y_t)$ in the same color class of $\Psi$, $x_s + y_t \in A \iff (x_s, y_s) = (x_t, y_t)$
     (`claim_sum_mem_iff_eq`), which establishes `isRainbowColoring_sumsetRainbowScheme`;
   - **Theorem V.1 (lines 458--489)**: each user caches at most
     $2m - |A| \le (2m)^\alpha$ packets (`card_cachedPackets_sumsetRainbowScheme_le`), every user
     recovers every demanded packet by subtracting cached packets from the color-class XOR broadcast
     (`sumsetRainbowScheme_decode_packet`), and the number of active colors satisfies
     $|\Psi| \le (2m - 1) |\chi(A)| < (2m)^{1+\beta}$
     (`card_activeColors_sumsetRainbowScheme_le` and `sumsetRainbow_Theorem`).
2. **Concrete $K = F = 4$ rainbow coded caching scheme**
   (Section V.A, Example V.1 / Table I, lines 492--524):
   - Verification of $\Theta$ on $[8]$ with uncolored $\{1, 5\}$ and 3 colors $a, b, c$ on
     $A = \{2, 3, 4, 6, 7, 8\}$, explicit counterexample `example51_not_isOnlyRainbowAP` showing
     $(A, \Theta)$ is **not** an only rainbow $3$-APs set (since $\{2, 4, 6\}$ and $\{4, 6, 8\}$
     have colors $(a, c, c)$ and $(c, c, a)$), verification of the weaker distinct-endpoint
     condition `example51_midpoint_rainbow` and `IsRainbowColoring`, all 16 entries of Table I
     (`example51_table`), active color count $|\Psi| = 6$ (`example51_parameters`), normalized
     rate $R = |\Psi|/F = 6/4 = 3/2$ (`example51_rate_eq`, correcting the unnormalized "$R = 6$"
     on line 523), and full `CentralizedCachingScheme.IsCachingScheme` packaging
     (`isCachingScheme_example51Scheme`).
3. **Non-existence of $O(1)$-color only rainbow $3$-APs sets**
   (Section V.A, Theorem V.2, lines 527--529):
   - For any $0 < \alpha < 1$ and any constant color bound $B : \mathbb{N}$, there does not exist a
     family of only rainbow $3$-APs sets $A \subseteq [n]$ with $|A| \ge n - n^\alpha$ and at most
     $B$ colors for all sufficiently large $n$ (`not_exists_onlyRainbowThreeAP_const_colors`).
4. **Subset-union schemes taking $m$ into consideration**
   (Section V.B, lines 531--581, Remark V.2 and Theorem V.3):
   - Specialization of the generalized rainbow MDS delivery framework to $\mathcal{A} = [n]$ and
     $\mathcal{B} \subseteq \binom{[n]}{t}$ with $\hat{\mathcal{C}} \subseteq \binom{[n]}{t+1}$
     (`subsetUnionRainbowScheme`, `IsSubsetUnionProperColoring`), proving
     `isRainbowColoring_subsetUnionRainbowScheme`, packet-level MDS recovery
     `eq_demanded_packet_subsetUnionRainbowScheme`, and the full **Theorem V.3**
     `CentralizedCachingScheme.IsCachingScheme` theorem
     (`subsetUnionCentralizedCachingScheme`, `isCachingScheme_subsetUnionRainbowScheme`) with
     non-degenerate `n = 5, t = 2` witness `exists_subsetUnionRainbowScheme_witness`.

## Main declarations

- `Papers.«arxiv-2209.04647».sumsetRainbowColor`,
  `Papers.«arxiv-2209.04647».sumsetRainbowScheme`
- `Papers.«arxiv-2209.04647».claim_sum_mem_iff_eq`,
  `Papers.«arxiv-2209.04647».isRainbowColoring_sumsetRainbowScheme`
- `Papers.«arxiv-2209.04647».card_cachedPackets_sumsetRainbowScheme_le`,
  `Papers.«arxiv-2209.04647».card_activeColors_sumsetRainbowScheme_le`,
  `Papers.«arxiv-2209.04647».sumsetRainbowScheme_decode_packet`,
  `Papers.«arxiv-2209.04647».sumsetCentralizedCachingScheme`,
  `Papers.«arxiv-2209.04647».isCachingScheme_sumsetRainbowScheme`,
  `Papers.«arxiv-2209.04647».sumsetRainbow_Theorem`
- `Papers.«arxiv-2209.04647».example51Set`,
  `Papers.«arxiv-2209.04647».example51Theta`,
  `Papers.«arxiv-2209.04647».example51Scheme`,
  `Papers.«arxiv-2209.04647».example51_not_isOnlyRainbowAP`,
  `Papers.«arxiv-2209.04647».example51_midpoint_rainbow`,
  `Papers.«arxiv-2209.04647».isRainbowColoring_example51Scheme`,
  `Papers.«arxiv-2209.04647».example51_table`,
  `Papers.«arxiv-2209.04647».example51_parameters`,
  `Papers.«arxiv-2209.04647».example51_rate_eq`,
  `Papers.«arxiv-2209.04647».isCachingScheme_example51Scheme`
- `Papers.«arxiv-2209.04647».onlyRainbowThreeAP_rpow_sub_bound`,
  `Papers.«arxiv-2209.04647».not_exists_onlyRainbowThreeAP_const_colors`
- `Papers.«arxiv-2209.04647».subsetUnionRainbowScheme`,
  `Papers.«arxiv-2209.04647».IsSubsetUnionProperColoring`,
  `Papers.«arxiv-2209.04647».isRainbowColoring_subsetUnionRainbowScheme`,
  `Papers.«arxiv-2209.04647».eq_demanded_packet_subsetUnionRainbowScheme`,
  `Papers.«arxiv-2209.04647».subsetUnionCentralizedCachingScheme`,
  `Papers.«arxiv-2209.04647».isCachingScheme_subsetUnionRainbowScheme`,
  `Papers.«arxiv-2209.04647».isSubsetUnionProperColoring_const_zero_not_isRainbowColoring`,
  `Papers.«arxiv-2209.04647».exists_subsetUnionRainbowScheme_witness`

## Source correspondence

- `main.tex` (`arXiv:2209.04647v1`):
  - Definition V.2 (lines 426--451) & Remark V.1 (lines 453--455):
    `sumsetRainbowColor`, `sumsetRainbowScheme`, `sumsetCentralizedCachingScheme`.
  - Claim 1 (lines 473--486):
    `claim_sum_mem_iff_eq`, `isRainbowColoring_sumsetRainbowScheme`.
  - Theorem V.1 (lines 458--489):
    `card_cachedPackets_sumsetRainbowScheme_le`, `card_activeColors_sumsetRainbowScheme_le`,
    `sumsetRainbowScheme_decode_packet`, `isCachingScheme_sumsetRainbowScheme`,
    `sumsetRainbow_Theorem`.
  - Example V.1 / Table I (lines 492--524):
    `example51Set`, `example51Theta`, `example51Scheme`, `example51_not_isOnlyRainbowAP`,
    `example51_midpoint_rainbow`, `isRainbowColoring_example51Scheme`, `example51_table`,
    `example51_parameters`, `example51_rate_eq`, `isCachingScheme_example51Scheme`.
  - Theorem V.2 (lines 527--529):
    `onlyRainbowThreeAP_rpow_sub_bound`, `not_exists_onlyRainbowThreeAP_const_colors`.
  - Section V.B (lines 538--581) & Theorem V.3 (lines 568--581):
    `subsetUnionRainbowScheme`, `IsSubsetUnionProperColoring`,
    `isRainbowColoring_subsetUnionRainbowScheme`,
    `eq_demanded_packet_subsetUnionRainbowScheme`,
    `subsetUnionCentralizedCachingScheme`, `isCachingScheme_subsetUnionRainbowScheme`,
    `isSubsetUnionProperColoring_const_zero_not_isRainbowColoring`.
-/

public section

namespace Papers.arxiv_2209_04647

open Finset

/-- Computable `Fintype` instance on a subtype `{x : α // x ∈ s}` of a `Finset α` via `s.attach`. -/
local instance instFintypeMemFinset {α : Type*} (s : Finset α) : Fintype {x : α // x ∈ s} :=
  ⟨s.attach, fun x ↦ mem_attach s x⟩

/-! ### 1. Sumset Rainbow Coded Caching Scheme (Definition V.2, Claim 1, & Theorem V.1) -/

section SumsetRainbow

/-- The pair coloring function `Ψ((x, y)) = (x - y, χ(x + y))` on `[m] × [m]` from
**Definition V.2** (lines 432--441). -/
@[expose] def sumsetRainbowColor {κ : Type*} (m : ℕ) (χ : ℕ → κ)
    (p : {x : ℕ // x ∈ Icc 1 m} × {y : ℕ // y ∈ Icc 1 m}) : ℤ × κ :=
  ((p.1.1 : ℤ) - (p.2.1 : ℤ), χ (p.1.1 + p.2.1))

@[simp]
lemma sumsetRainbowColor_apply {κ : Type*} (m : ℕ) (χ : ℕ → κ)
    (p : {x : ℕ // x ∈ Icc 1 m} × {y : ℕ // y ∈ Icc 1 m}) :
    sumsetRainbowColor m χ p = ((p.1.1 : ℤ) - (p.2.1 : ℤ), χ (p.1.1 + p.2.1)) := rfl

/-- **Definition V.2 (lines 426--451)**:
The sumset rainbow coded caching scheme on `𝒜 = A₁ = [m]`, `ℬ = A₂ = [m]`, with addition operation
`x + y`, colored set `A ⊆ [2m]` (so pairs with `x + y ∉ A` are uncolored and cached by user `x`),
and coloring `Ψ = sumsetRainbowColor m χ`. -/
def sumsetRainbowScheme {κ : Type*} (m : ℕ) (A : Finset ℕ) (χ : ℕ → κ) :
    GeneralizedRainbowScheme
      {x : ℕ // x ∈ Icc 1 m}
      {y : ℕ // y ∈ Icc 1 m}
      ℕ (ℤ × κ) where
  op x y := x.1 + y.1
  coloredSet := A
  pairColor := sumsetRainbowColor m χ

/-- **Claim 1 (lines 473--486)** under the midpoint-endpoint rainbow property
(and in particular for any only rainbow $3$-APs set `(A, χ)`):
If `(x_s, y_s)` and `(x_t, y_t)` are in the same color class of `sumsetRainbowScheme m A χ`
(so `x_s + y_s ∈ A`, `x_t + y_t ∈ A`, and `Ψ(x_s, y_s) = Ψ(x_t, y_t)`), then
`x_s + y_t ∈ A ↔ (x_s, y_s) = (x_t, y_t)`. -/
theorem claim_sum_mem_iff_eq_of_midpoint {κ : Type*} {m : ℕ} {A : Finset ℕ} {χ : ℕ → κ}
    (hmid : ∀ ⦃u v w : ℕ⦄, u ∈ A → v ∈ A → w ∈ A → u + w = 2 * v → u ≠ w → χ u ≠ χ w)
    {p_s p_t : {x : ℕ // x ∈ Icc 1 m} × {y : ℕ // y ∈ Icc 1 m}}
    (hs : p_s.1.1 + p_s.2.1 ∈ A) (ht : p_t.1.1 + p_t.2.1 ∈ A)
    (hcol : sumsetRainbowColor m χ p_s = sumsetRainbowColor m χ p_t) :
    p_s.1.1 + p_t.2.1 ∈ A ↔ p_s = p_t := by
  refine ⟨fun hst ↦ ?_, fun hEq ↦ by rw [← hEq]; exact hs⟩
  by_contra hne
  have hdiff : (p_s.1.1 : ℤ) - (p_s.2.1 : ℤ) = (p_t.1.1 : ℤ) - (p_t.2.1 : ℤ) :=
    (Prod.ext_iff.mp hcol).1
  have hchi : χ (p_s.1.1 + p_s.2.1) = χ (p_t.1.1 + p_t.2.1) :=
    (Prod.ext_iff.mp hcol).2
  have hap : (p_s.1.1 + p_s.2.1) + (p_t.1.1 + p_t.2.1) = 2 * (p_s.1.1 + p_t.2.1) := by
    omega
  have hsum_ne : p_s.1.1 + p_s.2.1 ≠ p_t.1.1 + p_t.2.1 := by
    intro hsum_eq
    have hx : p_s.1.1 = p_t.1.1 := by omega
    have hy : p_s.2.1 = p_t.2.1 := by omega
    exact hne (Prod.ext (Subtype.ext hx) (Subtype.ext hy))
  exact hmid hs hst ht hap hsum_ne hchi

/-- **Claim 1 (lines 473--486)**:
For any only rainbow $3$-APs set `A ⊆ [2m]` colored by `χ` and any two pairs
`p_s = (x_s, y_s)` and `p_t = (x_t, y_t)` in the same color class of `Ψ`,
`x_s + y_t ∈ A ↔ p_s = p_t`. -/
theorem claim_sum_mem_iff_eq {κ : Type*} {m : ℕ} {A : Finset ℕ} {χ : ℕ → κ}
    (hA : IsOnlyRainbowAP (2 * m) 3 A χ)
    {p_s p_t : {x : ℕ // x ∈ Icc 1 m} × {y : ℕ // y ∈ Icc 1 m}}
    (hs : p_s.1.1 + p_s.2.1 ∈ A) (ht : p_t.1.1 + p_t.2.1 ∈ A)
    (hcol : sumsetRainbowColor m χ p_s = sumsetRainbowColor m χ p_t) :
    p_s.1.1 + p_t.2.1 ∈ A ↔ p_s = p_t := by
  classical
  exact claim_sum_mem_iff_eq_of_midpoint (fun _ _ _ hu hv hw hap hne ↦
    hA.ne_of_midpoint_mem hu hv hw hap hne) hs ht hcol

/-- By Claim 1, `sumsetRainbowScheme m A χ` satisfies `IsRainbowColoring` whenever `A` is an only
rainbow $3$-APs set under `χ`. -/
theorem isRainbowColoring_sumsetRainbowScheme {κ : Type*} {m : ℕ}
    {A : Finset ℕ} {χ : ℕ → κ} (hA : IsOnlyRainbowAP (2 * m) 3 A χ) :
    (sumsetRainbowScheme m A χ).IsRainbowColoring := by
  intro p_s p_t hs ht hcol hne hst
  exact hne ((claim_sum_mem_iff_eq hA hs ht hcol).mp hst)

/-- **Placement cache bound (Proof of Theorem V.1, line 462)**:
For `A ⊆ Icc 1 (2 * m)` and every user `x ∈ Icc 1 m`, the map `y ↦ x + y` injects the user's
cached packets `{y ∈ Icc 1 m | x + y ∉ A}` into `Icc 1 (2 * m) \ A`, so user `x` caches at most
`2 * m - A.card` packets of each file. -/
theorem card_cachedPackets_sumsetRainbowScheme_le {κ : Type*} {m : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 (2 * m)) (χ : ℕ → κ) (x : {x : ℕ // x ∈ Icc 1 m}) :
    ((sumsetRainbowScheme m A χ).cachedPackets x).card ≤ 2 * m - A.card := by
  have hsub : ((sumsetRainbowScheme m A χ).cachedPackets x).image (fun y ↦ x.1 + y.1) ⊆
      Icc 1 (2 * m) \ A := by
    intro z hz
    rcases mem_image.mp hz with ⟨y, hy, rfl⟩
    have hnot : x.1 + y.1 ∉ A :=
      ((sumsetRainbowScheme m A χ).mem_cachedPackets_iff x y).mp hy
    have hx := mem_Icc.mp x.2
    have hy' := mem_Icc.mp y.2
    rw [mem_sdiff, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hnot⟩
  have hinj : Set.InjOn (fun y : {y : ℕ // y ∈ Icc 1 m} ↦ x.1 + y.1)
      (((sumsetRainbowScheme m A χ).cachedPackets x : Finset {y : ℕ // y ∈ Icc 1 m}) :
        Set {y : ℕ // y ∈ Icc 1 m}) := by
    intro y₁ _ y₂ _ hEq
    exact Subtype.ext (Nat.add_left_cancel hEq)
  have hcard_img :
      (((sumsetRainbowScheme m A χ).cachedPackets x).image (fun y ↦ x.1 + y.1)).card =
        ((sumsetRainbowScheme m A χ).cachedPackets x).card :=
    card_image_of_injOn hinj
  have hcard_sdiff : (Icc 1 (2 * m) \ A).card = 2 * m - A.card := by
    rw [card_sdiff_of_subset hA, Nat.card_Icc, Nat.add_sub_cancel]
  calc ((sumsetRainbowScheme m A χ).cachedPackets x).card
      = (((sumsetRainbowScheme m A χ).cachedPackets x).image (fun y ↦ x.1 + y.1)).card :=
        hcard_img.symm
    _ ≤ (Icc 1 (2 * m) \ A).card := card_le_card hsub
    _ = 2 * m - A.card := hcard_sdiff

/-- **Color count bound (Proof of Theorem V.1, line 488)**:
For `1 ≤ m`, every active color `((x : ℤ) - (y : ℤ), χ(x + y))` of `sumsetRainbowScheme m A χ` lies
in `Icc (1 - (m : ℤ)) ((m : ℤ) - 1) ×ˢ A.image χ`, so the number of active colors `|Ψ|` is at most
`(2 * m - 1) * (A.image χ).card`. -/
theorem card_activeColors_sumsetRainbowScheme_le {κ : Type*} [DecidableEq κ] {m : ℕ}
    (hm : 1 ≤ m) (A : Finset ℕ) (χ : ℕ → κ) :
    (sumsetRainbowScheme m A χ).activeColors.card ≤ (2 * m - 1) * (A.image χ).card := by
  have hsub : (sumsetRainbowScheme m A χ).activeColors ⊆
      Icc (1 - (m : ℤ)) ((m : ℤ) - 1) ×ˢ A.image χ := by
    intro c hc
    rw [GeneralizedRainbowScheme.activeColors_def, mem_image] at hc
    rcases hc with ⟨p, hp, rfl⟩
    have hpA : p.1.1 + p.2.1 ∈ A :=
      ((sumsetRainbowScheme m A χ).mem_uncachedPairs_iff p).mp hp
    have hx := mem_Icc.mp p.1.2
    have hy := mem_Icc.mp p.2.2
    dsimp [sumsetRainbowScheme]
    rw [mem_product, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, mem_image_of_mem χ hpA⟩
  have hcard_icc : (Icc (1 - (m : ℤ)) ((m : ℤ) - 1)).card = 2 * m - 1 := by
    rw [Int.card_Icc]
    omega
  calc (sumsetRainbowScheme m A χ).activeColors.card
      ≤ (Icc (1 - (m : ℤ)) ((m : ℤ) - 1) ×ˢ A.image χ).card := card_le_card hsub
    _ = (Icc (1 - (m : ℤ)) ((m : ℤ) - 1)).card * (A.image χ).card := card_product _ _
    _ = (2 * m - 1) * (A.image χ).card := by rw [hcard_icc]

/-- Direct color-class XOR decoding under `IsRainbowColoring`: in `sumsetRainbowScheme m A χ`,
for any demand vector `d`, any file library `W` over an additive commutative group `V`, and any
user `x` and uncached packet `y` (`x + y ∈ A`), the demanded packet `W (d x) y` is recovered from
the color-class broadcast `colorPacket d W (Ψ(x, y))` by subtracting the cached packets
`W (d p.1) p.2` for `p ∈ (colorClass (Ψ(x, y))).erase (x, y)`. -/
theorem sumsetRainbowScheme_decode_packet_of_isRainbowColoring {κ : Type*} [DecidableEq κ]
    {ι V : Type*} [AddCommGroup V] {m : ℕ} {A : Finset ℕ} {χ : ℕ → κ}
    (hG : (sumsetRainbowScheme m A χ).IsRainbowColoring)
    (d : {x : ℕ // x ∈ Icc 1 m} → ι) (W : ι → {y : ℕ // y ∈ Icc 1 m} → V)
    (x : {x : ℕ // x ∈ Icc 1 m}) (y : {y : ℕ // y ∈ Icc 1 m})
    (hxy : x.1 + y.1 ∈ A) :
    let G := sumsetRainbowScheme m A χ
    let c := sumsetRainbowColor m χ (x, y)
    c ∈ G.activeColors ∧
      (∀ p ∈ (G.colorClass c).erase (x, y), p.2 ∈ G.cachedPackets x) ∧
      W (d x) y =
        G.colorPacket d W c - ∑ p ∈ (G.colorClass c).erase (x, y), W (d p.1) p.2 := by
  dsimp
  have hmem_unc : (x, y) ∈ (sumsetRainbowScheme m A χ).uncachedPairs :=
    ((sumsetRainbowScheme m A χ).mem_uncachedPairs_iff (x, y)).mpr hxy
  have hact : sumsetRainbowColor m χ (x, y) ∈ (sumsetRainbowScheme m A χ).activeColors := by
    rw [GeneralizedRainbowScheme.activeColors_def]
    exact mem_image_of_mem _ hmem_unc
  rcases (sumsetRainbowScheme m A χ).colorPacket_eq_add_cached_sum hG d W hxy with ⟨hsum, hcached⟩
  exact ⟨hact, hcached, eq_sub_of_add_eq hsum.symm⟩

/-- **Direct color-class XOR decoding (Proof of Theorem V.1, lines 464--487)**:
In `sumsetRainbowScheme m A χ`, for any demand vector `d`, any file library `W` over an additive
commutative group `V`, and any user `x` and uncached packet `y` (`x + y ∈ A`), the demanded packet
`W (d x) y` is recovered from the color-class broadcast `colorPacket d W (Ψ(x, y))` by subtracting
the packets `W (d p.1) p.2` for `p ∈ (colorClass (Ψ(x, y))).erase (x, y)`, every one of which is
cached by user `x` (`p.2 ∈ cachedPackets x`). -/
theorem sumsetRainbowScheme_decode_packet {κ : Type*} [DecidableEq κ] {ι V : Type*}
    [AddCommGroup V] {m : ℕ} {A : Finset ℕ} {χ : ℕ → κ}
    (hA : IsOnlyRainbowAP (2 * m) 3 A χ)
    (d : {x : ℕ // x ∈ Icc 1 m} → ι) (W : ι → {y : ℕ // y ∈ Icc 1 m} → V)
    (x : {x : ℕ // x ∈ Icc 1 m}) (y : {y : ℕ // y ∈ Icc 1 m})
    (hxy : x.1 + y.1 ∈ A) :
    let G := sumsetRainbowScheme m A χ
    let c := sumsetRainbowColor m χ (x, y)
    c ∈ G.activeColors ∧
      (∀ p ∈ (G.colorClass c).erase (x, y), p.2 ∈ G.cachedPackets x) ∧
      W (d x) y =
        G.colorPacket d W c - ∑ p ∈ (G.colorClass c).erase (x, y), W (d p.1) p.2 :=
  sumsetRainbowScheme_decode_packet_of_isRainbowColoring
    (isRainbowColoring_sumsetRainbowScheme hA) d W x y hxy

/-- **Centralized coded caching wrapper for Definition V.2 and Theorem V.1 (`main.tex:426--489`)**:
packages `sumsetRainbowScheme m A χ` (`K = F = m`, `S = |Ψ| = activeColors.card`) as a
`CentralizedCachingScheme m N m (sumsetRainbowScheme m A χ).activeColors.card V` over any additive
commutative group `V`, broadcasting each active color-class XOR sum `W_c` directly
(Remark V.1, line 454) and decoding via explicit cache subtraction. -/
noncomputable def sumsetCentralizedCachingScheme {κ V : Type*} [DecidableEq κ] [AddCommGroup V]
    (m N : ℕ) (A : Finset ℕ) (χ : ℕ → κ) :
    CentralizedCachingScheme m N m (sumsetRainbowScheme m A χ).activeColors.card V where
  packetUsers y _i := Finset.univ.filter (fun x : Fin m ↦ (x.1 + 1) + (y.1 + 1) ∉ A)
  broadcast d W k :=
    let G := sumsetRainbowScheme m A χ
    let c := (G.activeColors.equivFin.symm k).1
    let d' : {x : ℕ // x ∈ Icc 1 m} → Fin N := fun x ↦
      d ⟨x.1 - 1, by have hx := mem_Icc.mp x.2; omega⟩
    let W' : Fin N → {y : ℕ // y ∈ Icc 1 m} → V := fun i y ↦
      W i ⟨y.1 - 1, by have hy := mem_Icc.mp y.2; omega⟩
    G.colorPacket d' W' c
  decode u d cached X p :=
    let G := sumsetRainbowScheme m A χ
    if _hu : u ∈ Finset.univ.filter (fun x : Fin m ↦ (x.1 + 1) + (p.1 + 1) ∉ A) then
      cached p (d u) (by simpa using _hu)
    else
      let u' : {x : ℕ // x ∈ Icc 1 m} := ⟨u.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      let p' : {y : ℕ // y ∈ Icc 1 m} := ⟨p.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      let c := sumsetRainbowColor m χ (u', p')
      if hc : c ∈ G.activeColors then
        let k := G.activeColors.equivFin ⟨c, hc⟩
        let d' : {x : ℕ // x ∈ Icc 1 m} → Fin N := fun x ↦
          d ⟨x.1 - 1, by have hx := mem_Icc.mp x.2; omega⟩
        X k - ∑ q ∈ (G.colorClass c).erase (u', p'),
          let qy : Fin m := ⟨q.2.1 - 1, by have hq := mem_Icc.mp q.2.2; omega⟩
          if hq : u ∈ Finset.univ.filter (fun x : Fin m ↦ (x.1 + 1) + (qy.1 + 1) ∉ A) then
            cached qy (d' q.1) hq
          else 0
      else 0

private lemma sumsetCentralizedCachingScheme_decode_of_isRainbowColoring
    {κ V : Type*} [DecidableEq κ] [AddCommGroup V]
    {m N : ℕ} {A : Finset ℕ} {χ : ℕ → κ}
    (hG : (sumsetRainbowScheme m A χ).IsRainbowColoring)
    (d : Fin m → Fin N) (W : Fin N → Fin m → V) (u p : Fin m) :
    (sumsetCentralizedCachingScheme (V := V) m N A χ).decode u d
      (fun p' i' _ ↦ W i' p') ((sumsetCentralizedCachingScheme (V := V) m N A χ).broadcast d W) p =
      W (d u) p := by
  let G := sumsetRainbowScheme m A χ
  let u' : {x : ℕ // x ∈ Icc 1 m} := ⟨u.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let p' : {y : ℕ // y ∈ Icc 1 m} := ⟨p.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let d' : {x : ℕ // x ∈ Icc 1 m} → Fin N := fun x ↦
    d ⟨x.1 - 1, by have hx := mem_Icc.mp x.2; omega⟩
  let W' : Fin N → {y : ℕ // y ∈ Icc 1 m} → V := fun i y ↦
    W i ⟨y.1 - 1, by have hy := mem_Icc.mp y.2; omega⟩
  by_cases hu : u ∈ Finset.univ.filter (fun x : Fin m ↦ (x.1 + 1) + (p.1 + 1) ∉ A)
  · dsimp [sumsetCentralizedCachingScheme]
    split_ifs
    rfl
  · have hxy : (u.1 + 1) + (p.1 + 1) ∈ A := by
      by_contra hnot
      exact hu (mem_filter.mpr ⟨mem_univ u, hnot⟩)
    rcases sumsetRainbowScheme_decode_packet_of_isRainbowColoring hG d' W' u' p' hxy with
      ⟨hc, hcached, hdec⟩
    change (if _hu : u ∈ Finset.univ.filter (fun x : Fin m ↦ (x.1 + 1) + (p.1 + 1) ∉ A) then
        W (d u) p
      else if hc' : sumsetRainbowColor m χ (u', p') ∈ G.activeColors then
        G.colorPacket d' W' (G.activeColors.equivFin.symm
          (G.activeColors.equivFin ⟨sumsetRainbowColor m χ (u', p'), hc'⟩)).1 -
          ∑ q ∈ (G.colorClass (sumsetRainbowColor m χ (u', p'))).erase (u', p'),
            let qy : Fin m := ⟨q.2.1 - 1, by have hq := mem_Icc.mp q.2.2; omega⟩
            if _hq : u ∈ Finset.univ.filter (fun x : Fin m ↦ (x.1 + 1) + (qy.1 + 1) ∉ A) then
              W (d' q.1) qy
            else 0
      else 0) = W (d u) p
    split_ifs
    have hsymm :
        G.activeColors.equivFin.symm
          (G.activeColors.equivFin ⟨sumsetRainbowColor m χ (u', p'), hc⟩) =
          ⟨sumsetRainbowColor m χ (u', p'), hc⟩ :=
      G.activeColors.equivFin.symm_apply_apply _
    have hbroad_eq :
        G.colorPacket d' W' (G.activeColors.equivFin.symm
          (G.activeColors.equivFin ⟨sumsetRainbowColor m χ (u', p'), hc⟩)).1 =
          G.colorPacket d' W' (sumsetRainbowColor m χ (u', p')) := by
      rw [hsymm]
    have hsum_eq :
        (∑ q ∈ (G.colorClass (sumsetRainbowColor m χ (u', p'))).erase (u', p'),
          let qy : Fin m := ⟨q.2.1 - 1, by have hq := mem_Icc.mp q.2.2; omega⟩
          if _hq : u ∈ Finset.univ.filter (fun x : Fin m ↦ (x.1 + 1) + (qy.1 + 1) ∉ A) then
            W (d' q.1) qy
          else 0) =
          ∑ q ∈ (G.colorClass (sumsetRainbowColor m χ (u', p'))).erase (u', p'),
            W' (d' q.1) q.2 := by
      refine sum_congr rfl (fun q hq ↦ ?_)
      have hqc := hcached q hq
      rw [GeneralizedRainbowScheme.mem_cachedPackets_iff] at hqc
      have hq2 := mem_Icc.mp q.2.2
      have hsub : q.2.1 - 1 + 1 = q.2.1 := by omega
      have hfilt : u ∈ Finset.univ.filter
          (fun x : Fin m ↦ (x.1 + 1) + (q.2.1 - 1 + 1) ∉ A) := by
        refine mem_filter.mpr ⟨mem_univ u, ?_⟩
        rw [hsub]
        exact hqc
      dsimp only
      split_ifs with h3
      · rfl
      · exact False.elim (h3 hfilt)
    rw [hbroad_eq, hsum_eq, ← hdec]
    have hu_eq : (⟨u'.1 - 1, by have := mem_Icc.mp u'.2; omega⟩ : Fin m) = u :=
      Fin.ext rfl
    have hp_eq : (⟨p'.1 - 1, by have := mem_Icc.mp p'.2; omega⟩ : Fin m) = p :=
      Fin.ext rfl
    simp only [W', d', hu_eq, hp_eq]

private lemma sumsetCentralizedCachingScheme_card_userCachedPackets
    {κ V : Type*} [DecidableEq κ] [AddCommGroup V]
    (m N : ℕ) (A : Finset ℕ) (χ : ℕ → κ) (u : Fin m) :
    ((sumsetCentralizedCachingScheme (V := V) m N A χ).userCachedPackets u).card =
      ((sumsetRainbowScheme m A χ).cachedPackets
        ⟨u.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩).card * N := by
  let G := sumsetRainbowScheme m A χ
  have hprod :
      (sumsetCentralizedCachingScheme (V := V) m N A χ).userCachedPackets u =
        (Finset.univ.filter (fun y : Fin m ↦ (u.1 + 1) + (y.1 + 1) ∉ A)) ×ˢ
          (Finset.univ : Finset (Fin N)) := by
    ext ⟨y, i⟩
    rw [CentralizedCachingScheme.mem_userCachedPackets_iff, mem_product]
    change u ∈ Finset.univ.filter (fun x : Fin m ↦ (x.1 + 1) + (y.1 + 1) ∉ A) ↔
      y ∈ Finset.univ.filter (fun y : Fin m ↦ (u.1 + 1) + (y.1 + 1) ∉ A) ∧
        i ∈ (Finset.univ : Finset (Fin N))
    simp
  rw [hprod, card_product, card_univ, Fintype.card_fin]
  congr 1
  refine card_bij (fun y _ ↦ ⟨y.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩) ?_ ?_ ?_
  · intro y hy
    rw [mem_filter] at hy
    rw [GeneralizedRainbowScheme.mem_cachedPackets_iff]
    exact hy.2
  · intro y₁ _ y₂ _ hEq
    exact Fin.ext (by have := congrArg Subtype.val hEq; dsimp at this; omega)
  · intro y hy
    rw [GeneralizedRainbowScheme.mem_cachedPackets_iff] at hy
    have hy_icc := mem_Icc.mp y.2
    refine ⟨⟨y.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change (u.1 + 1) + (y.1 - 1 + 1) ∉ A
      have hsub : y.1 - 1 + 1 = y.1 := by omega
      rw [hsub]
      exact hy
    · exact Subtype.ext (by dsimp; omega)

/-- **Theorem V.1 (lines 458--489) as `CentralizedCachingScheme.IsCachingScheme`**:
for `1 ≤ m`, any `(α, β)`-only rainbow $3$-APs set `A ⊆ Icc 1 (2 * m)` colored by `χ`, any
library size `N`, and any cache size `M` satisfying `(2 * m)^α * N ≤ M * m`,
`sumsetCentralizedCachingScheme m N A χ` is an `(R = |Ψ| / m, K = m, M, N, F = m)` centralized
coded caching scheme. -/
theorem isCachingScheme_sumsetRainbowScheme {κ V : Type*} [DecidableEq κ] [AddCommGroup V]
    {m : ℕ} {α β : ℝ} {A : Finset ℕ} {χ : ℕ → κ}
    (hA : IsAlphaBetaOnlyRainbowThreeAPSet (2 * m) α β A χ) (N : ℕ) {M : ℝ}
    (hM : ((2 * m : ℕ) : ℝ) ^ α * (N : ℝ) ≤ M * (m : ℝ)) :
    (sumsetCentralizedCachingScheme (V := V) m N A χ).IsCachingScheme
      (((sumsetRainbowScheme m A χ).activeColors.card : ℝ) / (m : ℝ)) M := by
  rcases hA with ⟨hor, hcardA, _⟩
  let G := sumsetRainbowScheme m A χ
  refine ⟨?_, ?_, le_rfl⟩
  · intro u
    let u' : {x : ℕ // x ∈ Icc 1 m} := ⟨u.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hcard_eq := sumsetCentralizedCachingScheme_card_userCachedPackets (V := V) m N A χ u
    have hle_nat := card_cachedPackets_sumsetRainbowScheme_le hor.1 χ u'
    have hA_le : A.card ≤ 2 * m := by
      have := card_le_card hor.1
      simpa using this
    have hle_r : ((G.cachedPackets u').card : ℝ) ≤ ((2 * m : ℕ) : ℝ) - (A.card : ℝ) := by
      rw [← Nat.cast_sub hA_le]
      exact_mod_cast hle_nat
    have hpow_le : ((G.cachedPackets u').card : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ α := by linarith
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [hcard_eq, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hpow_le hN_nn).trans hM
  · exact sumsetCentralizedCachingScheme_decode_of_isRainbowColoring
      (isRainbowColoring_sumsetRainbowScheme hor)

/-- **Theorem V.1 (lines 458--489)**:
For `1 ≤ m` and any `(α, β)`-only rainbow $3$-APs set `A ⊆ Icc 1 (2 * m)` colored by `χ`:
1. `sumsetRainbowScheme m A χ` satisfies `IsRainbowColoring`;
2. every user `x ∈ Icc 1 m` caches at most `(2 * m)^α` packets per file;
3. the number of active colors `|Ψ|` is strictly less than `(2 * m)^(1 + β)`;
4. for any demand vector `d` and library `W` over an additive commutative group `V`, every user `x`
   recovers every uncached demanded packet `W (d x) y` from the color-class broadcast
   `colorPacket d W (Ψ(x, y))` and user `x`'s local cache; and
5. for every additive commutative group `V`, library size `N`, and cache size `M` satisfying
   `(2 * m)^α * N ≤ M * m`, `sumsetCentralizedCachingScheme m N A χ` is an
   `(R = |Ψ| / m, K = m, M, N, F = m)` centralized coded caching scheme (`IsCachingScheme`). -/
theorem sumsetRainbow_Theorem {κ : Type*} [DecidableEq κ] {m : ℕ} (hm : 1 ≤ m)
    {α β : ℝ} {A : Finset ℕ} {χ : ℕ → κ}
    (hA : IsAlphaBetaOnlyRainbowThreeAPSet (2 * m) α β A χ) :
    let G := sumsetRainbowScheme m A χ
    G.IsRainbowColoring ∧
      (∀ x : {x : ℕ // x ∈ Icc 1 m}, ((G.cachedPackets x).card : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ α) ∧
      (G.activeColors.card : ℝ) < ((2 * m : ℕ) : ℝ) ^ (1 + β) ∧
      (∀ {ι V : Type*} [AddCommGroup V]
        (d : {x : ℕ // x ∈ Icc 1 m} → ι) (W : ι → {y : ℕ // y ∈ Icc 1 m} → V)
        (x : {x : ℕ // x ∈ Icc 1 m}) (y : {y : ℕ // y ∈ Icc 1 m}),
        x.1 + y.1 ∈ A →
          W (d x) y =
            G.colorPacket d W (sumsetRainbowColor m χ (x, y)) -
              ∑ p ∈ (G.colorClass (sumsetRainbowColor m χ (x, y))).erase (x, y), W (d p.1) p.2) ∧
      ∀ {V : Type*} [AddCommGroup V] (N : ℕ) (M : ℝ),
        ((2 * m : ℕ) : ℝ) ^ α * (N : ℝ) ≤ M * (m : ℝ) →
          (sumsetCentralizedCachingScheme (V := V) m N A χ).IsCachingScheme
            ((G.activeColors.card : ℝ) / (m : ℝ)) M := by
  dsimp
  have hA_copy := hA
  rcases hA with ⟨hor, hcardA, hcolA⟩
  refine ⟨isRainbowColoring_sumsetRainbowScheme hor, ?_, ?_, ?_, ?_⟩
  · intro x
    have hle_nat := card_cachedPackets_sumsetRainbowScheme_le hor.1 χ x
    have hA_le : A.card ≤ 2 * m := by
      have := card_le_card hor.1
      simpa using this
    have hle_r : (((sumsetRainbowScheme m A χ).cachedPackets x).card : ℝ) ≤
        ((2 * m : ℕ) : ℝ) - (A.card : ℝ) := by
      rw [← Nat.cast_sub hA_le]
      exact_mod_cast hle_nat
    linarith
  · have hcol_nat := card_activeColors_sumsetRainbowScheme_le hm A χ
    have hcol_r : ((sumsetRainbowScheme m A χ).activeColors.card : ℝ) ≤
        ((2 * m - 1 : ℕ) : ℝ) * ((A.image χ).card : ℝ) := by
      exact_mod_cast hcol_nat
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos h2m_pos β
    have h2m_sub : ((2 * m - 1 : ℕ) : ℝ) < ((2 * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_lt (by omega : 0 < 2 * m) (by decide : 0 < 1)
    have hlt : ((2 * m - 1 : ℕ) : ℝ) * ((A.image χ).card : ℝ) <
        ((2 * m : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) ^ β := by
      calc ((2 * m - 1 : ℕ) : ℝ) * ((A.image χ).card : ℝ)
          ≤ ((2 * m - 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) ^ β := by
            have h2m1_nn : (0 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_left hcolA h2m1_nn
        _ < ((2 * m : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) ^ β :=
            mul_lt_mul_of_pos_right h2m_sub hpow_pos
    have hrpow_add : ((2 * m : ℕ) : ℝ) ^ (1 + β) =
        ((2 * m : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) ^ β := by
      rw [Real.rpow_add h2m_pos, Real.rpow_one]
    linarith
  · intro ι V _ d W x y hxy
    exact (sumsetRainbowScheme_decode_packet hor d W x y hxy).2.2
  · intro V _ N M hM
    exact isCachingScheme_sumsetRainbowScheme hA_copy N hM

end SumsetRainbow

/-! ### 2. Concrete Example V.1 ($K = F = 4$ Rainbow Coded Caching Scheme, Table I) -/

/-- The colored subset `A = {2, 3, 4, 6, 7, 8} ⊆ [8]` (with `{1, 5}` uncolored) from Example V.1
(lines 493--503). -/
def example51Set : Finset ℕ :=
  {2, 3, 4, 6, 7, 8}

/-- The 3-color assignment `Θ : ℕ → Fin 3` on `example51Set` from Example V.1 (lines 497--503),
where `0` represents `a` (`x = 2, 8`), `1` represents `b` (`x = 3, 7`), and `2` represents `c`
(`x = 4, 6`). -/
def example51Theta (x : ℕ) : Fin 3 :=
  if x = 2 ∨ x = 8 then 0
  else if x = 3 ∨ x = 7 then 1
  else 2

/-- The concrete $K = F = 4$ sumset rainbow scheme of Example V.1 (lines 492--524). -/
def example51Scheme :
    GeneralizedRainbowScheme
      {x : ℕ // x ∈ Icc 1 4}
      {y : ℕ // y ∈ Icc 1 4}
      ℕ (ℤ × Fin 3) :=
  sumsetRainbowScheme 4 example51Set example51Theta

/-- Source discrepancy witness for Example V.1 (lines 497--503): `(example51Set, example51Theta)`
is **not** an only rainbow $3$-APs set (`¬ IsOnlyRainbowAP 8 3 example51Set example51Theta`),
because `{2, 4, 6} = arithProg 2 2 3 ⊆ example51Set` (and similarly `{4, 6, 8}`) receives colors
`(a, c, c)` under `example51Theta` with `example51Theta 4 = example51Theta 6 = 2`. -/
theorem example51_not_isOnlyRainbowAP :
    ¬ IsOnlyRainbowAP 8 3 example51Set example51Theta := by
  intro h
  have hQ_mem : arithProg 2 2 3 ∈ arithProgs 8 3 := by
    rw [mem_arithProgs]
    exact ⟨by omega, 2, 2, by omega, by omega, by omega, rfl⟩
  have hQ_sub : arithProg 2 2 3 ⊆ example51Set := by decide
  have hinj := h.2 (arithProg 2 2 3) hQ_mem hQ_sub
  have h4 : (4 : ℕ) ∈ (arithProg 2 2 3 : Set ℕ) := by decide
  have h6 : (6 : ℕ) ∈ (arithProg 2 2 3 : Set ℕ) := by decide
  have hcol : example51Theta 4 = example51Theta 6 := by decide
  exact (by decide : (4 : ℕ) ≠ 6) (hinj h4 h6 hcol)

/-- In Example V.1, every 3-AP in `example51Set` has distinct endpoint colors (since every
monochromatic pair `{2, 8}`, `{3, 7}`, `{4, 6}` has midpoint `5 ∉ example51Set`). This weaker
endpoint-distinctness property suffices for `claim_sum_mem_iff_eq_of_midpoint` and
`IsRainbowColoring`, compensating for `example51_not_isOnlyRainbowAP`. -/
theorem example51_midpoint_rainbow :
    ∀ u ∈ example51Set, ∀ v ∈ example51Set, ∀ w ∈ example51Set,
      u + w = 2 * v → u ≠ w → example51Theta u ≠ example51Theta w := by
  decide

/-- By Claim 1 (`claim_sum_mem_iff_eq_of_midpoint`), `example51Scheme` satisfies
`IsRainbowColoring`. -/
theorem isRainbowColoring_example51Scheme :
    example51Scheme.IsRainbowColoring := by
  intro p_s p_t hs ht hcol hne hst
  exact hne ((claim_sum_mem_iff_eq_of_midpoint
    (fun u v w hu hv hw ↦ example51_midpoint_rainbow u hu v hv w hw) hs ht hcol).mp hst)

/-- Verification of all 16 entries of **Table I (lines 506--522)**:
- the 4 uncolored (cached) pairs `(x, y)` with `x + y = 5 ∉ example51Set` are
  `(1, 4), (2, 3), (3, 2), (4, 1)`;
- the 12 colored pairs partition into the 6 color classes
  `(0, a) = {(1, 1), (4, 4)}`, `(-1, b) = {(1, 2), (3, 4)}`, `(-2, c) = {(1, 3), (2, 4)}`,
  `(1, b) = {(2, 1), (4, 3)}`, `(0, c) = {(2, 2), (3, 3)}`, and `(2, c) = {(3, 1), (4, 2)}`. -/
theorem example51_table :
    (∀ (x : {x : ℕ // x ∈ Icc 1 4}) (y : {y : ℕ // y ∈ Icc 1 4}),
      y ∈ example51Scheme.cachedPackets x ↔ x.1 + y.1 = 5) ∧
    example51Scheme.activeColors =
      {(0, 0), (-1, 1), (-2, 2), (1, 1), (0, 2), (2, 2)} ∧
    ∀ c ∈ example51Scheme.activeColors, (example51Scheme.colorClass c).card = 2 := by
  decide

/-- Verification of the scheme parameters `(K, F, M/N, |Ψ|) = (4, 4, 1/4, 6)` of Example V.1
(line 523): 4 users, 4 packets per file, each user caches 1 of the 4 packets (`M/N = 1/4`), and
there are 6 active colors in `Ψ` (giving normalized rate `R = |Ψ| / F = 6 / 4 = 3 / 2`; line 523
writes the unnormalized color count `6` as `R`). -/
theorem example51_parameters :
    (Icc 1 4 : Finset ℕ).card = 4 ∧
      (∀ x : {x : ℕ // x ∈ (Icc 1 4 : Finset ℕ)}, (example51Scheme.cachedPackets x).card = 1) ∧
      (∀ x : {x : ℕ // x ∈ (Icc 1 4 : Finset ℕ)}, (example51Scheme.uncachedPackets x).card = 3) ∧
      example51Scheme.activeColors.card = 6 := by
  decide

/-- Normalized transmission rate of Example V.1 (correcting `R = 6` in `main.tex:523`):
with `S = |Ψ| = 6` active colors and `F = 4` packets per file, the rate is `R = 6 / 4 = 3 / 2`. -/
theorem example51_rate_eq {V : Type*} [AddCommGroup V] (N : ℕ) :
    (sumsetCentralizedCachingScheme (V := V) 4 N example51Set example51Theta).rate = 3 / 2 := by
  rw [CentralizedCachingScheme.rate_def]
  have hcard : (sumsetRainbowScheme 4 example51Set example51Theta).activeColors.card = 6 :=
    example51_parameters.2.2.2
  rw [hcard]
  norm_num

/-- **Example V.1 (`main.tex:492--524`) as `CentralizedCachingScheme.IsCachingScheme`**:
for any additive commutative group `V`, library size `N`, and cache size `M` with `N ≤ 4 * M`
(i.e., `M / N ≥ 1 / 4`), `sumsetCentralizedCachingScheme 4 N example51Set example51Theta` is a valid
`(R = 3 / 2, K = 4, M, N, F = 4)` centralized coded caching scheme. -/
theorem isCachingScheme_example51Scheme {V : Type*} [AddCommGroup V]
    (N : ℕ) {M : ℝ} (hM : (N : ℝ) ≤ M * 4) :
    (sumsetCentralizedCachingScheme (V := V) 4 N example51Set example51Theta).IsCachingScheme
      (3 / 2) M := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have hcard_eq :=
      sumsetCentralizedCachingScheme_card_userCachedPackets (V := V) 4 N
        example51Set example51Theta u
    let u' : {x : ℕ // x ∈ (Icc 1 4 : Finset ℕ)} := ⟨u.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hcached : (example51Scheme.cachedPackets u').card = 1 :=
      example51_parameters.2.1 u'
    change ((sumsetCentralizedCachingScheme (V := V) 4 N
      example51Set example51Theta).userCachedPackets u).card = _ at hcard_eq
    rw [hcard_eq]
    have h1 : ((sumsetRainbowScheme 4 example51Set example51Theta).cachedPackets u').card = 1 :=
      hcached
    rw [h1, one_mul]
    exact hM
  · exact sumsetCentralizedCachingScheme_decode_of_isRainbowColoring
      isRainbowColoring_example51Scheme
  · exact (example51_rate_eq (V := V) N).le

/-! ### 3. Non-Existence of $O(1)$-Color Only Rainbow $3$-APs Sets (Theorem V.2) -/

/-- **Quantitative $n^{1-\alpha}$ Color Lower Bound for Only Rainbow $3$-APs Sets**:
If `1 ≤ n`, `0 < α`, and `A ⊆ Icc 1 n` is an only rainbow $3$-APs set under `Φ` with
`|A| ≥ n - n^α` and `(A.image Φ).card ≤ B`, then `n^(1 - α) ≤ 4 * B + 1`. -/
theorem onlyRainbowThreeAP_rpow_sub_bound {κ : Type*} [DecidableEq κ]
    {n B : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {A : Finset ℕ} {Φ : ℕ → κ} (hor : IsOnlyRainbowAP n 3 A Φ)
    (hcard : (n : ℝ) - (n : ℝ) ^ α ≤ (A.card : ℝ))
    (hcol : (A.image Φ).card ≤ B) :
    (n : ℝ) ^ (1 - α) ≤ 4 * (B : ℝ) + 1 := by
  have hmul := hor.mul_card_le_two_mul_colors_mul_succ
  have hmul_r : ((2 * (A.image Φ).card + 1 : ℕ) : ℝ) * (A.card : ℝ) ≤
      ((2 * (A.image Φ).card : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast hmul
  push_cast at hmul_r
  have hA_le_n : (A.card : ℝ) ≤ (n : ℝ) := by
    have hsub := card_le_card hor.1
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hsub
    exact_mod_cast hsub
  have hcol_r : ((A.image Φ).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcol
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn_ge_one (le_of_lt hα)
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ α := by linarith
  have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hn_le : (n : ℝ) ≤ (4 * (B : ℝ) + 1) * (n : ℝ) ^ α := by
    nlinarith
  have hsplit : (n : ℝ) ^ (1 - α) * (n : ℝ) ^ α = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
  have hn_le' : (n : ℝ) ^ (1 - α) * (n : ℝ) ^ α ≤ (4 * (B : ℝ) + 1) * (n : ℝ) ^ α :=
    hsplit.trans_le hn_le
  exact le_of_mul_le_mul_right hn_le' hrpow_pos

/-- **Theorem V.2 (lines 527--529)**:
For any `0 < α < 1` and any constant color bound `B : ℕ`, there does not exist an only rainbow
$3$-APs set `A ⊆ Icc 1 n` with `|A| ≥ n - n^α` and at most `B` colors for all sufficiently large
`n`. -/
theorem not_exists_onlyRainbowThreeAP_const_colors {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (B : ℕ) :
    ¬ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ (A : Finset ℕ) (Φ : ℕ → ℕ),
      IsOnlyRainbowAP n 3 A Φ ∧
        (n : ℝ) - (n : ℝ) ^ α ≤ (A.card : ℝ) ∧
        (A.image Φ).card ≤ B := by
  rintro ⟨N₀, hN₀⟩
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have hbase_nn : (0 : ℝ) ≤ 4 * (B : ℝ) + 2 := by positivity
  let target : ℕ := ⌈(4 * (B : ℝ) + 2) ^ (1 / (1 - α))⌉₊ + 1
  let n : ℕ := max N₀ target
  have hn_N₀ : N₀ ≤ n := le_max_left N₀ target
  have hn_target : target ≤ n := le_max_right N₀ target
  have hn_one : 1 ≤ n := by omega
  rcases hN₀ n hn_N₀ with ⟨A, Φ, hor, hcard, hcol⟩
  have hub := onlyRainbowThreeAP_rpow_sub_bound hn_one hα₀ hor hcard hcol
  have hn_ge_pow : (4 * (B : ℝ) + 2) ^ (1 / (1 - α)) ≤ (n : ℝ) := by
    have h1 : (4 * (B : ℝ) + 2) ^ (1 / (1 - α)) ≤ (⌈(4 * (B : ℝ) + 2) ^ (1 / (1 - α))⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈(4 * (B : ℝ) + 2) ^ (1 / (1 - α))⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_add_right _ 1).trans hn_target
    exact h1.trans h2
  have hpow_ge : 4 * (B : ℝ) + 2 ≤ (n : ℝ) ^ (1 - α) := by
    calc 4 * (B : ℝ) + 2
        = ((4 * (B : ℝ) + 2) ^ (1 / (1 - α))) ^ (1 - α) := by
          rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel (ne_of_gt h1α_pos), Real.rpow_one]
      _ ≤ (n : ℝ) ^ (1 - α) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hn_ge_pow (le_of_lt h1α_pos)
  linarith

/-! ### 4. Subset-Union Schemes Taking $m$ into Consideration (Section V.B, Theorem V.3) -/

/-- The subset-union rainbow scheme of **Section V.B (lines 538--548)** with user set
`𝒜 = {a : ℕ // a ∈ Icc 1 n}`, subpacket family `ℬ ⊆ binom([n], t)`, set union operation
`{a} ∪ B`, colored subset `Ĉ ⊆ binom([n], t + 1)`, and element coloring `φ : Finset ℕ → κ`. -/
def subsetUnionRainbowScheme {κ : Type*} (n : ℕ) (ℬ : Finset (Finset ℕ))
    (Ĉ : Finset (Finset ℕ)) (φ : Finset ℕ → κ) :
    GeneralizedRainbowScheme
      {a : ℕ // a ∈ Icc 1 n}
      {B : Finset ℕ // B ∈ ℬ}
      (Finset ℕ) κ :=
  GeneralizedRainbowScheme.ofElementColoring
    (fun a B ↦ insert a.1 B.1) Ĉ φ

/-- The two rainbow coloring conditions of **Section V.B (lines 540--543)** on a coloring
`φ : Finset ℕ → κ` restricted strictly to `Ĉ`:
1. if `C₁ ≠ C₂ ∈ Ĉ` and `(C₁ ∩ C₂).Nonempty`, then `φ C₁ ≠ φ C₂`;
2. if `C₁, C₂, C₃ ∈ Ĉ` are pairwise distinct and `C₁ ⊆ C₂ ∪ C₃`, then `C₁, C₂, C₃` receive
   pairwise distinct colors under `φ`. -/
def IsSubsetUnionProperColoring {κ : Type*} (Ĉ : Finset (Finset ℕ))
    (φ : Finset ℕ → κ) : Prop :=
  (∀ ⦃C₁ C₂ : Finset ℕ⦄, C₁ ∈ Ĉ → C₂ ∈ Ĉ →
    C₁ ≠ C₂ → (C₁ ∩ C₂).Nonempty → φ C₁ ≠ φ C₂) ∧
  (∀ ⦃C₁ C₂ C₃ : Finset ℕ⦄, C₁ ∈ Ĉ → C₂ ∈ Ĉ → C₃ ∈ Ĉ →
    C₁ ≠ C₂ → C₂ ≠ C₃ → C₁ ≠ C₃ → C₁ ⊆ C₂ ∪ C₃ →
    φ C₁ ≠ φ C₂ ∧ φ C₂ ≠ φ C₃ ∧ φ C₁ ≠ φ C₃)

/-- Any global `IsAliNiesenProperColoring n t φ` restricts to `IsSubsetUnionProperColoring Ĉ φ`
on every subset `Ĉ ⊆ binom([n], t + 1)`. -/
theorem IsAliNiesenProperColoring.toSubsetUnionProperColoring {κ : Type*} {n t : ℕ}
    {Ĉ : Finset (Finset ℕ)} (hĈ : Ĉ ⊆ nSubsets n (t + 1)) {φ : Finset ℕ → κ}
    (hφ : IsAliNiesenProperColoring n t φ) :
    IsSubsetUnionProperColoring Ĉ φ :=
  ⟨fun _ _ h₁ h₂ ↦ hφ.1 (hĈ h₁) (hĈ h₂),
    fun _ _ _ h₁ h₂ h₃ ↦ hφ.2 (hĈ h₁) (hĈ h₂) (hĈ h₃)⟩

/-- **Section V.B (lines 538--548)**: If `1 ≤ t`, `ℬ ⊆ binom([n], t)`, `Ĉ ⊆ binom([n], t + 1)`,
and `φ` satisfies the two `Ĉ`-restricted rainbow conditions of lines 540--543
(`IsSubsetUnionProperColoring Ĉ φ`), then `subsetUnionRainbowScheme n ℬ Ĉ φ` satisfies
`IsRainbowColoring`. -/
theorem isRainbowColoring_subsetUnionRainbowScheme {κ : Type*} {n t : ℕ} (ht : 1 ≤ t)
    {ℬ Ĉ : Finset (Finset ℕ)} (hℬ : ℬ ⊆ nSubsets n t) (hĈ : Ĉ ⊆ nSubsets n (t + 1))
    {φ : Finset ℕ → κ} (hφ : IsSubsetUnionProperColoring Ĉ φ) :
    (subsetUnionRainbowScheme n ℬ Ĉ φ).IsRainbowColoring := by
  rintro ⟨a₁, B₁⟩ ⟨a₂, B₂⟩ hC₁ hC₂ hcol hne hC₃
  change insert a₁.1 B₁.1 ∈ Ĉ at hC₁
  change insert a₂.1 B₂.1 ∈ Ĉ at hC₂
  change φ (insert a₁.1 B₁.1) = φ (insert a₂.1 B₂.1) at hcol
  change insert a₁.1 B₂.1 ∈ Ĉ at hC₃
  have hB₁_card : B₁.1.card = t := (mem_nSubsets_iff.mp (hℬ B₁.2)).2
  have hB₂_card : B₂.1.card = t := (mem_nSubsets_iff.mp (hℬ B₂.2)).2
  have hC₁_card : (insert a₁.1 B₁.1).card = t + 1 := (mem_nSubsets_iff.mp (hĈ hC₁)).2
  have hC₂_card : (insert a₂.1 B₂.1).card = t + 1 := (mem_nSubsets_iff.mp (hĈ hC₂)).2
  have hC₃_card : (insert a₁.1 B₂.1).card = t + 1 := (mem_nSubsets_iff.mp (hĈ hC₃)).2
  have ha₁_notMem_B₁ : a₁.1 ∉ B₁.1 := fun hmem ↦ by
    rw [insert_eq_of_mem hmem] at hC₁_card; omega
  have ha₂_notMem_B₂ : a₂.1 ∉ B₂.1 := fun hmem ↦ by
    rw [insert_eq_of_mem hmem] at hC₂_card; omega
  have ha₁_notMem_B₂ : a₁.1 ∉ B₂.1 := fun hmem ↦ by
    rw [insert_eq_of_mem hmem] at hC₃_card; omega
  have hC₁_ne_C₂ : insert a₁.1 B₁.1 ≠ insert a₂.1 B₂.1 := by
    intro hEq
    by_cases ha : a₁.1 = a₂.1
    · have hB : B₁.1 = B₂.1 := by
        calc B₁.1 = (insert a₁.1 B₁.1).erase a₁.1 := (erase_insert ha₁_notMem_B₁).symm
          _ = (insert a₂.1 B₂.1).erase a₂.1 := by rw [hEq, ha]
          _ = B₂.1 := erase_insert ha₂_notMem_B₂
      exact hne (Prod.ext (Subtype.ext ha) (Subtype.ext hB))
    · have ha₁_in_B₂ : a₁.1 ∈ B₂.1 := by
        have : a₁.1 ∈ insert a₂.1 B₂.1 := hEq ▸ mem_insert_self a₁.1 B₁.1
        rcases mem_insert.mp this with h | h
        · exact False.elim (ha h)
        · exact h
      exact ha₁_notMem_B₂ ha₁_in_B₂
  have hdisj : (insert a₁.1 B₁.1) ∩ (insert a₂.1 B₂.1) = ∅ := by
    by_contra hne_empty
    exact hφ.1 hC₁ hC₂ hC₁_ne_C₂ (nonempty_iff_ne_empty.mpr hne_empty) hcol
  have ha₁_notMem_C₂ : a₁.1 ∉ insert a₂.1 B₂.1 := by
    intro hmem
    have : a₁.1 ∈ (insert a₁.1 B₁.1) ∩ (insert a₂.1 B₂.1) :=
      mem_inter.mpr ⟨mem_insert_self a₁.1 B₁.1, hmem⟩
    rw [hdisj] at this
    exact notMem_empty a₁.1 this
  have hC₃_ne_C₂ : insert a₁.1 B₂.1 ≠ insert a₂.1 B₂.1 := fun h32 ↦
    ha₁_notMem_C₂ (h32 ▸ mem_insert_self a₁.1 B₂.1)
  have hC₃_ne_C₁ : insert a₁.1 B₂.1 ≠ insert a₁.1 B₁.1 := by
    intro h31
    have hB₂_nonempty : B₂.1.Nonempty := by rw [← card_pos, hB₂_card]; omega
    rcases hB₂_nonempty with ⟨x, hx⟩
    have hx_in_C₁ : x ∈ insert a₁.1 B₁.1 := h31 ▸ mem_insert_of_mem hx
    have hx_in_C₂ : x ∈ insert a₂.1 B₂.1 := mem_insert_of_mem hx
    have : x ∈ (insert a₁.1 B₁.1) ∩ (insert a₂.1 B₂.1) := mem_inter.mpr ⟨hx_in_C₁, hx_in_C₂⟩
    rw [hdisj] at this
    exact notMem_empty x this
  have hC₃_sub : insert a₁.1 B₂.1 ⊆ (insert a₁.1 B₁.1) ∪ (insert a₂.1 B₂.1) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxB₂
    · exact mem_union_left _ (mem_insert_self a₁.1 B₁.1)
    · exact mem_union_right _ (mem_insert_of_mem hxB₂)
  exact (hφ.2 hC₃ hC₁ hC₂ hC₃_ne_C₁ hC₁_ne_C₂ hC₃_ne_C₂ hC₃_sub).2.1 hcol

/-- Packet-level MDS recovery for **Section V.B (Theorem V.3, lines 568--581)**:
for `1 ≤ t`, `ℬ ⊆ binom([n], t)`, `Ĉ ⊆ binom([n], t + 1)`, any coloring `φ` satisfying
`IsSubsetUnionProperColoring Ĉ φ`, and any `m × |κ|` MDS delivery matrix `P` of height
`m ≥ (localColors a).card`, every user `a`'s local cache and the MDS broadcast uniquely determine
every packet `W (d a) B` of user `a`'s demanded file `d a`. -/
theorem eq_demanded_packet_subsetUnionRainbowScheme {κ ρ ι F : Type*} [Fintype κ] [DecidableEq κ]
    [CommRing F] {n t m : ℕ} (ht : 1 ≤ t)
    {ℬ Ĉ : Finset (Finset ℕ)} (hℬ : ℬ ⊆ nSubsets n t) (hĈ : Ĉ ⊆ nSubsets n (t + 1))
    {φ : Finset ℕ → κ} (hφ : IsSubsetUnionProperColoring Ĉ φ)
    {P : Matrix ρ κ F} (hP : IsMDSDeliveryMatrix m P)
    (d : {a : ℕ // a ∈ Icc 1 n} → ι)
    {W₁ W₂ : ι → {B : Finset ℕ // B ∈ ℬ} → F} {a : {a : ℕ // a ∈ Icc 1 n}}
    (hloc : ((subsetUnionRainbowScheme n ℬ Ĉ φ).localColors a).card ≤ m)
    (hcache : ∀ (i : ι) (B : {B : Finset ℕ // B ∈ ℬ}),
      B ∈ (subsetUnionRainbowScheme n ℬ Ĉ φ).cachedPackets a → W₁ i B = W₂ i B)
    (hbroad : (subsetUnionRainbowScheme n ℬ Ĉ φ).mdsBroadcast P d W₁ =
      (subsetUnionRainbowScheme n ℬ Ĉ φ).mdsBroadcast P d W₂)
    (B : {B : Finset ℕ // B ∈ ℬ}) :
    W₁ (d a) B = W₂ (d a) B :=
  (subsetUnionRainbowScheme n ℬ Ĉ φ).eq_demanded_packet_of_mdsBroadcast_eq
    (isRainbowColoring_subsetUnionRainbowScheme ht hℬ hĈ hφ) hP d hloc hcache hbroad B

/-- Canonical `Fin`-indexed version of `subsetUnionRainbowScheme n ℬ Ĉ φ` with user set `Fin n`
(corresponding to `[n]` via `i ↦ i.1 + 1`) and subpacket set `Fin ℬ.card` (via `ℬ.equivFin`). -/
noncomputable def subsetUnionRainbowSchemeFin {κ : Type*} (n : ℕ) (ℬ Ĉ : Finset (Finset ℕ))
    (φ : Finset ℕ → κ) :
    GeneralizedRainbowScheme (Fin n) (Fin ℬ.card) (Finset ℕ) κ :=
  GeneralizedRainbowScheme.ofElementColoring
    (fun i j ↦ insert (i.1 + 1) (ℬ.equivFin.symm j).1) Ĉ φ

/-- The centralized coded caching scheme (`K = n`, `N` files, `F = ℬ.card` subpackets, `S = m`
MDS broadcast transmissions) associated to the Section V.B subset-union construction
(`main.tex:538-581`). -/
noncomputable def subsetUnionCentralizedCachingScheme {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [CommRing R] (n : ℕ) {m : ℕ} (N : ℕ) (ℬ Ĉ : Finset (Finset ℕ)) (φ : Finset ℕ → κ)
    (P : Matrix (Fin m) κ R) :
    CentralizedCachingScheme n N ℬ.card m R :=
  (subsetUnionRainbowSchemeFin n ℬ Ĉ φ).toCentralizedCachingScheme N P

private lemma isRainbowColoring_subsetUnionRainbowSchemeFin {κ : Type*} {n t : ℕ} (ht : 1 ≤ t)
    {ℬ Ĉ : Finset (Finset ℕ)} (hℬ : ℬ ⊆ nSubsets n t) (hĈ : Ĉ ⊆ nSubsets n (t + 1))
    {φ : Finset ℕ → κ} (hφ : IsSubsetUnionProperColoring Ĉ φ) :
    (subsetUnionRainbowSchemeFin n ℬ Ĉ φ).IsRainbowColoring := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h₁ h₂ hcol hne
  let a₁ : {a : ℕ // a ∈ Icc 1 n} := ⟨i₁.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let a₂ : {a : ℕ // a ∈ Icc 1 n} := ⟨i₂.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hne' : (a₁, ℬ.equivFin.symm j₁) ≠ (a₂, ℬ.equivFin.symm j₂) := by
    intro hEq
    have hi : i₁ = i₂ := Fin.ext (by
      have := congrArg (fun p ↦ p.1.1) hEq
      dsimp [a₁, a₂] at this; omega)
    have hj : j₁ = j₂ := ℬ.equivFin.symm.injective (congrArg Prod.snd hEq)
    exact hne (Prod.ext hi hj)
  exact isRainbowColoring_subsetUnionRainbowScheme ht hℬ hĈ hφ
    (p₁ := (a₁, ℬ.equivFin.symm j₁)) (p₂ := (a₂, ℬ.equivFin.symm j₂)) h₁ h₂ hcol hne'

private lemma card_cachedPackets_subsetUnionRainbowSchemeFin {κ : Type*} (n : ℕ)
    (ℬ Ĉ : Finset (Finset ℕ)) (φ : Finset ℕ → κ) (u : Fin n) :
    ((subsetUnionRainbowSchemeFin n ℬ Ĉ φ).cachedPackets u).card =
      ((subsetUnionRainbowScheme n ℬ Ĉ φ).cachedPackets
        ⟨u.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩).card := by
  refine card_bij (fun j _ ↦ ℬ.equivFin.symm j) ?_ ?_ ?_
  · intro j hj
    rw [GeneralizedRainbowScheme.mem_cachedPackets_iff] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ hEq; exact ℬ.equivFin.symm.injective hEq
  · intro B hB
    refine ⟨ℬ.equivFin B, ?_, by simp⟩
    rw [GeneralizedRainbowScheme.mem_cachedPackets_iff] at hB ⊢
    change insert (u.1 + 1) B.1 ∉ Ĉ at hB
    change insert (u.1 + 1) (ℬ.equivFin.symm (ℬ.equivFin B)).1 ∉ Ĉ
    simpa using hB

private lemma localColors_subsetUnionRainbowSchemeFin {κ : Type*} [DecidableEq κ] (n : ℕ)
    (ℬ Ĉ : Finset (Finset ℕ)) (φ : Finset ℕ → κ) (u : Fin n) :
    (subsetUnionRainbowSchemeFin n ℬ Ĉ φ).localColors u =
      (subsetUnionRainbowScheme n ℬ Ĉ φ).localColors
        ⟨u.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩ := by
  ext c
  simp only [GeneralizedRainbowScheme.mem_localColors_iff]
  constructor
  · rintro ⟨⟨i', j'⟩, hunc, hrel, hcol⟩
    refine ⟨(⟨i'.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ℬ.equivFin.symm j'), hunc, ?_, hcol⟩
    rcases hrel with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr hmem
  · rintro ⟨⟨a', B'⟩, hunc, hrel, hcol⟩
    have ha' := mem_Icc.mp a'.2
    have hsub : a'.1 - 1 + 1 = a'.1 := by omega
    refine ⟨(⟨a'.1 - 1, by omega⟩, ℬ.equivFin B'), ?_, ?_, ?_⟩
    · change insert a'.1 B'.1 ∈ Ĉ at hunc
      change insert (a'.1 - 1 + 1) (ℬ.equivFin.symm (ℬ.equivFin B')).1 ∈ Ĉ
      simpa [hsub] using hunc
    · rcases hrel with heq | hmem
      · left
        have hval : a'.1 = u.1 + 1 := congrArg Subtype.val heq
        exact Fin.ext (by dsimp; omega)
      · right
        change insert (u.1 + 1) B'.1 ∈ Ĉ at hmem
        change insert (u.1 + 1) (ℬ.equivFin.symm (ℬ.equivFin B')).1 ∈ Ĉ
        simpa using hmem
    · change φ (insert a'.1 B'.1) = c at hcol
      change φ (insert (a'.1 - 1 + 1) (ℬ.equivFin.symm (ℬ.equivFin B')).1) = c
      simpa [hsub] using hcol

/-- **Theorem V.3 (Section V.B, lines 568--581)**:
For `1 ≤ t`, `ℬ ⊆ binom([n], t)`, `Ĉ ⊆ binom([n], t + 1)`, any `Ĉ`-restricted proper coloring
`φ : Finset ℕ → κ` (`IsSubsetUnionProperColoring Ĉ φ`), any `m × |κ|` MDS delivery matrix
`P : Matrix (Fin m) κ R` with `m ≥ (localColors a).card` for every `a ∈ [n]`, and any cache-size
parameter `M` satisfying `|(cachedPackets a)| * N ≤ M * |ℬ|` for every `a ∈ [n]`, the subset-union
rainbow scheme with MDS delivery (`subsetUnionCentralizedCachingScheme n N ℬ Ĉ φ P`) is an
`(R = m / |ℬ|, K = n, F = |ℬ|, M, N)` centralized coded caching scheme (`IsCachingScheme`). -/
theorem isCachingScheme_subsetUnionRainbowScheme {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [CommRing R] {n t m : ℕ} (N : ℕ) (M : ℝ) (ht : 1 ≤ t)
    {ℬ Ĉ : Finset (Finset ℕ)} (hℬ : ℬ ⊆ nSubsets n t) (hĈ : Ĉ ⊆ nSubsets n (t + 1))
    {φ : Finset ℕ → κ} (hφ : IsSubsetUnionProperColoring Ĉ φ)
    {P : Matrix (Fin m) κ R} (hP : IsMDSDeliveryMatrix m P)
    (hloc : ∀ a : {a : ℕ // a ∈ Icc 1 n},
      ((subsetUnionRainbowScheme n ℬ Ĉ φ).localColors a).card ≤ m)
    (hM : ∀ a : {a : ℕ // a ∈ Icc 1 n},
      (((subsetUnionRainbowScheme n ℬ Ĉ φ).cachedPackets a).card : ℝ) * (N : ℝ) ≤
        M * (ℬ.card : ℝ)) :
    (subsetUnionCentralizedCachingScheme n N ℬ Ĉ φ P).IsCachingScheme
      ((m : ℝ) / (ℬ.card : ℝ)) M := by
  set G := subsetUnionRainbowSchemeFin n ℬ Ĉ φ
  have hG : G.IsRainbowColoring := isRainbowColoring_subsetUnionRainbowSchemeFin ht hℬ hĈ hφ
  refine ⟨?_, ?_, le_rfl⟩
  · intro u
    have hprod_eq : (subsetUnionCentralizedCachingScheme n N ℬ Ĉ φ P).userCachedPackets u =
        G.cachedPackets u ×ˢ (Finset.univ : Finset (Fin N)) := by
      ext ⟨p, i⟩
      rw [CentralizedCachingScheme.mem_userCachedPackets_iff, mem_product]
      change u ∈ Finset.univ.filter (fun u' ↦ p ∈ G.cachedPackets u') ↔
        p ∈ G.cachedPackets u ∧ i ∈ Finset.univ
      simp
    rw [hprod_eq, card_product, card_univ, Fintype.card_fin, Nat.cast_mul,
      card_cachedPackets_subsetUnionRainbowSchemeFin]
    exact hM ⟨u.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · intro d W u p
    classical
    have hex : ∃ W' : Fin N → Fin ℬ.card → R,
        (∀ (p' : Fin ℬ.card) (i' : Fin N)
          (hu : u ∈ Finset.univ.filter (fun u ↦ p' ∈ G.cachedPackets u)),
          W' i' p' = W i' p') ∧
        G.mdsBroadcast P d W' = G.mdsBroadcast P d W := ⟨W, fun _ _ _ ↦ rfl, rfl⟩
    change (if h : ∃ W' : Fin N → Fin ℬ.card → R,
        (∀ (p' : Fin ℬ.card) (i' : Fin N)
          (hu : u ∈ Finset.univ.filter (fun u ↦ p' ∈ G.cachedPackets u)),
          W' i' p' = W i' p') ∧
        G.mdsBroadcast P d W' = G.mdsBroadcast P d W
      then (Classical.choose h) (d u) p else 0) = W (d u) p
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hspec := Classical.choose_spec hex
    have hloc_u : (G.localColors u).card ≤ m := by
      rw [localColors_subsetUnionRainbowSchemeFin]
      exact hloc ⟨u.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    exact G.eq_demanded_packet_of_mdsBroadcast_eq hG hP d hloc_u
      (fun i' p' hp' ↦ hspec.1 p' i' (mem_filter.mpr ⟨mem_univ u, hp'⟩)) hspec.2 p

/-- Sharpness of `1 ≤ t` in **Section V.B (`main.tex:538--548`)** and **Theorem V.3
(`main.tex:568--581`)**: when `t = 0` and `2 ≤ n`, with `ℬ = {∅}` and `Ĉ = binom([n], 1)`, the
constant coloring `fun _ ↦ (0 : Fin 1)` satisfies `IsSubsetUnionProperColoring Ĉ`, yet
`subsetUnionRainbowScheme n ℬ Ĉ` fails `IsRainbowColoring`. -/
theorem isSubsetUnionProperColoring_const_zero_not_isRainbowColoring {n : ℕ} (hn : 2 ≤ n) :
    let ℬ : Finset (Finset ℕ) := {∅}
    let Ĉ : Finset (Finset ℕ) := nSubsets n 1
    ℬ ⊆ nSubsets n 0 ∧ Ĉ ⊆ nSubsets n 1 ∧
      IsSubsetUnionProperColoring Ĉ (fun _ ↦ (0 : Fin 1)) ∧
      ¬ (subsetUnionRainbowScheme n ℬ Ĉ (fun _ ↦ (0 : Fin 1))).IsRainbowColoring := by
  intro ℬ Ĉ
  have hℬ : ℬ ⊆ nSubsets n 0 := by
    intro S hS
    rw [mem_singleton] at hS
    subst hS
    simp [nSubsets_def]
  have hĈ : Ĉ ⊆ nSubsets n 1 := Subset.rfl
  refine ⟨hℬ, hĈ, ⟨?_, ?_⟩, ?_⟩
  · intro C₁ C₂ hC₁ hC₂ hne ⟨x, hx⟩
    rw [mem_nSubsets_iff] at hC₁ hC₂
    rw [mem_inter] at hx
    rw [card_eq_one] at hC₁ hC₂
    rcases hC₁.2 with ⟨a, rfl⟩
    rcases hC₂.2 with ⟨b, rfl⟩
    simp only [mem_singleton] at hx
    exact False.elim (hne (by rw [← hx.1, ← hx.2]))
  · intro C₁ C₂ C₃ hC₁ hC₂ hC₃ h12 _ h13 hsub
    rw [mem_nSubsets_iff] at hC₁ hC₂ hC₃
    rw [card_eq_one] at hC₁ hC₂ hC₃
    rcases hC₁.2 with ⟨a, rfl⟩
    rcases hC₂.2 with ⟨b, rfl⟩
    rcases hC₃.2 with ⟨c, rfl⟩
    have ha : a ∈ ({b} : Finset ℕ) ∪ {c} := hsub (mem_singleton_self a)
    simp only [mem_union, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact False.elim (h12 rfl)
    · exact False.elim (h13 rfl)
  · intro hrain
    let a₁ : {a : ℕ // a ∈ Icc 1 n} := ⟨1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let a₂ : {a : ℕ // a ∈ Icc 1 n} := ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let B : {B : Finset ℕ // B ∈ ℬ} := ⟨∅, mem_singleton_self _⟩
    have h₁ : (subsetUnionRainbowScheme n ℬ Ĉ (fun _ ↦ (0 : Fin 1))).op a₁ B ∈
        (subsetUnionRainbowScheme n ℬ Ĉ (fun _ ↦ (0 : Fin 1))).coloredSet := by
      change ({1} : Finset ℕ) ∈ nSubsets n 1
      rw [mem_nSubsets_iff]
      exact ⟨singleton_subset_iff.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), card_singleton 1⟩
    have h₂ : (subsetUnionRainbowScheme n ℬ Ĉ (fun _ ↦ (0 : Fin 1))).op a₂ B ∈
        (subsetUnionRainbowScheme n ℬ Ĉ (fun _ ↦ (0 : Fin 1))).coloredSet := by
      change ({2} : Finset ℕ) ∈ nSubsets n 1
      rw [mem_nSubsets_iff]
      exact ⟨singleton_subset_iff.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), card_singleton 2⟩
    have hne : (a₁, B) ≠ (a₂, B) := by
      intro hEq
      have : a₁.1 = a₂.1 := congrArg (fun p ↦ p.1.1) hEq
      dsimp [a₁, a₂] at this
      omega
    exact hrain (p₁ := (a₁, B)) (p₂ := (a₂, B)) h₁ h₂ rfl hne h₁

/-- Non-degenerate joint-hypothesis witness for **Theorem V.3** (`n = 5`, `t = 2`,
`ℬ = {{1, 2}, {1, 3}}` with `F = 2`, `Ĉ = {{1, 2, 3}, {1, 2, 4}, {1, 3, 4}}`, `κ = Fin 3`, `m = 3`,
`P = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))`): witnesses `isCachingScheme_subsetUnionRainbowScheme`
with `K = 5`, `F = 2`, rate `R = 3 / 2`, and `M = N`, while simultaneously demonstrating that
`IsSubsetUnionProperColoring Ĉ φ` is strictly weaker than `IsAliNiesenProperColoring 5 2 φ`. -/
theorem exists_subsetUnionRainbowScheme_witness (N : ℕ) :
    let ℬ : Finset (Finset ℕ) := {{1, 2}, {1, 3}}
    let Ĉ : Finset (Finset ℕ) := {{1, 2, 3}, {1, 2, 4}, {1, 3, 4}}
    let φ : Finset ℕ → Fin 3 := fun S ↦ if 4 ∉ S then 0 else if 2 ∈ S then 1 else 2
    let P : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1
    IsSubsetUnionProperColoring Ĉ φ ∧
      ¬ IsAliNiesenProperColoring 5 2 φ ∧
      (subsetUnionCentralizedCachingScheme 5 N ℬ Ĉ φ P).IsCachingScheme
        ((3 : ℝ) / (ℬ.card : ℝ)) (N : ℝ) := by
  intro ℬ Ĉ φ P
  have hℬ : ℬ ⊆ nSubsets 5 2 := by decide
  have hĈ : Ĉ ⊆ nSubsets 5 3 := by decide
  have hφ : IsSubsetUnionProperColoring Ĉ φ := by
    constructor
    · intro C₁ C₂ h₁ h₂ hne _
      fin_cases h₁ <;> fin_cases h₂ <;> simp [φ] at hne ⊢
    · intro C₁ C₂ C₃ h₁ h₂ h₃ h12 h23 h13 _
      fin_cases h₁ <;> fin_cases h₂ <;> fin_cases h₃ <;> simp [φ] at h12 h23 h13 ⊢
  have hnot_an : ¬ IsAliNiesenProperColoring 5 2 φ := by
    intro han
    have h1 : ({1, 2, 3} : Finset ℕ) ∈ nSubsets 5 3 := by decide
    have h2 : ({1, 2, 5} : Finset ℕ) ∈ nSubsets 5 3 := by decide
    have hne : ({1, 2, 3} : Finset ℕ) ≠ {1, 2, 5} := by decide
    have hinter : (({1, 2, 3} : Finset ℕ) ∩ {1, 2, 5}).Nonempty := ⟨1, by decide⟩
    have hcol : φ {1, 2, 3} = φ {1, 2, 5} := by decide
    exact han.1 h1 h2 hne hinter hcol
  have hP : IsMDSDeliveryMatrix 3 P := by
    intro S _
    rw [LinearIndepOn, Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg i.1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      P, Matrix.one_apply] at hi
    rw [Fintype.sum_eq_single i] at hi
    · simpa using hi
    · intro j hji
      have hne : i.1 ≠ j.1 := fun h ↦ hji (Subtype.ext h.symm)
      simp [hne]
  have hloc : ∀ a : {a : ℕ // a ∈ Icc 1 5},
      ((subsetUnionRainbowScheme 5 ℬ Ĉ φ).localColors a).card ≤ 3 := fun a ↦
    le_trans (card_le_univ _) (by simp)
  exact ⟨hφ, hnot_an, isCachingScheme_subsetUnionRainbowScheme N (N : ℝ) (by omega) hℬ hĈ hφ hP hloc
    (fun a ↦ by
      have hle : ((subsetUnionRainbowScheme 5 ℬ Ĉ φ).cachedPackets a).card ≤ ℬ.card :=
        card_le_card (filter_subset _ _)
      have hle_r : (((subsetUnionRainbowScheme 5 ℬ Ĉ φ).cachedPackets a).card : ℝ) ≤
          (ℬ.card : ℝ) := by exact_mod_cast hle
      nlinarith [Nat.cast_nonneg (α := ℝ) N])⟩

end Papers.arxiv_2209_04647
