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

public import PaperLib.Combinatorics.SetFamily.ArithmeticProgression
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminaries: Coded Caching, MapReduce Distributed Computing, and Rainbow $k$-APs

This module formalizes Section II and Definition V.1 of Min Xu, Zixiang Xu,
Gennian Ge, and Min-Qian Liu, *"A generic framework for coded caching and distributed computation
schemes"* (`arXiv:2209.04647v1`), under standard Lean axioms:

1. **Centralized coded caching model** (Section II.A and Definition V.1):
   library of $N$ files partitioned into $F$ packets over an alphabet $\alpha$, uncoded user cache
   placement, broadcast transmission of $S$ packets ($R = S / F$), user decodability for all demand
   vectors $\mathbf{d} \in [N]^K$, the Maddah-Ali--Niesen cut-set lower bound expression, and the
   Maddah-Ali--Niesen rate formula $R = K(1 - M/N) / (1 + KM/N)$.
2. **MapReduce distributed computing model** (Section II.B):
   decomposition of $Q$ target functions $\phi_j(W_1, \dots, W_N) = f_j(g_{j1}(W_1), \dots,
   g_{jN}(W_N))$ into map and reduce functions with $T$-bit intermediate values $v_{jn}$, map
   storage subsets $\mathcal{M}_k \subseteq [N]$, computation load
   $r = (\sum_{k \in [K]} |\mathcal{M}_k|) / N$, shuffle communication load
   $L = (\sum_{k \in [K]} |X_k|) / (QNT)$, and the Li et al. optimal tradeoff
   $L^* = \frac{1}{r}(1 - \frac{r}{K})$.
3. **Only rainbow $k$-APs sets and $(\alpha, \beta)$-only rainbow $3$-APs sets** (Section II.C):
   Definition II.1 (`IsOnlyRainbowAP`) built on `Finset.arithProgs`, $3$-AP midpoint rainbowness,
   the sharp parity-fiber cardinality bound $(2B + 1)|A| \le 2B(n + 1)$ for any $B$-colored only
   rainbow $3$-APs set $A \subseteq [n]$ and its corollary $n / 2 \le B$ on $A = [n]$, the
   Pach--Tomon exponents $\alpha(C)$ and $\beta(C)$, the $(\alpha, \beta)$-only rainbow $3$-APs set
   predicate (`IsAlphaBetaOnlyRainbowThreeAPSet`), and the exact power identities for
   `(C^d)^(pachTomonAlpha C)` and `(C^d)^(pachTomonBeta C)` (with the full proof of Theorem II.1
   in `Papers.arxiv_2209_04647.PachTomon`).

## Main declarations

- `Papers.«arxiv-2209.04647».CentralizedCachingScheme`,
  `Papers.«arxiv-2209.04647».CentralizedCachingScheme.rate`,
  `Papers.«arxiv-2209.04647».CentralizedCachingScheme.userCachedPackets`,
  `Papers.«arxiv-2209.04647».CentralizedCachingScheme.IsCachingScheme`
- `Papers.«arxiv-2209.04647».cutSetBoundTerm`, `Papers.«arxiv-2209.04647».cutSetLowerBound`,
  `Papers.«arxiv-2209.04647».manRate`, `Papers.«arxiv-2209.04647».manRate_eq_div_of_mul_div`
- `Papers.«arxiv-2209.04647».MapReduceDecomposition`,
  `Papers.«arxiv-2209.04647».MapReduceDecomposition.intermediateValue`,
  `Papers.«arxiv-2209.04647».MapReduceDecomposition.evalFunction`,
  `Papers.«arxiv-2209.04647».computationLoad`, `Papers.«arxiv-2209.04647».communicationLoad`,
  `Papers.«arxiv-2209.04647».optimalCommunicationLoad`
- `Papers.«arxiv-2209.04647».IsOnlyRainbowAP`,
  `Papers.«arxiv-2209.04647».IsOnlyRainbowAP.ne_of_midpoint_mem`,
  `Papers.«arxiv-2209.04647».IsOnlyRainbowAP.mul_card_le_two_mul_colors_mul_succ`,
  `Papers.«arxiv-2209.04647».IsOnlyRainbowAP.half_le_colors_of_icc`
- `Papers.«arxiv-2209.04647».pachTomonAlpha`, `Papers.«arxiv-2209.04647».pachTomonBeta`,
  `Papers.«arxiv-2209.04647».IsAlphaBetaOnlyRainbowThreeAPSet`,
  `Papers.«arxiv-2209.04647».rpow_pachTomonAlpha_eq`,
  `Papers.«arxiv-2209.04647».rpow_pachTomonBeta_eq`

## Source correspondence

- `main.tex` (`arXiv:2209.04647v1`):
  - Section II.A (lines 90--113) & Section V.A Definition V.1 (lines 415--422):
    `CentralizedCachingScheme`, `cutSetBoundTerm`, `cutSetLowerBound`, `manRate`.
  - Section II.B (lines 121--148): `MapReduceDecomposition`, `computationLoad`,
    `communicationLoad`, `optimalCommunicationLoad`.
  - Section II.C Definition II.1 (lines 152--155): `IsOnlyRainbowAP`,
    `IsOnlyRainbowAP.mul_card_le_two_mul_colors_mul_succ`,
    `IsOnlyRainbowAP.half_le_colors_of_icc`.
  - Section II.C Theorem II.1 (lines 156--160) & Section V.A Definition V.2
    (line 427): `pachTomonAlpha`, `pachTomonBeta`, `IsAlphaBetaOnlyRainbowThreeAPSet`,
    `rpow_pachTomonAlpha_eq`, `rpow_pachTomonBeta_eq` (full theorem proved in
    `Papers.arxiv_2209_04647.PachTomon`).
-/

public section

namespace Papers.arxiv_2209_04647

open Finset

/-! ### 1. Centralized Coded Caching Model (Section II.A and Definition V.1) -/

/-- A centralized coded caching scheme with uncoded placement over a packet alphabet `α` with `K`
users, `N` files, `F` packets per file, and `S` broadcast packet transmissions:
- `packetUsers p i` is the set of users `W_{p, i} ⊆ Fin K` who cache the `p`-th packet of file `i`
  during the placement phase;
- `broadcast d W` is the vector of `S` transmitted packets sent over the shared link for demand
  vector `d : Fin K → Fin N` and file library `W : Fin N → Fin F → α`;
- `decode u d cached X p` reconstructs the `p`-th packet of user `u`'s demanded file from user
  `u`'s cached packets `cached` and the broadcast message `X : Fin S → α`. -/
structure CentralizedCachingScheme (K N F S : ℕ) (α : Type*) where
  /-- Set of users caching the `p`-th packet of file `i`. -/
  packetUsers : Fin F → Fin N → Finset (Fin K)
  /-- Broadcast transmission function sending `S` coded packets for demand `d` and library `W`. -/
  broadcast : (Fin K → Fin N) → (Fin N → Fin F → α) → Fin S → α
  /-- User decoding function recovering each packet of the requested file from cached content and
  the broadcast vector. -/
  decode : (u : Fin K) → (Fin K → Fin N) →
    ((p : Fin F) → (i : Fin N) → u ∈ packetUsers p i → α) → (Fin S → α) → Fin F → α

namespace CentralizedCachingScheme

variable {K N F S : ℕ} {α : Type*}

/-- The set of `(packet, file)` pairs `(p, i) ∈ Fin F × Fin N` cached by user `u : Fin K`. -/
@[expose] def userCachedPackets (C : CentralizedCachingScheme K N F S α) (u : Fin K) :
    Finset (Fin F × Fin N) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun pi : Fin F × Fin N ↦ u ∈ C.packetUsers pi.1 pi.2)

lemma userCachedPackets_def (C : CentralizedCachingScheme K N F S α) (u : Fin K) :
    C.userCachedPackets u =
      (Finset.univ ×ˢ Finset.univ).filter
        (fun pi : Fin F × Fin N ↦ u ∈ C.packetUsers pi.1 pi.2) := rfl

@[simp, grind =]
lemma mem_userCachedPackets_iff (C : CentralizedCachingScheme K N F S α) (u : Fin K)
    (pi : Fin F × Fin N) :
    pi ∈ C.userCachedPackets u ↔ u ∈ C.packetUsers pi.1 pi.2 := by
  simp [C.userCachedPackets_def]

/-- The transmission rate `R = S / F` of a centralized coded caching scheme sending `S` coded
packets when each file consists of `F` packets. -/
@[expose] noncomputable def rate (_C : CentralizedCachingScheme K N F S α) : ℝ :=
  (S : ℝ) / (F : ℝ)

lemma rate_def (C : CentralizedCachingScheme K N F S α) :
    C.rate = (S : ℝ) / (F : ℝ) := rfl

/-- A `CentralizedCachingScheme` is an `(R, K, M, N, F)` centralized coded caching scheme if:
1. every user caches at most `M * F` file packets during the placement phase,
2. every user `u` decodes every packet `p` of their demanded file `W (d u)` for every demand
   vector `d` and library `W`, and
3. the transmission rate `S / F` is at most `R`. -/
@[expose] def IsCachingScheme (C : CentralizedCachingScheme K N F S α) (R M : ℝ) : Prop :=
  (∀ u : Fin K, ((C.userCachedPackets u).card : ℝ) ≤ M * (F : ℝ)) ∧
    (∀ (d : Fin K → Fin N) (W : Fin N → Fin F → α) (u : Fin K) (p : Fin F),
      C.decode u d (fun p' i' _ ↦ W i' p') (C.broadcast d W) p = W (d u) p) ∧
    C.rate ≤ R

lemma isCachingScheme_def (C : CentralizedCachingScheme K N F S α) (R M : ℝ) :
    C.IsCachingScheme R M =
      ((∀ u : Fin K, ((C.userCachedPackets u).card : ℝ) ≤ M * (F : ℝ)) ∧
        (∀ (d : Fin K → Fin N) (W : Fin N → Fin F → α) (u : Fin K) (p : Fin F),
          C.decode u d (fun p' i' _ ↦ W i' p') (C.broadcast d W) p = W (d u) p) ∧
        C.rate ≤ R) := rfl

@[simp, grind =]
lemma isCachingScheme_iff (C : CentralizedCachingScheme K N F S α) (R M : ℝ) :
    C.IsCachingScheme R M ↔
      (∀ u : Fin K, ((C.userCachedPackets u).card : ℝ) ≤ M * (F : ℝ)) ∧
        (∀ (d : Fin K → Fin N) (W : Fin N → Fin F → α) (u : Fin K) (p : Fin F),
          C.decode u d (fun p' i' _ ↦ W i' p') (C.broadcast d W) p = W (d u) p) ∧
        C.rate ≤ R := by
  rw [C.isCachingScheme_def]

end CentralizedCachingScheme

/-- Individual term `s - (s / ⌊N / s⌋) * M` in the Maddah-Ali--Niesen cut-set lower bound. -/
@[expose] noncomputable def cutSetBoundTerm (N : ℕ) (M : ℝ) (s : ℕ) : ℝ :=
  (s : ℝ) - ((s : ℝ) / ((N / s : ℕ) : ℝ)) * M

lemma cutSetBoundTerm_def (N : ℕ) (M : ℝ) (s : ℕ) :
    cutSetBoundTerm N M s = (s : ℝ) - ((s : ℝ) / ((N / s : ℕ) : ℝ)) * M := rfl

/-- The Maddah-Ali--Niesen cut-set lower bound expression
`max_{s ∈ {1, ..., min(N, K)}} (s - (s / ⌊N / s⌋) * M)` for `1 ≤ min N K`
(`0` when `min N K = 0`). -/
@[expose] noncomputable def cutSetLowerBound (K N : ℕ) (M : ℝ) : ℝ :=
  if h : (Icc 1 (min N K)).Nonempty then
    (Icc 1 (min N K)).sup' h (cutSetBoundTerm N M)
  else 0

lemma cutSetLowerBound_def (K N : ℕ) (M : ℝ) :
    cutSetLowerBound K N M =
      if h : (Icc 1 (min N K)).Nonempty then
        (Icc 1 (min N K)).sup' h (cutSetBoundTerm N M)
      else 0 := rfl

/-- Every term `cutSetBoundTerm N M s` for `s ∈ Icc 1 (min N K)` is bounded above by
`cutSetLowerBound K N M`. -/
theorem cutSetBoundTerm_le_cutSetLowerBound {K N s : ℕ} (M : ℝ)
    (hs : s ∈ Icc 1 (min N K)) :
    cutSetBoundTerm N M s ≤ cutSetLowerBound K N M := by
  rw [cutSetLowerBound_def]
  split_ifs with hne
  · exact le_sup' (cutSetBoundTerm N M) hs
  · exact False.elim (hne ⟨s, hs⟩)

/-- The Maddah-Ali--Niesen centralized coded caching transmission rate
`R = K * (1 - M / N) * (1 / (1 + K * M / N))`. -/
@[expose] noncomputable def manRate (K N : ℕ) (M : ℝ) : ℝ :=
  (K : ℝ) * (1 - M / (N : ℝ)) * (1 / (1 + (K : ℝ) * M / (N : ℝ)))

lemma manRate_def (K N : ℕ) (M : ℝ) :
    manRate K N M = (K : ℝ) * (1 - M / (N : ℝ)) * (1 / (1 + (K : ℝ) * M / (N : ℝ))) := rfl

/-- When `t = K * M / N`, the Maddah-Ali--Niesen rate simplifies to `(K - t) / (t + 1)`. -/
theorem manRate_eq_div_of_mul_div {K N : ℕ} {M t : ℝ}
    (ht : (K : ℝ) * M / (N : ℝ) = t) :
    manRate K N M = ((K : ℝ) - t) / (t + 1) := by
  rw [manRate_def, ht]
  have hKM : (K : ℝ) * (1 - M / (N : ℝ)) = (K : ℝ) - t := by
    rw [← ht]
    ring
  rw [hKM]
  ring

/-! ### 2. MapReduce Distributed Computing Model (Section II.B) -/

/-- A MapReduce function decomposition of `Q` functions `φ₁, ..., φ_Q` over `N` files `W₁, ..., W_N`
into map functions `g_{j, n} : 𝒲 → 𝒱` producing intermediate values `v_{j, n} = g_{j, n}(W_n)` and
reduce functions `f_j : (Fin N → 𝒱) → 𝒴` so that
`φ_j(W₁, ..., W_N) = f_j(g_{j, 1}(W₁), ..., g_{j, N}(W_N))`. -/
structure MapReduceDecomposition (Q N : ℕ) (𝒲 𝒱 𝒴 : Type*) where
  /-- Map function `g_{j, n}` applied to file `W_n` for function `j`. -/
  mapFn : Fin Q → Fin N → 𝒲 → 𝒱
  /-- Reduce function `f_j` combining all `N` intermediate values for function `j`. -/
  reduceFn : Fin Q → (Fin N → 𝒱) → 𝒴

namespace MapReduceDecomposition

variable {Q N : ℕ} {𝒲 𝒱 𝒴 : Type*}

/-- The intermediate value `v_{j, n} = g_{j, n}(W_n)` for function `j` and file `n`. -/
@[expose] def intermediateValue (D : MapReduceDecomposition Q N 𝒲 𝒱 𝒴) (W : Fin N → 𝒲)
    (j : Fin Q) (n : Fin N) : 𝒱 :=
  D.mapFn j n (W n)

lemma intermediateValue_def (D : MapReduceDecomposition Q N 𝒲 𝒱 𝒴) (W : Fin N → 𝒲)
    (j : Fin Q) (n : Fin N) :
    D.intermediateValue W j n = D.mapFn j n (W n) := rfl

/-- The `j`-th target function `φ_j(W₁, ..., W_N) = f_j(g_{j, 1}(W₁), ..., g_{j, N}(W_N))`. -/
@[expose] def evalFunction (D : MapReduceDecomposition Q N 𝒲 𝒱 𝒴) (j : Fin Q) (W : Fin N → 𝒲) : 𝒴 :=
  D.reduceFn j (fun n ↦ D.intermediateValue W j n)

lemma evalFunction_def (D : MapReduceDecomposition Q N 𝒲 𝒱 𝒴) (j : Fin Q) (W : Fin N → 𝒲) :
    D.evalFunction j W = D.reduceFn j (fun n ↦ D.intermediateValue W j n) := rfl

end MapReduceDecomposition

/-- The MapReduce computation load `r = (∑_{k ∈ 𝒜} |ℳ_k|) / |ℬ|`, measuring the average number of
work nodes storing each file. -/
@[expose] noncomputable def computationLoad {𝒜 ℬ : Type*} [Fintype 𝒜] [Fintype ℬ]
    (ℳ : 𝒜 → Finset ℬ) : ℝ :=
  (∑ k : 𝒜, ((ℳ k).card : ℝ)) / (Fintype.card ℬ : ℝ)

lemma computationLoad_def {𝒜 ℬ : Type*} [Fintype 𝒜] [Fintype ℬ] (ℳ : 𝒜 → Finset ℬ) :
    computationLoad ℳ = (∑ k : 𝒜, ((ℳ k).card : ℝ)) / (Fintype.card ℬ : ℝ) := rfl

/-- If every work node `k ∈ 𝒜` stores `c` files, the computation load equals
`(|𝒜| * c) / |ℬ|`. -/
theorem computationLoad_of_const_card {𝒜 ℬ : Type*} [Fintype 𝒜] [Fintype ℬ]
    (ℳ : 𝒜 → Finset ℬ) {c : ℕ} (hc : ∀ k : 𝒜, (ℳ k).card = c) :
    computationLoad ℳ = ((Fintype.card 𝒜 : ℝ) * (c : ℝ)) / (Fintype.card ℬ : ℝ) := by
  simp [computationLoad_def, hc]

/-- The MapReduce shuffle communication load `L = (∑_{k ∈ 𝒜} |X_k|) / (Q * N * T)`, where
`msgBits k` is the bit length `|X_k|` of the message broadcast by work node `k` and each
intermediate value has `T` bits. -/
@[expose] noncomputable def communicationLoad {𝒜 : Type*} [Fintype 𝒜]
    (Q N T : ℕ) (msgBits : 𝒜 → ℕ) : ℝ :=
  (∑ k : 𝒜, (msgBits k : ℝ)) / ((Q : ℝ) * (N : ℝ) * (T : ℝ))

lemma communicationLoad_def {𝒜 : Type*} [Fintype 𝒜] (Q N T : ℕ) (msgBits : 𝒜 → ℕ) :
    communicationLoad Q N T msgBits =
      (∑ k : 𝒜, (msgBits k : ℝ)) / ((Q : ℝ) * (N : ℝ) * (T : ℝ)) := rfl

/-- The Li et al. optimal MapReduce communication--computation tradeoff
`L*(K, r) = (1 / r) * (1 - r / K)`. -/
@[expose] noncomputable def optimalCommunicationLoad (K : ℕ) (r : ℝ) : ℝ :=
  (1 / r) * (1 - r / (K : ℝ))

lemma optimalCommunicationLoad_def (K : ℕ) (r : ℝ) :
    optimalCommunicationLoad K r = (1 / r) * (1 - r / (K : ℝ)) := rfl

/-- When `r = K` (`K ≠ 0`), every work node stores all files and the optimal communication load is
`L*(K, K) = 0`. -/
@[simp]
theorem optimalCommunicationLoad_self {K : ℕ} (hK : K ≠ 0) :
    optimalCommunicationLoad K (K : ℝ) = 0 := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  simp [optimalCommunicationLoad_def, div_self hKr]

/-- For `K = 4` work nodes and computation load `r = 2`, the optimal communication load is
`L*(4, 2) = 1 / 4`. -/
theorem optimalCommunicationLoad_four_two :
    optimalCommunicationLoad 4 2 = 1 / 4 := by
  rw [optimalCommunicationLoad_def]
  norm_num

/-! ### 3. Only Rainbow $k$-APs Sets and $(\alpha, \beta)$-Only Rainbow $3$-APs Sets
(Section II.C) -/

/-- A subset `A ⊆ Icc 1 n` equipped with a coloring `Φ : ℕ → κ` is an **only rainbow `k`-APs set**
(Definition II.1) if `A ⊆ Icc 1 n` and every `k`-term arithmetic progression `Q ∈ arithProgs n k`
contained in `A` is rainbow under `Φ` (all elements of `Q` receive distinct colors). -/
@[expose] def IsOnlyRainbowAP {κ : Type*} (n k : ℕ) (A : Finset ℕ) (Φ : ℕ → κ) : Prop :=
  A ⊆ Icc 1 n ∧ ∀ Q ∈ arithProgs n k, Q ⊆ A → Set.InjOn Φ (Q : Set ℕ)

lemma isOnlyRainbowAP_def {κ : Type*} (n k : ℕ) (A : Finset ℕ) (Φ : ℕ → κ) :
    IsOnlyRainbowAP n k A Φ =
      (A ⊆ Icc 1 n ∧ ∀ Q ∈ arithProgs n k, Q ⊆ A → Set.InjOn Φ (Q : Set ℕ)) := rfl

@[simp, grind =]
lemma isOnlyRainbowAP_iff {κ : Type*} {n k : ℕ} {A : Finset ℕ} {Φ : ℕ → κ} :
    IsOnlyRainbowAP n k A Φ ↔
      A ⊆ Icc 1 n ∧ ∀ Q ∈ arithProgs n k, Q ⊆ A → Set.InjOn Φ (Q : Set ℕ) := Iff.rfl

/-- Any subset `A ⊆ Icc 1 n` colored by a function `Φ` injective on `A` is an only rainbow `k`-APs
set for every `k`. -/
theorem isOnlyRainbowAP_of_injOn {κ : Type*} {n k : ℕ} {A : Finset ℕ} {Φ : ℕ → κ}
    (hA : A ⊆ Icc 1 n) (hinj : Set.InjOn Φ (A : Set ℕ)) :
    IsOnlyRainbowAP n k A Φ :=
  ⟨hA, fun _ _ hQA ↦ hinj.mono (Finset.coe_subset.mpr hQA)⟩

/-- Monotonicity of `IsOnlyRainbowAP` under taking subsets `A' ⊆ A`. -/
theorem IsOnlyRainbowAP.subset {κ : Type*} {n k : ℕ} {A A' : Finset ℕ} {Φ : ℕ → κ}
    (h : IsOnlyRainbowAP n k A Φ) (hsub : A' ⊆ A) :
    IsOnlyRainbowAP n k A' Φ :=
  ⟨hsub.trans h.1, fun Q hQ hQA' ↦ h.2 Q hQ (hQA'.trans hsub)⟩

/-- In an only rainbow `3`-APs set `(A, Φ)`, if `a, a + d, a + 2 * d ∈ A` with `0 < d`, then
`a`, `a + d`, and `a + 2 * d` receive pairwise distinct colors under `Φ`. -/
theorem IsOnlyRainbowAP.three_terms_ne {κ : Type*} {n : ℕ} {A : Finset ℕ} {Φ : ℕ → κ}
    (h : IsOnlyRainbowAP n 3 A Φ) {a d : ℕ} (hd : 0 < d)
    (ha0 : a ∈ A) (ha1 : a + d ∈ A) (ha2 : a + 2 * d ∈ A) :
    Φ a ≠ Φ (a + d) ∧ Φ (a + d) ≠ Φ (a + 2 * d) ∧ Φ a ≠ Φ (a + 2 * d) := by
  have ha0_icc := mem_Icc.mp (h.1 ha0)
  have ha2_icc := mem_Icc.mp (h.1 ha2)
  have hQ_mem : arithProg a d 3 ∈ arithProgs n 3 := by
    rw [mem_arithProgs]
    exact ⟨by omega, a, d, ha0_icc.1, hd, by simpa using ha2_icc.2, rfl⟩
  have hQ_sub : arithProg a d 3 ⊆ A := by
    intro x hx
    rcases mem_arithProg.mp hx with ⟨t, ht, rfl⟩
    have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht3 with rfl | rfl | rfl
    · simpa using ha0
    · simpa using ha1
    · simpa using ha2
  have hinj := h.2 (arithProg a d 3) hQ_mem hQ_sub
  have hm0 : a ∈ (arithProg a d 3 : Set ℕ) :=
    mem_coe.mpr (mem_arithProg.mpr ⟨0, by omega, by simp⟩)
  have hm1 : a + d ∈ (arithProg a d 3 : Set ℕ) :=
    mem_coe.mpr (mem_arithProg.mpr ⟨1, by omega, by simp⟩)
  have hm2 : a + 2 * d ∈ (arithProg a d 3 : Set ℕ) :=
    mem_coe.mpr (mem_arithProg.mpr ⟨2, by omega, by simp⟩)
  refine ⟨fun h01 ↦ ?_, fun h12 ↦ ?_, fun h02 ↦ ?_⟩
  · have := hinj hm0 hm1 h01; omega
  · have := hinj hm1 hm2 h12; omega
  · have := hinj hm0 hm2 h02; omega

/-- Midpoint rainbowness for `IsOnlyRainbowAP n 3 A Φ`: if `x, y, z ∈ A` satisfy `x + z = 2 * y`
with `x ≠ z`, then `Φ x ≠ Φ z` (and `Φ x ≠ Φ y`, `Φ y ≠ Φ z`). -/
theorem IsOnlyRainbowAP.ne_of_midpoint_mem {κ : Type*} {n : ℕ} {A : Finset ℕ} {Φ : ℕ → κ}
    (h : IsOnlyRainbowAP n 3 A Φ) {x y z : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hmid : x + z = 2 * y) (hne : x ≠ z) :
    Φ x ≠ Φ z := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd : 0 < y - x := by omega
    have hy_eq : x + (y - x) = y := by omega
    have hz_eq : x + 2 * (y - x) = z := by omega
    have h3 := h.three_terms_ne hd hx (by rwa [hy_eq]) (by rwa [hz_eq])
    simpa [hz_eq] using h3.2.2
  · have hd : 0 < y - z := by omega
    have hy_eq : z + (y - z) = y := by omega
    have hx_eq : z + 2 * (y - z) = x := by omega
    have h3 := h.three_terms_ne hd hz (by rwa [hy_eq]) (by rwa [hx_eq])
    exact fun hxz ↦ h3.2.2 (by simpa [hx_eq] using hxz.symm)

/-- In an only rainbow `3`-APs set `(A, Φ)`, every `(color, parity)` fiber
`{x ∈ A | Φ x = c ∧ x % 2 = r}` has cardinality at most `(n - A.card) + 1`, because the midpoints
`(x₀ + z) / 2` connecting the minimum element `x₀` of the fiber to every other element `z` of the
fiber are pairwise distinct elements of `Icc 1 n \ A`. -/
private lemma card_color_parity_fiber_le {κ : Type*} [DecidableEq κ] {n : ℕ} {A : Finset ℕ}
    {Φ : ℕ → κ} (h : IsOnlyRainbowAP n 3 A Φ) (c : κ) (r : ℕ) :
    (A.filter (fun x ↦ Φ x = c ∧ x % 2 = r)).card ≤ n - A.card + 1 := by
  set F := A.filter (fun x ↦ Φ x = c ∧ x % 2 = r)
  by_cases hF : F.Nonempty
  · let x₀ := F.min' hF
    have hx₀F : x₀ ∈ F := min'_mem F hF
    have hx₀A : x₀ ∈ A := (mem_filter.mp hx₀F).1
    have hx₀c : Φ x₀ = c := (mem_filter.mp hx₀F).2.1
    have hx₀r : x₀ % 2 = r := (mem_filter.mp hx₀F).2.2
    have hx₀_icc := mem_Icc.mp (h.1 hx₀A)
    have hmap : (F.erase x₀).image (fun z ↦ (x₀ + z) / 2) ⊆ Icc 1 n \ A := by
      intro m hm
      rcases mem_image.mp hm with ⟨z, hzE, rfl⟩
      have hz_ne : z ≠ x₀ := (mem_erase.mp hzE).1
      have hzF : z ∈ F := (mem_erase.mp hzE).2
      have hzA : z ∈ A := (mem_filter.mp hzF).1
      have hzc : Φ z = c := (mem_filter.mp hzF).2.1
      have hzr : z % 2 = r := (mem_filter.mp hzF).2.2
      have hz_icc := mem_Icc.mp (h.1 hzA)
      have hx₀_le : x₀ ≤ z := min'_le F z hzF
      have hmid_eq : x₀ + z = 2 * ((x₀ + z) / 2) := by omega
      rw [mem_sdiff, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, fun hmA ↦ ?_⟩
      exact h.ne_of_midpoint_mem hx₀A hmA hzA hmid_eq hz_ne.symm (hx₀c.trans hzc.symm)
    have hinj : Set.InjOn (fun z ↦ (x₀ + z) / 2) (F.erase x₀ : Set ℕ) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hEq' : (x₀ + z₁) / 2 = (x₀ + z₂) / 2 := hEq
      have hz₁r : z₁ % 2 = r := (mem_filter.mp (mem_erase.mp hz₁).2).2.2
      have hz₂r : z₂ % 2 = r := (mem_filter.mp (mem_erase.mp hz₂).2).2.2
      omega
    have hcard_img : ((F.erase x₀).image (fun z ↦ (x₀ + z) / 2)).card = F.card - 1 := by
      rw [card_image_of_injOn hinj, card_erase_of_mem hx₀F]
    have hcard_sdiff : (Icc 1 n \ A).card = n - A.card := by
      rw [card_sdiff_of_subset h.1, Nat.card_Icc, Nat.add_sub_cancel]
    have hle := card_le_card hmap
    omega
  · rw [not_nonempty_iff_eq_empty.mp hF, card_empty]
    omega

/-- **Quantitative Color--Size Bound for Only Rainbow $3$-APs Sets**: for any only rainbow $3$-APs
set `A ⊆ Icc 1 n` colored by `Φ : ℕ → κ` using `B = (A.image Φ).card` colors,
`(2 * B + 1) * A.card ≤ 2 * B * (n + 1)`. -/
theorem IsOnlyRainbowAP.mul_card_le_two_mul_colors_mul_succ {κ : Type*} [DecidableEq κ]
    {n : ℕ} {A : Finset ℕ} {Φ : ℕ → κ} (h : IsOnlyRainbowAP n 3 A Φ) :
    (2 * (A.image Φ).card + 1) * A.card ≤ 2 * (A.image Φ).card * (n + 1) := by
  set C := A.image Φ
  have hsum : A.card = ∑ c ∈ C, ∑ r ∈ range 2,
      (A.filter (fun x ↦ Φ x = c ∧ x % 2 = r)).card := by
    have h1 : A.card = ∑ c ∈ C, (A.filter (fun x ↦ Φ x = c)).card := by
      rw [← card_biUnion]
      · congr 1; ext x
        simp only [C, mem_biUnion, mem_image, mem_filter]
        exact ⟨fun hx ↦ ⟨Φ x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      · intro c₁ _ c₂ _ hne; exact disjoint_filter.mpr (fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))
    rw [h1]
    refine sum_congr rfl (fun c _ ↦ ?_)
    rw [← card_biUnion]
    · congr 1; ext x; simp only [mem_filter, mem_biUnion, mem_range]
      exact ⟨fun ⟨hxA, hxc⟩ ↦ ⟨x % 2, Nat.mod_lt x (by omega), hxA, hxc, rfl⟩,
        fun ⟨_, _, hxA, hxc, _⟩ ↦ ⟨hxA, hxc⟩⟩
    · intro r₁ _ r₂ _ hne
      exact disjoint_filter.mpr (fun _ _ h1 h2 ↦ hne (h1.2.symm.trans h2.2))
  have hbound : A.card ≤ 2 * C.card * (n - A.card + 1) := by
    calc A.card
        = ∑ c ∈ C, ∑ r ∈ range 2, (A.filter (fun x ↦ Φ x = c ∧ x % 2 = r)).card := hsum
      _ ≤ ∑ _c ∈ C, ∑ _r ∈ range 2, (n - A.card + 1) :=
          sum_le_sum (fun c _ ↦ sum_le_sum (fun r _ ↦ card_color_parity_fiber_le h c r))
      _ = 2 * C.card * (n - A.card + 1) := by
          simp [Nat.mul_comm, Nat.mul_left_comm]
  have hA_le_n : A.card ≤ n := by
    have := card_le_card h.1
    simpa using this
  zify [hA_le_n] at hbound ⊢
  nlinarith

/-- Coloring the full interval `Icc 1 n` so that every `3`-AP is rainbow requires at least `n / 2`
colors (Section II.C, line 155: "if $k = 3$, then at least $n / 2$ colors are needed"). -/
theorem IsOnlyRainbowAP.half_le_colors_of_icc {κ : Type*} [DecidableEq κ]
    {n : ℕ} {Φ : ℕ → κ} (h : IsOnlyRainbowAP n 3 (Icc 1 n) Φ) :
    (n : ℝ) / 2 ≤ (((Icc 1 n).image Φ).card : ℝ) := by
  have hmul := h.mul_card_le_two_mul_colors_mul_succ
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hmul
  have hmul_r : ((2 * ((Icc 1 n).image Φ).card + 1 : ℕ) : ℝ) * (n : ℝ) ≤
      ((2 * ((Icc 1 n).image Φ).card : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast hmul
  push_cast at hmul_r
  nlinarith

/-- The Pach--Tomon density exponent `α(C) = 1 - 1 / (18 * C^6 * log C)` from Theorem II.1
(line 157). -/
@[expose] noncomputable def pachTomonAlpha (C : ℕ) : ℝ :=
  1 - 1 / (18 * (C : ℝ) ^ 6 * Real.log (C : ℝ))

lemma pachTomonAlpha_def (C : ℕ) :
    pachTomonAlpha C = 1 - 1 / (18 * (C : ℝ) ^ 6 * Real.log (C : ℝ)) := rfl

/-- The Pach--Tomon color exponent `β(C) = log_C (10 * C^(16 / C) * log₂ C)` from Theorem II.1
(line 157). -/
@[expose] noncomputable def pachTomonBeta (C : ℕ) : ℝ :=
  Real.logb (C : ℝ) (10 * (C : ℝ) ^ (16 / (C : ℝ)) * Real.logb 2 (C : ℝ))

lemma pachTomonBeta_def (C : ℕ) :
    pachTomonBeta C =
      Real.logb (C : ℝ) (10 * (C : ℝ) ^ (16 / (C : ℝ)) * Real.logb 2 (C : ℝ)) := rfl

/-- A subset `A ⊆ Icc 1 n` with coloring `χ : ℕ → κ` is an **`(α, β)`-only rainbow `3`-APs set** in
`[n]` (Section II.C line 159 and Section V.A Definition V.2 line 427) if `A` is an only rainbow
`3`-APs set under `χ`, `|A| ≥ n - n^α`, and `χ` uses at most `n^β` colors on `A`. -/
@[expose] def IsAlphaBetaOnlyRainbowThreeAPSet {κ : Type*} [DecidableEq κ] (n : ℕ) (α β : ℝ)
    (A : Finset ℕ) (χ : ℕ → κ) : Prop :=
  IsOnlyRainbowAP n 3 A χ ∧
    (n : ℝ) - (n : ℝ) ^ α ≤ (A.card : ℝ) ∧
    ((A.image χ).card : ℝ) ≤ (n : ℝ) ^ β

lemma isAlphaBetaOnlyRainbowThreeAPSet_def {κ : Type*} [DecidableEq κ] (n : ℕ) (α β : ℝ)
    (A : Finset ℕ) (χ : ℕ → κ) :
    IsAlphaBetaOnlyRainbowThreeAPSet n α β A χ =
      (IsOnlyRainbowAP n 3 A χ ∧
        (n : ℝ) - (n : ℝ) ^ α ≤ (A.card : ℝ) ∧
        ((A.image χ).card : ℝ) ≤ (n : ℝ) ^ β) := rfl

@[simp, grind =]
lemma isAlphaBetaOnlyRainbowThreeAPSet_iff {κ : Type*} [DecidableEq κ] {n : ℕ} {α β : ℝ}
    {A : Finset ℕ} {χ : ℕ → κ} :
    IsAlphaBetaOnlyRainbowThreeAPSet n α β A χ ↔
      IsOnlyRainbowAP n 3 A χ ∧
        (n : ℝ) - (n : ℝ) ^ α ≤ (A.card : ℝ) ∧
        ((A.image χ).card : ℝ) ≤ (n : ℝ) ^ β := Iff.rfl

/-- For `C ≥ 2` and `n = C^d`,
`(n : ℝ) ^ (pachTomonAlpha C) = (n : ℝ) * Real.exp (-d / (18 * C^6))`. -/
theorem rpow_pachTomonAlpha_eq {C d : ℕ} (hC : 2 ≤ C) :
    ((C ^ d : ℕ) : ℝ) ^ pachTomonAlpha C =
      ((C ^ d : ℕ) : ℝ) * Real.exp (-(d : ℝ) / (18 * (C : ℝ) ^ 6)) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
  have hC_gt1 : (1 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 1 < C)
  have hlog_ne : Real.log (C : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hC_gt1)
  have hn_pos : (0 : ℝ) < ((C ^ d : ℕ) : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hn_pos]
  conv_rhs => rw [← Real.exp_log hn_pos, ← Real.exp_add]
  congr 1
  push_cast
  rw [Real.log_pow, pachTomonAlpha_def]
  field_simp
  ring

/-- For `C ≥ 2` and `n = C^d`, `(n : ℝ) ^ (pachTomonBeta C) = (10 * C^(16/C) * log₂ C)^d`. -/
theorem rpow_pachTomonBeta_eq {C d : ℕ} (hC : 2 ≤ C) :
    ((C ^ d : ℕ) : ℝ) ^ pachTomonBeta C =
      (10 * (C : ℝ) ^ (16 / (C : ℝ)) * Real.logb 2 (C : ℝ)) ^ d := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
  have hC_gt1 : (1 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 1 < C)
  have hC_ne1 : (C : ℝ) ≠ 1 := ne_of_gt hC_gt1
  have hlog2_pos : 0 < Real.logb 2 (C : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hC : (1 : ℝ) < (C : ℝ))
  have hbase_pos : 0 < 10 * (C : ℝ) ^ (16 / (C : ℝ)) * Real.logb 2 (C : ℝ) := by positivity
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hC_pos), mul_comm (d : ℝ),
    Real.rpow_mul (le_of_lt hC_pos), Real.rpow_natCast, pachTomonBeta_def,
    Real.rpow_logb hC_pos hC_ne1 hbase_pos]

end Papers.arxiv_2209_04647
