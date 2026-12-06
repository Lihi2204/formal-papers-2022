module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geyang Wang, Qi Wang, "On the size
   distribution of Levenshtein balls with radius one", arXiv:2204.02201 (2024-02-23 revision),
   https://arxiv.org/abs/2204.02201. Original paper copyright (c) 2022–2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02201.SegmentDecomposition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Length Levenshtein Distance, Balls, and Sala–Dolecek Formula

This module formalizes Section 2 (Definitions 2.3–2.4 and Lemma 2.5) of Geyang Wang and Qi Wang,
*"On the size distribution of the fixed-length Levenshtein balls with radius one"*
(`arXiv:2204.02201`, 2024-02-23 revision):

1. **Subsequences, deletion spheres $D_t(\boldsymbol{x})$, and insertion spheres
   $I_t(\boldsymbol{x})$ (`IsSubsequence`, `deletionSphere`, `insertionSphere`)**:
   $t$-subsequences and $t$-supersequences of $m$-ary words, together with the radius-$1$ size
   formulas $|D_1(\boldsymbol{x})| = \rho(\boldsymbol{x})$ and
   $|I_1(\boldsymbol{u})| = n(m - 1) + m$.
2. **Fixed-length Levenshtein (FLL) distance and FLL $t$-balls (`fllDist`, `fllBall`,
   `card_fllBall_self_length`)**:
   Definition 2.3 ($d_l(\boldsymbol{x}, \boldsymbol{y}) = \min\{t \mid D_t(\boldsymbol{x}) \cap
   D_t(\boldsymbol{y}) \ne \emptyset\}$), Definition 2.4 ($L_t(\boldsymbol{x}) = \{\boldsymbol{y}
   \in \mathbb{Z}_m^n \mid d_l(\boldsymbol{x}, \boldsymbol{y}) \le t\}$), and the full-radius
   identity $|L_n(\boldsymbol{x})| = m^n$.
3. **Lemma 2.5 (Sala–Dolecek formula, `card_fllBall_one_add_card_altSubsegments3`,
   `card_fllBall_one_eq`, `card_fllBall_one_le`)**:
   the Sala–Dolecek formula (Eq. (3)):
   $$|L_1(\boldsymbol{x})| = \rho(\boldsymbol{x})(mn - n - 1) + 2
     - \frac{1}{2}\sum_{i=1}^{a(\boldsymbol{x})} s_i^2
     + \frac{3}{2}\sum_{i=1}^{a(\boldsymbol{x})} s_i - a(\boldsymbol{x})$$
   and the upper bound $|L_1(\boldsymbol{x})| \le \rho(\boldsymbol{x})(mn - n - 1) + 2$.

## Main declarations

* `Papers.arxiv_2204_02201.IsSubsequence`: subsequence relation on words via strictly monotone
  index embeddings.
* `Papers.arxiv_2204_02201.deletionSphere`: deletion $t$-sphere $D_t(\boldsymbol{x})$.
* `Papers.arxiv_2204_02201.insertionSphere`: insertion $t$-sphere $I_t(\boldsymbol{x})$.
* `Papers.arxiv_2204_02201.fllDist`: fixed-length Levenshtein distance $d_l(\boldsymbol{x},
  \boldsymbol{y})$ (Definition 2.3).
* `Papers.arxiv_2204_02201.fllBall`: FLL $t$-ball $L_t(\boldsymbol{x})$ (Definition 2.4).
* `Papers.arxiv_2204_02201.card_fllBall_self_length`: $|L_n(\boldsymbol{x})| = m^n$.
* `Papers.arxiv_2204_02201.card_fllBall_one_add_card_altSubsegments3`: combinatorial form of
  Lemma 2.5.
* `Papers.arxiv_2204_02201.card_fllBall_one_eq`: Lemma 2.5 (Sala–Dolecek formula, Eq. (3)).
* `Papers.arxiv_2204_02201.card_fllBall_one_le`: upper bound
  $|L_1(\boldsymbol{x})| \le \rho(\boldsymbol{x})(mn - n - 1) + 2$.

## Source correspondence

* `fllball_arxiv.tex`, Section 2, lines 166–193.
-/

public section

namespace Papers.arxiv_2204_02201

open Finset

/-! ### 1. Subsequences, Deletion Spheres, and Insertion Spheres -/

/-- A word `y : Word m k` is a subsequence of `x : Word m n` (`IsSubsequence y x`) if there exists
a strictly monotone index map `ι : Fin k → Fin n` such that `y = x ∘ ι`. -/
@[expose, nolint defsWithUnderscore]
def IsSubsequence {m k n : ℕ} (y : Word m k) (x : Word m n) : Prop :=
  ∃ ι : Fin k → Fin n, StrictMono ι ∧ y = x ∘ ι

@[nolint defsWithUnderscore]
instance instDecidableIsSubsequence {m k n : ℕ} (y : Word m k) (x : Word m n) :
    Decidable (IsSubsequence y x) := by
  unfold IsSubsequence StrictMono
  infer_instance

/-- The deletion $t$-sphere $D_t(\boldsymbol{x}) \subseteq \mathbb{Z}_m^{n-t}$ centered at
`x : Word m n`, consisting of all $(n - t)$-subsequences formed by deleting $t$ symbols from `x`. -/
@[nolint defsWithUnderscore]
def deletionSphere {m n : ℕ} (t : ℕ) (x : Word m n) : Finset (Word m (n - t)) :=
  Finset.univ.filter fun y ↦ IsSubsequence y x

@[simp, grind =]
theorem mem_deletionSphere_iff {m n : ℕ} (t : ℕ) (x : Word m n) (y : Word m (n - t)) :
    y ∈ deletionSphere t x ↔ IsSubsequence y x := by
  simp [deletionSphere]

/-- The insertion $t$-sphere $I_t(\boldsymbol{x}) \subseteq \mathbb{Z}_m^{n+t}$ centered at
`x : Word m n`, consisting of all $(n + t)$-supersequences of `x`. -/
@[nolint defsWithUnderscore]
def insertionSphere {m n : ℕ} (t : ℕ) (x : Word m n) : Finset (Word m (n + t)) :=
  Finset.univ.filter fun z ↦ IsSubsequence x z

@[simp, grind =]
theorem mem_insertionSphere_iff {m n : ℕ} (t : ℕ) (x : Word m n) (z : Word m (n + t)) :
    z ∈ insertionSphere t x ↔ IsSubsequence x z := by
  simp [insertionSphere]

private lemma strictMono_add_le {k n : ℕ} {ι : Fin k → Fin n} (hι : StrictMono ι)
    (a b : Fin k) (hab : a.1 ≤ b.1) :
    (ι a).1 + (b.1 - a.1) ≤ (ι b).1 := by
  obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + d := ⟨b.1 - a.1, by omega⟩
  have hsub : b.1 - a.1 = d := by omega
  have had_lt : a.1 + d < k := by omega
  have hb_eq : b = ⟨a.1 + d, had_lt⟩ := Fin.ext hd
  rw [hsub, hb_eq]
  clear hb_eq hd hsub hab b
  induction d with
  | zero =>
    have ha_eq : (⟨a.1 + 0, had_lt⟩ : Fin k) = a := Fin.ext (by dsimp)
    rw [ha_eq, Nat.add_zero]
  | succ d ih =>
    have ih' := ih (by omega)
    have hlt : (⟨a.1 + d, by omega⟩ : Fin k) < ⟨a.1 + (d + 1), had_lt⟩ := by
      change a.1 + d < a.1 + (d + 1)
      omega
    have hstep : (ι ⟨a.1 + d, by omega⟩).1 < (ι ⟨a.1 + (d + 1), had_lt⟩).1 := hι hlt
    omega

theorem isSubsequence_refl {m n : ℕ} (x : Word m n) : IsSubsequence x x :=
  ⟨id, strictMono_id, rfl⟩

theorem isSubsequence_trans {m k₁ k₂ k₃ : ℕ} {u : Word m k₁} {v : Word m k₂} {w : Word m k₃}
    (h₁ : IsSubsequence u v) (h₂ : IsSubsequence v w) : IsSubsequence u w := by
  rcases h₁ with ⟨ι₁, hι₁, rfl⟩
  rcases h₂ with ⟨ι₂, hι₂, rfl⟩
  exact ⟨ι₂ ∘ ι₁, hι₂.comp hι₁, rfl⟩

theorem isSubsequence_same_iff {m n : ℕ} (y x : Word m n) :
    IsSubsequence y x ↔ y = x := by
  constructor
  · rintro ⟨ι, hι, rfl⟩
    have hι_id : ∀ k : Fin n, ι k = k := fun k ↦ by
      have hk_lt := k.2
      have h1 := strictMono_add_le hι ⟨0, by omega⟩ k (by dsimp; omega)
      have h2 := strictMono_add_le hι k ⟨n - 1, by omega⟩ (by dsimp; omega)
      have h3 := (ι ⟨n - 1, by omega⟩).2
      dsimp at h1 h2
      exact Fin.ext (by omega)
    funext k
    simp [hι_id k]
  · rintro rfl
    exact isSubsequence_refl y

theorem isSubsequence_zero_left {m n : ℕ} (y : Word m 0) (x : Word m n) :
    IsSubsequence y x :=
  ⟨Fin.elim0, fun a ↦ Fin.elim0 a, funext fun a ↦ Fin.elim0 a⟩

/-- Structural decomposition of `IsSubsequence w (snocWord x a)` for `w : Word m (k + 1)` and
`x : Word m N`: `w` is a subsequence of `snocWord x a` if and only if either `w = snocWord u a`
for some subsequence `u` of `x`, or `w` is already a subsequence of `x`. -/
theorem isSubsequence_snocWord_iff {m k N : ℕ} (w : Word m (k + 1)) (x : Word m N) (a : Fin m) :
    IsSubsequence w (snocWord x a) ↔
      (∃ u : Word m k, IsSubsequence u x ∧ w = snocWord u a) ∨ IsSubsequence w x := by
  constructor
  · rintro ⟨ι, hι, rfl⟩
    by_cases hlast : (ι (Fin.last k)).1 < N
    · right
      have hj_lt : ∀ j : Fin (k + 1), (ι j).1 < N := fun j ↦
        Nat.lt_of_le_of_lt (hι.monotone (Fin.le_last j)) hlast
      let ι₀ : Fin (k + 1) → Fin N := fun j ↦ ⟨(ι j).1, hj_lt j⟩
      refine ⟨ι₀, fun i j hij ↦ hι hij, ?_⟩
      funext j
      change snocWord x a (ι j) = x (ι₀ j)
      have hι_eq : ι j = (ι₀ j).castSucc := Fin.ext rfl
      rw [hι_eq, snocWord_castSucc]
    · left
      have hlast_lt := (ι (Fin.last k)).2
      have hlast_eq : ι (Fin.last k) = Fin.last N := Fin.ext (by dsimp; omega)
      have hj_lt : ∀ j : Fin k, (ι j.castSucc).1 < N := fun j ↦ by
        have hlt : (ι j.castSucc).1 < (ι (Fin.last k)).1 := hι (Fin.castSucc_lt_last j)
        rw [hlast_eq] at hlt
        exact hlt
      let ι₀ : Fin k → Fin N := fun j ↦ ⟨(ι j.castSucc).1, hj_lt j⟩
      have hι₀ : StrictMono ι₀ := fun i j hij ↦ hι (Fin.castSucc_lt_castSucc_iff.mpr hij)
      refine ⟨x ∘ ι₀, ⟨ι₀, hι₀, rfl⟩, ?_⟩
      funext j
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · change snocWord x a (ι (Fin.last k)) = snocWord (x ∘ ι₀) a (Fin.last k)
        rw [hlast_eq, snocWord_last, snocWord_last]
      · change snocWord x a (ι j₀.castSucc) = snocWord (x ∘ ι₀) a j₀.castSucc
        have hι_cast : ι j₀.castSucc = (ι₀ j₀).castSucc := Fin.ext rfl
        rw [hι_cast, snocWord_castSucc, snocWord_castSucc]
        rfl
  · rintro (⟨u, ⟨ι₀, hι₀, rfl⟩, rfl⟩ | ⟨ι₀, hι₀, rfl⟩)
    · let ι : Fin (k + 1) → Fin (N + 1) :=
        Fin.snoc (fun j ↦ (ι₀ j).castSucc) (Fin.last N)
      have hι : StrictMono ι := by
        intro i j
        refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · refine Fin.lastCases (fun hij ↦ (lt_irrefl _ hij).elim) (fun i₀ _ ↦ ?_) i
          simp only [ι, Fin.snoc_castSucc (α := fun _ ↦ Fin (N + 1)),
            Fin.snoc_last (α := fun _ ↦ Fin (N + 1))]
          exact Fin.castSucc_lt_last (ι₀ i₀)
        · refine Fin.lastCases (fun hij ↦ ?_) (fun i₀ hij ↦ ?_) i
          · exfalso
            exact (not_lt_of_ge (Fin.le_last j₀.castSucc)) hij
          · simp only [ι, Fin.snoc_castSucc (α := fun _ ↦ Fin (N + 1))]
            exact Fin.castSucc_lt_castSucc_iff.mpr
              (hι₀ (Fin.castSucc_lt_castSucc_iff.mp hij))
      refine ⟨ι, hι, ?_⟩
      funext j
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simp [ι, Fin.snoc_last (α := fun _ ↦ Fin (N + 1))]
      · simp [ι, Fin.snoc_castSucc (α := fun _ ↦ Fin (N + 1))]
    · refine ⟨fun j ↦ (ι₀ j).castSucc, fun i j hij ↦
        Fin.castSucc_lt_castSucc_iff.mpr (hι₀ hij), ?_⟩
      funext j
      change x (ι₀ j) = snocWord x a (ι₀ j).castSucc
      exact (snocWord_castSucc x a (ι₀ j)).symm

/-! ### 2. Fixed-Length Levenshtein Distance and FLL Balls -/

theorem exists_deletionSphere_inter_nonempty {m n : ℕ} (x y : Word m n) :
    ∃ t, (deletionSphere t x ∩ deletionSphere t y).Nonempty := by
  refine ⟨n, ?_⟩
  have hsub : n - n = 0 := Nat.sub_self n
  let e : Word m (n - n) := fun k ↦ Fin.elim0 (hsub ▸ k)
  refine ⟨e, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · rw [mem_deletionSphere_iff]
    exact ⟨fun k ↦ Fin.elim0 (hsub ▸ k), fun a ↦ Fin.elim0 (hsub ▸ a),
      funext fun a ↦ Fin.elim0 (hsub ▸ a)⟩
  · rw [mem_deletionSphere_iff]
    exact ⟨fun k ↦ Fin.elim0 (hsub ▸ k), fun a ↦ Fin.elim0 (hsub ▸ a),
      funext fun a ↦ Fin.elim0 (hsub ▸ a)⟩

/-- **Definition 2.3 (Fixed-length Levenshtein distance)**: the smallest $t \in \mathbb{N}$ such
that $D_t(\boldsymbol{x}) \cap D_t(\boldsymbol{y}) \ne \emptyset$. -/
@[nolint defsWithUnderscore]
def fllDist {m n : ℕ} (x y : Word m n) : ℕ :=
  Nat.find (exists_deletionSphere_inter_nonempty x y)

private lemma deletionSphere_inter_mono {m n : ℕ} {x y : Word m n} {s t : ℕ} (hst : s ≤ t)
    (h : (deletionSphere s x ∩ deletionSphere s y).Nonempty) :
    (deletionSphere t x ∩ deletionSphere t y).Nonempty := by
  rcases h with ⟨w, hw⟩
  rw [Finset.mem_inter, mem_deletionSphere_iff, mem_deletionSphere_iff] at hw
  rcases hw with ⟨⟨ι₁, hι₁, hw₁⟩, ⟨ι₂, hι₂, hw₂⟩⟩
  let cast : Fin (n - t) → Fin (n - s) := fun k ↦ ⟨k.1, by omega⟩
  have hcast : StrictMono cast := fun a b hab ↦ hab
  refine ⟨w ∘ cast, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · rw [mem_deletionSphere_iff]
    exact ⟨ι₁ ∘ cast, hι₁.comp hcast, by rw [hw₁]; rfl⟩
  · rw [mem_deletionSphere_iff]
    exact ⟨ι₂ ∘ cast, hι₂.comp hcast, by rw [hw₂]; rfl⟩

/-- `fllDist x y ≤ t` iff $D_t(\boldsymbol{x}) \cap D_t(\boldsymbol{y}) \ne \emptyset$. -/
theorem fllDist_le_iff {m n : ℕ} (x y : Word m n) (t : ℕ) :
    fllDist x y ≤ t ↔ (deletionSphere t x ∩ deletionSphere t y).Nonempty := by
  constructor
  · intro hle
    exact deletionSphere_inter_mono hle (Nat.find_spec (exists_deletionSphere_inter_nonempty x y))
  · intro hne
    exact Nat.find_min' (exists_deletionSphere_inter_nonempty x y) hne

@[simp, grind =]
theorem fllDist_self {m n : ℕ} (x : Word m n) : fllDist x x = 0 := by
  rw [← Nat.le_zero, fllDist_le_iff]
  refine ⟨x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩ <;>
    · rw [mem_deletionSphere_iff]
      exact isSubsequence_refl x

theorem fllDist_comm {m n : ℕ} (x y : Word m n) : fllDist x y = fllDist y x := by
  apply le_antisymm
  · rw [fllDist_le_iff, Finset.inter_comm, ← fllDist_le_iff]
  · rw [fllDist_le_iff, Finset.inter_comm, ← fllDist_le_iff]

theorem fllDist_eq_zero_iff {m n : ℕ} (x y : Word m n) :
    fllDist x y = 0 ↔ x = y := by
  rw [← Nat.le_zero, fllDist_le_iff]
  constructor
  · rintro ⟨w, hw⟩
    rw [Finset.mem_inter, mem_deletionSphere_iff, mem_deletionSphere_iff,
      isSubsequence_same_iff, isSubsequence_same_iff] at hw
    exact hw.1.symm.trans hw.2
  · rintro rfl
    exact ⟨x, Finset.mem_inter.mpr ⟨(mem_deletionSphere_iff 0 x x).mpr (isSubsequence_refl x),
      (mem_deletionSphere_iff 0 x x).mpr (isSubsequence_refl x)⟩⟩

theorem fllDist_le_length {m n : ℕ} (x y : Word m n) : fllDist x y ≤ n := by
  rw [fllDist_le_iff]
  have hsub : n - n = 0 := Nat.sub_self n
  let e : Word m (n - n) := fun k ↦ Fin.elim0 (hsub ▸ k)
  refine ⟨e, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · rw [mem_deletionSphere_iff]
    exact ⟨fun k ↦ Fin.elim0 (hsub ▸ k), fun a ↦ Fin.elim0 (hsub ▸ a),
      funext fun a ↦ Fin.elim0 (hsub ▸ a)⟩
  · rw [mem_deletionSphere_iff]
    exact ⟨fun k ↦ Fin.elim0 (hsub ▸ k), fun a ↦ Fin.elim0 (hsub ▸ a),
      funext fun a ↦ Fin.elim0 (hsub ▸ a)⟩

/-- **Definition 2.4 (FLL $t$-ball)**:
$L_t(\boldsymbol{x}) = \{\boldsymbol{y} \in \mathbb{Z}_m^n \mid
  d_l(\boldsymbol{x}, \boldsymbol{y}) \le t\}$. -/
@[nolint defsWithUnderscore]
def fllBall {m n : ℕ} (t : ℕ) (x : Word m n) : Finset (Word m n) :=
  Finset.univ.filter fun y ↦ fllDist x y ≤ t

@[simp, grind =]
theorem mem_fllBall_iff {m n : ℕ} (t : ℕ) (x y : Word m n) :
    y ∈ fllBall t x ↔ fllDist x y ≤ t := by
  simp [fllBall]

theorem mem_fllBall_iff_deletionSphere_inter {m n : ℕ} (t : ℕ) (x y : Word m n) :
    y ∈ fllBall t x ↔ (deletionSphere t x ∩ deletionSphere t y).Nonempty := by
  rw [mem_fllBall_iff, fllDist_le_iff]

/-- The full-radius FLL ball $L_n(\boldsymbol{x})$ equals $\mathbb{Z}_m^n$ and has size $m^n$. -/
@[simp, grind =]
theorem card_fllBall_self_length {m n : ℕ} (x : Word m n) :
    (fllBall n x).card = m ^ n := by
  have huniv : fllBall n x = Finset.univ := by
    ext y
    simp [mem_fllBall_iff, fllDist_le_length]
  rw [huniv, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]

/-! ### 3. Structure of $D_1(\boldsymbol{x})$, $I_1(\boldsymbol{x})$, and $L_1(\boldsymbol{x})$ -/

theorem snocWord_injective {m n : ℕ} (a : Fin m) :
    Function.Injective (fun u : Word m n ↦ snocWord u a) := by
  intro u₁ u₂ h
  have := congrArg initWord h
  simpa using this

theorem isSubsequence_initWord {m n : ℕ} (x : Word m (n + 1)) :
    IsSubsequence (initWord x) x :=
  ⟨Fin.castSucc, fun _ _ hij ↦ Fin.castSucc_lt_castSucc_iff.mpr hij, rfl⟩

theorem isSubsequence_snocWord_self {m n : ℕ} (x : Word m n) (a : Fin m) :
    IsSubsequence x (snocWord x a) := by
  have h := isSubsequence_initWord (snocWord x a)
  rwa [initWord_snocWord] at h

/-- One-step recurrence for the deletion $1$-sphere under `snocWord x a`:
$D_1(\boldsymbol{x}a) = \{\boldsymbol{x}\} \cup
  \{\boldsymbol{u}a \mid \boldsymbol{u} \in D_1(\boldsymbol{x})\}$. -/
theorem deletionSphere_one_snocWord {m n : ℕ} (x : Word m (n + 1)) (a : Fin m) :
    deletionSphere 1 (snocWord x a) =
      insert x ((deletionSphere 1 x).image (fun u ↦ snocWord u a)) := by
  ext w
  simp only [mem_deletionSphere_iff, Finset.mem_insert, Finset.mem_image]
  change IsSubsequence (w : Word m (n + 1)) (snocWord x a) ↔
    w = x ∨ ∃ u : Word m n, IsSubsequence u x ∧ snocWord u a = w
  rw [isSubsequence_snocWord_iff, isSubsequence_same_iff, or_comm]
  refine or_congr_right ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.symm⟩⟩

theorem initWord_mem_deletionSphere_one {m n : ℕ} (x : Word m (n + 1)) :
    initWord x ∈ deletionSphere 1 x := by
  rw [mem_deletionSphere_iff]
  exact isSubsequence_initWord x

/-- $\boldsymbol{x} \in \{\boldsymbol{u}a \mid \boldsymbol{u} \in D_1(\boldsymbol{x})\}$ if and
only if the last symbol of $\boldsymbol{x}$ equals $a$. -/
theorem mem_image_snocWord_deletionSphere_one_iff {m n : ℕ} (x : Word m (n + 1)) (a : Fin m) :
    x ∈ (deletionSphere 1 x).image (fun u ↦ snocWord u a) ↔ x (Fin.last n) = a := by
  simp only [Finset.mem_image, mem_deletionSphere_iff]
  constructor
  · rintro ⟨u, _, hEq⟩
    have h := congrArg lastSymbol hEq
    simpa using h.symm
  · intro heq
    refine ⟨initWord x, isSubsequence_initWord x, ?_⟩
    rw [← heq]
    exact snocWord_initWord_lastSymbol x

/-- For every word $\boldsymbol{x} \in \mathbb{Z}_m^n$ of positive length $n \ge 1$, the size of the
deletion $1$-sphere equals the number of runs: $|D_1(\boldsymbol{x})| = \rho(\boldsymbol{x})$. -/
theorem card_deletionSphere_one {m n : ℕ} (hn : 0 < n) (x : Word m n) :
    (deletionSphere 1 x).card = numRuns x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k with
  | zero =>
    rw [numRuns_one]
    have huniq : deletionSphere 1 x = {Fin.elim0} := by
      ext u
      simp only [mem_deletionSphere_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ isSubsequence_zero_left u x⟩
    rw [huniq, Finset.card_singleton]
  | succ k ih =>
    have hx_eq := snocWord_initWord_lastSymbol x
    set x₀ := initWord x
    set a := lastSymbol x
    rw [← hx_eq, deletionSphere_one_snocWord, numRuns_snocWord]
    have hcard_img :
        ((deletionSphere 1 x₀).image (fun u ↦ snocWord u a)).card = (deletionSphere 1 x₀).card :=
      Finset.card_image_of_injective _ (snocWord_injective a)
    by_cases heq : x₀ (Fin.last k) = a
    · have hmem : x₀ ∈ (deletionSphere 1 x₀).image (fun u ↦ snocWord u a) :=
        (mem_image_snocWord_deletionSphere_one_iff x₀ a).mpr heq
      rw [Finset.insert_eq_of_mem hmem, hcard_img, ih x₀]
      simp [heq]
    · have hnotMem : x₀ ∉ (deletionSphere 1 x₀).image (fun u ↦ snocWord u a) := by
        rw [mem_image_snocWord_deletionSphere_one_iff]; exact heq
      rw [Finset.card_insert_of_notMem hnotMem, hcard_img, ih x₀]
      simp [heq]

/-- Membership in $I_1(\boldsymbol{u})$ for $\boldsymbol{z} = \boldsymbol{y}b$:
$\boldsymbol{y}b \in I_1(\boldsymbol{u}c) \iff (b = c \land \boldsymbol{y} \in I_1(\boldsymbol{u}))
 \lor \boldsymbol{y} = \boldsymbol{u}c$. -/
theorem snocWord_mem_insertionSphere_one_iff {m n : ℕ} (u : Word m n) (c : Fin m)
    (y : Word m (n + 1)) (b : Fin m) :
    snocWord y b ∈ insertionSphere 1 (snocWord u c) ↔
      (b = c ∧ y ∈ insertionSphere 1 u) ∨ y = snocWord u c := by
  simp only [mem_insertionSphere_iff]
  rw [isSubsequence_snocWord_iff (snocWord u c) y b, isSubsequence_same_iff]
  constructor
  · rintro (⟨w, hw, hEq⟩ | hEq)
    · have h1 : u = w := by
        have := congrArg initWord hEq
        simpa using this
      have h2 : c = b := by
        have := congrArg lastSymbol hEq
        simpa using this
      subst h1 h2
      exact Or.inl ⟨rfl, hw⟩
    · exact Or.inr hEq.symm
  · rintro (⟨rfl, hy⟩ | rfl)
    · exact Or.inl ⟨u, hy, rfl⟩
    · exact Or.inr rfl

/-- For every word $\boldsymbol{u} \in \mathbb{Z}_m^n$, the insertion $1$-sphere has cardinality
$|I_1(\boldsymbol{u})| = n(m - 1) + m$. -/
theorem card_insertionSphere_one {m n : ℕ} (u : Word m n) :
    (insertionSphere 1 u).card = n * (m - 1) + m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.zero_sub, Nat.mul_zero, Nat.add_zero]
    have hempty : IsEmpty (Word 0 (n + 1)) := ⟨fun z ↦ Fin.elim0 (z ⟨0, Nat.succ_pos n⟩)⟩
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
  · induction n with
    | zero =>
      have huniv : insertionSphere 1 u = Finset.univ := by
        ext z
        simp only [mem_insertionSphere_iff, Finset.mem_univ, iff_true]
        exact isSubsequence_zero_left u z
      rw [huniv, Finset.card_univ, Fintype.card_pi]
      simp
    | succ n ih =>
      rw [← snocWord_initWord_lastSymbol u]
      set u₀ := initWord u
      set c := lastSymbol u
      set S_same := (insertionSphere 1 u₀).image (fun y ↦ snocWord y c)
      set S_diff := (Finset.univ.erase c).image (fun b ↦ snocWord (snocWord u₀ c) b)
      have hsplit : insertionSphere 1 (snocWord u₀ c) = S_same ∪ S_diff := by
        ext z
        rw [← snocWord_initWord_lastSymbol z]
        set y := initWord z
        set b := lastSymbol z
        simp only [snocWord_mem_insertionSphere_one_iff, Finset.mem_union, S_same, S_diff,
          Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro (⟨hbc, hy⟩ | hy_eq)
          · exact Or.inl ⟨y, hy, by rw [hbc]⟩
          · by_cases hbc : b = c
            · refine Or.inl ⟨snocWord u₀ b, ?_, by rw [hbc, ← hy_eq]⟩
              rw [mem_insertionSphere_iff]
              exact isSubsequence_snocWord_self u₀ b
            · exact Or.inr ⟨b, hbc, by rw [hy_eq]⟩
        · rintro (⟨y', hy', hEq⟩ | ⟨b', hb', hEq⟩)
          · have hy_eq : y' = y := by
              have := congrArg initWord hEq
              simpa using this
            have hb_eq : c = b := by
              have := congrArg lastSymbol hEq
              simpa using this
            exact Or.inl ⟨hb_eq.symm, hy_eq ▸ hy'⟩
          · have hy_eq : snocWord u₀ c = y := by
              have := congrArg initWord hEq
              simpa using this
            exact Or.inr hy_eq.symm
      have hdisj : Disjoint S_same S_diff := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [S_same, S_diff, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
          and_true] at hz1 hz2
        rcases hz1 with ⟨y', _, rfl⟩
        rcases hz2 with ⟨b', hb', hEq⟩
        have hcb : b' = c := by
          have := congrArg lastSymbol hEq
          simpa using this
        exact hb' hcb
      have hcard_same : S_same.card = (insertionSphere 1 u₀).card :=
        Finset.card_image_of_injective _ (snocWord_injective c)
      have hcard_diff : S_diff.card = m - 1 := by
        rw [Finset.card_image_of_injective _ (fun b₁ b₂ h ↦ by
          have := congrArg lastSymbol h; simpa using this)]
        rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_same, ih u₀, hcard_diff]
      ring

/-- When $x_n \ne a$, the intersection
$D_1(\boldsymbol{x}a) \cap I_1(\mathrm{initWord}(\boldsymbol{x}))$ has cardinality
$t(\boldsymbol{x}a) = \mathrm{lastAltLen}(\boldsymbol{x}a)$. -/
theorem card_deletionSphere_inter_insertionSphere_initWord {m n : ℕ}
    (x : Word m (n + 1)) (a : Fin m) (hne : x (Fin.last n) ≠ a) :
    (deletionSphere 1 (snocWord x a) ∩ insertionSphere 1 (initWord x)).card =
      lastAltLen (snocWord x a) := by
  induction n generalizing a with
  | zero =>
    have htspec := lastAltLen_spec (by omega : 0 < 2) (snocWord x a)
    have hpair : IsAltSegment (snocWord x a) 0 1 := by
      rw [isAltSegment_pair (by omega)]
      have h0 : snocWord x a ⟨0, by omega⟩ = x (Fin.last 0) :=
        snocWord_castSucc x a (Fin.last 0)
      have h1 : snocWord x a ⟨1, by omega⟩ = a :=
        snocWord_last x a
      rwa [h0, h1]
    have h0_mem : 0 ∈ (Finset.range 2).filter (fun i ↦ IsAltSegment (snocWord x a) i 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpair⟩
    have h1_mem : 1 ∈ (Finset.range 2).filter (fun i ↦ IsAltSegment (snocWord x a) i 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), isAltSegment_self _ (by omega)⟩
    have ht_ge : 2 ≤ lastAltLen (snocWord x a) := by
      rw [lastAltLen_def]
      have hsub : ({0, 1} : Finset ℕ) ⊆
          (Finset.range 2).filter (fun i ↦ IsAltSegment (snocWord x a) i 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact h0_mem
        · exact h1_mem
      exact (by decide : 2 ≤ ({0, 1} : Finset ℕ).card).trans (Finset.card_le_card hsub)
    have ht_eq : lastAltLen (snocWord x a) = 2 := by omega
    have hinter :
        deletionSphere 1 (snocWord x a) ∩ insertionSphere 1 (initWord x) =
          deletionSphere 1 (snocWord x a) := by
      rw [Finset.inter_eq_left]
      intro w _
      rw [mem_insertionSphere_iff]
      exact isSubsequence_zero_left (initWord x) w
    have hruns : numRuns (snocWord x a) = 2 := by
      rw [numRuns_snocWord, numRuns_one]
      have hne0 : x 0 ≠ a := hne
      simp [hne0]
    rw [hinter, card_deletionSphere_one (by omega) (snocWord x a), hruns, ht_eq]
  | succ n ih =>
    set x₀ := initWord x
    set b := lastSymbol x
    have hx_eq : snocWord x₀ b = x := snocWord_initWord_lastSymbol x
    have hba : b ≠ a := hne
    set x₀₀ := initWord x₀
    set c := lastSymbol x₀
    have hx₀_eq : snocWord x₀₀ c = x₀ := snocWord_initWord_lastSymbol x₀
    have hdecomp :
        deletionSphere 1 (snocWord x a) ∩ insertionSphere 1 x₀ =
          insert x (((deletionSphere 1 x).filter
            (fun u ↦ snocWord u a ∈ insertionSphere 1 x₀)).image (fun u ↦ snocWord u a)) := by
      ext w
      simp only [Finset.mem_inter, deletionSphere_one_snocWord, Finset.mem_insert,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hwx | ⟨u, hu, rfl⟩, hw⟩
        · exact Or.inl hwx
        · exact Or.inr ⟨u, ⟨hu, hw⟩, rfl⟩
      · rintro (hwx | ⟨u, ⟨hu, hw⟩, rfl⟩)
        · rw [hwx]
          refine ⟨Or.inl rfl, ?_⟩
          rw [mem_insertionSphere_iff]
          exact isSubsequence_initWord x
        · exact ⟨Or.inr ⟨u, hu, rfl⟩, hw⟩
    have hx_notMem :
        x ∉ ((deletionSphere 1 x).filter
          (fun u ↦ snocWord u a ∈ insertionSphere 1 x₀)).image (fun u ↦ snocWord u a) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, _, hEq⟩
      have h := congrArg lastSymbol hEq
      simp only [lastSymbol_snocWord] at h
      exact hba h.symm
    change (deletionSphere 1 (snocWord x a) ∩ insertionSphere 1 x₀).card =
      lastAltLen (snocWord x a)
    rw [hdecomp, Finset.card_insert_of_notMem hx_notMem,
      Finset.card_image_of_injective _ (snocWord_injective a)]
    by_cases hca : c = a
    · have hfilter :
          (deletionSphere 1 x).filter (fun u ↦ snocWord u a ∈ insertionSphere 1 x₀) =
            deletionSphere 1 (snocWord x₀ b) ∩ insertionSphere 1 x₀₀ := by
        ext u
        rw [Finset.mem_filter, Finset.mem_inter, ← hx_eq, ← hx₀_eq, hca,
          snocWord_mem_insertionSphere_one_iff]
        simp only [true_and]
        constructor
        · rintro ⟨hu, hu_ins | rfl⟩
          · exact ⟨hu, hu_ins⟩
          · refine ⟨hu, ?_⟩
            rw [mem_insertionSphere_iff]
            exact isSubsequence_snocWord_self x₀₀ a
        · rintro ⟨hu, hu_ins⟩
          exact ⟨hu, Or.inl hu_ins⟩
      have hcb : x₀ (Fin.last n) ≠ b := by
        change c ≠ b
        rw [hca]
        exact Ne.symm hba
      have ih_val := ih x₀ b hcb
      change ((deletionSphere 1 x).filter
        (fun u ↦ snocWord u a ∈ insertionSphere 1 x₀)).card + 1 = lastAltLen (snocWord x a)
      rw [hfilter, ih_val, hx_eq]
      -- Show lastAltLen (snocWord x a) = lastAltLen x + 1 when c = a and b ≠ a
      have hset_eq :
          ((Finset.range (n + 2)).filter fun i ↦ IsAltSegment x i (n + 1)) =
            (Finset.range (n + 2)).filter fun i ↦ IsAltSegment (snocWord x a) i (n + 2) := by
        refine Finset.filter_congr fun i hi ↦ ?_
        have hi_lt : i < n + 2 := Finset.mem_range.mp hi
        constructor
        · intro hAlt
          have hAlt' : IsAltSegment (snocWord x a) i (n + 1) :=
            (isAltSegment_prefixWord_iff (snocWord x a) (Nat.le_succ (n + 2))
              (Nat.lt_succ_self (n + 1))).mp (by simpa [prefixWord_snocWord_self] using hAlt)
          rw [isAltSegment_succ_right_iff hAlt' (Nat.lt_succ_self (n + 2))]
          refine ⟨?_, fun _ ↦ ?_⟩
          · have h1 : snocWord x a ⟨n + 1, by omega⟩ = b :=
              snocWord_castSucc x a (Fin.last (n + 1))
            have h2 : snocWord x a ⟨n + 1 + 1, by omega⟩ = a :=
              snocWord_last x a
            rw [h1, h2]
            exact hba
          · have h1 : snocWord x a ⟨n + 1 - 1, by omega⟩ = c := by
              change snocWord x a (Fin.last n).castSucc.castSucc = x₀ (Fin.last n)
              rw [snocWord_castSucc]
              rfl
            have h2 : snocWord x a ⟨n + 1 + 1, by omega⟩ = a :=
              snocWord_last x a
            rw [h1, h2, hca]
        · intro hAlt'
          have hAlt_sub : IsAltSegment (snocWord x a) i (n + 1) :=
            isAltSegment_mono hAlt' le_rfl (Nat.le_succ (n + 1)) (by omega)
          have hpre := (isAltSegment_prefixWord_iff (snocWord x a) (Nat.le_succ (n + 2))
            (Nat.lt_succ_self (n + 1))).mpr hAlt_sub
          simpa [prefixWord_snocWord_self] using hpre
      rw [lastAltLen_def (snocWord x a), lastAltLen_def x]
      simp only [Nat.add_sub_cancel]
      rw [Finset.range_add_one (n := n + 2), Finset.filter_insert]
      have hself : IsAltSegment (snocWord x a) (n + 2) (n + 2) :=
        isAltSegment_self _ (Nat.lt_succ_self (n + 2))
      have hnotMem : n + 2 ∉ (Finset.range (n + 2)).filter
          (fun i ↦ IsAltSegment (snocWord x a) i (n + 2)) := by simp
      simp only [hself, ↓reduceIte]
      rw [Finset.card_insert_of_notMem hnotMem, ← hset_eq]
    · have hfilter :
          (deletionSphere 1 x).filter (fun u ↦ snocWord u a ∈ insertionSphere 1 x₀) = {x₀} := by
        ext u
        rw [Finset.mem_filter, Finset.mem_singleton, ← hx₀_eq,
          snocWord_mem_insertionSphere_one_iff]
        simp only [Ne.symm hca, false_and, false_or]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rw [h, hx₀_eq]
        exact initWord_mem_deletionSphere_one x
      change ((deletionSphere 1 x).filter
        (fun u ↦ snocWord u a ∈ insertionSphere 1 x₀)).card + 1 = lastAltLen (snocWord x a)
      rw [hfilter, Finset.card_singleton]
      -- Show lastAltLen (snocWord x a) = 2 when c ≠ a and b ≠ a
      have hpair : IsAltSegment (snocWord x a) (n + 1) (n + 2) := by
        rw [isAltSegment_pair (Nat.lt_succ_self (n + 2))]
        have h1 : snocWord x a ⟨n + 1, by omega⟩ = b :=
          snocWord_castSucc x a (Fin.last (n + 1))
        have h2 : snocWord x a ⟨n + 1 + 1, by omega⟩ = a :=
          snocWord_last x a
        rw [h1, h2]
        exact hba
      have hnot3 : ¬ IsAltSegment (snocWord x a) n (n + 2) := by
        intro hAlt3
        have heq2 := hAlt3.2.2.2 ⟨n, by omega⟩ ⟨n + 2, by omega⟩ le_rfl le_rfl rfl
        have h1 : snocWord x a ⟨n, by omega⟩ = c := by
          change snocWord x a (Fin.last n).castSucc.castSucc = x₀ (Fin.last n)
          rw [snocWord_castSucc]
          rfl
        have h2 : snocWord x a ⟨n + 2, by omega⟩ = a :=
          snocWord_last x a
        rw [h1, h2] at heq2
        exact hca heq2
      have hset :
          ((Finset.range (n + 3)).filter fun i ↦ IsAltSegment (snocWord x a) i (n + 2)) =
            {n + 1, n + 2} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hAlt⟩
          by_cases hle : i ≤ n
          · exfalso
            exact hnot3 (isAltSegment_mono hAlt hle le_rfl (by omega))
          · omega
        · rintro (rfl | rfl)
          · exact ⟨by omega, hpair⟩
          · exact ⟨by omega, isAltSegment_self _ (by omega)⟩
      rw [lastAltLen_def]
      change 1 + 1 = ((Finset.range (n + 3)).filter
        fun i ↦ IsAltSegment (snocWord x a) i (n + 2)).card
      rw [hset, Finset.card_pair (by omega)]

/-- Slice characterization of $L_1(\boldsymbol{x}a)$ at the same last symbol $b = a$:
$\boldsymbol{y}a \in L_1(\boldsymbol{x}a) \iff \boldsymbol{y} \in L_1(\boldsymbol{x})$. -/
theorem snocWord_mem_fllBall_one_same_iff {m n : ℕ} (x y : Word m (n + 1)) (a : Fin m) :
    snocWord y a ∈ fllBall 1 (snocWord x a) ↔ y ∈ fllBall 1 x := by
  simp only [mem_fllBall_iff_deletionSphere_inter, deletionSphere_one_snocWord]
  constructor
  · rintro ⟨w, hw⟩
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_insert,
      Finset.mem_image] at hw
    rcases hw with ⟨hwx | ⟨u, hu, rfl⟩, hwy | ⟨v, hv, hEq⟩⟩
    · rw [hwx] at hwy
      rw [hwy]
      exact ⟨initWord y, Finset.mem_inter.mpr ⟨initWord_mem_deletionSphere_one y,
        initWord_mem_deletionSphere_one y⟩⟩
    · rw [hwx] at hEq
      have hv_eq : initWord x = v := by
        have := congrArg initWord hEq
        simpa using this.symm
      rw [← hv_eq] at hv
      exact ⟨initWord x, Finset.mem_inter.mpr ⟨initWord_mem_deletionSphere_one x, hv⟩⟩
    · have hu_eq : u = initWord y := by
        have := congrArg initWord hwy
        simpa using this
      rw [hu_eq] at hu
      exact ⟨initWord y, Finset.mem_inter.mpr ⟨hu, initWord_mem_deletionSphere_one y⟩⟩
    · have huv : u = v := by
        have := congrArg initWord hEq
        simpa using this.symm
      rw [← huv] at hv
      exact ⟨u, Finset.mem_inter.mpr ⟨hu, hv⟩⟩
  · rintro ⟨u, hu⟩
    rw [Finset.mem_inter] at hu
    refine ⟨snocWord u a, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu.1)
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu.2)

/-- Slice characterization of $L_1(\boldsymbol{x}a)$ at a distinct last symbol $b \ne a$:
$\boldsymbol{y}b \in L_1(\boldsymbol{x}a) \iff \boldsymbol{y} \in D_1(\boldsymbol{x}a) \lor
 (x_n = b \land \boldsymbol{y} \in I_1(\mathrm{initWord}(\boldsymbol{x})))$. -/
theorem snocWord_mem_fllBall_one_ne_iff {m n : ℕ} (x y : Word m (n + 1)) {a b : Fin m}
    (hab : b ≠ a) :
    snocWord y b ∈ fllBall 1 (snocWord x a) ↔
      y ∈ deletionSphere 1 (snocWord x a) ∨
        (x (Fin.last n) = b ∧ y ∈ insertionSphere 1 (initWord x)) := by
  simp only [mem_fllBall_iff_deletionSphere_inter, deletionSphere_one_snocWord]
  constructor
  · rintro ⟨w, hw⟩
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_insert,
      Finset.mem_image] at hw
    rcases hw with ⟨hwx | ⟨u, hu, rfl⟩, hwy | ⟨v, hv, hEq⟩⟩
    · rw [← hwy, hwx]
      exact Or.inl (Finset.mem_insert_self x _)
    · rw [hwx] at hEq
      have hxb : x (Fin.last n) = b := by
        have := congrArg lastSymbol hEq
        simpa using this.symm
      have hv_eq : initWord x = v := by
        have := congrArg initWord hEq
        simpa using this.symm
      rw [← hv_eq] at hv
      rw [mem_insertionSphere_iff]
      exact Or.inr ⟨hxb, (mem_deletionSphere_iff 1 y (initWord x)).mp hv⟩
    · rw [← hwy]
      exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))
    · exfalso
      have := congrArg lastSymbol hEq
      simp only [lastSymbol_snocWord] at this
      exact hab this
  · rintro (hy | ⟨hxb, hy⟩)
    · refine ⟨y, Finset.mem_inter.mpr ⟨hy, Finset.mem_insert_self y _⟩⟩
    · rw [mem_insertionSphere_iff] at hy
      have hy' : initWord x ∈ deletionSphere 1 y :=
        (mem_deletionSphere_iff 1 y (initWord x)).mpr hy
      refine ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x _, ?_⟩⟩
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨initWord x, hy', ?_⟩)
      rw [← hxb]
      exact snocWord_initWord_lastSymbol x

/-- One-step recurrence for $|L_1(\boldsymbol{x}a)|$:
- if $x_n = a$, $|L_1(\boldsymbol{x}a)| = |L_1(\boldsymbol{x})| + (m - 1)\rho(\boldsymbol{x})$;
- if $x_n \ne a$,
  $|L_1(\boldsymbol{x}a)| + t(\boldsymbol{x}a) =
    |L_1(\boldsymbol{x})| + (m - 1)(\rho(\boldsymbol{x}) + 1) + n(m - 1) + m$. -/
theorem card_fllBall_one_snocWord {m n : ℕ} (x : Word m (n + 1)) (a : Fin m) :
    (fllBall 1 (snocWord x a)).card +
        (if x (Fin.last n) = a then 0 else lastAltLen (snocWord x a)) =
      (fllBall 1 x).card +
        (if x (Fin.last n) = a then (m - 1) * numRuns x
          else (m - 1) * (numRuns x + 1) + n * (m - 1) + m) := by
  have hpart :
      (fllBall 1 (snocWord x a)).card =
        ∑ b : Fin m, ((Finset.univ : Finset (Word m (n + 1))).filter
          (fun y ↦ snocWord y b ∈ fllBall 1 (snocWord x a))).card := by
    have hbij :
        fllBall 1 (snocWord x a) =
          Finset.biUnion Finset.univ (fun b : Fin m ↦
            ((Finset.univ : Finset (Word m (n + 1))).filter
              (fun y ↦ snocWord y b ∈ fllBall 1 (snocWord x a))).image
              (fun y ↦ snocWord y b)) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter]
      constructor
      · intro hz
        refine ⟨lastSymbol z, initWord z, ?_, snocWord_initWord_lastSymbol z⟩
        rwa [snocWord_initWord_lastSymbol z]
      · rintro ⟨b, y, hy, rfl⟩
        exact hy
    have hdisj :
        ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun b : Fin m ↦
          ((Finset.univ : Finset (Word m (n + 1))).filter
            (fun y ↦ snocWord y b ∈ fllBall 1 (snocWord x a))).image
            (fun y ↦ snocWord y b)) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_image] at hz1 hz2
      rcases hz1 with ⟨y₁, _, rfl⟩
      rcases hz2 with ⟨y₂, _, hEq⟩
      have := congrArg lastSymbol hEq
      simp only [lastSymbol_snocWord] at this
      exact hne this.symm
    conv_lhs => rw [hbij]
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact Finset.card_image_of_injective _ (snocWord_injective b)
  rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hsame :
      ((Finset.univ : Finset (Word m (n + 1))).filter
        (fun y ↦ snocWord y a ∈ fllBall 1 (snocWord x a))) = fllBall 1 x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact snocWord_mem_fllBall_one_same_iff x y a
  rw [hsame]
  by_cases heq : x (Fin.last n) = a
  · simp only [heq, ↓reduceIte, Nat.add_zero]
    have hrest :
        ∀ b ∈ Finset.univ.erase a,
          ((Finset.univ : Finset (Word m (n + 1))).filter
            (fun y ↦ snocWord y b ∈ fllBall 1 (snocWord x a))).card = numRuns x := by
      intro b hb
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hset :
          ((Finset.univ : Finset (Word m (n + 1))).filter
            (fun y ↦ snocWord y b ∈ fllBall 1 (snocWord x a))) =
          deletionSphere 1 (snocWord x a) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          snocWord_mem_fllBall_one_ne_iff x y hba, heq, Ne.symm hba, false_and, or_false]
      rw [hset, card_deletionSphere_one (Nat.succ_pos (n + 1)), numRuns_snocWord]
      simp [heq]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · simp only [heq, ↓reduceIte]
    let b₀ := x (Fin.last n)
    have hb₀_mem : b₀ ∈ Finset.univ.erase a :=
      Finset.mem_erase.mpr ⟨heq, Finset.mem_univ b₀⟩
    rw [← Finset.add_sum_erase _ _ hb₀_mem]
    have hrest :
        ∀ b ∈ (Finset.univ.erase a).erase b₀,
          ((Finset.univ : Finset (Word m (n + 1))).filter
            (fun y ↦ snocWord y b ∈ fllBall 1 (snocWord x a))).card = numRuns x + 1 := by
      intro b hb
      have hbb₀ : b ≠ b₀ := (Finset.mem_erase.mp hb).1
      have hba : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      have hset :
          ((Finset.univ : Finset (Word m (n + 1))).filter
            (fun y ↦ snocWord y b ∈ fllBall 1 (snocWord x a))) =
          deletionSphere 1 (snocWord x a) := by
        ext y
        rw [Finset.mem_filter, snocWord_mem_fllBall_one_ne_iff x y hba]
        have hxb : x (Fin.last n) ≠ b := Ne.symm hbb₀
        simp [hxb]
      rw [hset, card_deletionSphere_one (Nat.succ_pos (n + 1)), numRuns_snocWord]
      simp [heq]
    have hb₀_set :
        ((Finset.univ : Finset (Word m (n + 1))).filter
          (fun y ↦ snocWord y b₀ ∈ fllBall 1 (snocWord x a))) =
        deletionSphere 1 (snocWord x a) ∪ insertionSphere 1 (initWord x) := by
      ext y
      rw [Finset.mem_filter, snocWord_mem_fllBall_one_ne_iff x y heq, Finset.mem_union]
      simp only [Finset.mem_univ, true_and]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem hb₀_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, hb₀_set]
    have hunion := Finset.card_union_add_card_inter
      (deletionSphere 1 (snocWord x a)) (insertionSphere 1 (initWord x))
    have hD1 : (deletionSphere 1 (snocWord x a)).card = numRuns x + 1 := by
      rw [card_deletionSphere_one (Nat.succ_pos (n + 1)), numRuns_snocWord]
      simp [heq]
    have hI1 : (insertionSphere 1 (initWord x)).card = n * (m - 1) + m :=
      card_insertionSphere_one (initWord x)
    have hInter :
        (deletionSphere 1 (snocWord x a) ∩ insertionSphere 1 (initWord x)).card =
          lastAltLen (snocWord x a) :=
      card_deletionSphere_inter_insertionSphere_initWord x a heq
    rw [hD1, hI1, hInter] at hunion
    have hm_ge2 : 2 ≤ m := by
      have ha_lt := a.2
      have hb_lt := b₀.2
      have hne_val : b₀.1 ≠ a.1 := fun h ↦ heq (Fin.ext h)
      omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    have hsub1 : m' + 2 - 1 - 1 = m' := by omega
    have hsub2 : m' + 2 - 1 = m' + 1 := by omega
    rw [hsub1]
    rw [hsub2] at hunion ⊢
    linarith

/-! ### 4. Lemma 2.5 (Sala–Dolecek Formula) -/

/-- Combinatorial form of **Lemma 2.5 (Sala–Dolecek formula)**: for all $m, n \ge 1$ and every
$\boldsymbol{x} \in \mathbb{Z}_m^n$,
$|L_1(\boldsymbol{x})| + \#\mathrm{altSubsegments3}(\boldsymbol{x}) + \rho(\boldsymbol{x})(n + 1)
 = \rho(\boldsymbol{x}) m n + 2$. -/
theorem card_fllBall_one_add_card_altSubsegments3 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x : Word m n) :
    (fllBall 1 x).card + (altSubsegments3 x).card + numRuns x * (n + 1) =
      numRuns x * (m * n) + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k with
  | zero =>
    have huniv : fllBall 1 x = Finset.univ := by
      ext y
      simp only [mem_fllBall_iff, Finset.mem_univ, iff_true]
      exact (fllDist_le_length x y)
    have hcard : (fllBall 1 x).card = m := by
      rw [huniv, Finset.card_univ, Fintype.card_pi]
      simp
    have halt : (altSubsegments3 x).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨p, q⟩ h
      rw [mem_altSubsegments3_iff] at h
      have := h.2.2.1
      omega
    rw [hcard, halt, numRuns_one]
    ring
  | succ k ih =>
    rw [← snocWord_initWord_lastSymbol x]
    set x₀ := initWord x
    set a := lastSymbol x
    have ih₀ := ih x₀
    have hball := card_fllBall_one_snocWord x₀ a
    have halt := card_altSubsegments3_snocWord x₀ a
    have hruns := numRuns_snocWord x₀ a
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hball
    by_cases heq : x₀ (Fin.last k) = a
    · simp only [heq, ↓reduceIte] at hball halt hruns
      rw [hruns]
      ring_nf at ih₀ hball halt ⊢
      linarith
    · simp only [heq, ↓reduceIte] at hball halt hruns
      rw [hruns]
      ring_nf at ih₀ hball halt ⊢
      linarith

/-- **Lemma 2.5 (Sala–Dolecek formula, Eq. (3))**: for all $\boldsymbol{x}
\in \mathbb{Z}_m^n$ ($m, n \ge 1$),
$$|L_1(\boldsymbol{x})| = \rho(\boldsymbol{x})(mn - n - 1) + 2
  - \frac{1}{2}\sum_{i=1}^{a(\boldsymbol{x})} s_i^2
  + \frac{3}{2}\sum_{i=1}^{a(\boldsymbol{x})} s_i - a(\boldsymbol{x}).$$ -/
theorem card_fllBall_one_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Word m n) :
    ((fllBall 1 x).card : ℝ) =
      (numRuns x : ℝ) * ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) + 2 -
        (1 / 2 : ℝ) * (sumAltSegLenSq x : ℝ) +
        (3 / 2 : ℝ) * (sumAltSegLen x : ℝ) - (numAltSegments x : ℝ) := by
  have hcomb :
      ((fllBall 1 x).card : ℝ) + ((altSubsegments3 x).card : ℝ) +
        (numRuns x : ℝ) * ((n : ℝ) + 1) =
      (numRuns x : ℝ) * ((m : ℝ) * (n : ℝ)) + 2 := by
    exact_mod_cast card_fllBall_one_add_card_altSubsegments3 hm hn x
  have hquad := half_sumAltSegLenSq_sub_three_halves x
  linarith

/-- **Upper bound from Lemma 2.5 (line 192)**: for all $\boldsymbol{x} \in \mathbb{Z}_m^n$
($m, n \ge 1$), $|L_1(\boldsymbol{x})| \le \rho(\boldsymbol{x})(mn - n - 1) + 2$. -/
theorem card_fllBall_one_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Word m n) :
    ((fllBall 1 x).card : ℝ) ≤
      (numRuns x : ℝ) * ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) + 2 := by
  have hcomb :
      ((fllBall 1 x).card : ℝ) + ((altSubsegments3 x).card : ℝ) +
        (numRuns x : ℝ) * ((n : ℝ) + 1) =
      (numRuns x : ℝ) * ((m : ℝ) * (n : ℝ)) + 2 := by
    exact_mod_cast card_fllBall_one_add_card_altSubsegments3 hm hn x
  have hpos : (0 : ℝ) ≤ ((altSubsegments3 x).card : ℝ) := Nat.cast_nonneg _
  linarith

end Papers.arxiv_2204_02201
