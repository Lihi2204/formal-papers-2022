module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm",
arXiv:2205.03728 (v1, 2022), https://arxiv.org/abs/2205.03728.
Original paper copyright (c) 2022 Changlong Wu, Mohsen Heidari, Ananth Grama, and
Wojciech Szpankowski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03728.SmoothTruncation
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Sequential Fat-Shattering Covers and M-SOA (`arXiv:2205.03728v1`, Section 3 Part 3 & Appendix F)

Formalizes sequential $\alpha$-fat-shattering trees and numbers (Definition 2 `\label{def2}`),
discretized $1$-shattering numbers (Definition 3 `\label{def3}`), the discretization comparison
lemma (Lemma 9 `\label{lem7}`), the misspecified SOA (M-SOA) algorithm (Algorithm 3
`\label{alg:app}`) and its discretized covering bound (Lemma 10 `\label{lem8}`), and the lifting to
global sequential coverings (Lemma 11 `\label{lem9}` and Lemma 8 `\label{th6}`) from Section 3
and Appendix F of Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
*"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm"* (`arXiv:2205.03728v1`).

## Main declarations

- **Sequential fat-shattering (Definition 2 `\label{def2}`)**:
  `Papers.«arxiv-2205.03728».BinTree`,
  `Papers.«arxiv-2205.03728».IsFatShattered`,
  `Papers.«arxiv-2205.03728».seqFatShatteringNumber`.
- **Discretization & M-SOA covering (Definition 3, Lemmas 9–11, Lemma 8 `\label{th6}`)**:
  `Papers.«arxiv-2205.03728».discretizeGrid`,
  `Papers.«arxiv-2205.03728».discretizePoint`,
  `Papers.«arxiv-2205.03728».discretizeFun`,
  `Papers.«arxiv-2205.03728».discretizeClass`,
  `Papers.«arxiv-2205.03728».IsDiscShattered`,
  `Papers.«arxiv-2205.03728».discShatteringNumber`,
  `Papers.«arxiv-2205.03728».lem7_discShattering_le_fatShattering`,
  `Papers.«arxiv-2205.03728».msoaChoice`,
  `Papers.«arxiv-2205.03728».msoaPredict`,
  `Papers.«arxiv-2205.03728».lem8_discCover_card_le`,
  `Papers.«arxiv-2205.03728».lem9_globalCover_of_discCover`,
  `Papers.«arxiv-2205.03728».th6_globalCover_of_fatShattering`.

## Source correspondence

- `nips22.tex` (`arXiv:2205.03728v1`):
  - `\label{def2}` (lines 974–993): `BinTree`, `IsFatShattered`, `seqFatShatteringNumber`.
  - `\label{def3}` (Appendix F lines 1471–1501): `discretizeGrid`, `discretizeClass`,
    `IsDiscShattered`, `discShatteringNumber`.
  - `\label{lem7}` (Appendix F lines 1505–1522): `lem7_discShattering_le_fatShattering`.
  - `\label{alg:app}` & `\label{lem8}` (Appendix F lines 1532–1621):
    `msoaChoice`, `msoaPredict`, `lem8_discCover_card_le`.
  - `\label{lem9}` & `\label{th6}` / `\label{eq-th6}` (lines 1000–1012, Appendix F lines 1626–1640):
    `lem9_globalCover_of_discCover`, `th6_globalCover_of_fatShattering`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2205_03728

/-! ### 1. Sequential Fat-Shattering Number (Definition 2 `\label{def2}`) -/

/-- A binary tree of depth $d$ with labels in $\alpha$, mapping each depth $k \in \mathrm{Fin}\, d$
and binary path prefix $\epsilon_1^{k} \in \{0, 1\}^k$ to a node label in $\alpha$
(lines 974–976). -/
@[expose] def BinTree (d : ℕ) (α : Type*) : Type _ := (k : Fin d) → (Fin k.1 → Bool) → α

/-- Sequential $\alpha$-fat-shattering of a depth-$d$ tree $\tau$ by $\mathcal{H} \subset
[0, 1]^{\mathcal{X}}$ (lines 977–986): there exists a $[0, 1]$-valued witness tree $\mathbf{s}$
such that every binary sequence $\epsilon \in \{0, 1\}^d$ is realized by some $h \in \mathcal{H}$
with margin $\alpha$ at all depths. -/
@[expose] def IsFatShattered {d : ℕ} {X : Type*} (H : Set (X → ℝ)) (α : ℝ)
    (τ : BinTree d X) : Prop :=
  ∃ s : BinTree d ℝ,
    (∀ (k : Fin d) (eps : Fin k.1 → Bool), s k eps ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ eps : Fin d → Bool, ∃ h ∈ H, ∀ k : Fin d,
      (eps k = false → h (τ k (strictPrefixOf eps k)) ≤ s k (strictPrefixOf eps k) - α) ∧
      (eps k = true → s k (strictPrefixOf eps k) + α ≤ h (τ k (strictPrefixOf eps k)))

lemma isFatShattered_def {d : ℕ} {X : Type*} (H : Set (X → ℝ)) (α : ℝ) (τ : BinTree d X) :
    IsFatShattered H α τ ↔
      ∃ s : BinTree d ℝ,
        (∀ (k : Fin d) (eps : Fin k.1 → Bool), s k eps ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ eps : Fin d → Bool, ∃ h ∈ H, ∀ k : Fin d,
          (eps k = false → h (τ k (strictPrefixOf eps k)) ≤ s k (strictPrefixOf eps k) - α) ∧
          (eps k = true → s k (strictPrefixOf eps k) + α ≤ h (τ k (strictPrefixOf eps k))) :=
  Iff.rfl

/-- Definition 2 (`\label{def2}`, lines 988–993): the sequential $\alpha$-fat-shattering number
$d(\alpha)$ of $\mathcal{H}$, defined as the supremum of depths $d$ for which $\mathcal{H}$
$\alpha$-fat-shatters a depth-$d$ tree. -/
@[expose] noncomputable def seqFatShatteringNumber {X : Type*} (H : Set (X → ℝ)) (α : ℝ) : ℕ :=
  sSup {d : ℕ | ∃ τ : BinTree d X, IsFatShattered H α τ}

lemma seqFatShatteringNumber_def {X : Type*} (H : Set (X → ℝ)) (α : ℝ) :
    seqFatShatteringNumber H α = sSup {d : ℕ | ∃ τ : BinTree d X, IsFatShattered H α τ} := rfl

lemma le_seqFatShatteringNumber {d : ℕ} {X : Type*} {H : Set (X → ℝ)} {α : ℝ}
    (hBdd : BddAbove {n : ℕ | ∃ τ : BinTree n X, IsFatShattered H α τ})
    {τ : BinTree d X} (hτ : IsFatShattered H α τ) :
    d ≤ seqFatShatteringNumber H α := le_csSup hBdd ⟨τ, hτ⟩

/-! ### 2. Discretization, Discretized `1`-Shattering, and Lemma 9 (`\label{lem7}`) -/

/-- Symmetric $2\alpha$-spaced discretization grid
$z_k = \frac{1}{2} + (2k - (\lceil 1/(2\alpha) \rceil - 1))\alpha \in (0, 1)$ for
$k \in \mathrm{Fin}\,\lceil 1/(2\alpha) \rceil$ (Appendix F line 1474). -/
@[expose] noncomputable def discretizeGrid (α : ℝ) (k : Fin (Nat.ceil (1 / (2 * α)))) : ℝ :=
  1 / 2 + (2 * (k.1 : ℝ) - ((Nat.ceil (1 / (2 * α)) : ℝ) - 1)) * α

lemma discretizeGrid_def (α : ℝ) (k : Fin (Nat.ceil (1 / (2 * α)))) :
    discretizeGrid α k = 1 / 2 + (2 * (k.1 : ℝ) - ((Nat.ceil (1 / (2 * α)) : ℝ) - 1)) * α := rfl

lemma discretizeGrid_mem_Ioo {α : ℝ} (hα : 0 < α) (k : Fin (Nat.ceil (1 / (2 * α)))) :
    discretizeGrid α k ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp [discretizeGrid]
  let K := Nat.ceil (1 / (2 * α))
  change 1 / 2 + (2 * (k.1 : ℝ) - ((K : ℝ) - 1)) * α ∈ Set.Ioo (0 : ℝ) 1
  have hKPos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  rcases Nat.eq_or_lt_of_le hKPos with hK1 | hK2
  · have hk0 : k.1 = 0 := by have := k.2; omega
    rw [hk0, ← hK1]; norm_num
  · have hCeilLt : (K : ℝ) < 1 / (2 * α) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hKSubLt : ((K : ℝ) - 1) * α < 1 / 2 := by
      have h1 : (K : ℝ) - 1 < 1 / (2 * α) := by linarith
      have := (lt_div_iff₀ (by positivity : 0 < 2 * α)).mp h1; linarith
    have hkLe : (k.1 : ℝ) ≤ (K : ℝ) - 1 := by
      have : k.1 + 1 ≤ K := k.2
      have : (k.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast this
      linarith
    have hkNonneg : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hLow : -(((K : ℝ) - 1) * α) ≤ (2 * (k.1 : ℝ) - ((K : ℝ) - 1)) * α := by nlinarith
    have hHigh : (2 * (k.1 : ℝ) - ((K : ℝ) - 1)) * α ≤ ((K : ℝ) - 1) * α := by nlinarith
    exact ⟨by linarith, by linarith⟩

lemma discretizeGrid_abs_diff_ge {α : ℝ} (hα : 0 < α)
    {k l : Fin (Nat.ceil (1 / (2 * α)))} (hkl : k ≠ l) :
    2 * α ≤ |discretizeGrid α k - discretizeGrid α l| := by
  dsimp [discretizeGrid]
  have hDiff : (1 / 2 + (2 * (k.1 : ℝ) - ((Nat.ceil (1 / (2 * α)) : ℝ) - 1)) * α) -
      (1 / 2 + (2 * (l.1 : ℝ) - ((Nat.ceil (1 / (2 * α)) : ℝ) - 1)) * α) =
      2 * ((k.1 : ℝ) - (l.1 : ℝ)) * α := by ring
  rw [hDiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hα]
  have hNe : k.1 ≠ l.1 := fun h ↦ hkl (Fin.ext h)
  have hOne : (1 : ℝ) ≤ |(k.1 : ℝ) - (l.1 : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne hNe with hlt | hgt
    · have hLe : (k.1 : ℝ) + 1 ≤ (l.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have hLe : (l.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_pos (by linarith)]; linarith
  nlinarith

lemma discretizeGrid_injective {α : ℝ} (hα : 0 < α) :
    Function.Injective (discretizeGrid α) := by
  intro k l hEq
  by_contra hkl
  have hGe := discretizeGrid_abs_diff_ge hα hkl
  rw [hEq, sub_self, abs_zero] at hGe
  linarith

lemma exists_discretizeGrid_close {α : ℝ} (hα : 0 < α) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : Fin (Nat.ceil (1 / (2 * α))), |y - discretizeGrid α k| ≤ α := by
  set K := Nat.ceil (1 / (2 * α))
  have hKPos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hHalfLe : (1 / 2 : ℝ) ≤ (K : ℝ) * α := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * α)).mp (Nat.le_ceil (1 / (2 * α))); linarith
  let y0 : ℝ := 1 / 2 - (K : ℝ) * α
  have hy0Le : y0 ≤ y := by dsimp [y0]; linarith [hy.1]
  let j := Nat.floor ((y - y0) / (2 * α))
  by_cases hj : j ≤ K - 1
  · refine ⟨⟨j, by omega⟩, ?_⟩; dsimp [discretizeGrid]
    have hLow : (j : ℝ) ≤ (y - y0) / (2 * α) :=
      Nat.floor_le (div_nonneg (by linarith) (by positivity))
    have hHigh : (y - y0) / (2 * α) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : y0 + 2 * (j : ℝ) * α ≤ y := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * α)).mp hLow; linarith
    have h2 : y ≤ y0 + 2 * ((j : ℝ) + 1) * α := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * α)).mp hHigh; linarith
    exact abs_le.mpr ⟨by dsimp [y0] at h1; linarith, by dsimp [y0] at h2; linarith⟩
  · push Not at hj
    refine ⟨⟨K - 1, Nat.sub_lt hKPos Nat.one_pos⟩, ?_⟩; dsimp [discretizeGrid]
    have hKGe : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show K ≤ j by omega)
    have hjLe : (j : ℝ) ≤ (y - y0) / (2 * α) :=
      Nat.floor_le (div_nonneg (by linarith) (by positivity))
    have h1 : y0 + 2 * (K : ℝ) * α ≤ y := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * α)).mp (le_trans hKGe hjLe); linarith
    have hCast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hKPos, Nat.cast_one]
    rw [hCast]; dsimp [y0] at h1
    exact abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.2]⟩

/-- Nearest-grid-point discretization $y \mapsto \arg\min_k |y - z_k|$ (Appendix F line 1479). -/
noncomputable def discretizePoint {α : ℝ} (hα : 0 < α) (y : ℝ) :
    Fin (Nat.ceil (1 / (2 * α))) :=
  Classical.choose
    (Finset.exists_min_image Finset.univ (fun k ↦ |y - discretizeGrid α k|)
      ⟨⟨0, Nat.ceil_pos.mpr (by positivity)⟩, Finset.mem_univ _⟩)

lemma discretizePoint_spec {α : ℝ} (hα : 0 < α) (y : ℝ) (k : Fin (Nat.ceil (1 / (2 * α)))) :
    |y - discretizeGrid α (discretizePoint hα y)| ≤ |y - discretizeGrid α k| :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun k ↦ |y - discretizeGrid α k|)
      ⟨⟨0, Nat.ceil_pos.mpr (by positivity)⟩, Finset.mem_univ _⟩)).2 k (Finset.mem_univ k)

lemma abs_sub_discretizeGrid_discretizePoint_le {α : ℝ} (hα : 0 < α)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |y - discretizeGrid α (discretizePoint hα y)| ≤ α := by
  obtain ⟨k₀, hk₀⟩ := exists_discretizeGrid_close hα hy
  exact le_trans (discretizePoint_spec hα y k₀) hk₀

/-- Discretized hypothesis $h'(x) = \arg\min_k |h(x) - z_k|$ (Appendix F line 1479). -/
@[expose] noncomputable def discretizeFun {X : Type*} {α : ℝ} (hα : 0 < α) (h : X → ℝ) :
    X → Fin (Nat.ceil (1 / (2 * α))) := fun x ↦ discretizePoint hα (h x)

/-- Discretized hypothesis class $\mathcal{H}' = \{h' : h \in \mathcal{H}\}$ at scale $\alpha$. -/
@[expose] noncomputable def discretizeClass {X : Type*} {α : ℝ} (hα : 0 < α) (H : Set (X → ℝ)) :
    Set (X → Fin (Nat.ceil (1 / (2 * α)))) := discretizeFun hα '' H

/-- Discretized $1$-shattering of a depth-$d$ tree $\tau$ by
$\mathcal{H}' \subset [K]^{\mathcal{X}}$ (Appendix F lines 1485–1493): there exists a
$[K]$-valued tree $\mathbf{s}$ such that for every path $\epsilon$, some $h' \in \mathcal{H}'$
satisfies $h'(\tau(\epsilon_1^{t-1})) \le \mathbf{s}(\epsilon_1^{t-1}) - 1$ when $\epsilon_t = 0$
and $\ge \mathbf{s}(\epsilon_1^{t-1}) + 1$ when $\epsilon_t = 1$. -/
@[expose] def IsDiscShattered {d K : ℕ} {X : Type*} (H' : Set (X → Fin K))
    (τ : BinTree d X) : Prop :=
  ∃ s : BinTree d (Fin K),
    ∀ eps : Fin d → Bool, ∃ h' ∈ H', ∀ k : Fin d,
      (eps k = false → (h' (τ k (strictPrefixOf eps k))).1 + 1 ≤ (s k (strictPrefixOf eps k)).1) ∧
      (eps k = true → (s k (strictPrefixOf eps k)).1 + 1 ≤ (h' (τ k (strictPrefixOf eps k))).1)

lemma isDiscShattered_def {d K : ℕ} {X : Type*} (H' : Set (X → Fin K)) (τ : BinTree d X) :
    IsDiscShattered H' τ ↔
      ∃ s : BinTree d (Fin K),
        ∀ eps : Fin d → Bool, ∃ h' ∈ H', ∀ k : Fin d,
          (eps k = false → (h' (τ k (strictPrefixOf eps k))).1 + 1 ≤
            (s k (strictPrefixOf eps k)).1) ∧
          (eps k = true → (s k (strictPrefixOf eps k)).1 + 1 ≤
            (h' (τ k (strictPrefixOf eps k))).1) := Iff.rfl

/-- Definition 3 (`\label{def3}`, Appendix F lines 1496–1501): the discretized $1$-shattering
number $\mathbf{FAT}_1(\mathcal{H}')$, equal to $\sup \{d : \mathcal{H}'\text{ }1\text{-shatters
some depth-}d\text{ tree}\}$ when $\mathcal{H}'$ is nonempty, and $\bot$ (`-1`) when
$\mathcal{H}'$ is empty. -/
noncomputable def discShatteringNumber {K : ℕ} {X : Type*} (H' : Set (X → Fin K)) : WithBot ℕ := by
  classical
  exact if H'.Nonempty then ↑(sSup {d : ℕ | ∃ τ : BinTree d X, IsDiscShattered H' τ}) else ⊥

/-- Lemma 9 (`\label{lem7}`, Appendix F lines 1505–1522): if the discretized class $\mathcal{H}'$
at scale $\alpha > 0$ $1$-shatters a tree $\tau$, then $\mathcal{H}$ $\alpha$-fat-shatters
$\tau$. -/
theorem lem7_discShattering_le_fatShattering {d : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α)
    {τ : BinTree d X} (hDisc : IsDiscShattered (discretizeClass hα H) τ) :
    IsFatShattered H α τ := by
  obtain ⟨s, hs⟩ := hDisc
  have hNodeMem : ∀ (k : Fin d) (p : Fin k.1 → Bool),
      discretizeGrid α (s k p) ∈ Set.Icc (0 : ℝ) 1 :=
    fun k p ↦ Set.Ioo_subset_Icc_self (discretizeGrid_mem_Ioo hα (s k p))
  refine ⟨fun k p ↦ discretizeGrid α (s k p), hNodeMem, fun eps ↦ ?_⟩
  obtain ⟨_, ⟨h, hhH, rfl⟩, hPath⟩ := hs eps
  refine ⟨h, hhH, fun k ↦ ?_⟩
  let xNode := τ k (strictPrefixOf eps k); let sNode := s k (strictPrefixOf eps k)
  let lNode := discretizePoint hα (h xNode)
  have hClose : |h xNode - discretizeGrid α lNode| ≤ α :=
    abs_sub_discretizeGrid_discretizePoint_le hα (hH_bound h hhH xNode)
  have hMin : |h xNode - discretizeGrid α lNode| ≤ |h xNode - discretizeGrid α sNode| :=
    discretizePoint_spec hα (h xNode) sNode
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hLeReal : (lNode.1 : ℝ) + 1 ≤ (sNode.1 : ℝ) := by exact_mod_cast (hPath k).1 h0
    have hGridDiff : discretizeGrid α lNode + 2 * α ≤ discretizeGrid α sNode := by
      dsimp [discretizeGrid]; nlinarith
    have hSq : |h xNode - discretizeGrid α lNode| ≤ discretizeGrid α sNode - h xNode := by
      refine le_trans hMin ?_
      have hLt : h xNode < discretizeGrid α sNode := by have := (abs_le.mp hClose).2; linarith
      rw [abs_of_neg (sub_neg.mpr hLt)]; linarith
    have := (abs_le.mp hSq).2; linarith
  · have hGeReal : (sNode.1 : ℝ) + 1 ≤ (lNode.1 : ℝ) := by exact_mod_cast (hPath k).2 h1
    have hGridDiff : discretizeGrid α sNode + 2 * α ≤ discretizeGrid α lNode := by
      dsimp [discretizeGrid]; nlinarith
    have hSq : |h xNode - discretizeGrid α lNode| ≤ h xNode - discretizeGrid α sNode := by
      refine le_trans hMin ?_
      have hGt : discretizeGrid α sNode < h xNode := by have := (abs_le.mp hClose).1; linarith
      rw [abs_of_pos (sub_pos.mpr hGt)]
    have := (abs_le.mp hSq).1; linarith

/-! ### 3. M-SOA (`\label{alg:app}`) and Discretized Covering Bound (Lemma 10 `\label{lem8}`) -/

/-- Consistent subclass $\mathcal{H}^*_{(x, k)} = \{h \in \mathcal{H}^* : h(x) = k\}$ in Step 4 of
M-SOA (`\label{alg:app}`, line 1541). -/
def restrictHyp {K : ℕ} {X : Type*} (S : Set (X → Fin K)) (x : X) (k : Fin K) :
    Set (X → Fin K) := {h ∈ S | h x = k}

/-- Step 5 of M-SOA (`\label{alg:app}`, line 1543): choose $\hat{y} \in \mathrm{Fin}\, K$
maximizing $\mathbf{FAT}_1(\mathcal{H}^*_{(x, k)})$. -/
noncomputable def msoaChoice {K : ℕ} {X : Type*} (hK : 0 < K)
    (S : Set (X → Fin K)) (x : X) : Fin K :=
  Classical.choose
    (Finset.exists_max_image Finset.univ
      (fun k : Fin K ↦ discShatteringNumber (restrictHyp S x k)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩)

lemma msoaChoice_spec {K : ℕ} {X : Type*} (hK : 0 < K)
    (S : Set (X → Fin K)) (x : X) (k : Fin K) :
    discShatteringNumber (restrictHyp S x k) ≤
      discShatteringNumber (restrictHyp S x (msoaChoice hK S x)) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ
      (fun k : Fin K ↦ discShatteringNumber (restrictHyp S x k))
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩)).2 k (Finset.mem_univ k)

/-- Running version space $\mathcal{H}^*$ of M-SOA (Algorithm 3 `\label{alg:app}`, lines 1537–1550)
after processing the first $n \le T$ pairs $(x_t, y_t)$. -/
noncomputable def msoaState {T K : ℕ} {X : Type*} (hK : 0 < K)
    (H₀ : Set (X → Fin K)) (x : Fin T → X) (y : Fin T → Fin K) :
    {n : ℕ} → n ≤ T → Set (X → Fin K)
  | 0, _ => H₀
  | m + 1, hm =>
    let S := msoaState hK H₀ x y (Nat.le_of_succ_le hm); let t : Fin T := ⟨m, hm⟩
    let ŷ := msoaChoice hK S (x t)
    if 2 ≤ Int.natAbs ((ŷ.1 : ℤ) - (y t).1) then restrictHyp S (x t) (y t) else S

/-- Prediction $\hat{y}_t$ produced by M-SOA (Algorithm 3 `\label{alg:app}`, line 1543) at round
$t \in \mathrm{Fin}\, T$. -/
noncomputable def msoaPredict {T K : ℕ} {X : Type*} (hK : 0 < K)
    (H₀ : Set (X → Fin K)) (x : Fin T → X) (y : Fin T → Fin K) (t : Fin T) : Fin K :=
  msoaChoice hK (msoaState hK H₀ x y t.2.le) (x t)

private lemma msoaState_mem {T K : ℕ} {X : Type*} (hK : 0 < K)
    {H₀ : Set (X → Fin K)} {x : Fin T → X} {hStar : X → Fin K} (hh : hStar ∈ H₀) :
    ∀ {n : ℕ} (hn : n ≤ T), hStar ∈ msoaState hK H₀ x (fun t ↦ hStar (x t)) hn
  | 0, _ => hh
  | m + 1, hm => by
    dsimp [msoaState]; split_ifs
    · exact ⟨msoaState_mem hK hh (Nat.le_of_succ_le hm), rfl⟩
    · exact msoaState_mem hK hh (Nat.le_of_succ_le hm)

private lemma discShatteringNumber_eq_coe_of_nonempty {K : ℕ} {X : Type*}
    {S : Set (X → Fin K)} (hS : S.Nonempty) :
    discShatteringNumber S = ↑(sSup {d : ℕ | ∃ τ : BinTree d X, IsDiscShattered S τ}) := by
  classical
  simp [discShatteringNumber, hS]

private lemma msoa_mistake_drops_fat {K d : ℕ} {X : Type*} (hK : 0 < K)
    {S : Set (X → Fin K)} (hDim : ∀ (d' : ℕ) (τ : BinTree d' X), IsDiscShattered S τ → d' ≤ d)
    {x : X} {y : Fin K} (hyNe : (restrictHyp S x y).Nonempty)
    (hMistake : 2 ≤ Int.natAbs (((msoaChoice hK S x).1 : ℤ) - (y.1 : ℤ))) :
    1 ≤ d ∧ ∀ (d' : ℕ) (τ : BinTree d' X), IsDiscShattered (restrictHyp S x y) τ → d' ≤ d - 1 := by
  have hNoDepthD : ¬ ∃ τ₀ : BinTree d X, IsDiscShattered (restrictHyp S x y) τ₀ := by
    rintro ⟨τ₀, hτ₀⟩
    have hSubDim : ∀ {z : Fin K} (n : ℕ) (τ : BinTree n X),
        IsDiscShattered (restrictHyp S x z) τ → n ≤ d := fun n τ ⟨s, hs⟩ ↦
      hDim n τ ⟨s, fun eps ↦ let ⟨h', hh', hP⟩ := hs eps; ⟨h', hh'.1, hP⟩⟩
    have hLeSupY : d ≤ sSup {n : ℕ | ∃ τ : BinTree n X, IsDiscShattered (restrictHyp S x y) τ} :=
      le_csSup ⟨d, fun n ⟨τ, hτ⟩ ↦ hSubDim n τ hτ⟩ ⟨τ₀, hτ₀⟩
    let ŷ := msoaChoice hK S x
    have hChoiceGe := msoaChoice_spec hK S x y
    rw [discShatteringNumber_eq_coe_of_nonempty hyNe] at hChoiceGe
    have hŷNe : (restrictHyp S x ŷ).Nonempty := by
      by_contra hEmpty
      rw [Set.not_nonempty_iff_eq_empty] at hEmpty
      have hBot : discShatteringNumber (restrictHyp S x ŷ) = ⊥ := by
        classical
        simp [discShatteringNumber, hEmpty]
      rw [hBot] at hChoiceGe
      exact not_le_of_gt (WithBot.bot_lt_coe _) hChoiceGe
    rw [discShatteringNumber_eq_coe_of_nonempty hŷNe] at hChoiceGe
    have hMemSup : sSup {n : ℕ | ∃ τ : BinTree n X, IsDiscShattered (restrictHyp S x ŷ) τ} ∈
        {n : ℕ | ∃ τ : BinTree n X, IsDiscShattered (restrictHyp S x ŷ) τ} := by
      apply Nat.sSup_mem
      · obtain ⟨h₀, hh₀⟩ := hŷNe
        exact ⟨0, ⟨fun k _ ↦ Fin.elim0 k,
          ⟨fun k _ ↦ Fin.elim0 k, fun _ ↦ ⟨h₀, hh₀, fun k ↦ Fin.elim0 k⟩⟩⟩⟩
      · exact ⟨d, fun n ⟨τ, hτ⟩ ↦ hSubDim n τ hτ⟩
    obtain ⟨τ₁, hτ₁⟩ := hMemSup
    have hDLeSup1 : d ≤ sSup {n : ℕ | ∃ τ : BinTree n X, IsDiscShattered (restrictHyp S x ŷ) τ} :=
      le_trans hLeSupY (WithBot.coe_le_coe.mp hChoiceGe)
    let τ₁' : BinTree d X := fun k p ↦ τ₁ ⟨k.1, Nat.lt_of_lt_of_le k.2 hDLeSup1⟩ p
    have hτ₁' : IsDiscShattered (restrictHyp S x ŷ) τ₁' := by
      obtain ⟨s₁, hs₁⟩ := hτ₁
      refine ⟨fun k p ↦ s₁ ⟨k.1, Nat.lt_of_lt_of_le k.2 hDLeSup1⟩ p, fun eps ↦ ?_⟩
      let epsExt : Fin (sSup {n : ℕ | ∃ τ : BinTree n X, IsDiscShattered (restrictHyp S x ŷ) τ}) →
          Bool := fun j ↦ if hj : j.1 < d then eps ⟨j.1, hj⟩ else false
      obtain ⟨h', hh', hP⟩ := hs₁ epsExt
      refine ⟨h', hh', fun k ↦ ?_⟩
      have hkEq : epsExt ⟨k.1, Nat.lt_of_lt_of_le k.2 hDLeSup1⟩ = eps k := by simp [epsExt, k.2]
      have hPref : strictPrefixOf epsExt ⟨k.1, Nat.lt_of_lt_of_le k.2 hDLeSup1⟩ =
          strictPrefixOf eps k := by
        ext ⟨u, hu⟩
        have huD : u < d := Nat.lt_trans hu k.2
        change (if hj : u < d then eps ⟨u, hj⟩ else false) = eps ⟨u, huD⟩
        simp [huD]
      have hStep := hP ⟨k.1, Nat.lt_of_lt_of_le k.2 hDLeSup1⟩; rwa [hkEq, hPref] at hStep
    let kMid : Fin K := ⟨(ŷ.1 + y.1) / 2, by have := ŷ.2; have := y.2; omega⟩
    have hCombine : ∀ {yL yR : Fin K} {τL τR : BinTree d X},
        yL.1 + 1 ≤ kMid.1 → kMid.1 + 1 ≤ yR.1 →
        IsDiscShattered (restrictHyp S x yL) τL →
        IsDiscShattered (restrictHyp S x yR) τR → False := by
      intro yL yR τL τR hLow hHigh ⟨sL, hsL⟩ ⟨sR, hsR⟩
      let τRoot : BinTree (d + 1) X := fun k p ↦
        if hk : k.1 = 0 then x
        else
          let j : Fin d := ⟨k.1 - 1, by omega⟩
          let pTail : Fin j.1 → Bool := fun u ↦ p ⟨u.1 + 1, Nat.add_lt_of_lt_sub u.2⟩
          if p ⟨0, Nat.pos_of_ne_zero hk⟩ then τR j pTail else τL j pTail
      let sRoot : BinTree (d + 1) (Fin K) := fun k p ↦
        if hk : k.1 = 0 then kMid
        else
          let j : Fin d := ⟨k.1 - 1, by omega⟩
          let pTail : Fin j.1 → Bool := fun u ↦ p ⟨u.1 + 1, Nat.add_lt_of_lt_sub u.2⟩
          if p ⟨0, Nat.pos_of_ne_zero hk⟩ then sR j pTail else sL j pTail
      have hRootShat : IsDiscShattered S τRoot := by
        refine ⟨sRoot, fun eps ↦ ?_⟩
        by_cases h0 : eps 0 = false
        · obtain ⟨h', hh', hP⟩ := hsL (Fin.tail eps)
          refine ⟨h', hh'.1, fun k ↦ ?_⟩
          by_cases hk : k.1 = 0
          · refine ⟨fun _ ↦ ?_, fun h1 ↦ by
              have : k = 0 := Fin.ext hk; subst this; simp [h0] at h1⟩
            dsimp [τRoot, sRoot]; simp only [hk, ↓reduceDIte]; rw [hh'.2]; exact hLow
          · let j : Fin d := ⟨k.1 - 1, by omega⟩
            have hEps0 : strictPrefixOf eps k ⟨0, Nat.pos_of_ne_zero hk⟩ = false := h0
            have hStep := hP j
            have hTailEps : Fin.tail eps j = eps k := by
              dsimp [Fin.tail]; congr 1; ext; simp only [Fin.val_succ, j]; omega
            rw [hTailEps] at hStep
            dsimp [τRoot, sRoot]; simp only [hk, ↓reduceDIte, hEps0, Bool.false_eq_true, ↓reduceIte]
            exact hStep
        · have h0t : eps 0 = true := by cases h : eps 0 <;> simp_all
          obtain ⟨h', hh', hP⟩ := hsR (Fin.tail eps)
          refine ⟨h', hh'.1, fun k ↦ ?_⟩
          by_cases hk : k.1 = 0
          · refine ⟨fun hf ↦ by
              have : k = 0 := Fin.ext hk; subst this; simp [h0t] at hf, fun _ ↦ ?_⟩
            dsimp [τRoot, sRoot]; simp only [hk, ↓reduceDIte]; rw [hh'.2]; exact hHigh
          · let j : Fin d := ⟨k.1 - 1, by omega⟩
            have hEps0 : strictPrefixOf eps k ⟨0, Nat.pos_of_ne_zero hk⟩ = true := h0t
            have hStep := hP j
            have hTailEps : Fin.tail eps j = eps k := by
              dsimp [Fin.tail]; congr 1; ext; simp only [Fin.val_succ, j]; omega
            rw [hTailEps] at hStep
            dsimp [τRoot, sRoot]; simp only [hk, ↓reduceDIte, hEps0, ↓reduceIte]; exact hStep
      have := hDim (d + 1) τRoot hRootShat; omega
    have hBranch : (ŷ.1 + 2 ≤ y.1 ∧ (ŷ.1 + 1 ≤ kMid.1 ∧ kMid.1 + 1 ≤ y.1)) ∨
        (y.1 + 2 ≤ ŷ.1 ∧ (y.1 + 1 ≤ kMid.1 ∧ kMid.1 + 1 ≤ ŷ.1)) := by dsimp [kMid]; omega
    rcases hBranch with ⟨_, hLow, hHigh⟩ | ⟨_, hLow, hHigh⟩
    · exact hCombine hLow hHigh hτ₁' hτ₀
    · exact hCombine hLow hHigh hτ₀ hτ₁'
  have hdPos : 1 ≤ d := by
    by_contra hd0; have hdEq : d = 0 := by omega
    subst hdEq; obtain ⟨h₀, hh₀⟩ := hyNe
    exact hNoDepthD ⟨fun k _ ↦ Fin.elim0 k,
      ⟨fun k _ ↦ Fin.elim0 k, fun _ ↦ ⟨h₀, hh₀, fun k ↦ Fin.elim0 k⟩⟩⟩
  refine ⟨hdPos, fun d' τ hτ ↦ ?_⟩
  have hLeD : d' ≤ d := hDim d' τ (by
    obtain ⟨s, hs⟩ := hτ; exact ⟨s, fun eps ↦ let ⟨h', hh', hP⟩ := hs eps; ⟨h', hh'.1, hP⟩⟩)
  by_cases hEq : d' = d
  · subst hEq; exact absurd ⟨τ, hτ⟩ hNoDepthD
  · omega

private lemma msoa_mistake_count_le {T K d : ℕ} {X : Type*} (hK : 0 < K)
    {H₀ : Set (X → Fin K)} (hDim : ∀ (d' : ℕ) (τ : BinTree d' X), IsDiscShattered H₀ τ → d' ≤ d)
    (x : Fin T → X) {hStar : X → Fin K} (hh : hStar ∈ H₀) :
    (Finset.univ.filter (fun t : Fin T ↦
      2 ≤ Int.natAbs (((msoaPredict hK H₀ x (fun s ↦ hStar (x s)) t).1 : ℤ) -
        ((hStar (x t)).1 : ℤ)))).card ≤ d := by
  let y : Fin T → Fin K := fun t ↦ hStar (x t)
  have hInv : ∀ (n : ℕ) (hn : n ≤ T), ∃ dRem : ℕ,
      dRem + (Finset.univ.filter (fun t : Fin T ↦ t.1 < n ∧
        2 ≤ Int.natAbs (((msoaPredict hK H₀ x y t).1 : ℤ) - ((y t).1 : ℤ)))).card ≤ d ∧
      ∀ (d' : ℕ) (τ : BinTree d' X), IsDiscShattered (msoaState hK H₀ x y hn) τ → d' ≤ dRem := by
    intro n; induction n with
    | zero => intro hn; exact ⟨d, by simp, hDim⟩
    | succ m ih =>
      intro hm
      obtain ⟨dRem, hCount, hDimRem⟩ := ih (Nat.le_of_succ_le hm)
      let t : Fin T := ⟨m, hm⟩
      let S := msoaState hK H₀ x y (Nat.le_of_succ_le hm)
      let ŷ := msoaChoice hK S (x t)
      have hFilterSplit :
          Finset.univ.filter (fun s : Fin T ↦ s.1 < m + 1 ∧
            2 ≤ Int.natAbs (((msoaPredict hK H₀ x y s).1 : ℤ) - ((y s).1 : ℤ))) =
          (if 2 ≤ Int.natAbs ((ŷ.1 : ℤ) - ((y t).1 : ℤ)) then {t} else ∅) ∪
            Finset.univ.filter (fun s : Fin T ↦ s.1 < m ∧
              2 ≤ Int.natAbs (((msoaPredict hK H₀ x y s).1 : ℤ) - ((y s).1 : ℤ))) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hst : s = t
        · subst hst
          have hmLt : t.1 < m + 1 := Nat.lt_succ_self m
          have hNotLt : ¬ t.1 < m := lt_irrefl m
          have hPredEq : msoaPredict hK H₀ x y t = ŷ := rfl
          simp only [hmLt, true_and, hNotLt, false_and, or_false, hPredEq]
          split_ifs with hM <;> simp [hM]
        · have hsNe : s.1 ≠ m := fun h ↦ hst (Fin.ext h)
          have hLtIff : s.1 < m + 1 ↔ s.1 < m := by omega
          split_ifs <;> simp [hst, hLtIff]
      by_cases hMist : 2 ≤ Int.natAbs ((ŷ.1 : ℤ) - ((y t).1 : ℤ))
      · obtain ⟨hdPos, hDrop⟩ := msoa_mistake_drops_fat hK hDimRem
          ⟨hStar, msoaState_mem hK hh (Nat.le_of_succ_le hm), rfl⟩ hMist
        refine ⟨dRem - 1, ?_, ?_⟩
        · simp only [hFilterSplit, hMist, ↓reduceIte, Finset.singleton_union]
          have hNotMem : t ∉ Finset.univ.filter (fun s : Fin T ↦ s.1 < m ∧
              2 ≤ Int.natAbs (((msoaPredict hK H₀ x y s).1 : ℤ) - ((y s).1 : ℤ))) := by simp [t]
          rw [Finset.card_insert_of_notMem hNotMem]; omega
        · simpa [msoaState, hMist, S, t, ŷ] using hDrop
      · refine ⟨dRem, ?_, ?_⟩
        · rw [hFilterSplit]; simp only [hMist, ↓reduceIte, Finset.empty_union]; exact hCount
        · simpa [msoaState, hMist, S, t, ŷ] using hDimRem
  obtain ⟨dRem, hFinal, _⟩ := hInv T le_rfl
  have hUniv : Finset.univ.filter (fun t : Fin T ↦
      2 ≤ Int.natAbs (((msoaPredict hK H₀ x y t).1 : ℤ) - ((y t).1 : ℤ))) =
      Finset.univ.filter (fun t : Fin T ↦ t.1 < T ∧
        2 ≤ Int.natAbs (((msoaPredict hK H₀ x y t).1 : ℤ) - ((y t).1 : ℤ))) := by ext t; simp
  rw [hUniv]; omega

private noncomputable def msoaSimState {T K : ℕ} {X : Type*} (hK : 0 < K)
    (H₀ : Set (X → Fin K)) (I : Finset (Fin T)) (c : Fin T → Fin K)
    (x : Fin T → X) : {n : ℕ} → n ≤ T → Set (X → Fin K)
  | 0, _ => H₀
  | m + 1, hm =>
    let S := msoaSimState hK H₀ I c x (Nat.le_of_succ_le hm); let t : Fin T := ⟨m, hm⟩
    if t ∈ I then restrictHyp S (x t) (c t) else S

private noncomputable def msoaSimFun {T K : ℕ} {X : Type*} (hK : 0 < K)
    (H₀ : Set (X → Fin K)) (I : Finset (Fin T)) (c : Fin T → Fin K)
    (t : Fin T) (xPref : Fin (t.1 + 1) → X) : Fin K :=
  if t ∈ I then c t
  else
    let xExt : Fin T → X := fun s ↦
      if hs : s.1 < t.1 + 1 then xPref ⟨s.1, hs⟩ else xPref (Fin.last t.1)
    msoaChoice hK (msoaSimState hK H₀ I c xExt t.2.le) (xPref (Fin.last t.1))

private lemma msoaSimState_congr_prefix {T K : ℕ} {X : Type*} (hK : 0 < K)
    (H₀ : Set (X → Fin K)) (I : Finset (Fin T)) (c : Fin T → Fin K)
    (x₁ x₂ : Fin T → X) :
    ∀ {n : ℕ} (hn : n ≤ T), (∀ s : Fin T, s.1 < n → x₁ s = x₂ s) →
      msoaSimState hK H₀ I c x₁ hn = msoaSimState hK H₀ I c x₂ hn
  | 0, _, _ => rfl
  | m + 1, hm, hPref => by
    dsimp [msoaSimState]
    rw [msoaSimState_congr_prefix hK H₀ I c x₁ x₂ (Nat.le_of_succ_le hm)
      (fun s hs ↦ hPref s (Nat.lt_succ_of_lt hs)), hPref ⟨m, hm⟩ (Nat.lt_succ_self m)]

private lemma msoaSimState_eq_msoaState {T K : ℕ} {X : Type*} (hK : 0 < K)
    (H₀ : Set (X → Fin K)) (x : Fin T → X) (y : Fin T → Fin K) :
    let I := Finset.univ.filter (fun t : Fin T ↦
      2 ≤ Int.natAbs (((msoaPredict hK H₀ x y t).1 : ℤ) - ((y t).1 : ℤ)))
    let c : Fin T → Fin K := fun t ↦ if t ∈ I then y t else ⟨0, hK⟩
    ∀ {n : ℕ} (hn : n ≤ T), msoaSimState hK H₀ I c x hn = msoaState hK H₀ x y hn
  | 0, _ => rfl
  | m + 1, hm => by
    dsimp only [msoaSimState, msoaState]
    rw [msoaSimState_eq_msoaState hK H₀ x y (Nat.le_of_succ_le hm)]
    let t : Fin T := ⟨m, hm⟩
    have hMemIff : t ∈ Finset.univ.filter (fun s : Fin T ↦
        2 ≤ Int.natAbs (((msoaPredict hK H₀ x y s).1 : ℤ) - ((y s).1 : ℤ))) ↔
        2 ≤ Int.natAbs (((msoaChoice hK (msoaState hK H₀ x y (Nat.le_of_succ_le hm))
          (x t)).1 : ℤ) - ((y t).1 : ℤ)) :=
      ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩⟩
    by_cases hMist : 2 ≤ Int.natAbs (((msoaChoice hK
        (msoaState hK H₀ x y (Nat.le_of_succ_le hm)) (x t)).1 : ℤ) - ((y t).1 : ℤ))
    · have htI := hMemIff.mpr hMist; simp [htI, hMist, t]
    · have htNotI : t ∉ Finset.univ.filter (fun s : Fin T ↦
          2 ≤ Int.natAbs (((msoaPredict hK H₀ x y s).1 : ℤ) - ((y s).1 : ℤ))) :=
        fun h ↦ hMist (hMemIff.mp h)
      simp [htNotI, hMist, t]

private lemma sum_choose_mul_pow_le_mul_pow {T K d : ℕ} (hT : 1 ≤ T) (hK : 2 ≤ K) :
    ∑ t ∈ Finset.range (d + 1), Nat.choose T t * K ^ t ≤ (T * K) ^ (d + 1) := by
  have hTK2 : 2 ≤ T * K := by nlinarith
  have hChooseLePow : ∀ T t : ℕ, Nat.choose T t ≤ T ^ t := by
    intro T; induction T with
    | zero => intro t; cases t <;> simp
    | succ T' ih =>
      intro t; rcases t with _ | _ | s
      · simp
      · simp
      · rw [Nat.choose_succ_succ]
        have h1 : T' ^ (s + 1) ≤ (T' + 1) ^ (s + 1) := Nat.pow_le_pow_left (Nat.le_succ T') _
        have h2 : T' ^ (s + 2) ≤ T' * (T' + 1) ^ (s + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_left T' h1
        calc
          Nat.choose T' (s + 1) + Nat.choose T' (s + 2) ≤ T' ^ (s + 1) + T' ^ (s + 2) :=
            Nat.add_le_add (ih (s + 1)) (ih (s + 2))
          _ ≤ (T' + 1) ^ (s + 1) + T' * (T' + 1) ^ (s + 1) := Nat.add_le_add h1 h2
          _ = (T' + 1) ^ (s + 2) := by ring
  induction d with
  | zero => simp; omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hTerm : Nat.choose T (m + 1) * K ^ (m + 1) ≤ (T * K) ^ (m + 1) := by
      calc
        Nat.choose T (m + 1) * K ^ (m + 1) ≤ T ^ (m + 1) * K ^ (m + 1) :=
          Nat.mul_le_mul_right _ (hChooseLePow T (m + 1))
        _ = (T * K) ^ (m + 1) := (Nat.mul_pow T K (m + 1)).symm
    calc
      ∑ t ∈ Finset.range (m + 1), Nat.choose T t * K ^ t +
          Nat.choose T (m + 1) * K ^ (m + 1) ≤
        (T * K) ^ (m + 1) + (T * K) ^ (m + 1) := Nat.add_le_add ih hTerm
      _ = 2 * (T * K) ^ (m + 1) := by ring
      _ ≤ (T * K) * (T * K) ^ (m + 1) := Nat.mul_le_mul_right _ hTK2
      _ = (T * K) ^ (m + 2) := by ring

/-- Lemma 10 (`\label{lem8}`, Appendix F lines 1573–1621): if the discretized $1$-shattering
number of $\mathcal{H}' \subset [K]^{\mathcal{X}}$ is at most $d$, then there exists a finite
sequential $1$-covering set $\mathcal{G}$ of $\mathcal{H}'$ over horizon $T$ with
$$|\mathcal{G}| \le \sum_{t=0}^d \binom{T}{t} K^t \le (T K)^{d + 1}.$$ -/
theorem lem8_discCover_card_le {T K d : ℕ} {X : Type*} (hK : 0 < K)
    {H' : Set (X → Fin K)} (hDim : ∀ (d' : ℕ) (τ : BinTree d' X), IsDiscShattered H' τ → d' ≤ d) :
    ∃ G : Finset ((t : Fin T) → (Fin (t.1 + 1) → X) → Fin K),
      G.Nonempty ∧
      (∀ (x : Fin T → X), ∀ h' ∈ H', ∃ g ∈ G, ∀ t : Fin T,
        Int.natAbs (((h' (x t)).1 : ℤ) - ((g t (prefixOf x t)).1 : ℤ)) ≤ 1) ∧
      G.card ≤ ∑ t ∈ Finset.range (d + 1), Nat.choose T t * K ^ t ∧
      (1 ≤ T → 2 ≤ K → G.card ≤ (T * K) ^ (d + 1)) := by
  classical
  let Subsets := (Finset.univ : Finset (Fin T)).powerset.filter (fun I ↦ I.card ≤ d)
  let Idx := Σ I : Subsets, (I.1 → Fin K)
  let G : Finset ((t : Fin T) → (Fin (t.1 + 1) → X) → Fin K) :=
    Finset.univ.image fun p : Idx ↦
      msoaSimFun hK H' p.1.1 (fun t ↦ if ht : t ∈ p.1.1 then p.2 ⟨t, ht⟩ else ⟨0, hK⟩)
  have hGNe : G.Nonempty := by
    let p₀ : Idx :=
      ⟨⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Nat.zero_le _⟩⟩,
       fun i ↦ absurd i.2 (Finset.notMem_empty i.1)⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p₀)⟩
  have hCardIdx : Fintype.card Idx = ∑ t ∈ Finset.range (d + 1), Nat.choose T t * K ^ t := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hPart : (∑ I : Subsets, K ^ (I : Finset (Fin T)).card) =
        ∑ t ∈ Finset.range (d + 1),
          ∑ I ∈ Subsets.filter (fun I : Finset (Fin T) ↦ I.card = t), K ^ I.card := by
      rw [Finset.sum_coe_sort Subsets (fun I : Finset (Fin T) ↦ K ^ I.card), ← Finset.sum_biUnion]
      · congr 1; ext I
        simp only [Subsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.mem_biUnion, Finset.mem_range]
        exact ⟨fun hle ↦ ⟨I.card, Nat.lt_succ_of_le hle, hle, rfl⟩, fun ⟨_, _, hle, _⟩ ↦ hle⟩
      · exact fun i _ j _ hij ↦ Finset.disjoint_filter.mpr fun I _ h1 h2 ↦ hij (h1.symm.trans h2)
    rw [hPart]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htLe : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hFilterEq : Subsets.filter (fun I : Finset (Fin T) ↦ I.card = t) =
        (Finset.univ : Finset (Fin T)).powersetCard t := by
      ext I
      simp only [Subsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_powersetCard]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ htLe, h⟩⟩
    rw [hFilterEq, Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hCardLe : G.card ≤ ∑ t ∈ Finset.range (d + 1), Nat.choose T t * K ^ t :=
    hCardIdx ▸ Finset.card_image_le
  refine ⟨G, hGNe, ?_, hCardLe,
    fun hT hK2 ↦ le_trans hCardLe (sum_choose_mul_pow_le_mul_pow hT hK2)⟩
  intro x h' hh'
  let y : Fin T → Fin K := fun t ↦ h' (x t)
  let I : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦
    2 ≤ Int.natAbs (((msoaPredict hK H' x y t).1 : ℤ) - ((y t).1 : ℤ)))
  let ISub : Subsets := ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
    msoa_mistake_count_le hK hDim x hh'⟩⟩
  let p : Idx := ⟨ISub, fun t ↦ y t.1⟩
  refine ⟨msoaSimFun hK H' I (fun t ↦ if ht : t ∈ I then y t else ⟨0, hK⟩), ?_, fun t ↦ ?_⟩
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  · dsimp [msoaSimFun]
    by_cases htI : t ∈ I
    · simp [htI, y]
    · simp only [htI, ↓reduceIte]
      set xExt : Fin T → X := fun s ↦
        if hs : s.1 < t.1 + 1 then prefixOf x t ⟨s.1, hs⟩ else prefixOf x t (Fin.last t.1)
      have hPrefEq : ∀ s : Fin T, s.1 < t.1 → xExt s = x s := by
        intro s hs
        have hs1 : s.1 < t.1 + 1 := Nat.lt_succ_of_lt hs
        change (if hs' : s.1 < t.1 + 1 then prefixOf x t ⟨s.1, hs'⟩ else _) = x s
        simp [hs1]; rfl
      have hStateEq : msoaSimState hK H' I
          (fun s ↦ if hs : s ∈ I then y s else ⟨0, hK⟩) xExt t.2.le =
          msoaState hK H' x y t.2.le := by
        rw [msoaSimState_congr_prefix hK H' I _ xExt x t.2.le hPrefEq]
        exact msoaSimState_eq_msoaState hK H' x y t.2.le
      have hPredEq :
          msoaChoice hK (msoaSimState hK H' I
            (fun s ↦ if hs : s ∈ I then y s else ⟨0, hK⟩) xExt t.2.le)
            (prefixOf x t (Fin.last t.1)) = msoaPredict hK H' x y t := by rw [hStateEq]; rfl
      have hNotMist : ¬ 2 ≤ Int.natAbs (((msoaPredict hK H' x y t).1 : ℤ) - ((y t).1 : ℤ)) := by
        simpa [I] using htI
      have hGoal : Int.natAbs (((h' (x t)).1 : ℤ) - ((msoaPredict hK H' x y t).1 : ℤ)) ≤ 1 := by
        dsimp [y] at hNotMist ⊢; omega
      have hGoal2 : Int.natAbs (((h' (x t)).1 : ℤ) -
          ((msoaChoice hK (msoaSimState hK H' I
            (fun s ↦ if hs : s ∈ I then y s else ⟨0, hK⟩) xExt t.2.le)
            (prefixOf x t (Fin.last t.1))).1 : ℤ)) ≤ 1 := by rw [hPredEq]; exact hGoal
      exact hGoal2

/-! ### 4. Global Sequential Coverings from Fat-Shattering (Lemma 11 & Lemma 8 `\label{th6}`) -/

/-- Lemma 11 (`\label{lem9}`, Appendix F lines 1626–1640): lifting a sequential $1$-cover
$\mathcal{G}$ of the scale-$\alpha$ discretized class $\mathcal{H}'$ to a global sequential
$3\alpha$-cover $\mathcal{G}'$ of $\mathcal{H}$ with exact cardinality
$|\mathcal{G}'| = |\mathcal{G}|$. -/
theorem lem9_globalCover_of_discCover {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α)
    (G : Finset ((t : Fin T) → (Fin (t.1 + 1) → X) → Fin (Nat.ceil (1 / (2 * α)))))
    (hG_ne : G.Nonempty)
    (hDiscCov : ∀ (x : Fin T → X), ∀ h' ∈ discretizeClass hα H, ∃ g ∈ G, ∀ t : Fin T,
      Int.natAbs (((h' (x t)).1 : ℤ) - ((g t (prefixOf x t)).1 : ℤ)) ≤ 1) :
    ∃ G' : Finset (SeqFun T X),
      G'.Nonempty ∧ (∀ g' ∈ G', ∀ t xPref, g' t xPref ∈ Set.Icc (0 : ℝ) 1) ∧
      IsGlobalSeqCover H (G' : Set (SeqFun T X)) (3 * α) ∧ G'.card = G.card := by
  classical
  let lift : ((t : Fin T) → (Fin (t.1 + 1) → X) → Fin (Nat.ceil (1 / (2 * α)))) → SeqFun T X :=
    fun g t xPref ↦ discretizeGrid α (g t xPref)
  have hLiftInj : Function.Injective lift := by
    intro g₁ g₂ hEq
    funext t xPref
    exact discretizeGrid_injective hα (congrFun (congrFun hEq t) xPref)
  refine ⟨G.image lift, hG_ne.image lift, ?_, ?_, Finset.card_image_of_injective G hLiftInj⟩
  · intro g' hg' t xPref
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hg'
    exact Set.Ioo_subset_Icc_self (discretizeGrid_mem_Ioo hα _)
  · rw [isGlobalSeqCover_def]
    intro x h hhH
    obtain ⟨g, hgG, hCloseDisc⟩ := hDiscCov x (discretizeFun hα h) ⟨h, hhH, rfl⟩
    refine ⟨lift g, Finset.mem_coe.mpr (Finset.mem_image_of_mem lift hgG), fun t ↦ ?_⟩
    have hClose1 : |h (x t) - discretizeGrid α (discretizePoint hα (h (x t)))| ≤ α :=
      abs_sub_discretizeGrid_discretizePoint_le hα (hH_bound h hhH (x t))
    have hClose2 : |discretizeGrid α (discretizePoint hα (h (x t))) -
        discretizeGrid α (g t (prefixOf x t))| ≤ 2 * α := by
      dsimp [discretizeGrid]
      have hDiff :
          (1 / 2 + (2 * ((discretizePoint hα (h (x t))).1 : ℝ) -
            ((Nat.ceil (1 / (2 * α)) : ℝ) - 1)) * α) -
          (1 / 2 + (2 * ((g t (prefixOf x t)).1 : ℝ) -
            ((Nat.ceil (1 / (2 * α)) : ℝ) - 1)) * α) =
          2 * (((discretizePoint hα (h (x t))).1 : ℝ) - ((g t (prefixOf x t)).1 : ℝ)) * α := by
        ring
      rw [hDiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hα]
      have hNat : Int.natAbs (((discretizePoint hα (h (x t))).1 : ℤ) -
          ((g t (prefixOf x t)).1 : ℤ)) ≤ 1 := hCloseDisc t
      have hInt : |(((discretizePoint hα (h (x t))).1 : ℤ) -
          ((g t (prefixOf x t)).1 : ℤ))| ≤ 1 := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hNat
      have hRealDiff : |((discretizePoint hα (h (x t))).1 : ℝ) -
          ((g t (prefixOf x t)).1 : ℝ)| ≤ 1 := by
        have hCast : |((discretizePoint hα (h (x t))).1 : ℝ) - ((g t (prefixOf x t)).1 : ℝ)| =
            ((|(((discretizePoint hα (h (x t))).1 : ℤ) -
              ((g t (prefixOf x t)).1 : ℤ))| : ℤ) : ℝ) := by push_cast; rfl
        rw [hCast]; exact_mod_cast hInt
      nlinarith
    exact le_trans (abs_sub_le _ _ _) (by linarith)

private lemma five_thirds_pow_le_factorial {t : ℕ} (ht : 3 ≤ t) :
    (5 / 3 : ℝ) ^ t ≤ (t.factorial : ℝ) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hm1 : (5 / 3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast; linarith
    calc
      (5 / 3 : ℝ) ^ m * (5 / 3 : ℝ) ≤ (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) :=
        mul_le_mul ih hm1 (by norm_num) (Nat.cast_nonneg _)
      _ = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := mul_comm _ _

private lemma sum_choose_mul_ceil_pow_le {T d : ℕ} {α : ℝ} (hT : 1 ≤ T) (hα : 0 < α) (hα1 : α < 1) :
    ∑ t ∈ Finset.range (d + 1), (Nat.choose T t : ℝ) * (Nat.ceil (3 / (2 * α)) : ℝ) ^ t ≤
      (Nat.ceil (3 * (T : ℝ) / (2 * α)) : ℝ) ^ (d + 1) := by
  set u : ℝ := 3 / (2 * α)
  set K : ℕ := Nat.ceil u
  set M : ℕ := Nat.ceil (3 * (T : ℝ) / (2 * α))
  have huGt : (3 / 2 : ℝ) < u := by
    dsimp [u]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hTuEq : 3 * (T : ℝ) / (2 * α) = (T : ℝ) * u := by dsimp [u]; ring
  rcases Nat.eq_or_lt_of_le hT with rfl | hT2
  · have hMEq : M = K := by dsimp [M, K, u]; congr 1; ring
    have hKGe2 : 2 ≤ K := by
      have h1 : (1 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil u)
      exact_mod_cast (by exact_mod_cast h1 : 1 < K)
    rw [hMEq]
    have hKGe2R : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKGe2
    cases d with
    | zero => simp; linarith
    | succ m =>
      have hSumEq : ∑ t ∈ Finset.range (m + 2), (Nat.choose 1 t : ℝ) * (K : ℝ) ^ t =
          1 + (K : ℝ) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hZero : ∑ t ∈ Finset.range m, (Nat.choose 1 (t + 2) : ℝ) * (K : ℝ) ^ (t + 2) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by
            rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        rw [hZero]; simp [add_comm]
      rw [hSumEq]
      calc
        1 + (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
        _ ≤ (K : ℝ) ^ (m + 2) :=
          pow_le_pow_right₀ (by linarith) (by omega)
  · have hTGe2R : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    have hMGe4 : 4 ≤ M := by
      have h3Lt : (3 : ℝ) < (M : ℝ) := by
        have h1 : (3 : ℝ) < (T : ℝ) * u := by nlinarith
        have h2 : (T : ℝ) * u ≤ (M : ℝ) := by rw [← hTuEq]; exact Nat.le_ceil _
        linarith
      exact_mod_cast (by exact_mod_cast h3Lt : 3 < M)
    have hMGe4R : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMGe4
    have hTKLe : (T : ℝ) * (K : ℝ) ≤ (5 / 3 : ℝ) * (M : ℝ) := by
      have hKLt : (K : ℝ) < (5 / 3 : ℝ) * u := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ u); linarith
      have hTuLeM : (T : ℝ) * u ≤ (M : ℝ) := by rw [← hTuEq]; exact Nat.le_ceil _
      nlinarith
    have hTermGe3 : ∀ t : ℕ, 3 ≤ t → (Nat.choose T t : ℝ) * (K : ℝ) ^ t ≤ (M : ℝ) ^ t := by
      intro t ht
      have hFactPos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
      have hChooseFact : (Nat.choose T t : ℝ) * (t.factorial : ℝ) ≤ (T : ℝ) ^ t := by
        have hNat : Nat.choose T t * t.factorial ≤ T ^ t := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow T t
        exact_mod_cast hNat
      have hMul : (Nat.choose T t : ℝ) * (K : ℝ) ^ t * (t.factorial : ℝ) ≤
          (M : ℝ) ^ t * (t.factorial : ℝ) := by
        calc
          (Nat.choose T t : ℝ) * (K : ℝ) ^ t * (t.factorial : ℝ) =
              ((Nat.choose T t : ℝ) * (t.factorial : ℝ)) * (K : ℝ) ^ t := by ring
          _ ≤ (T : ℝ) ^ t * (K : ℝ) ^ t :=
            mul_le_mul_of_nonneg_right hChooseFact (by positivity)
          _ = ((T : ℝ) * (K : ℝ)) ^ t := (mul_pow _ _ _).symm
          _ ≤ ((5 / 3 : ℝ) * (M : ℝ)) ^ t :=
            pow_le_pow_left₀ (by positivity) hTKLe t
          _ = (M : ℝ) ^ t * (5 / 3 : ℝ) ^ t := by rw [mul_pow, mul_comm]
          _ ≤ (M : ℝ) ^ t * (t.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left (five_thirds_pow_le_factorial ht) (by positivity)
      exact le_of_mul_le_mul_right hMul hFactPos
    have hBase2 : ∑ t ∈ Finset.range 3, (Nat.choose T t : ℝ) * (K : ℝ) ^ t ≤ (M : ℝ) ^ 3 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.choose_one_right,
        pow_one]
      have hC2 : (Nat.choose T 2 : ℝ) ≤ (T : ℝ) ^ 2 / 2 := by
        have hNat : Nat.choose T 2 * 2 ≤ T ^ 2 := by
          have h1 := Nat.descFactorial_le_pow T 2
          rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
          simpa [Nat.factorial, mul_comm] using h1
        have hR : (Nat.choose T 2 : ℝ) * 2 ≤ (T : ℝ) ^ 2 := by exact_mod_cast hNat
        linarith
      have hSq : (Nat.choose T 2 : ℝ) * (K : ℝ) ^ 2 ≤ ((T : ℝ) * (K : ℝ)) ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_right hC2 (by positivity : 0 ≤ (K : ℝ) ^ 2)
        linarith [show ((T : ℝ) * (K : ℝ)) ^ 2 / 2 = (T : ℝ) ^ 2 / 2 * (K : ℝ) ^ 2 by ring]
      have hTK2 : ((T : ℝ) * (K : ℝ)) ^ 2 ≤ ((5 / 3 : ℝ) * (M : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hTKLe 2
      have hPoly : 1 + (5 / 3 : ℝ) * (M : ℝ) + ((5 / 3 : ℝ) * (M : ℝ)) ^ 2 / 2 ≤ (M : ℝ) ^ 3 := by
        nlinarith [sq_nonneg ((M : ℝ) - 4)]
      linarith
    match d with
    | 0 => simp; linarith
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one,
        show (M : ℝ) ^ (1 + 1) = (M : ℝ) * (M : ℝ) by ring]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.choose_one_right,
        pow_one]
      nlinarith
    | m + 2 =>
      induction m with
      | zero => exact hBase2
      | succ r ih =>
        rw [Finset.sum_range_succ]
        have hT3 := hTermGe3 (r + 3) (by omega)
        calc
          ∑ t ∈ Finset.range (r + 3), (Nat.choose T t : ℝ) * (K : ℝ) ^ t +
              (Nat.choose T (r + 3) : ℝ) * (K : ℝ) ^ (r + 3) ≤
            (M : ℝ) ^ (r + 3) + (M : ℝ) ^ (r + 3) := add_le_add ih hT3
          _ = 2 * (M : ℝ) ^ (r + 3) := by ring
          _ ≤ (M : ℝ) * (M : ℝ) ^ (r + 3) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (M : ℝ) ^ (r + 4) := by ring

/-- Lemma 8 (`\label{th6}` / `\label{eq-th6}`, lines 1000–1012): for any class
$\mathcal{H} \subset [0, 1]^{\mathcal{X}}$ with finite sequential $(\alpha/3)$-fat-shattering
number $d(\alpha/3)$, there exists a valid global sequential $\alpha$-covering $\mathcal{G}_\alpha$
of $\mathcal{H}$ at scale $T$ with
$$|\mathcal{G}_\alpha| \le \sum_{t=0}^{d(\alpha/3)} \binom{T}{t}
\left\lceil \frac{3}{2\alpha} \right\rceil^t \le
\left\lceil \frac{3T}{2\alpha} \right\rceil^{d(\alpha/3) + 1}.$$ -/
theorem th6_globalCover_of_fatShattering {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α)
    (hBdd : BddAbove {n : ℕ | ∃ τ : BinTree n X, IsFatShattered H (α / 3) τ}) :
    ∃ G : Finset (SeqFun T X),
      ValidSeqCover H α G ∧
      (G.card : ℝ) ≤ ∑ t ∈ Finset.range (seqFatShatteringNumber H (α / 3) + 1),
        (Nat.choose T t : ℝ) * (Nat.ceil (3 / (2 * α)) : ℝ) ^ t ∧
      (1 ≤ T → α < 1 → (G.card : ℝ) ≤
        (Nat.ceil (3 * (T : ℝ) / (2 * α)) : ℝ) ^
          (seqFatShatteringNumber H (α / 3) + 1)) := by
  have hα3 : 0 < α / 3 := by positivity
  let K := Nat.ceil (1 / (2 * (α / 3)))
  have hKEq : K = Nat.ceil (3 / (2 * α)) := by dsimp [K]; congr 1; ring
  have hKPos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hDimDisc : ∀ (d' : ℕ) (τ : BinTree d' X), IsDiscShattered (discretizeClass hα3 H) τ →
      d' ≤ seqFatShatteringNumber H (α / 3) := fun _ _ hτ ↦
    le_seqFatShatteringNumber hBdd (lem7_discShattering_le_fatShattering hH_bound hα3 hτ)
  obtain ⟨Gdisc, hGdiscNe, hDiscCov, hDiscCard1, _⟩ :=
    lem8_discCover_card_le hKPos hDimDisc
  obtain ⟨G, hGNe, hGBound, hGCov3, hGCardEq⟩ :=
    @lem9_globalCover_of_discCover T X H hH_bound (α / 3) hα3 Gdisc hGdiscNe hDiscCov
  have hGCov : IsGlobalSeqCover H (G : Set (SeqFun T X)) α := by
    rwa [show 3 * (α / 3) = α by ring] at hGCov3
  have hLe1 : (G.card : ℝ) ≤ ∑ t ∈ Finset.range (seqFatShatteringNumber H (α / 3) + 1),
      (Nat.choose T t : ℝ) * (Nat.ceil (3 / (2 * α)) : ℝ) ^ t := by
    have hNat : G.card ≤ ∑ t ∈ Finset.range (seqFatShatteringNumber H (α / 3) + 1),
        Nat.choose T t * Nat.ceil (3 / (2 * α)) ^ t := by
      rw [hGCardEq, ← hKEq]; exact hDiscCard1
    exact_mod_cast hNat
  exact ⟨G, (validSeqCover_def H α G).mpr ⟨hGNe, hGBound, hGCov⟩, hLe1,
    fun hT hα1 ↦ le_trans hLe1 (sum_choose_mul_ceil_pow_le hT hα hα1)⟩

end Papers.arxiv_2205_03728
