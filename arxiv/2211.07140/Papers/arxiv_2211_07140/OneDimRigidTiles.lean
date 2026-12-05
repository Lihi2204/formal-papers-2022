module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07140.RigidTileSystem

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Auxiliary Rigid Tiles and Rigidity Lemmas

Auxiliary 1D bump-and-dent tiles $T^{(1)}_j$ ($0 \le j < s$) and rigidity theorems for
$\mathrm{Tile}_0(T^{(1)}_0, \dots, T^{(1)}_{s-1}; \mathbb{Z})$ supporting Lemma 2.1 of
Meyerovitch, Sanadhya, and Solomon, *A note on reduction of tiling
problems* (`arXiv:2211.07140`) in dimension $d = 1$.

## Main declarations

- `Papers.arxiv_2211_07140.oneDimSplitMasterSet`: split 1D master tile
  $\{0, \dots, N - 2\} \cup \{2N - 1\}$ ($N \ge 4$).
- `Papers.arxiv_2211_07140.oneDimDentPair`, `Papers.arxiv_2211_07140.oneDimAuxTile`:
  1D dent pair $D_j = \{s + 2 + j, 2s + 4 + 2j\}$ and modified tile $T^{(1)}_j$.
- `Papers.arxiv_2211_07140.oneDimAuxTile_isFundamentalDomain`: $T^{(1)}_j$ is a fundamental
  domain for $(6s + 14)\mathbb{Z}$.
- `Papers.arxiv_2211_07140.oneDimEmbeddedMaster_props`,
  `Papers.arxiv_2211_07140.oneDimEmbeddedSplitMaster_props`: embeddings of 1D master tiles
  into $\mathbb{Z}^1$.
- `Papers.arxiv_2211_07140.frobenius_step_invariant`: Frobenius coin-exchange step lemma for
  coprime steps $(3j + 3)\Delta$ and $(3j + 4)\Delta$.
- `Papers.arxiv_2211_07140.oneDimAuxTile_tileZero_forward`: characterization of
  $\mathrm{Tile}_0(T^{(1)}_0, \dots, T^{(1)}_{s-1}; \mathbb{Z})$ for $w \ge 1$.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 208–220, $d = 1$ case).

## Formalization Notes

None.
-/

@[expose] public section

open Function Set
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-! ### 1D Split Master Tile, Auxiliary Tiles, and Fundamental Domain Property -/

section AuxTiles

/-- Split 1D master tile $\{0, 1, \dots, N - 2\} \cup \{2N - 1\} \subset \mathbb{Z}$ ($N \ge 4$).
-/
def oneDimSplitMasterSet (N : ℕ) : Finset ℤ :=
  insert (2 * (N : ℤ) - 1) ((Finset.range (N - 1)).map ⟨Nat.cast, Nat.cast_injective⟩)

theorem mem_oneDimSplitMasterSet_iff {N : ℕ} (hN : 4 ≤ N) {x : ℤ} :
    x ∈ oneDimSplitMasterSet N ↔ (0 ≤ x ∧ x ≤ (N : ℤ) - 2) ∨ x = 2 * (N : ℤ) - 1 := by
  simp only [oneDimSplitMasterSet, Finset.mem_insert, Finset.mem_map, Finset.mem_range,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl ⟨Nat.cast_nonneg k, by omega⟩
  · rintro (⟨hx0, hxN⟩ | rfl)
    · right; exact ⟨x.toNat, by omega, Int.toNat_of_nonneg hx0⟩
    · left; rfl

theorem zero_mem_oneDimSplitMasterSet {N : ℕ} (hN : 4 ≤ N) :
    (0 : ℤ) ∈ oneDimSplitMasterSet N := by
  rw [mem_oneDimSplitMasterSet_iff hN]; left; omega

/-- The split 1D master tile is a fundamental domain for $N \mathbb{Z}$ ($N \ge 4$). -/
theorem oneDimSplitMasterSet_isFundamentalDomain {N : ℕ} (hN : 4 ≤ N) :
    IsFundamentalDomain (oneDimSplitMasterSet N : Set ℤ) (scaleSubgroup N ⊤) := by
  rw [isFundamentalDomain_def, isDirectSum_iff]
  have hNpos : (0 : ℤ) < N := by omega
  have hfd_c := isDirectSum_iff.mp (oneDimMasterSet_isFundamentalDomain hN)
  let base : ℤ → ℤ := fun t ↦ if t = 2 * (N : ℤ) - 1 then (N : ℤ) - 1 else t
  have hbase_mem : ∀ t ∈ (oneDimSplitMasterSet N : Set ℤ),
      base t ∈ (oneDimMasterSet N : Set ℤ) := by
    intro t ht
    rw [Finset.mem_coe, mem_oneDimSplitMasterSet_iff hN] at ht
    rw [Finset.mem_coe, mem_oneDimMasterSet_iff]
    dsimp [base]
    rcases ht with ⟨h1, h2⟩ | rfl <;> split_ifs <;> omega
  refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · rintro t₁ ht₁ _ ⟨q₁, _, rfl⟩ t₂ ht₂ _ ⟨q₂, _, rfl⟩ heq
    have heq' : base t₁ + (N : ℤ) * (q₁ + (if t₁ = 2 * (N : ℤ) - 1 then 1 else 0)) =
        base t₂ + (N : ℤ) * (q₂ + (if t₂ = 2 * (N : ℤ) - 1 then 1 else 0)) := by
      simp only [nsmulAddMonoidHom_apply, nsmul_eq_mul] at heq
      dsimp [base]
      split_ifs at heq ⊢ <;> linarith
    obtain ⟨hb_eq, _⟩ := hfd_c.2.1 (base t₁) (hbase_mem t₁ ht₁)
      ((N : ℤ) * (q₁ + (if t₁ = 2 * (N : ℤ) - 1 then 1 else 0))) ⟨_, trivial, rfl⟩
      (base t₂) (hbase_mem t₂ ht₂)
      ((N : ℤ) * (q₂ + (if t₂ = 2 * (N : ℤ) - 1 then 1 else 0))) ⟨_, trivial, rfl⟩ heq'
    have ht12 : t₁ = t₂ := by
      rw [Finset.mem_coe, mem_oneDimSplitMasterSet_iff hN] at ht₁ ht₂
      dsimp [base] at hb_eq
      rcases ht₁ with ⟨_, _⟩ | rfl <;> rcases ht₂ with ⟨_, _⟩ | rfl <;>
        split_ifs at hb_eq <;> omega
    subst ht12
    exact ⟨rfl, add_left_cancel heq⟩
  · intro z _
    obtain ⟨t, htM, _, ⟨q, _, rfl⟩, rfl⟩ := hfd_c.2.2 z (Set.mem_univ z)
    rw [Finset.mem_coe, mem_oneDimMasterSet_iff] at htM
    by_cases htop : t = (N : ℤ) - 1
    · refine ⟨2 * (N : ℤ) - 1, ?_, (N : ℤ) * (q - 1), ⟨q - 1, trivial, rfl⟩, ?_⟩
      · rw [Finset.mem_coe, mem_oneDimSplitMasterSet_iff hN]; exact Or.inr rfl
      · simp only [nsmulAddMonoidHom_apply, nsmul_eq_mul]; rw [htop]; ring
    · refine ⟨t, ?_, (N : ℤ) * q, ⟨q, trivial, rfl⟩, ?_⟩
      · rw [Finset.mem_coe, mem_oneDimSplitMasterSet_iff hN]; exact Or.inl ⟨htM.1, by omega⟩
      · simp only [nsmulAddMonoidHom_apply, nsmul_eq_mul]

/-- Rigidity of the split 1D master tile:
$\mathrm{Tile}_0(T^{(1,\mathrm{split})}_N; \mathbb{Z}) = \{N \mathbb{Z}\}$ for $N \ge 4$. -/
theorem oneDimSplitMasterSet_tileZero_eq {N : ℕ} (hN : 4 ≤ N) :
    TileZero (fun _ : Fin 1 ↦ (oneDimSplitMasterSet N : Set ℤ)) Set.univ =
      {fun _ : Fin 1 ↦ (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ)} := by
  ext C
  constructor
  · intro hC
    rw [mem_tileZero_iff, mem_tile_iff] at hC
    obtain ⟨⟨hds, _, hunion⟩, _, h0mem⟩ := hC
    rw [Set.mem_iUnion, Fin.exists_fin_one] at h0mem
    have huniv : (oneDimSplitMasterSet N : Set ℤ) + C 0 = Set.univ := by
      ext z
      have hz : z ∈ ⋃ j, (oneDimSplitMasterSet N : Set ℤ) + C j := hunion ▸ Set.mem_univ z
      rw [Set.mem_iUnion, Fin.exists_fin_one] at hz
      exact ⟨fun _ ↦ trivial, fun _ ↦ hz⟩
    have hds0 : IsDirectSum (oneDimSplitMasterSet N : Set ℤ) (C 0) Set.univ := by
      rw [← huniv]; exact hds 0
    have huniq := (isDirectSum_iff.mp hds0).2.1
    have h0 : (0 : ℤ) ∈ (oneDimSplitMasterSet N : Set ℤ) := by
      rw [Finset.mem_coe]; exact zero_mem_oneDimSplitMasterSet hN
    have h1 : (1 : ℤ) ∈ (oneDimSplitMasterSet N : Set ℤ) := by
      rw [Finset.mem_coe, mem_oneDimSplitMasterSet_iff hN]; left; omega
    have htop : 2 * (N : ℤ) - 1 ∈ (oneDimSplitMasterSet N : Set ℤ) := by
      rw [Finset.mem_coe, mem_oneDimSplitMasterSet_iff hN]; right; rfl
    have hno_close : ∀ {c₁ c₂ : ℤ}, c₁ ∈ C 0 → c₂ ∈ C 0 →
        1 ≤ c₂ - c₁ → c₂ - c₁ ≤ (N : ℤ) - 2 → False := by
      intro c₁ c₂ hc₁ hc₂ hlo hhi
      have hmem : c₂ - c₁ ∈ (oneDimSplitMasterSet N : Set ℤ) := by
        rw [Finset.mem_coe, mem_oneDimSplitMasterSet_iff hN]; left; omega
      have := (huniq (c₂ - c₁) hmem c₁ hc₁ 0 h0 c₂ hc₂ (by ring)).1
      omega
    have hnot_N_sub_one : ∀ c ∈ C 0, c + (N : ℤ) - 1 ∉ C 0 := by
      intro c hc hd
      have hcov : c + 2 * (N : ℤ) - 2 ∈ (oneDimSplitMasterSet N : Set ℤ) + C 0 := by
        rw [huniv]; exact Set.mem_univ _
      obtain ⟨t, ht, d, hd', htd⟩ := hcov
      dsimp only at htd
      rw [Finset.mem_coe, mem_oneDimSplitMasterSet_iff hN] at ht
      rcases ht with ⟨ht0, hthi⟩ | rfl
      · by_cases hd1 : d ≤ c + 2 * (N : ℤ) - 3
        · exact hno_close hd hd' (by omega) (by omega)
        · have hdeq : d = c + 2 * (N : ℤ) - 2 := by omega
          have := (huniq 1 h1 d hd' (2 * (N : ℤ) - 1) htop c hc (by linarith)).1
          omega
      · exact hno_close hd' hc (by omega) (by omega)
    have hstep_back : ∀ c ∈ C 0, c - (N : ℤ) ∈ C 0 := by
      intro c hc
      have hcov : c + (N : ℤ) - 1 ∈ (oneDimSplitMasterSet N : Set ℤ) + C 0 := by
        rw [huniv]; exact Set.mem_univ _
      obtain ⟨t, ht, d, hd', htd⟩ := hcov
      dsimp only at htd
      rw [Finset.mem_coe, mem_oneDimSplitMasterSet_iff hN] at ht
      by_cases hdc : c ≤ d
      · by_cases hd0 : d = c
        · rcases ht with ⟨_, _⟩ | _ <;> omega
        · have hdiff : (N : ℤ) ≤ d - c := by
            by_contra hlt
            by_cases hdN : d = c + (N : ℤ) - 1
            · exact hnot_N_sub_one c hc (hdN ▸ hd')
            · exact hno_close hc hd' (by omega) (by omega)
          rcases ht with ⟨_, _⟩ | _ <;> omega
      · have hdiff : (N : ℤ) ≤ c - d := by
          by_contra hlt
          by_cases hdN : d = c - ((N : ℤ) - 1)
          · exact hnot_N_sub_one d hd' ((by omega : d + (N : ℤ) - 1 = c) ▸ hc)
          · exact hno_close hd' hc (by omega) (by omega)
        rcases ht with ⟨_, _⟩ | rfl
        · omega
        · have : d = c - (N : ℤ) := by linarith
          rwa [← this]
    have hstep_fwd : ∀ c ∈ C 0, c + (N : ℤ) ∈ C 0 := by
      intro c hc
      have hcov : c + (N : ℤ) ∈ (oneDimSplitMasterSet N : Set ℤ) + C 0 := by
        rw [huniv]; exact Set.mem_univ _
      obtain ⟨t, ht, d, hd', htd⟩ := hcov
      dsimp only at htd
      rw [Finset.mem_coe, mem_oneDimSplitMasterSet_iff hN] at ht
      by_cases hdc : d = c + (N : ℤ)
      · rwa [← hdc]
      · exfalso
        by_cases hgt : c + (N : ℤ) < d
        · rcases ht with ⟨_, _⟩ | _ <;> omega
        · by_cases hc_lt : c < d
          · by_cases hdN : d = c + (N : ℤ) - 1
            · exact hnot_N_sub_one c hc (hdN ▸ hd')
            · exact hno_close hc hd' (by omega) (by omega)
          · by_cases hdc0 : d = c
            · rcases ht with ⟨_, _⟩ | _ <;> omega
            · have hdiff : (N : ℤ) ≤ c - d := by
                by_contra hlt
                by_cases hdN : d = c - ((N : ℤ) - 1)
                · exact hno_close (hstep_back c hc) hd' (by omega) (by omega)
                · exact hno_close hd' hc (by omega) (by omega)
              rcases ht with ⟨_, _⟩ | _ <;> omega
    have hper : IsSubgroupPeriodic (scaleSubgroup N ⊤) (C 0) := by
      rintro _ ⟨q, -, rfl⟩ c hc
      change c + (N : ℤ) * q ∈ C 0
      induction q using Int.induction_on generalizing c with
      | zero => simpa using hc
      | succ n ih =>
        have h1' : c + (N : ℤ) * (n + 1) = (c + (N : ℤ) * n) + (N : ℤ) := by ring
        rw [h1']; exact hstep_fwd _ (ih c hc)
      | pred n ih =>
        have h1' : c + (N : ℤ) * (-↑n - 1) = (c + (N : ℤ) * (-↑n)) - (N : ℤ) := by ring
        rw [h1']; exact hstep_back _ (ih c hc)
    have hC0 : C 0 = (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ) := by
      ext x
      constructor
      · intro hx
        obtain ⟨t, ht, y, hy, hty⟩ :=
          (isDirectSum_iff.mp (oneDimSplitMasterSet_isFundamentalDomain hN)).2.2 x (Set.mem_univ x)
        have hx' : t + y ∈ C 0 := hty ▸ hx
        have hy' : y ∈ (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ) := hy
        have hyneg : -y ∈ (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ) :=
          (scaleSubgroup N (⊤ : AddSubgroup ℤ)).neg_mem hy'
        have htC : t ∈ C 0 := by simpa using hper (-y) hyneg (t + y) hx'
        have hty' : t + 0 = 0 + t := by ring
        have heq := ((isDirectSum_iff.mp hds0).2.1 t ht 0 h0mem 0 h0 t htC hty').1
        subst heq
        rw [← hty]
        simpa using hy'
      · intro hx
        simpa using hper x hx 0 h0mem
    rw [Set.mem_singleton_iff]
    ext j x
    fin_cases j
    simp [hC0]
  · rintro rfl
    rw [mem_tileZero_iff, mem_tile_iff]
    have hfd := oneDimSplitMasterSet_isFundamentalDomain hN
    refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
    · fin_cases j
      rw [hfd.add_eq]
      exact hfd
    · ext x
      simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_univ, iff_true]
      have h := hfd.add_eq
      rw [h]
      exact Set.mem_univ x
    · simp only [Set.mem_iUnion, Fin.exists_fin_one]
      exact (scaleSubgroup N ⊤).zero_mem

/-- Dent pair $D_j = \{a_j, b_j\} = \{s + 2 + j, 2s + 4 + 2j\} \subset \mathbb{Z}$ for
$0 \le j < s$, with $b_j - a_j = s + 2 + j$ all distinct. -/
def oneDimDentPair (s j : ℕ) : Finset ℤ :=
  {(s : ℤ) + 2 + (j : ℤ), 2 * (s : ℤ) + 4 + 2 * (j : ℤ)}

theorem oneDimDentPair_def (s j : ℕ) :
    oneDimDentPair s j = {(s : ℤ) + 2 + (j : ℤ), 2 * (s : ℤ) + 4 + 2 * (j : ℤ)} :=
  rfl

@[simp, grind =]
theorem mem_oneDimDentPair_iff {s j : ℕ} {x : ℤ} :
    x ∈ oneDimDentPair s j ↔
      x = (s : ℤ) + 2 + (j : ℤ) ∨ x = 2 * (s : ℤ) + 4 + 2 * (j : ℤ) := by
  simp [oneDimDentPair]

theorem zero_notMem_oneDimDentPair (s j : ℕ) : (0 : ℤ) ∉ oneDimDentPair s j := by
  rw [mem_oneDimDentPair_iff]
  have hj0 : (0 : ℤ) ≤ j := Nat.cast_nonneg j
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  rintro (h | h) <;> omega

/-- Auxiliary 1D modified tile $T^{(1)}_j$: replaces $a_j = s + 2 + j$ by $a_j + (3j + 3) N w$
and $b_j = 2s + 4 + 2j$ by $b_j + (3j + 4) N w$ inside `oneDimSplitMasterSet (6 * s + 14)`. -/
def oneDimAuxTile (s w j : ℕ) : Finset ℤ :=
  let N := 6 * s + 14
  let a := (s : ℤ) + 2 + (j : ℤ)
  let b := 2 * (s : ℤ) + 4 + 2 * (j : ℤ)
  insert (a + (3 * (j : ℤ) + 3) * ((N : ℤ) * (w : ℤ)))
    (insert (b + (3 * (j : ℤ) + 4) * ((N : ℤ) * (w : ℤ)))
      (oneDimSplitMasterSet N \ oneDimDentPair s j))

theorem oneDimAuxTile_def (s w j : ℕ) :
    oneDimAuxTile s w j =
      insert ((s : ℤ) + 2 + (j : ℤ) +
          (3 * (j : ℤ) + 3) * (((6 * s + 14 : ℕ) : ℤ) * (w : ℤ)))
        (insert (2 * (s : ℤ) + 4 + 2 * (j : ℤ) +
            (3 * (j : ℤ) + 4) * (((6 * s + 14 : ℕ) : ℤ) * (w : ℤ)))
          (oneDimSplitMasterSet (6 * s + 14) \ oneDimDentPair s j)) :=
  rfl

theorem mem_oneDimAuxTile_iff' {s w j : ℕ} {x : ℤ} :
    x ∈ oneDimAuxTile s w j ↔
      x = (s : ℤ) + 2 + (j : ℤ) +
        (3 * (j : ℤ) + 3) * (((6 * s + 14 : ℕ) : ℤ) * (w : ℤ)) ∨
      x = 2 * (s : ℤ) + 4 + 2 * (j : ℤ) +
        (3 * (j : ℤ) + 4) * (((6 * s + 14 : ℕ) : ℤ) * (w : ℤ)) ∨
      (x ∈ oneDimSplitMasterSet (6 * s + 14) ∧ x ∉ oneDimDentPair s j) := by
  simp [oneDimAuxTile]

theorem zero_mem_oneDimAuxTile {s w j : ℕ} : (0 : ℤ) ∈ oneDimAuxTile s w j := by
  have hN : 4 ≤ 6 * s + 14 := by omega
  rw [mem_oneDimAuxTile_iff']
  right; right
  exact ⟨zero_mem_oneDimSplitMasterSet hN, zero_notMem_oneDimDentPair s j⟩

theorem mem_oneDimAuxTile_iff {s w : ℕ} (i : Fin s) (x : ℤ) :
    x ∈ oneDimAuxTile s w i.1 ↔
      (0 ≤ x ∧ x ≤ ((6 * s + 14 : ℕ) : ℤ) - 2 ∧ x ∉ oneDimDentPair s i.1) ∨
      x = 2 * ((6 * s + 14 : ℕ) : ℤ) - 1 ∨
      x = (s : ℤ) + 2 + (i.1 : ℤ) +
        (3 * (i.1 : ℤ) + 3) * (((6 * s + 14 : ℕ) : ℤ) * (w : ℤ)) ∨
      x = 2 * (s : ℤ) + 4 + 2 * (i.1 : ℤ) +
        (3 * (i.1 : ℤ) + 4) * (((6 * s + 14 : ℕ) : ℤ) * (w : ℤ)) := by
  have hN : 4 ≤ 6 * s + 14 := by omega
  rw [mem_oneDimAuxTile_iff', mem_oneDimSplitMasterSet_iff hN]
  have hi1 : (i.1 : ℤ) + 1 ≤ s := by exact_mod_cast i.2
  have hi0 : (0 : ℤ) ≤ i.1 := Nat.cast_nonneg i.1
  constructor
  · rintro (hx | hx | ⟨⟨h1, h2⟩ | hx, hnotD⟩)
    · exact Or.inr (Or.inr (Or.inl hx))
    · exact Or.inr (Or.inr (Or.inr hx))
    · exact Or.inl ⟨h1, h2, hnotD⟩
    · exact Or.inr (Or.inl hx)
  · rintro (⟨h1, h2, hnotD⟩ | hx | hx | hx)
    · exact Or.inr (Or.inr ⟨Or.inl ⟨h1, h2⟩, hnotD⟩)
    · refine Or.inr (Or.inr ⟨Or.inr hx, fun hD ↦ ?_⟩)
      rw [mem_oneDimDentPair_iff] at hD
      rcases hD with h | h <;> omega
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)

/-- Each auxiliary tile $T^{(1)}_j$ ($j < s$, $w \ge 1$) is a fundamental domain for
$(6s + 14)\mathbb{Z}$. -/
theorem oneDimAuxTile_isFundamentalDomain {s w j : ℕ} (hj : j < s) (hw : 1 ≤ w) :
    IsFundamentalDomain (oneDimAuxTile s w j : Set ℤ)
      (scaleSubgroup (6 * s + 14) ⊤) := by
  let N : ℕ := 6 * s + 14
  have hN : 4 ≤ N := by dsimp [N]; omega
  have hfd := oneDimSplitMasterSet_isFundamentalDomain hN
  have ha_mem : (s : ℤ) + 2 + (j : ℤ) ∈ oneDimSplitMasterSet N := by
    rw [mem_oneDimSplitMasterSet_iff hN]
    have hj1 : (j : ℤ) + 1 ≤ s := by exact_mod_cast hj
    have hj0 : (0 : ℤ) ≤ j := Nat.cast_nonneg j
    left; dsimp [N]; omega
  have hb_mem : 2 * (s : ℤ) + 4 + 2 * (j : ℤ) ∈ oneDimSplitMasterSet N := by
    rw [mem_oneDimSplitMasterSet_iff hN]
    have hj1 : (j : ℤ) + 1 ≤ s := by exact_mod_cast hj
    have hj0 : (0 : ℤ) ≤ j := Nat.cast_nonneg j
    left; dsimp [N]; omega
  rw [isFundamentalDomain_def, isDirectSum_iff]
  have hfd_c := isDirectSum_iff.mp hfd
  let base : ℤ → ℤ := fun t ↦
    if t = (s : ℤ) + 2 + (j : ℤ) + (3 * (j : ℤ) + 3) * ((N : ℤ) * (w : ℤ)) then
      (s : ℤ) + 2 + (j : ℤ)
    else if t = 2 * (s : ℤ) + 4 + 2 * (j : ℤ) + (3 * (j : ℤ) + 4) * ((N : ℤ) * (w : ℤ)) then
      2 * (s : ℤ) + 4 + 2 * (j : ℤ)
    else t
  let shift : ℤ → ℤ := fun t ↦
    if t = (s : ℤ) + 2 + (j : ℤ) + (3 * (j : ℤ) + 3) * ((N : ℤ) * (w : ℤ)) then
      (3 * (j : ℤ) + 3) * (w : ℤ)
    else if t = 2 * (s : ℤ) + 4 + 2 * (j : ℤ) + (3 * (j : ℤ) + 4) * ((N : ℤ) * (w : ℤ)) then
      (3 * (j : ℤ) + 4) * (w : ℤ)
    else 0
  have hj0 : (0 : ℤ) ≤ j := Nat.cast_nonneg j
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hw0 : (1 : ℤ) ≤ w := by exact_mod_cast hw
  have hNw : (N : ℤ) ≤ (N : ℤ) * (w : ℤ) := by
    have : (4 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hbase_a :
      base ((s : ℤ) + 2 + (j : ℤ) + (3 * (j : ℤ) + 3) * ((N : ℤ) * (w : ℤ))) =
        (s : ℤ) + 2 + (j : ℤ) := by
    dsimp [base]; simp only [↓reduceIte]
  have hbase_b :
      base (2 * (s : ℤ) + 4 + 2 * (j : ℤ) + (3 * (j : ℤ) + 4) * ((N : ℤ) * (w : ℤ))) =
        2 * (s : ℤ) + 4 + 2 * (j : ℤ) := by
    dsimp [base]
    have hne : 2 * (s : ℤ) + 4 + 2 * (j : ℤ) + (3 * (j : ℤ) + 4) * ((N : ℤ) * (w : ℤ)) ≠
        (s : ℤ) + 2 + (j : ℤ) + (3 * (j : ℤ) + 3) * ((N : ℤ) * (w : ℤ)) := by
      dsimp [N] at hNw ⊢; nlinarith
    simp only [hne, ↓reduceIte]
  have hbase_of_mem : ∀ t ∈ oneDimSplitMasterSet N, base t = t := by
    intro t htM
    dsimp [base]
    split_ifs with h1 h2
    · rw [mem_oneDimSplitMasterSet_iff hN] at htM
      rcases htM with ⟨_, _⟩ | rfl
      · dsimp [N] at *; nlinarith
      · dsimp [N] at *; nlinarith
    · rw [mem_oneDimSplitMasterSet_iff hN] at htM
      rcases htM with ⟨_, _⟩ | rfl
      · dsimp [N] at *; nlinarith
      · dsimp [N] at *; nlinarith
    · rfl
  have hbase_mem :
      ∀ t ∈ (oneDimAuxTile s w j : Set ℤ), base t ∈ (oneDimSplitMasterSet N : Set ℤ) := by
    intro t ht
    rw [Finset.mem_coe, mem_oneDimAuxTile_iff'] at ht
    rcases ht with rfl | rfl | ⟨htM, _⟩
    · change base ((s : ℤ) + 2 + (j : ℤ) + (3 * (j : ℤ) + 3) * ((N : ℤ) * (w : ℤ))) ∈ _
      rw [hbase_a]; exact ha_mem
    · change base (2 * (s : ℤ) + 4 + 2 * (j : ℤ) + (3 * (j : ℤ) + 4) * ((N : ℤ) * (w : ℤ))) ∈ _
      rw [hbase_b]; exact hb_mem
    · rw [hbase_of_mem t htM]; exact htM
  have ht_eq_base : ∀ t : ℤ, t = base t + (N : ℤ) * shift t := by
    intro t; dsimp [base, shift]
    split_ifs with h1 h2
    · rw [h1]; ring
    · rw [h2]; ring
    · ring
  refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · rintro t₁ ht₁ _ ⟨q₁, _, rfl⟩ t₂ ht₂ _ ⟨q₂, _, rfl⟩ heq
    have heq' : base t₁ + (N : ℤ) * (shift t₁ + q₁) = base t₂ + (N : ℤ) * (shift t₂ + q₂) := by
      have h1 := ht_eq_base t₁
      have h2 := ht_eq_base t₂
      simp only [nsmulAddMonoidHom_apply, nsmul_eq_mul] at heq
      linarith
    obtain ⟨hb_eq, _⟩ := hfd_c.2.1 (base t₁) (hbase_mem t₁ ht₁)
      ((N : ℤ) * (shift t₁ + q₁)) ⟨shift t₁ + q₁, trivial, rfl⟩
      (base t₂) (hbase_mem t₂ ht₂)
      ((N : ℤ) * (shift t₂ + q₂)) ⟨shift t₂ + q₂, trivial, rfl⟩ heq'
    have ht12 : t₁ = t₂ := by
      rw [Finset.mem_coe, mem_oneDimAuxTile_iff'] at ht₁ ht₂
      change base _ = base _ at hb_eq
      rcases ht₁ with rfl | rfl | ⟨ht₁M, ht₁D⟩ <;>
        rcases ht₂ with rfl | rfl | ⟨ht₂M, ht₂D⟩
      · rfl
      · exfalso; rw [hbase_a, hbase_b] at hb_eq; omega
      · exfalso
        rw [mem_oneDimDentPair_iff, not_or] at ht₂D
        rw [hbase_a, hbase_of_mem _ ht₂M] at hb_eq; omega
      · exfalso; rw [hbase_b, hbase_a] at hb_eq; omega
      · rfl
      · exfalso
        rw [mem_oneDimDentPair_iff, not_or] at ht₂D
        rw [hbase_b, hbase_of_mem _ ht₂M] at hb_eq; omega
      · exfalso
        rw [mem_oneDimDentPair_iff, not_or] at ht₁D
        rw [hbase_of_mem _ ht₁M, hbase_a] at hb_eq; omega
      · exfalso
        rw [mem_oneDimDentPair_iff, not_or] at ht₁D
        rw [hbase_of_mem _ ht₁M, hbase_b] at hb_eq; omega
      · rw [hbase_of_mem _ ht₁M, hbase_of_mem _ ht₂M] at hb_eq; exact hb_eq
    subst ht12
    exact ⟨rfl, add_left_cancel heq⟩
  · intro z _
    obtain ⟨t, htM, _, ⟨q, _, rfl⟩, rfl⟩ := hfd_c.2.2 z (Set.mem_univ z)
    by_cases hta : t = (s : ℤ) + 2 + (j : ℤ)
    · rw [hta]
      refine ⟨(s : ℤ) + 2 + (j : ℤ) + (3 * (j : ℤ) + 3) * ((N : ℤ) * (w : ℤ)), ?_,
        (N : ℤ) * (q - (3 * (j : ℤ) + 3) * (w : ℤ)),
        ⟨q - (3 * (j : ℤ) + 3) * (w : ℤ), trivial, rfl⟩,
        by simp only [nsmulAddMonoidHom_apply, nsmul_eq_mul]; ring⟩
      rw [Finset.mem_coe, mem_oneDimAuxTile_iff']
      left; dsimp [N]
    · by_cases htb : t = 2 * (s : ℤ) + 4 + 2 * (j : ℤ)
      · rw [htb]
        refine ⟨2 * (s : ℤ) + 4 + 2 * (j : ℤ) + (3 * (j : ℤ) + 4) * ((N : ℤ) * (w : ℤ)), ?_,
          (N : ℤ) * (q - (3 * (j : ℤ) + 4) * (w : ℤ)),
          ⟨q - (3 * (j : ℤ) + 4) * (w : ℤ), trivial, rfl⟩,
          by simp only [nsmulAddMonoidHom_apply, nsmul_eq_mul]; ring⟩
        rw [Finset.mem_coe, mem_oneDimAuxTile_iff']
        right; left; dsimp [N]
      · refine ⟨t, ?_, (N : ℤ) * q, ⟨q, trivial, rfl⟩,
          by simp only [nsmulAddMonoidHom_apply, nsmul_eq_mul]⟩
        rw [Finset.mem_coe, mem_oneDimAuxTile_iff', mem_oneDimDentPair_iff, not_or]
        right; right; exact ⟨htM, hta, htb⟩

private theorem oneDimEmbedded_props_of (e1 : (Fin 1 → ℤ) ≃+ ℤ) {N : ℕ} (M : Finset ℤ)
    (hfd1 : IsFundamentalDomain (M : Set ℤ) (scaleSubgroup N ⊤))
    (htz1 : TileZero (fun _ : Fin 1 ↦ (M : Set ℤ)) Set.univ =
      {fun _ : Fin 1 ↦ (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ)}) :
    (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) =
      e1.symm '' (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ) ∧
    IsDirectSum ((M.map e1.symm.toEmbedding : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ))
      (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) Set.univ ∧
    TileZero (fun _ : Fin 1 ↦
        ((M.map e1.symm.toEmbedding : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)))
      Set.univ =
      {fun _ : Fin 1 ↦ (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ))} := by
  let T : Finset (Fin 1 → ℤ) := M.map e1.symm.toEmbedding
  have hTcoe : (T : Set (Fin 1 → ℤ)) = e1.symm '' (M : Set ℤ) := by ext v; simp [T]
  have htop : (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) =
      e1.symm '' (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ) := by
    ext v
    simp only [coe_scaleSubgroup, mem_scaleSet_iff, Set.mem_image, SetLike.mem_coe,
      AddSubgroup.mem_top, true_and]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨e1 v, ⟨e1 u, by rw [← map_nsmul, hu]⟩, e1.symm_apply_apply v⟩,
      fun ⟨z, ⟨x, hxz⟩, hzv⟩ ↦ ⟨e1.symm x, by rw [← map_nsmul, hxz, hzv]⟩⟩
  have hfd : IsDirectSum (T : Set (Fin 1 → ℤ))
      (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) Set.univ := by
    rw [hTcoe, htop]
    simpa [Set.image_univ_of_surjective e1.symm.surjective] using hfd1.map_addEquiv e1.symm
  refine ⟨htop, hfd, ?_⟩
  ext C
  constructor
  · intro hC
    let C1 : Fin 1 → Set ℤ := fun j ↦ e1 '' C j
    have hC1 : C1 ∈ TileZero (fun _ : Fin 1 ↦ (M : Set ℤ)) Set.univ := by
      rw [mem_tileZero_iff, mem_tile_iff] at hC ⊢
      refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩,
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
      · fin_cases j
        have h0 := (hC.1.1 0).map_addEquiv e1
        have heT : e1 '' (T : Set (Fin 1 → ℤ)) = (M : Set ℤ) := by
          rw [hTcoe, ← Set.image_comp]; simp
        have hesum : e1 '' ((T : Set (Fin 1 → ℤ)) + C 0) = (M : Set ℤ) + C1 0 := by
          rw [← heT]; ext z; simp only [Set.mem_image, Set.mem_add, C1]
          constructor
          · rintro ⟨_, ⟨t, ht, c, hc, rfl⟩, rfl⟩
            exact ⟨e1 t, ⟨t, ht, rfl⟩, e1 c, ⟨c, hc, rfl⟩, (map_add e1 t c).symm⟩
          · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
            exact ⟨t + c, ⟨t, ht, c, hc, rfl⟩, map_add e1 t c⟩
        rw [heT, hesum] at h0; exact h0
      · ext z
        simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_univ, iff_true]
        have hz : e1.symm z ∈ ⋃ j, (T : Set (Fin 1 → ℤ)) + C j := hC.1.2.2 ▸ Set.mem_univ _
        simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_add] at hz
        obtain ⟨t, ht, c, hc, htc⟩ := hz
        refine ⟨e1 t, ?_, e1 c, ⟨c, hc, rfl⟩, ?_⟩
        · rw [hTcoe] at ht; obtain ⟨t', ht', rfl⟩ := ht; simpa using ht'
        · change e1 t + e1 c = z
          rw [← map_add e1, htc, e1.apply_symm_apply]
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hC.2.2
        fin_cases j
        exact Set.mem_iUnion.mpr ⟨0, ⟨0, hj, map_zero e1⟩⟩
    rw [htz1, Set.mem_singleton_iff] at hC1
    rw [Set.mem_singleton_iff]
    ext j v; fin_cases j
    have h0 := congrFun hC1 0
    rw [htop]
    simp only [C1] at h0
    constructor
    · intro hv
      have : e1 v ∈ e1 '' C 0 := ⟨v, hv, rfl⟩
      rw [h0] at this
      obtain ⟨z, hz, hzv⟩ := this
      exact ⟨(nsmulAddMonoidHom N) z, ⟨z, hz, rfl⟩, by rw [hzv]; exact e1.symm_apply_apply v⟩
    · rintro ⟨z, hz, rfl⟩
      have : z ∈ e1 '' C 0 := by rw [h0]; exact hz
      obtain ⟨u, hu, huz⟩ := this
      have : u = e1.symm z := e1.injective (huz.trans (e1.apply_symm_apply z).symm)
      rwa [← this]
  · rintro rfl
    rw [mem_tileZero_iff, mem_tile_iff]
    refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
    · fin_cases j; rw [hfd.add_eq]; exact hfd
    · ext v; simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_univ, iff_true]
      exact hfd.add_eq.symm ▸ Set.mem_univ v
    · simp only [Set.mem_iUnion, Fin.exists_fin_one]
      exact (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ))).zero_mem

/-- Embedding `oneDimMasterSet N` into `Fin 1 → ℤ` via `e1 : (Fin 1 → ℤ) ≃+ ℤ` preserves the
fundamental domain and anchored rigidity properties. -/
theorem oneDimEmbeddedMaster_props (e1 : (Fin 1 → ℤ) ≃+ ℤ) {N : ℕ} (hN : 4 ≤ N) :
    (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) =
      e1.symm '' (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ) ∧
    IsDirectSum (((oneDimMasterSet N).map e1.symm.toEmbedding : Finset (Fin 1 → ℤ)) :
        Set (Fin 1 → ℤ))
      (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) Set.univ ∧
    TileZero (fun _ : Fin 1 ↦
        (((oneDimMasterSet N).map e1.symm.toEmbedding : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)))
      Set.univ =
      {fun _ : Fin 1 ↦ (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ))} :=
  oneDimEmbedded_props_of e1 (oneDimMasterSet N)
    (oneDimMasterSet_isFundamentalDomain hN) (oneDimMasterSet_tileZero_eq hN)

/-- Embedding `oneDimSplitMasterSet N` into `Fin 1 → ℤ` via `e1 : (Fin 1 → ℤ) ≃+ ℤ` preserves
the fundamental domain and anchored rigidity properties. -/
theorem oneDimEmbeddedSplitMaster_props (e1 : (Fin 1 → ℤ) ≃+ ℤ) {N : ℕ} (hN : 4 ≤ N) :
    (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) =
      e1.symm '' (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ) ∧
    IsDirectSum (((oneDimSplitMasterSet N).map e1.symm.toEmbedding : Finset (Fin 1 → ℤ)) :
        Set (Fin 1 → ℤ))
      (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) Set.univ ∧
    TileZero (fun _ : Fin 1 ↦
        (((oneDimSplitMasterSet N).map e1.symm.toEmbedding : Finset (Fin 1 → ℤ)) :
          Set (Fin 1 → ℤ)))
      Set.univ =
      {fun _ : Fin 1 ↦ (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ))} :=
  oneDimEmbedded_props_of e1 (oneDimSplitMasterSet N)
    (oneDimSplitMasterSet_isFundamentalDomain hN) (oneDimSplitMasterSet_tileZero_eq hN)

/-- Frobenius coin-exchange step invariance: if a partition $(C_0, \dots, C_{s-1})$ has union
invariant under $\pm \Delta$ and each $C_j$ is closed under subtracting $(3j + 3)\Delta$ and
$(3j + 4)\Delta$, then each $C_j$ is invariant under $\pm \Delta$. -/
theorem frobenius_step_invariant {s : ℕ} (Δ : ℤ) (C : Fin s → Set ℤ)
    (hdisj : Pairwise (Disjoint on C))
    (hU_step : ∀ x ∈ ⋃ j, C j, x + Δ ∈ ⋃ j, C j ∧ x - Δ ∈ ⋃ j, C j)
    (hback : ∀ (j : Fin s) (c : ℤ), c ∈ C j →
      c - (3 * (j.1 : ℤ) + 3) * Δ ∈ C j ∧ c - (3 * (j.1 : ℤ) + 4) * Δ ∈ C j) :
    ∀ (j : Fin s) (c : ℤ), c ∈ C j → c + Δ ∈ C j ∧ c - Δ ∈ C j := by
  have hsub_nat : ∀ (j : Fin s) (m : ℕ) (c : ℤ),
      (3 * j.1 + 3) * (3 * j.1 + 3) ≤ m → c ∈ C j → c - (m : ℤ) * Δ ∈ C j := by
    intro j m c hm hc
    let A : ℕ := 3 * j.1 + 3
    let B : ℕ := 3 * j.1 + 4
    have hA_step : ∀ (u : ℕ) (x : ℤ), x ∈ C j → x - (u : ℤ) * (A : ℤ) * Δ ∈ C j := by
      intro u
      induction u with
      | zero => intro x hx; simpa using hx
      | succ u ih =>
        intro x hx
        have h1 : x - ((u + 1 : ℕ) : ℤ) * (A : ℤ) * Δ =
            (x - (u : ℤ) * (A : ℤ) * Δ) - (3 * (j.1 : ℤ) + 3) * Δ := by
          dsimp [A]; ring
        rw [h1]; exact (hback j _ (ih x hx)).1
    have hB_step : ∀ (v : ℕ) (x : ℤ), x ∈ C j → x - (v : ℤ) * (B : ℤ) * Δ ∈ C j := by
      intro v
      induction v with
      | zero => intro x hx; simpa using hx
      | succ v ih =>
        intro x hx
        have h1 : x - ((v + 1 : ℕ) : ℤ) * (B : ℤ) * Δ =
            (x - (v : ℤ) * (B : ℤ) * Δ) - (3 * (j.1 : ℤ) + 4) * Δ := by
          dsimp [B]; ring
        rw [h1]; exact (hback j _ (ih x hx)).2
    have hA_pos : 0 < A := by dsimp [A]; omega
    let q : ℕ := m / A
    let r : ℕ := m % A
    have hr_lt : r < A := Nat.mod_lt m hA_pos
    have hq_ge : A ≤ q := (Nat.le_div_iff_mul_le hA_pos).mpr hm
    have hm_decomp : (m : ℤ) = ((q - r : ℕ) : ℤ) * (A : ℤ) + (r : ℤ) * (B : ℤ) := by
      have hqr : ((q - r : ℕ) : ℤ) = (q : ℤ) - (r : ℤ) := Nat.cast_sub (by omega)
      have hdiv : A * q + r = m := Nat.div_add_mod m A
      have hdivZ : (A : ℤ) * (q : ℤ) + (r : ℤ) = (m : ℤ) := by exact_mod_cast hdiv
      have hB_eq : (B : ℤ) = (A : ℤ) + 1 := by dsimp [A, B]; ring
      rw [hqr, hB_eq]; linarith
    have heq : c - (m : ℤ) * Δ =
        (c - ((q - r : ℕ) : ℤ) * (A : ℤ) * Δ) - (r : ℤ) * (B : ℤ) * Δ := by
      rw [hm_decomp]; ring
    rw [heq]
    exact hB_step r _ (hA_step (q - r) c hc)
  let M : ℕ := (3 * s + 3) * (3 * s + 3)
  have hM_ge : ∀ j : Fin s, (3 * j.1 + 3) * (3 * j.1 + 3) ≤ M - 1 := fun j ↦ by
    have hj : 3 * j.1 + 3 ≤ 3 * s := by have := j.2; omega
    have hsq1 : (3 * j.1 + 3) * (3 * j.1 + 3) ≤ (3 * s) * (3 * s) := Nat.mul_le_mul hj hj
    have hsq2 : (3 * s) * (3 * s) + 1 ≤ M := by dsimp [M]; nlinarith
    omega
  have hplus : ∀ (j : Fin s) (c : ℤ), c ∈ C j → c + Δ ∈ C j := by
    intro j c hc
    have hcU : c ∈ ⋃ l, C l := Set.mem_iUnion.mpr ⟨j, hc⟩
    obtain ⟨_, ⟨j', rfl⟩, hcj'⟩ := (hU_step c hcU).1
    have h1 : (c + Δ) - (M : ℤ) * Δ ∈ C j' :=
      hsub_nat j' M (c + Δ) (le_trans (hM_ge j') (Nat.sub_le M 1)) hcj'
    have h2 : c - ((M - 1 : ℕ) : ℤ) * Δ ∈ C j := hsub_nat j (M - 1) c (hM_ge j) hc
    have heq : (c + Δ) - (M : ℤ) * Δ = c - ((M - 1 : ℕ) : ℤ) * Δ := by
      have hM1 : 1 ≤ M := by dsimp [M]; nlinarith
      have hcast : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := Nat.cast_sub hM1
      rw [hcast]; ring
    rw [heq] at h1
    by_cases hjj' : j' = j
    · exact hjj' ▸ hcj'
    · exact absurd h2 (Set.disjoint_left.mp (hdisj hjj') h1)
  intro j c hc
  refine ⟨hplus j c hc, ?_⟩
  have hcU : c ∈ ⋃ l, C l := Set.mem_iUnion.mpr ⟨j, hc⟩
  obtain ⟨_, ⟨j'', rfl⟩, hcj''⟩ := (hU_step c hcU).2
  have hc_in : (c - Δ) + Δ ∈ C j'' := hplus j'' (c - Δ) hcj''
  rw [sub_add_cancel] at hc_in
  by_cases hjj'' : j'' = j
  · exact hjj'' ▸ hcj''
  · exact absurd hc (Set.disjoint_left.mp (hdisj hjj'') hc_in)

end AuxTiles

/-! ### Rigidity of the 1D Auxiliary Tile Tuple -/

section OneDimRigidity

private lemma oneDim_no_close {s w : ℕ} {C1 : Fin s → Set ℤ}
    (hdisj_pt : ∀ {i₁ i₂ : Fin s} {c₁ c₂ t₁ t₂ : ℤ},
      c₁ ∈ C1 i₁ → c₂ ∈ C1 i₂ → t₁ ∈ oneDimAuxTile s w i₁.1 → t₂ ∈ oneDimAuxTile s w i₂.1 →
      c₁ + t₁ = c₂ + t₂ → i₁ = i₂ ∧ c₁ = c₂ ∧ t₁ = t₂)
    {i₁ i₂ : Fin s} {c₁ c₂ : ℤ} (hc₁ : c₁ ∈ C1 i₁) (hc₂ : c₂ ∈ C1 i₂)
    (hlo : 1 ≤ c₂ - c₁) (hhi : c₂ - c₁ ≤ ((6 * s + 14 : ℕ) : ℤ) - 2) : False := by
  have hi₁1 : (i₁.1 : ℤ) + 1 ≤ s := by exact_mod_cast i₁.2
  have hi₁0 : (0 : ℤ) ≤ i₁.1 := Nat.cast_nonneg i₁.1
  have hi₂1 : (i₂.1 : ℤ) + 1 ≤ s := by exact_mod_cast i₂.2
  have hi₂0 : (0 : ℤ) ≤ i₂.1 := Nat.cast_nonneg i₂.1
  let δ : ℤ := c₂ - c₁
  by_cases hδ2 : δ ≤ 2
  · have hδ_Tj : δ ∈ oneDimAuxTile s w i₁.1 := by
      rw [mem_oneDimAuxTile_iff]; left
      refine ⟨by dsimp [δ]; omega, by dsimp [δ]; omega, ?_⟩
      simp only [oneDimDentPair, Finset.mem_insert, Finset.mem_singleton]
      dsimp [δ]; rintro (h | h) <;> omega
    obtain ⟨_, hceq, _⟩ := hdisj_pt hc₁ hc₂ hδ_Tj zero_mem_oneDimAuxTile (by dsimp [δ]; linarith)
    omega
  · by_cases hδ_hi : δ ≤ ((6 * s + 14 : ℕ) : ℤ) - 4
    · have hex_v : ∃ v ∈ ({0, 1, 2} : Finset ℤ), δ + v ∉ oneDimDentPair s i₁.1 := by
        by_contra hall; push Not at hall
        have h0 := hall 0 (by simp); have h1 := hall 1 (by simp); have h2 := hall 2 (by simp)
        simp only [oneDimDentPair, Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
      obtain ⟨v, hv012, hv_notD⟩ := hex_v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv012
      have hv_Tj₂ : v ∈ oneDimAuxTile s w i₂.1 := by
        rw [mem_oneDimAuxTile_iff]; left
        refine ⟨by rcases hv012 with rfl | rfl | rfl <;> omega,
          by rcases hv012 with rfl | rfl | rfl <;> omega, ?_⟩
        simp only [oneDimDentPair, Finset.mem_insert, Finset.mem_singleton]
        rcases hv012 with rfl | rfl | rfl <;> rintro (h | h) <;> omega
      have hδv_Tj₁ : δ + v ∈ oneDimAuxTile s w i₁.1 := by
        rw [mem_oneDimAuxTile_iff]; left
        refine ⟨by dsimp [δ]; rcases hv012 with rfl | rfl | rfl <;> omega,
          by dsimp [δ]; rcases hv012 with rfl | rfl | rfl <;> omega, hv_notD⟩
      obtain ⟨_, hceq, _⟩ := hdisj_pt hc₁ hc₂ hδv_Tj₁ hv_Tj₂ (by dsimp [δ]; linarith)
      omega
    · have hδ_Tj : δ ∈ oneDimAuxTile s w i₁.1 := by
        rw [mem_oneDimAuxTile_iff]; left
        refine ⟨by dsimp [δ]; omega, by dsimp [δ]; omega, ?_⟩
        simp only [oneDimDentPair, Finset.mem_insert, Finset.mem_singleton]
        dsimp [δ]; rintro (h | h) <;> omega
      obtain ⟨_, hceq, _⟩ := hdisj_pt hc₁ hc₂ hδ_Tj zero_mem_oneDimAuxTile (by dsimp [δ]; linarith)
      omega

private lemma oneDim_bump_pigeonhole {s w : ℕ} {C1 : Fin s → Set ℤ}
    (hno_close : ∀ {i₁ i₂ : Fin s} {c₁ c₂ : ℤ},
      c₁ ∈ C1 i₁ → c₂ ∈ C1 i₂ → 1 ≤ c₂ - c₁ → c₂ - c₁ ≤ ((6 * s + 14 : ℕ) : ℤ) - 2 → False)
    (z₀ : ℤ) (ι : Fin (2 * s + 1) → ℕ)
    (hι_inj : Function.Injective ι) (hι_hi : ∀ m : Fin (2 * s + 1), ι m ≤ 2 * s + 2)
    (hall : ∀ m : Fin (2 * s + 1), ∃ (j'' : Fin s) (e : ℤ) (b : Bool),
      e ∈ C1 j'' ∧
      e + (if b then
        2 * (s : ℤ) + 4 + 2 * (j''.1 : ℤ) +
          (3 * (j''.1 : ℤ) + 4) * (((6 * s + 14 : ℕ) : ℤ) * (w : ℤ))
      else
        (s : ℤ) + 2 + (j''.1 : ℤ) +
          (3 * (j''.1 : ℤ) + 3) * (((6 * s + 14 : ℕ) : ℤ) * (w : ℤ))) = z₀ - (ι m : ℤ)) :
    False := by
  choose j'' e b he hb using hall
  let f : Fin (2 * s + 1) → Fin s × Bool := fun m ↦ (j'' m, b m)
  have hcard : Fintype.card (Fin s × Bool) < Fintype.card (Fin (2 * s + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  obtain ⟨m₁, m₂, hmne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hj_eq : j'' m₁ = j'' m₂ := congrArg Prod.fst hfeq
  have hb_eq : b m₁ = b m₂ := congrArg Prod.snd hfeq
  have h1 := hb m₁
  have h2 := hb m₂
  rw [hj_eq, hb_eq] at h1
  have hm1_hi : (ι m₁ : ℤ) ≤ 2 * (s : ℤ) + 2 := by exact_mod_cast hι_hi m₁
  have hm2_hi : (ι m₂ : ℤ) ≤ 2 * (s : ℤ) + 2 := by exact_mod_cast hι_hi m₂
  have hm1_0 : (0 : ℤ) ≤ ι m₁ := Nat.cast_nonneg (ι m₁)
  have hm2_0 : (0 : ℤ) ≤ ι m₂ := Nat.cast_nonneg (ι m₂)
  have hmne' : (ι m₁ : ℤ) ≠ (ι m₂ : ℤ) := fun h ↦ hmne (hι_inj (Nat.cast_injective h))
  by_cases hlt : (ι m₂ : ℤ) < (ι m₁ : ℤ)
  · exact hno_close (he m₁) (he m₂) (by omega) (by push_cast; omega)
  · exact hno_close (he m₂) (he m₁) (by omega) (by push_cast; omega)

private lemma oneDim_not_N_sub_one {s w : ℕ} {C1 : Fin s → Set ℤ}
    (hunion : (⋃ j, (oneDimAuxTile s w j.1 : Set ℤ) + C1 j) = Set.univ)
    (hdisj_pt : ∀ {i₁ i₂ : Fin s} {c₁ c₂ t₁ t₂ : ℤ},
      c₁ ∈ C1 i₁ → c₂ ∈ C1 i₂ → t₁ ∈ oneDimAuxTile s w i₁.1 → t₂ ∈ oneDimAuxTile s w i₂.1 →
      c₁ + t₁ = c₂ + t₂ → i₁ = i₂ ∧ c₁ = c₂ ∧ t₁ = t₂)
    (hno_close : ∀ {i₁ i₂ : Fin s} {c₁ c₂ : ℤ},
      c₁ ∈ C1 i₁ → c₂ ∈ C1 i₂ → 1 ≤ c₂ - c₁ → c₂ - c₁ ≤ ((6 * s + 14 : ℕ) : ℤ) - 2 → False)
    {c : ℤ} (hc : c ∈ ⋃ j, C1 j) :
    c + ((6 * s + 14 : ℕ) : ℤ) - 1 ∉ ⋃ j, C1 j := by
  classical
  let N : ℕ := 6 * s + 14
  let U1 : Set ℤ := ⋃ j, C1 j
  have hno_close_U1 : ∀ c₁ ∈ U1, ∀ c₂ ∈ U1, 1 ≤ c₂ - c₁ → c₂ - c₁ ≤ (N : ℤ) - 2 → False := by
    rintro c₁ ⟨_, ⟨i₁, rfl⟩, hc₁⟩ c₂ ⟨_, ⟨i₂, rfl⟩, hc₂⟩ hlo hhi
    exact hno_close hc₁ hc₂ hlo hhi
  intro hd
  rcases hc with ⟨_, ⟨j, rfl⟩, hcj⟩
  rcases hd with ⟨_, ⟨jd, rfl⟩, hdj⟩
  have htop_Tj : (2 * N : ℤ) - 1 ∈ oneDimAuxTile s w j.1 := by
    rw [mem_oneDimAuxTile_iff]; right; left; rfl
  have htop_Tjd : (2 * N : ℤ) - 1 ∈ oneDimAuxTile s w jd.1 := by
    rw [mem_oneDimAuxTile_iff]; right; left; rfl
  have hmid_empty : ∀ x : ℤ, c + (N : ℤ) ≤ x → x ≤ c + 2 * (N : ℤ) - 1 → x ∉ U1 := by
    intro x hx1 hx2 hxU
    rcases hxU with ⟨_, ⟨jx, rfl⟩, hxj⟩
    by_cases hx3 : x ≤ c + 2 * (N : ℤ) - 3
    · exact hno_close_U1 (c + (N : ℤ) - 1) ⟨_, ⟨jd, rfl⟩, hdj⟩
        x ⟨C1 jx, ⟨jx, rfl⟩, hxj⟩ (by omega) (by omega)
    · by_cases hx2' : x = c + 2 * (N : ℤ) - 2
      · have h1_Tjx : (1 : ℤ) ∈ oneDimAuxTile s w jx.1 := by
          rw [mem_oneDimAuxTile_iff]; left
          refine ⟨by omega, by dsimp [N]; omega, ?_⟩
          simp only [oneDimDentPair, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h) <;> omega
        obtain ⟨_, hxc, _⟩ := hdisj_pt hxj hcj h1_Tjx htop_Tj (by omega)
        omega
      · obtain ⟨_, hxc, _⟩ := hdisj_pt hxj hcj zero_mem_oneDimAuxTile htop_Tj (by omega)
        omega
  apply @oneDim_bump_pigeonhole s w C1 hno_close (c + 2 * (N : ℤ) + 2 * (s : ℤ)) (fun m ↦ m.1)
    (fun _ _ h ↦ Fin.ext h) (fun m ↦ by have := m.2; omega)
  intro m
  have hm_hi : (m.1 : ℤ) ≤ 2 * (s : ℤ) := by
    have : m.1 < 2 * s + 1 := m.2; exact_mod_cast Nat.le_of_lt_succ this
  have hm_0 : (0 : ℤ) ≤ m.1 := Nat.cast_nonneg m.1
  have hcov : c + 2 * (N : ℤ) + 2 * (s : ℤ) - (m.1 : ℤ) ∈
      ⋃ j'', (oneDimAuxTile s w j''.1 : Set ℤ) + C1 j'' := by
    rw [hunion]; exact Set.mem_univ _
  simp only [Set.mem_iUnion, Set.mem_add] at hcov
  obtain ⟨j'', t'', ht'', e, he, hte⟩ := hcov
  have heU : e ∈ U1 := ⟨C1 j'', ⟨j'', rfl⟩, he⟩
  have hj''1 : (j''.1 : ℤ) + 1 ≤ s := by exact_mod_cast j''.2
  have hj''0 : (0 : ℤ) ≤ j''.1 := Nat.cast_nonneg j''.1
  rw [Finset.mem_coe, mem_oneDimAuxTile_iff] at ht''
  rcases ht'' with ⟨_, ht''hi, _⟩ | rfl | rfl | rfl
  · exfalso
    by_cases he2N : e ≤ c + 2 * (N : ℤ) - 1
    · exact hmid_empty e (by dsimp [N]; omega) he2N heU
    · let t' : ℤ := c + 3 * (N : ℤ) - 2 - e
      have ht'_mem : t' ∈ oneDimAuxTile s w j''.1 := by
        rw [mem_oneDimAuxTile_iff]; left
        refine ⟨by dsimp [N, t']; omega, by dsimp [N, t']; omega, ?_⟩
        simp only [oneDimDentPair, Finset.mem_insert, Finset.mem_singleton]
        dsimp [N, t']; rintro (h | h) <;> omega
      obtain ⟨_, he_eq, _⟩ := hdisj_pt he hdj ht'_mem htop_Tjd
        (by dsimp [N, t']; ring)
      omega
  · exfalso
    exact hno_close hcj he (by omega) (by dsimp [N]; omega)
  · exact ⟨j'', e, false, he, by dsimp [N] at hte ⊢; linarith⟩
  · exact ⟨j'', e, true, he, by dsimp [N] at hte ⊢; linarith⟩

private lemma oneDim_union_eq_scaleTop {s w : ℕ} {C1 : Fin s → Set ℤ}
    (hunion : (⋃ j, (oneDimAuxTile s w j.1 : Set ℤ) + C1 j) = Set.univ)
    (h0mem : (0 : ℤ) ∈ ⋃ j, C1 j)
    (hdisj_pt : ∀ {i₁ i₂ : Fin s} {c₁ c₂ t₁ t₂ : ℤ},
      c₁ ∈ C1 i₁ → c₂ ∈ C1 i₂ → t₁ ∈ oneDimAuxTile s w i₁.1 → t₂ ∈ oneDimAuxTile s w i₂.1 →
      c₁ + t₁ = c₂ + t₂ → i₁ = i₂ ∧ c₁ = c₂ ∧ t₁ = t₂) :
    (⋃ j, C1 j) = (scaleSubgroup (6 * s + 14) (⊤ : AddSubgroup ℤ) : Set ℤ) := by
  let N : ℕ := 6 * s + 14
  have hNpos : (0 : ℤ) < N := by dsimp [N]; omega
  let U1 : Set ℤ := ⋃ j, C1 j
  have hno_close : ∀ {i₁ i₂ : Fin s} {c₁ c₂ : ℤ},
      c₁ ∈ C1 i₁ → c₂ ∈ C1 i₂ → 1 ≤ c₂ - c₁ → c₂ - c₁ ≤ (N : ℤ) - 2 → False :=
    fun hc₁ hc₂ hlo hhi ↦ oneDim_no_close hdisj_pt hc₁ hc₂ hlo hhi
  have hno_close_U1 : ∀ c₁ ∈ U1, ∀ c₂ ∈ U1, 1 ≤ c₂ - c₁ → c₂ - c₁ ≤ (N : ℤ) - 2 → False := by
    rintro c₁ ⟨_, ⟨i₁, rfl⟩, hc₁⟩ c₂ ⟨_, ⟨i₂, rfl⟩, hc₂⟩ hlo hhi
    exact hno_close hc₁ hc₂ hlo hhi
  have hnot_N1 : ∀ c ∈ U1, c + (N : ℤ) - 1 ∉ U1 :=
    fun c hc ↦ oneDim_not_N_sub_one hunion hdisj_pt hno_close hc
  have hU1_back : ∀ c ∈ U1, c - (N : ℤ) ∈ U1 := by
    intro c hc
    by_contra hnot
    rcases hc with ⟨_, ⟨j, rfl⟩, hcj⟩
    have hcU : c ∈ U1 := ⟨C1 j, ⟨j, rfl⟩, hcj⟩
    have hleft_empty : ∀ e ∈ U1, ¬(c - (N : ℤ) - 2 * (s : ℤ) - 1 ≤ e ∧ e ≤ c - 1) := by
      intro e heU ⟨hlo, hhi⟩
      by_cases he1 : e ≥ c - (N : ℤ) + 2
      · exact hno_close_U1 e heU c hcU (by omega) (by omega)
      · by_cases he2 : e = c - (N : ℤ) + 1
        · have he_c : e + (N : ℤ) - 1 = c := by omega
          exact hnot_N1 e heU (he_c ▸ hcU)
        · by_cases he3 : e = c - (N : ℤ)
          · exact hnot (he3 ▸ heU)
          · rcases heU with ⟨_, ⟨je, rfl⟩, hej⟩
            have htop_Tje : (2 * N : ℤ) - 1 ∈ oneDimAuxTile s w je.1 := by
              rw [mem_oneDimAuxTile_iff]; right; left; rfl
            have hcov_Tj : e + ((2 * N : ℤ) - 1) - c ∈ oneDimAuxTile s w j.1 := by
              rw [mem_oneDimAuxTile_iff]; left
              refine ⟨by dsimp [N]; omega, by dsimp [N]; omega, ?_⟩
              simp only [oneDimDentPair, Finset.mem_insert, Finset.mem_singleton]
              dsimp [N]; rintro (h | h) <;> omega
            obtain ⟨_, hec, _⟩ := hdisj_pt hej hcj htop_Tje hcov_Tj (by ring)
            omega
    have hex_top_eq : ∀ m : Fin (2 * s + 1),
        (∃ (j'' : Fin s) (e : ℤ), e ∈ C1 j'' ∧ e + ((2 * N : ℤ) - 1) = c - 1 - (m.1 : ℤ)) →
        c - 2 * (N : ℤ) - (m.1 : ℤ) ∈ U1 := by
      rintro m ⟨j'', e, he, hte⟩
      have : e = c - 2 * (N : ℤ) - (m.1 : ℤ) := by linarith
      exact this ▸ ⟨C1 j'', ⟨j'', rfl⟩, he⟩
    have hat_most_one : ∀ m₁ m₂ : Fin (2 * s + 1),
        c - 2 * (N : ℤ) - (m₁.1 : ℤ) ∈ U1 →
        c - 2 * (N : ℤ) - (m₂.1 : ℤ) ∈ U1 → m₁ = m₂ := by
      intro m₁ m₂ hm₁ hm₂
      by_contra hne
      have hm1_hi : (m₁.1 : ℤ) ≤ 2 * (s : ℤ) := by
        have : m₁.1 < 2 * s + 1 := m₁.2; exact_mod_cast Nat.le_of_lt_succ this
      have hm2_hi : (m₂.1 : ℤ) ≤ 2 * (s : ℤ) := by
        have : m₂.1 < 2 * s + 1 := m₂.2; exact_mod_cast Nat.le_of_lt_succ this
      have hmne' : (m₁.1 : ℤ) ≠ (m₂.1 : ℤ) := fun h ↦ hne (Fin.ext (Nat.cast_injective h))
      by_cases hlt : (m₁.1 : ℤ) < (m₂.1 : ℤ)
      · exact hno_close_U1 _ hm₂ _ hm₁ (by omega) (by dsimp [N]; omega)
      · exact hno_close_U1 _ hm₁ _ hm₂ (by omega) (by dsimp [N]; omega)
    by_cases hex_m0 : ∃ m₀ : Fin (2 * s + 1), c - 2 * (N : ℤ) - (m₀.1 : ℤ) ∈ U1
    · obtain ⟨m₀, hm₀⟩ := hex_m0
      let z_val : Fin (2 * s + 1) → ℤ := fun m ↦
        if m = m₀ then c - 1 - (2 * (s : ℤ) + 1) else c - 1 - (m.1 : ℤ)
      have hchoose : ∀ m : Fin (2 * s + 1), ∃ (j'' : Fin s) (e : ℤ) (b : Bool),
          e ∈ C1 j'' ∧
          e + (if b then
            2 * (s : ℤ) + 4 + 2 * (j''.1 : ℤ) + (3 * (j''.1 : ℤ) + 4) * ((N : ℤ) * (w : ℤ))
          else
            (s : ℤ) + 2 + (j''.1 : ℤ) + (3 * (j''.1 : ℤ) + 3) * ((N : ℤ) * (w : ℤ))) =
            z_val m := by
        intro m
        have hm_hi : (m.1 : ℤ) ≤ 2 * (s : ℤ) := by
          have : m.1 < 2 * s + 1 := m.2; exact_mod_cast Nat.le_of_lt_succ this
        have hm_0 : (0 : ℤ) ≤ m.1 := Nat.cast_nonneg m.1
        have hcov : z_val m ∈ ⋃ j'', (oneDimAuxTile s w j''.1 : Set ℤ) + C1 j'' := by
          rw [hunion]; exact Set.mem_univ _
        simp only [Set.mem_iUnion, Set.mem_add] at hcov
        obtain ⟨j'', t'', ht'', e, he, hte⟩ := hcov
        have heU : e ∈ U1 := ⟨C1 j'', ⟨j'', rfl⟩, he⟩
        rw [Finset.mem_coe, mem_oneDimAuxTile_iff] at ht''
        rcases ht'' with ⟨_, _, _⟩ | rfl | rfl | rfl
        · exfalso
          by_cases hmm0 : m = m₀
          · dsimp [z_val] at hte; simp only [hmm0, ↓reduceIte] at hte
            exact hleft_empty e heU ⟨by dsimp [N]; omega, by omega⟩
          · dsimp [z_val] at hte; simp only [hmm0, ↓reduceIte] at hte
            exact hleft_empty e heU ⟨by dsimp [N]; omega, by omega⟩
        · exfalso
          by_cases hmm0 : m = m₀
          · dsimp [z_val] at hte; simp only [hmm0, ↓reduceIte] at hte
            have he_eq : e = c - 2 * (N : ℤ) - (2 * (s : ℤ) + 1) := by dsimp [N] at hte ⊢; linarith
            have hm₀_hi : (m₀.1 : ℤ) ≤ 2 * (s : ℤ) := by
              have : m₀.1 < 2 * s + 1 := m₀.2; exact_mod_cast Nat.le_of_lt_succ this
            exact hno_close_U1 e (he_eq ▸ heU) _ hm₀ (by omega) (by dsimp [N]; omega)
          · dsimp [z_val] at hte; simp only [hmm0, ↓reduceIte] at hte
            exact hmm0 (hat_most_one m m₀
              (hex_top_eq m ⟨j'', e, he, by dsimp [N] at *; linarith⟩) hm₀)
        · exact ⟨j'', e, false, he, by dsimp [N] at *; linarith⟩
        · exact ⟨j'', e, true, he, by dsimp [N] at *; linarith⟩
      choose j'' e b he hb using hchoose
      let f : Fin (2 * s + 1) → Fin s × Bool := fun m ↦ (j'' m, b m)
      have hcard : Fintype.card (Fin s × Bool) < Fintype.card (Fin (2 * s + 1)) := by
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
      obtain ⟨m₁, m₂, hmne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hj_eq : j'' m₁ = j'' m₂ := congrArg Prod.fst hfeq
      have hb_eq : b m₁ = b m₂ := congrArg Prod.snd hfeq
      have h1 := hb m₁; have h2 := hb m₂
      rw [hj_eq, hb_eq] at h1
      have hm1_hi : (m₁.1 : ℤ) ≤ 2 * (s : ℤ) := by
        have : m₁.1 < 2 * s + 1 := m₁.2; exact_mod_cast Nat.le_of_lt_succ this
      have hm2_hi : (m₂.1 : ℤ) ≤ 2 * (s : ℤ) := by
        have : m₂.1 < 2 * s + 1 := m₂.2; exact_mod_cast Nat.le_of_lt_succ this
      have hm1_0 : (0 : ℤ) ≤ m₁.1 := Nat.cast_nonneg m₁.1
      have hm2_0 : (0 : ℤ) ≤ m₂.1 := Nat.cast_nonneg m₂.1
      have hmne' : (m₁.1 : ℤ) ≠ (m₂.1 : ℤ) := fun h ↦ hmne (Fin.ext (Nat.cast_injective h))
      have hz_ne : z_val m₁ ≠ z_val m₂ := by
        dsimp [z_val]; split_ifs with h1m h2m h2m
        · exact absurd (h1m.trans h2m.symm) hmne
        · omega
        · omega
        · omega
      have hz_lo : c - 1 - (2 * (s : ℤ) + 1) ≤ z_val m₁ ∧
          c - 1 - (2 * (s : ℤ) + 1) ≤ z_val m₂ := by dsimp [z_val]; split_ifs <;> omega
      have hz_hi : z_val m₁ ≤ c - 1 ∧ z_val m₂ ≤ c - 1 := by dsimp [z_val]; split_ifs <;> omega
      by_cases hlt : z_val m₁ < z_val m₂
      · exact hno_close (he m₁) (he m₂) (by omega) (by dsimp [N]; omega)
      · exact hno_close (he m₂) (he m₁) (by omega) (by dsimp [N]; omega)
    · push Not at hex_m0
      apply @oneDim_bump_pigeonhole s w C1 hno_close (c - 1) (fun m ↦ m.1)
        (fun _ _ h ↦ Fin.ext h) (fun m ↦ by have := m.2; omega)
      intro m
      have hm_hi : (m.1 : ℤ) ≤ 2 * (s : ℤ) := by
        have : m.1 < 2 * s + 1 := m.2; exact_mod_cast Nat.le_of_lt_succ this
      have hm_0 : (0 : ℤ) ≤ m.1 := Nat.cast_nonneg m.1
      have hcov : c - 1 - (m.1 : ℤ) ∈ ⋃ j'', (oneDimAuxTile s w j''.1 : Set ℤ) + C1 j'' := by
        rw [hunion]; exact Set.mem_univ _
      simp only [Set.mem_iUnion, Set.mem_add] at hcov
      obtain ⟨j'', t'', ht'', e, he, hte⟩ := hcov
      have heU : e ∈ U1 := ⟨C1 j'', ⟨j'', rfl⟩, he⟩
      rw [Finset.mem_coe, mem_oneDimAuxTile_iff] at ht''
      rcases ht'' with ⟨_, _, _⟩ | rfl | rfl | rfl
      · exfalso; exact hleft_empty e heU ⟨by dsimp [N]; omega, by omega⟩
      · exfalso; exact hex_m0 m (hex_top_eq m ⟨j'', e, he, by dsimp [N] at *; linarith⟩)
      · exact ⟨j'', e, false, he, by dsimp [N] at *; linarith⟩
      · exact ⟨j'', e, true, he, by dsimp [N] at *; linarith⟩
  have hU1_fwd : ∀ c ∈ U1, c + (N : ℤ) ∈ U1 := by
    intro c hc
    by_contra hnot
    have hright_empty : ∀ e ∈ U1, ¬(c + 1 ≤ e ∧ e ≤ c + (N : ℤ) + 2 * (s : ℤ)) := by
      intro e heU ⟨hlo, hhi⟩
      by_cases he1 : e ≤ c + (N : ℤ) - 2
      · exact hno_close_U1 c hc e heU (by omega) (by omega)
      · by_cases he2 : e = c + (N : ℤ) - 1
        · exact hnot_N1 c hc (he2 ▸ heU)
        · by_cases he3 : e = c + (N : ℤ)
          · exact hnot (he3 ▸ heU)
          · exact hno_close_U1 c hc (e - (N : ℤ)) (hU1_back e heU)
              (by omega) (by dsimp [N]; omega)
    apply @oneDim_bump_pigeonhole s w C1 hno_close (c + (N : ℤ) + 2 * (s : ℤ)) (fun m ↦ m.1)
      (fun _ _ h ↦ Fin.ext h) (fun m ↦ by have := m.2; omega)
    intro m
    have hm_hi : (m.1 : ℤ) ≤ 2 * (s : ℤ) := by
      have : m.1 < 2 * s + 1 := m.2; exact_mod_cast Nat.le_of_lt_succ this
    have hm_0 : (0 : ℤ) ≤ m.1 := Nat.cast_nonneg m.1
    have hcov : c + (N : ℤ) + 2 * (s : ℤ) - (m.1 : ℤ) ∈
        ⋃ j'', (oneDimAuxTile s w j''.1 : Set ℤ) + C1 j'' := by
      rw [hunion]; exact Set.mem_univ _
    simp only [Set.mem_iUnion, Set.mem_add] at hcov
    obtain ⟨j'', t'', ht'', e, he, hte⟩ := hcov
    have heU : e ∈ U1 := ⟨C1 j'', ⟨j'', rfl⟩, he⟩
    rw [Finset.mem_coe, mem_oneDimAuxTile_iff] at ht''
    rcases ht'' with ⟨_, _, _⟩ | rfl | rfl | rfl
    · exfalso; exact hright_empty e heU ⟨by omega, by omega⟩
    · exfalso
      exact hno_close_U1 (c - (N : ℤ)) (hU1_back c hc) e heU (by omega) (by dsimp [N]; omega)
    · exact ⟨j'', e, false, he, by dsimp [N] at *; linarith⟩
    · exact ⟨j'', e, true, he, by dsimp [N] at *; linarith⟩
  have hU1_shift : ∀ (q : ℤ) (c : ℤ), c ∈ U1 → c + (N : ℤ) * q ∈ U1 := by
    intro q
    induction q using Int.induction_on with
    | zero => intro c hc; simpa using hc
    | succ n ih =>
      intro c hc
      have h1 : c + (N : ℤ) * (n + 1) = (c + (N : ℤ) * n) + (N : ℤ) := by ring
      rw [h1]; exact hU1_fwd _ (ih c hc)
    | pred n ih =>
      intro c hc
      have h1 : c + (N : ℤ) * (-↑n - 1) = (c + (N : ℤ) * (-↑n)) - (N : ℤ) := by ring
      rw [h1]; exact hU1_back _ (ih c hc)
  ext z
  simp only [SetLike.mem_coe, mem_scaleSubgroup_iff, AddSubgroup.mem_top, true_and,
    nsmul_eq_mul]
  constructor
  · intro hz
    let q : ℤ := z / (N : ℤ)
    let r : ℤ := z % (N : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg z hNpos.ne'
    have hrN : r < (N : ℤ) := Int.emod_lt_of_pos z hNpos
    have hdiv : r + (N : ℤ) * q = z := Int.emod_add_mul_ediv z (N : ℤ)
    have hr_U1 : r ∈ U1 := by
      have : z + (N : ℤ) * (-q) = r := by linarith
      rw [← this]; exact hU1_shift (-q) z hz
    by_cases hr_top : r = (N : ℤ) - 1
    · exfalso
      have h0r : (0 : ℤ) + (N : ℤ) - 1 = r := by linarith
      exact hnot_N1 0 h0mem (h0r ▸ hr_U1)
    · by_cases hr0' : r = 0
      · exact ⟨q, by linarith⟩
      · exfalso; exact hno_close_U1 0 h0mem r hr_U1 (by omega) (by omega)
  · rintro ⟨q, rfl⟩
    have h0q := hU1_shift q 0 h0mem
    dsimp [U1, N] at h0q
    simpa using h0q

private lemma oneDim_back_step {s w : ℕ} {C1 : Fin s → Set ℤ}
    (hunion : (⋃ j, (oneDimAuxTile s w j.1 : Set ℤ) + C1 j) = Set.univ)
    (hU1_eq : (⋃ j, C1 j) = (scaleSubgroup (6 * s + 14) (⊤ : AddSubgroup ℤ) : Set ℤ))
    (hdisj_pt : ∀ {i₁ i₂ : Fin s} {c₁ c₂ t₁ t₂ : ℤ},
      c₁ ∈ C1 i₁ → c₂ ∈ C1 i₂ → t₁ ∈ oneDimAuxTile s w i₁.1 → t₂ ∈ oneDimAuxTile s w i₂.1 →
      c₁ + t₁ = c₂ + t₂ → i₁ = i₂ ∧ c₁ = c₂ ∧ t₁ = t₂)
    {j : Fin s} {c : ℤ} (hc : c ∈ C1 j) :
    c - (3 * (j.1 : ℤ) + 3) * (((6 * s + 14 : ℕ) : ℤ) * (w : ℤ)) ∈ C1 j ∧
    c - (3 * (j.1 : ℤ) + 4) * (((6 * s + 14 : ℕ) : ℤ) * (w : ℤ)) ∈ C1 j := by
  let N : ℕ := 6 * s + 14
  have hNpos : (0 : ℤ) < N := by dsimp [N]; omega
  have hN_eq : (N : ℤ) = 6 * (s : ℤ) + 14 := rfl
  have hcU : c ∈ ⋃ l, C1 l := Set.mem_iUnion.mpr ⟨j, hc⟩
  rw [hU1_eq] at hcU
  simp only [SetLike.mem_coe, mem_scaleSubgroup_iff, AddSubgroup.mem_top, true_and,
    nsmul_eq_mul] at hcU
  obtain ⟨qc, rfl⟩ := hcU
  change (N : ℤ) * qc ∈ C1 j at hc
  have hj1 : (j.1 : ℤ) + 1 ≤ s := by exact_mod_cast j.2
  have hj0 : (0 : ℤ) ≤ j.1 := Nat.cast_nonneg j.1
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hmul_step : ∀ a b : ℤ, a < b → (N : ℤ) * a + (N : ℤ) ≤ (N : ℤ) * b := by
    intro a b hab
    have h1 : (N : ℤ) * (a + 1) ≤ (N : ℤ) * b :=
      Int.mul_le_mul_of_nonneg_left (by omega) hNpos.le
    have h2 : (N : ℤ) * (a + 1) = (N : ℤ) * a + (N : ℤ) := by ring
    linarith
  constructor
  · have hcov : (N : ℤ) * qc + ((s : ℤ) + 2 + (j.1 : ℤ)) ∈
        ⋃ j', (oneDimAuxTile s w j'.1 : Set ℤ) + C1 j' := by
      rw [hunion]; exact Set.mem_univ _
    simp only [Set.mem_iUnion, Set.mem_add] at hcov
    obtain ⟨j', t', ht', d, hd, htd⟩ := hcov
    have hdU : d ∈ ⋃ l, C1 l := Set.mem_iUnion.mpr ⟨j', hd⟩
    rw [hU1_eq] at hdU
    simp only [SetLike.mem_coe, mem_scaleSubgroup_iff, AddSubgroup.mem_top, true_and,
      nsmul_eq_mul] at hdU
    obtain ⟨qd, rfl⟩ := hdU
    change (N : ℤ) * qd ∈ C1 j' at hd
    have hj'1 : (j'.1 : ℤ) + 1 ≤ s := by exact_mod_cast j'.2
    have hj'0 : (0 : ℤ) ≤ j'.1 := Nat.cast_nonneg j'.1
    rw [Finset.mem_coe, mem_oneDimAuxTile_iff] at ht'
    rcases ht' with ⟨ht'0, ht'hi, ht'notD⟩ | rfl | rfl | rfl
    · exfalso
      have hq_eq : qd = qc := by
        by_cases hlt : qd < qc
        · have := hmul_step qd qc hlt; linarith
        · by_cases hgt : qc < qd
          · have := hmul_step qc qd hgt; linarith
          · omega
      subst qd
      have ht'_eq : t' = (s : ℤ) + 2 + (j.1 : ℤ) := by linarith
      by_cases hjj' : j' = j
      · subst j'; apply ht'notD; simp [oneDimDentPair, ht'_eq]
      · exact hjj' (hdisj_pt hd hc zero_mem_oneDimAuxTile zero_mem_oneDimAuxTile rfl).1
    · exfalso
      have hq_eq : qd + 2 = qc + 1 := by
        by_cases hlt : qd + 2 < qc + 1
        · have := hmul_step (qd + 2) (qc + 1) hlt
          have h1 : (N : ℤ) * (qd + 2) = (N : ℤ) * qd + 2 * (N : ℤ) := by ring
          have h2 : (N : ℤ) * (qc + 1) = (N : ℤ) * qc + (N : ℤ) := by ring
          linarith
        · by_cases hgt : qc + 1 < qd + 2
          · have := hmul_step (qc + 1) (qd + 2) hgt
            have h1 : (N : ℤ) * (qd + 2) = (N : ℤ) * qd + 2 * (N : ℤ) := by ring
            have h2 : (N : ℤ) * (qc + 1) = (N : ℤ) * qc + (N : ℤ) := by ring
            linarith
          · omega
      have hN_mul : (N : ℤ) * (qd + 2) = (N : ℤ) * (qc + 1) := congrArg ((N : ℤ) * ·) hq_eq
      have h1 : (N : ℤ) * (qd + 2) = (N : ℤ) * qd + 2 * (N : ℤ) := by ring
      have h2 : (N : ℤ) * (qc + 1) = (N : ℤ) * qc + (N : ℤ) := by ring
      linarith
    · let q' : ℤ := qd + (3 * (j'.1 : ℤ) + 3) * (w : ℤ)
      have hrew : (N : ℤ) * q' =
          (N : ℤ) * qd + (3 * (j'.1 : ℤ) + 3) * ((N : ℤ) * (w : ℤ)) := by dsimp [q']; ring
      have hq_eq : q' = qc := by
        by_cases hlt : q' < qc
        · have := hmul_step q' qc hlt; linarith
        · by_cases hgt : qc < q'
          · have := hmul_step qc q' hgt; linarith
          · omega
      have hN_mul : (N : ℤ) * q' = (N : ℤ) * qc := congrArg ((N : ℤ) * ·) hq_eq
      have hj_eq : j' = j := Fin.ext (by
        have : (j'.1 : ℤ) = (j.1 : ℤ) := by linarith
        exact_mod_cast this)
      subst j'
      have hd_eq : (N : ℤ) * qd =
          (N : ℤ) * qc - (3 * (j.1 : ℤ) + 3) * ((N : ℤ) * (w : ℤ)) := by linarith
      change (N : ℤ) * qc - (3 * (j.1 : ℤ) + 3) * ((N : ℤ) * (w : ℤ)) ∈ C1 j
      rwa [← hd_eq]
    · exfalso
      let q' : ℤ := qd + (3 * (j'.1 : ℤ) + 4) * (w : ℤ)
      have hrew : (N : ℤ) * q' =
          (N : ℤ) * qd + (3 * (j'.1 : ℤ) + 4) * ((N : ℤ) * (w : ℤ)) := by dsimp [q']; ring
      have hq_eq : q' = qc := by
        by_cases hlt : q' < qc
        · have := hmul_step q' qc hlt; linarith
        · by_cases hgt : qc < q'
          · have := hmul_step qc q' hgt; linarith
          · omega
      have hN_mul : (N : ℤ) * q' = (N : ℤ) * qc := congrArg ((N : ℤ) * ·) hq_eq
      linarith
  · have hcov : (N : ℤ) * qc + (2 * (s : ℤ) + 4 + 2 * (j.1 : ℤ)) ∈
        ⋃ j', (oneDimAuxTile s w j'.1 : Set ℤ) + C1 j' := by
      rw [hunion]; exact Set.mem_univ _
    simp only [Set.mem_iUnion, Set.mem_add] at hcov
    obtain ⟨j', t', ht', d, hd, htd⟩ := hcov
    have hdU : d ∈ ⋃ l, C1 l := Set.mem_iUnion.mpr ⟨j', hd⟩
    rw [hU1_eq] at hdU
    simp only [SetLike.mem_coe, mem_scaleSubgroup_iff, AddSubgroup.mem_top, true_and,
      nsmul_eq_mul] at hdU
    obtain ⟨qd, rfl⟩ := hdU
    change (N : ℤ) * qd ∈ C1 j' at hd
    have hj'1 : (j'.1 : ℤ) + 1 ≤ s := by exact_mod_cast j'.2
    have hj'0 : (0 : ℤ) ≤ j'.1 := Nat.cast_nonneg j'.1
    rw [Finset.mem_coe, mem_oneDimAuxTile_iff] at ht'
    rcases ht' with ⟨ht'0, ht'hi, ht'notD⟩ | rfl | rfl | rfl
    · exfalso
      have hq_eq : qd = qc := by
        by_cases hlt : qd < qc
        · have := hmul_step qd qc hlt; linarith
        · by_cases hgt : qc < qd
          · have := hmul_step qc qd hgt; linarith
          · omega
      subst qd
      have ht'_eq : t' = 2 * (s : ℤ) + 4 + 2 * (j.1 : ℤ) := by linarith
      by_cases hjj' : j' = j
      · subst j'; apply ht'notD; simp [oneDimDentPair, ht'_eq]
      · exact hjj' (hdisj_pt hd hc zero_mem_oneDimAuxTile zero_mem_oneDimAuxTile rfl).1
    · exfalso
      have hq_eq : qd + 2 = qc + 1 := by
        by_cases hlt : qd + 2 < qc + 1
        · have := hmul_step (qd + 2) (qc + 1) hlt
          have h1 : (N : ℤ) * (qd + 2) = (N : ℤ) * qd + 2 * (N : ℤ) := by ring
          have h2 : (N : ℤ) * (qc + 1) = (N : ℤ) * qc + (N : ℤ) := by ring
          linarith
        · by_cases hgt : qc + 1 < qd + 2
          · have := hmul_step (qc + 1) (qd + 2) hgt
            have h1 : (N : ℤ) * (qd + 2) = (N : ℤ) * qd + 2 * (N : ℤ) := by ring
            have h2 : (N : ℤ) * (qc + 1) = (N : ℤ) * qc + (N : ℤ) := by ring
            linarith
          · omega
      have hN_mul : (N : ℤ) * (qd + 2) = (N : ℤ) * (qc + 1) := congrArg ((N : ℤ) * ·) hq_eq
      have h1 : (N : ℤ) * (qd + 2) = (N : ℤ) * qd + 2 * (N : ℤ) := by ring
      have h2 : (N : ℤ) * (qc + 1) = (N : ℤ) * qc + (N : ℤ) := by ring
      linarith
    · exfalso
      let q' : ℤ := qd + (3 * (j'.1 : ℤ) + 3) * (w : ℤ)
      have hrew : (N : ℤ) * q' =
          (N : ℤ) * qd + (3 * (j'.1 : ℤ) + 3) * ((N : ℤ) * (w : ℤ)) := by dsimp [q']; ring
      have hq_eq : q' = qc := by
        by_cases hlt : q' < qc
        · have := hmul_step q' qc hlt; linarith
        · by_cases hgt : qc < q'
          · have := hmul_step qc q' hgt; linarith
          · omega
      have hN_mul : (N : ℤ) * q' = (N : ℤ) * qc := congrArg ((N : ℤ) * ·) hq_eq
      linarith
    · let q' : ℤ := qd + (3 * (j'.1 : ℤ) + 4) * (w : ℤ)
      have hrew : (N : ℤ) * q' =
          (N : ℤ) * qd + (3 * (j'.1 : ℤ) + 4) * ((N : ℤ) * (w : ℤ)) := by dsimp [q']; ring
      have hq_eq : q' = qc := by
        by_cases hlt : q' < qc
        · have := hmul_step q' qc hlt; linarith
        · by_cases hgt : qc < q'
          · have := hmul_step qc q' hgt; linarith
          · omega
      have hN_mul : (N : ℤ) * q' = (N : ℤ) * qc := congrArg ((N : ℤ) * ·) hq_eq
      have hj_eq : j' = j := Fin.ext (by
        have : (j'.1 : ℤ) = (j.1 : ℤ) := by linarith
        exact_mod_cast this)
      subst j'
      have hd_eq : (N : ℤ) * qd =
          (N : ℤ) * qc - (3 * (j.1 : ℤ) + 4) * ((N : ℤ) * (w : ℤ)) := by linarith
      change (N : ℤ) * qc - (3 * (j.1 : ℤ) + 4) * ((N : ℤ) * (w : ℤ)) ∈ C1 j
      rwa [← hd_eq]

/-- Forward rigidity of the 1D auxiliary tile tuple: if $C_1 \in \mathrm{Tile}_0(T^{(1)}_0,
\dots, T^{(1)}_{s-1}; \mathbb{Z})$, then the sets $C_1(j)$ are pairwise disjoint,
partition $N \mathbb{Z}$, and are $(N w)\mathbb{Z}$-periodic. -/
theorem oneDimAuxTile_tileZero_forward {s w : ℕ} {C1 : Fin s → Set ℤ}
    (hC1 : C1 ∈ TileZero (fun j : Fin s ↦ (oneDimAuxTile s w j.1 : Set ℤ)) Set.univ) :
    Pairwise (Disjoint on C1) ∧
    (⋃ j, C1 j) = (scaleSubgroup (6 * s + 14) (⊤ : AddSubgroup ℤ) : Set ℤ) ∧
    ∀ j : Fin s, ∀ q c : ℤ, c ∈ C1 j →
      c + (((6 * s + 14 : ℕ) : ℤ) * (w : ℤ)) * q ∈ C1 j := by
  let N : ℕ := 6 * s + 14
  rw [mem_tileZero_iff, mem_tile_iff] at hC1
  obtain ⟨⟨hds, hdisj, hunion⟩, _, h0mem⟩ := hC1
  have hdisj_pt : ∀ {i₁ i₂ : Fin s} {c₁ c₂ t₁ t₂ : ℤ},
      c₁ ∈ C1 i₁ → c₂ ∈ C1 i₂ → t₁ ∈ oneDimAuxTile s w i₁.1 → t₂ ∈ oneDimAuxTile s w i₂.1 →
      c₁ + t₁ = c₂ + t₂ → i₁ = i₂ ∧ c₁ = c₂ ∧ t₁ = t₂ := by
    intro i₁ i₂ c₁ c₂ t₁ t₂ hc₁ hc₂ ht₁ ht₂ heq
    by_cases hi12 : i₁ = i₂
    · subst hi12
      obtain ⟨hteq, hceq⟩ := (isDirectSum_iff.mp (hds i₁)).2.1 t₁ ht₁ c₁ hc₁ t₂ ht₂ c₂ hc₂
        (by linarith)
      exact ⟨rfl, hceq, hteq⟩
    · exfalso
      exact Set.disjoint_left.mp (hdisj hi12)
        ⟨t₁, ht₁, c₁, hc₁, add_comm t₁ c₁⟩ ⟨t₂, ht₂, c₂, hc₂, by linarith⟩
  have hU1_eq := oneDim_union_eq_scaleTop hunion h0mem hdisj_pt
  have hU1_step : ∀ x ∈ ⋃ j, C1 j,
      x + ((N : ℤ) * (w : ℤ)) ∈ ⋃ j, C1 j ∧ x - ((N : ℤ) * (w : ℤ)) ∈ ⋃ j, C1 j := by
    intro x hx
    rw [hU1_eq] at hx ⊢
    simp only [SetLike.mem_coe, mem_scaleSubgroup_iff, AddSubgroup.mem_top, true_and,
      nsmul_eq_mul] at hx ⊢
    obtain ⟨q, rfl⟩ := hx
    exact ⟨⟨q + w, by ring⟩, ⟨q - w, by ring⟩⟩
  have hC1_disj : Pairwise (Disjoint on C1) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro c hci hcj
    exact hij (hdisj_pt hci hcj zero_mem_oneDimAuxTile zero_mem_oneDimAuxTile rfl).1
  have hC1_step := frobenius_step_invariant ((N : ℤ) * (w : ℤ)) C1 hC1_disj hU1_step
    (fun j c hc ↦ oneDim_back_step hunion hU1_eq hdisj_pt hc)
  refine ⟨hC1_disj, hU1_eq, fun j q ↦ ?_⟩
  induction q using Int.induction_on with
  | zero => intro c hc; simpa using hc
  | succ n ih =>
    intro c hc
    have h1 : c + ((N : ℤ) * (w : ℤ)) * (n + 1) =
        (c + ((N : ℤ) * (w : ℤ)) * n) + ((N : ℤ) * (w : ℤ)) := by ring
    rw [h1]; exact (hC1_step j _ (ih c hc)).1
  | pred n ih =>
    intro c hc
    have h1 : c + ((N : ℤ) * (w : ℤ)) * (-↑n - 1) =
        (c + ((N : ℤ) * (w : ℤ)) * (-↑n)) - ((N : ℤ) * (w : ℤ)) := by ring
    rw [h1]; exact (hC1_step j _ (ih c hc)).2

end OneDimRigidity

end Papers.arxiv_2211_07140
