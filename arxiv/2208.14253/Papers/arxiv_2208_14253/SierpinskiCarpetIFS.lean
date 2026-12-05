module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Leśniak, Magdalena Nowak, "Split
   square and split carpet as examples of non-metrizable IFS attractors", arXiv:2208.14253,
   https://arxiv.org/abs/2208.14253, DOI: https://doi.org/10.4064/bc125-6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SierpinskiCarpet
public import PaperLib.Dynamics.IteratedFunctionSystem.StrictAttractor

import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Planar Sierpiński Carpet Background and Iterated Function System $\mathcal{G}$

This module develops the planar Sierpiński carpet $\mathbb{C} \subseteq [0, 1]^2$ in
$\mathbb{R}^2$ and the eight-map IFS $\mathcal{G} = ([0, 1]^2; g_{ij})$ from Section 4 of
Krzysztof Leśniak and Magdalena Nowak, *Split square and split carpet as examples of
non-metrizable IFS attractors* (`arXiv:2208.14253`), inside `namespace Papers.arxiv_2208_14253`.

Bridging to the canonical `Complex.sierpinskiCarpet` carrier in
`PaperLib.Analysis.Complex.SierpinskiCarpet`, we verify the inductive stage relation
$C_k = C_{k-1} \setminus \bigcup_{0 \le l, m < 3^{k-1}} \dots$, prove that $\mathbb{C}$ is a
strict attractor with full basin of $\mathcal{G}$ on $[0, 1]^2$, and prove the connected-set
open-rectangle hole-containment lemma needed for the split carpet.

## Main declarations

- `Papers.arxiv_2208_14253.CarpetIndex`,
  `Papers.arxiv_2208_14253.carpetCoordMap`,
  `Papers.arxiv_2208_14253.planarCarpetIFS`:
  index type $\{0, 1, 2\}^2 \setminus \{(1, 1)\}$, $1/3$-scaled coordinate contractions, and the
  eight-map IFS $\mathcal{G}$ on $[0, 1]^2$.
- `Papers.arxiv_2208_14253.planarHole`,
  `Papers.arxiv_2208_14253.planarCarpetStage`,
  `Papers.arxiv_2208_14253.planarCarpet`,
  `Papers.arxiv_2208_14253.mem_planarCarpet_iff_complex`:
  planar stages $C_k$, Sierpiński carpet $\mathbb{C} = \bigcap_{k \in \mathbb{N}} C_k$, and
  exact identification with `Complex.sierpinskiCarpet`.
- `Papers.arxiv_2208_14253.planarCarpetCompacts`,
  `Papers.arxiv_2208_14253.isStrictAttractorFullBasin_planarCarpetIFS`:
  $\mathbb{C}$ as a strict attractor with full basin of $\mathcal{G}$ on $[0, 1]^2$.
- `Papers.arxiv_2208_14253.exists_hole_subset_of_Ioo_prod_disjoint_planarCarpet`:
  connected-set hole-containment theorem for open rectangles disjoint from $\mathbb{C}$.

## Source correspondence

- `NonmetrizIFS-Quadrat_ver22_arxive.tex` Section 4:
  - lines 644–660: `planarHole`, `planarCarpetStage`, `planarCarpet`,
    `mem_planarCarpetStage_iff_complex`, `mem_planarCarpet_iff_complex`;
  - , : `CarpetIndex`, `carpetCoordMap`,
    `planarCarpetIFS`, `isStrictAttractorFullBasin_planarCarpetIFS`;
  -  proof step (lines 730–743):
    `exists_hole_subset_of_Ioo_prod_disjoint_planarCarpet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14253

open Dynamics Filter Set TopologicalSpace
open scoped Topology

/-- Eight-element index set $\{0, 1, 2\}^2 \setminus \{(1, 1)\}$ for the Sierpiński carpet and
split carpet IFSs. -/
abbrev CarpetIndex : Type := {p : Fin 3 × Fin 3 // p ≠ (1, 1)}

/-- `CarpetIndex` is nonempty, witnessed by `(0, 0)`. -/
instance instNonemptyCarpetIndex : Nonempty CarpetIndex := ⟨⟨(0, 0), by decide⟩⟩

/-! #### Planar Sierpiński carpet stages and bridge to `Complex.sierpinskiCarpet` -/

/-- Open union of $3^{-(k+1)}$-scale middle-third holes excised in stage $k + 1$ of the planar
Sierpiński carpet. -/
noncomputable def planarHole (k : ℕ) : Set (ℝ × ℝ) :=
  ⋃ (l : ℕ) (_ : l < 3 ^ k) (m : ℕ) (_ : m < 3 ^ k),
    Set.Ioo ((3 * (l : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (l : ℝ) + 2) / 3 ^ (k + 1)) ×ˢ
      Set.Ioo ((3 * (m : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (m : ℝ) + 2) / 3 ^ (k + 1))

lemma planarHole_def (k : ℕ) :
    planarHole k =
      ⋃ (l : ℕ) (_ : l < 3 ^ k) (m : ℕ) (_ : m < 3 ^ k),
        Set.Ioo ((3 * (l : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (l : ℝ) + 2) / 3 ^ (k + 1)) ×ˢ
          Set.Ioo ((3 * (m : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (m : ℝ) + 2) / 3 ^ (k + 1)) := (rfl)

lemma mem_planarHole_iff {k : ℕ} {u : ℝ × ℝ} :
    u ∈ planarHole k ↔
      ∃ l : ℕ, l < 3 ^ k ∧ ∃ m : ℕ, m < 3 ^ k ∧
        (3 * (l : ℝ) + 1) / 3 ^ (k + 1) < u.1 ∧ u.1 < (3 * (l : ℝ) + 2) / 3 ^ (k + 1) ∧
        (3 * (m : ℝ) + 1) / 3 ^ (k + 1) < u.2 ∧ u.2 < (3 * (m : ℝ) + 2) / 3 ^ (k + 1) := by
  simp only [planarHole, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioo, exists_prop]
  constructor
  · rintro ⟨l, hl, m, hm, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact ⟨l, hl, m, hm, hx1, hx2, hy1, hy2⟩
  · rintro ⟨l, hl, m, hm, hx1, hx2, hy1, hy2⟩
    exact ⟨l, hl, m, hm, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩

/-- Each planar hole set `planarHole k` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_planarHole (k : ℕ) : IsOpen (planarHole k) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    isOpen_Ioo.prod isOpen_Ioo

/-- Inductive approximation stages $C_k$ of the planar Sierpiński carpet in $[0, 1]^2$. -/
noncomputable def planarCarpetStage : ℕ → Set (ℝ × ℝ)
  | 0 => Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  | k + 1 => planarCarpetStage k \ planarHole k

@[simp] lemma planarCarpetStage_zero :
    planarCarpetStage 0 = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := (rfl)

@[simp] lemma planarCarpetStage_succ (k : ℕ) :
    planarCarpetStage (k + 1) = planarCarpetStage k \ planarHole k := (rfl)

/-- Explicit membership characterization for `planarCarpetStage m`. -/
theorem mem_planarCarpetStage_iff {m : ℕ} {u : ℝ × ℝ} :
    u ∈ planarCarpetStage m ↔
      (0 ≤ u.1 ∧ u.1 ≤ 1) ∧ (0 ≤ u.2 ∧ u.2 ≤ 1) ∧ ∀ k < m, u ∉ planarHole k := by
  induction m with
  | zero =>
    simp only [planarCarpetStage_zero, Set.mem_prod, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩,
      fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  | succ m ih =>
    rw [planarCarpetStage_succ, Set.mem_sdiff, ih]
    refine ⟨fun ⟨⟨h1, h2, hk⟩, hnm⟩ ↦ ⟨h1, h2, fun k hklt ↦ ?_⟩,
      fun ⟨h1, h2, hk⟩ ↦ ⟨⟨h1, h2, fun k hklt ↦ hk k (Nat.lt_succ_of_lt hklt)⟩,
        hk m (Nat.lt_succ_self m)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hklt with h | rfl
    exacts [hk k h, hnm]

/-- The planar Sierpiński carpet $\mathbb{C} = \bigcap_{k \in \mathbb{N}} C_k$ in
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarCarpet : Set (ℝ × ℝ) := ⋂ k : ℕ, planarCarpetStage k

lemma planarCarpet_def : planarCarpet = ⋂ k : ℕ, planarCarpetStage k := (rfl)

@[simp, grind =] lemma mem_planarCarpet_iff {u : ℝ × ℝ} :
    u ∈ planarCarpet ↔ ∀ k : ℕ, u ∈ planarCarpetStage k := Set.mem_iInter

/-- Pointwise hole-avoidance characterization of `planarCarpet`. -/
theorem mem_planarCarpet_iff_bounds_and_notMem {u : ℝ × ℝ} :
    u ∈ planarCarpet ↔
      (0 ≤ u.1 ∧ u.1 ≤ 1) ∧ (0 ≤ u.2 ∧ u.2 ≤ 1) ∧ ∀ k : ℕ, u ∉ planarHole k := by
  rw [mem_planarCarpet_iff]
  refine ⟨fun hu ↦ ⟨(mem_planarCarpetStage_iff.mp (hu 0)).1,
      (mem_planarCarpetStage_iff.mp (hu 0)).2.1,
      fun k ↦ (mem_planarCarpetStage_iff.mp (hu (k + 1))).2.2 k (Nat.lt_succ_self k)⟩,
    fun ⟨h1, h2, hk⟩ m ↦ mem_planarCarpetStage_iff.mpr ⟨h1, h2, fun k _ ↦ hk k⟩⟩

private lemma mem_planarHole_iff_complex {k : ℕ} {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    (x, y) ∈ planarHole k ↔
      (x : ℂ) + (y : ℂ) * Complex.I ∈ Complex.sierpinskiHole k := by
  rw [mem_planarHole_iff, Complex.mem_sierpinskiHole_iff]
  have hpow : (0 : ℝ) < 3 ^ (k + 1) := by positivity
  have hzre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have hzim : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  rw [hzre, hzim]
  refine ⟨fun ⟨l, _, m, _, hx1, hx2, hy1, hy2⟩ ↦ ⟨(l : ℤ), (m : ℤ), ?_⟩,
    fun ⟨a, b, hx1, hx2, hy1, hy2⟩ ↦ ?_⟩
  · simpa using ⟨hx1, hx2, hy1, hy2⟩
  · have hbound (t : ℝ) (c : ℤ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
        (hc1 : (3 * c + 1 : ℝ) / 3 ^ (k + 1) < t)
        (hc2 : t < (3 * c + 2 : ℝ) / 3 ^ (k + 1)) :
        0 ≤ c ∧ c < (3 ^ k : ℤ) := by
      have hpos : (0 : ℝ) < (3 * c + 2 : ℝ) / 3 ^ (k + 1) := ht0.trans_lt hc2
      have hlt1 : (3 * c + 1 : ℝ) / 3 ^ (k + 1) < 1 := hc1.trans_le ht1
      have hpos_z : 0 < 3 * c + 2 := by
        exact_mod_cast (div_pos_iff_of_pos_right hpow).mp hpos
      have hlt_z : 3 * c + 1 < (3 ^ (k + 1) : ℤ) := by
        exact_mod_cast (div_lt_one hpow).mp hlt1
      have hexp : (3 ^ (k + 1) : ℤ) = 3 * 3 ^ k := by ring
      omega
    obtain ⟨ha0, ha3⟩ := hbound x a hx.1 hx.2 hx1 hx2
    obtain ⟨hb0, hb3⟩ := hbound y b hy.1 hy.2 hy1 hy2
    refine ⟨a.toNat, by exact_mod_cast (Int.toNat_of_nonneg ha0).symm ▸ ha3,
      b.toNat, by exact_mod_cast (Int.toNat_of_nonneg hb0).symm ▸ hb3, ?_⟩
    have haeq : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha0
    have hbeq : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb0
    rw [haeq, hbeq]; exact ⟨hx1, hx2, hy1, hy2⟩

/-- Exact equivalence between `planarCarpetStage m` and `Complex.sierpinskiCarpetStage m`. -/
theorem mem_planarCarpetStage_iff_complex {m : ℕ} {x y : ℝ} :
    (x, y) ∈ planarCarpetStage m ↔
      (x : ℂ) + (y : ℂ) * Complex.I ∈ Complex.sierpinskiCarpetStage m := by
  rw [mem_planarCarpetStage_iff, Complex.mem_sierpinskiCarpetStage_iff]
  have hzre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have hzim : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  rw [hzre, hzim]
  refine ⟨fun ⟨hx, hy, hk⟩ ↦ ⟨hx, hy, fun k hkm ↦ ?_⟩,
    fun ⟨hx, hy, hk⟩ ↦ ⟨hx, hy, fun k hkm ↦ ?_⟩⟩
  · exact (mem_planarHole_iff_complex hx hy).not.mp (hk k hkm)
  · exact (mem_planarHole_iff_complex hx hy).not.mpr (hk k hkm)

/-- Exact equivalence between `planarCarpet` and `Complex.sierpinskiCarpet`. -/
theorem mem_planarCarpet_iff_complex {x y : ℝ} :
    (x, y) ∈ planarCarpet ↔ (x : ℂ) + (y : ℂ) * Complex.I ∈ Complex.sierpinskiCarpet := by
  simp only [mem_planarCarpet_iff, Complex.mem_sierpinskiCarpet_iff,
    mem_planarCarpetStage_iff_complex]

/-- Image of `Complex.sierpinskiCarpet` under `Complex.equivRealProdCLM` equals `planarCarpet`. -/
theorem image_equivRealProd_sierpinskiCarpet :
    Complex.equivRealProdCLM '' Complex.sierpinskiCarpet = planarCarpet := by
  ext ⟨x, y⟩; constructor
  · rintro ⟨z, hz, hzx⟩
    have hx : z.re = x := congrArg Prod.fst hzx
    have hy : z.im = y := congrArg Prod.snd hzx
    subst hx hy
    exact mem_planarCarpet_iff_complex.mpr (by simpa [Complex.re_add_im] using hz)
  · intro hxy
    refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, mem_planarCarpet_iff_complex.mp hxy, ?_⟩
    ext <;> simp

/-- `planarCarpet` is compact in $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_planarCarpet : IsCompact planarCarpet := by
  rw [← image_equivRealProd_sierpinskiCarpet]
  exact Complex.isCompact_sierpinskiCarpet.image Complex.equivRealProdCLM.continuous

/-- `(0, 0)` belongs to `planarCarpet`. -/
theorem zero_mem_planarCarpet : ((0 : ℝ), (0 : ℝ)) ∈ planarCarpet :=
  mem_planarCarpet_iff_complex.mpr (by simpa using Complex.zero_mem_sierpinskiCarpet)

/-- `planarCarpet` is nonempty. -/
theorem planarCarpet_nonempty : planarCarpet.Nonempty := ⟨(0, 0), zero_mem_planarCarpet⟩

/-! #### Eight-map Sierpiński carpet IFS $\mathcal{G}$ on $[0, 1]^2$ -/

lemma carpetCoordMap_mem_Icc (i : Fin 3) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (x + ((i : ℕ) : ℝ)) / 3 ∈ Set.Icc (0 : ℝ) 1 := by
  have hi_nn : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hi_le : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.2
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- $1/3$-scaled affine contraction $x \mapsto (x + i) / 3$ on $[0, 1]$ for $i \in \{0, 1, 2\}$. -/
noncomputable def carpetCoordMap (i : Fin 3) (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨((x : ℝ) + ((i : ℕ) : ℝ)) / 3, carpetCoordMap_mem_Icc i x.2⟩

lemma carpetCoordMap_def (i : Fin 3) (x : Set.Icc (0 : ℝ) 1) :
    carpetCoordMap i x = ⟨((x : ℝ) + ((i : ℕ) : ℝ)) / 3, carpetCoordMap_mem_Icc i x.2⟩ := (rfl)

@[simp, grind =] lemma coe_carpetCoordMap (i : Fin 3) (x : Set.Icc (0 : ℝ) 1) :
    (carpetCoordMap i x : ℝ) = ((x : ℝ) + ((i : ℕ) : ℝ)) / 3 := (rfl)

/-- Each map `carpetCoordMap i` is strictly increasing on $[0, 1]$. -/
theorem strictMono_carpetCoordMap (i : Fin 3) : StrictMono (carpetCoordMap i) := fun _ _ h ↦ by
  rw [← Subtype.coe_lt_coe, coe_carpetCoordMap, coe_carpetCoordMap]
  linarith [Subtype.coe_lt_coe.mpr h]

/-- Each map `carpetCoordMap i` is continuous on $[0, 1]$. -/
theorem continuous_carpetCoordMap (i : Fin 3) : Continuous (carpetCoordMap i) :=
  Continuous.subtype_mk ((continuous_subtype_val.add continuous_const).div_const 3) _

/-- The eight-map Sierpiński carpet IFS $\mathcal{G} = ([0, 1]^2; g_{ij})$ with
$g_{ij}(x, y) = ((x + i)/3, (y + j)/3)$ for $(i, j) \in \{0, 1, 2\}^2 \setminus \{(1, 1)\}$. -/
noncomputable def planarCarpetIFS (p : CarpetIndex)
    (u : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
  (carpetCoordMap p.1.1 u.1, carpetCoordMap p.1.2 u.2)

lemma planarCarpetIFS_def (p : CarpetIndex)
    (u : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    planarCarpetIFS p u = (carpetCoordMap p.1.1 u.1, carpetCoordMap p.1.2 u.2) := (rfl)

@[simp, grind =] lemma coe_fst_planarCarpetIFS (p : CarpetIndex)
    (u : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    ((planarCarpetIFS p u).1 : ℝ) = ((u.1 : ℝ) + ((p.1.1 : ℕ) : ℝ)) / 3 := (rfl)

@[simp, grind =] lemma coe_snd_planarCarpetIFS (p : CarpetIndex)
    (u : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    ((planarCarpetIFS p u).2 : ℝ) = ((u.2 : ℝ) + ((p.1.2 : ℕ) : ℝ)) / 3 := (rfl)

/-- Continuity of each branch of `planarCarpetIFS`. -/
theorem continuous_planarCarpetIFS (p : CarpetIndex) : Continuous (planarCarpetIFS p) :=
  (continuous_carpetCoordMap p.1.1).prodMap (continuous_carpetCoordMap p.1.2)

private theorem isContractingSimilarity_planarCarpetIFS (p : CarpetIndex) :
    IsContractingSimilarity (1 / 3) (planarCarpetIFS p) := by
  refine ⟨by norm_num, by norm_num, fun u v ↦ ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    Subtype.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    coe_fst_planarCarpetIFS, coe_fst_planarCarpetIFS, coe_snd_planarCarpetIFS,
    coe_snd_planarCarpetIFS]
  have hx : |((u.1 : ℝ) + ((p.1.1 : ℕ) : ℝ)) / 3 -
      ((v.1 : ℝ) + ((p.1.1 : ℕ) : ℝ)) / 3| = (1 / 3 : ℝ) * |(u.1 : ℝ) - (v.1 : ℝ)| := by
    rw [show ((u.1 : ℝ) + ((p.1.1 : ℕ) : ℝ)) / 3 - ((v.1 : ℝ) + ((p.1.1 : ℕ) : ℝ)) / 3 =
      (1 / 3 : ℝ) * ((u.1 : ℝ) - (v.1 : ℝ)) by ring, abs_mul, abs_of_nonneg (by positivity)]
  have hy : |((u.2 : ℝ) + ((p.1.2 : ℕ) : ℝ)) / 3 -
      ((v.2 : ℝ) + ((p.1.2 : ℕ) : ℝ)) / 3| = (1 / 3 : ℝ) * |(u.2 : ℝ) - (v.2 : ℝ)| := by
    rw [show ((u.2 : ℝ) + ((p.1.2 : ℕ) : ℝ)) / 3 - ((v.2 : ℝ) + ((p.1.2 : ℕ) : ℝ)) / 3 =
      (1 / 3 : ℝ) * ((u.2 : ℝ) - (v.2 : ℝ)) by ring, abs_mul, abs_of_nonneg (by positivity)]
  rw [hx, hy, ← mul_max_of_nonneg _ _ (by positivity)]

/-- Embed `planarCarpet` inside `[0, 1]^2` as a `NonemptyCompacts` element. -/
noncomputable def planarCarpetCompacts :
    NonemptyCompacts (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) where
  carrier := {u | ((u.1 : ℝ), (u.2 : ℝ)) ∈ planarCarpet}
  isCompact' := by
    let _ : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    let emb : (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) → ℝ × ℝ := fun u ↦ (u.1, u.2)
    have hcont : Continuous emb :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    have hclosed : IsClosed {u : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | emb u ∈ planarCarpet} :=
      isCompact_planarCarpet.isClosed.preimage hcont
    exact isCompact_univ.of_isClosed_subset hclosed (Set.subset_univ _)
  nonempty' := ⟨(⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩),
    zero_mem_planarCarpet⟩

@[simp, grind =] lemma mem_planarCarpetCompacts_iff
    {u : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} :
    u ∈ planarCarpetCompacts ↔ ((u.1 : ℝ), (u.2 : ℝ)) ∈ planarCarpet := Iff.rfl

private theorem planarCarpetStage_antitone : Antitone planarCarpetStage := by
  intro m n hmn u hu
  rw [mem_planarCarpetStage_iff] at hu ⊢
  exact ⟨hu.1, hu.2.1, fun k hk ↦ hu.2.2 k (lt_of_lt_of_le hk hmn)⟩

private theorem planarCarpetStage_succ_eq_iUnion (m : ℕ) :
    planarCarpetStage (m + 1) =
      ⋃ p : CarpetIndex,
        (Prod.map (fun x ↦ (x + ((p.1.1 : ℕ) : ℝ)) / 3)
          (fun y ↦ (y + ((p.1.2 : ℕ) : ℝ)) / 3)) '' planarCarpetStage m := by
  ext ⟨x, y⟩
  rw [mem_planarCarpetStage_iff_complex, Complex.sierpinskiCarpetStage_succ m]
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨i, hi, j, hj, hij, z, hz, hzx⟩
    have hne : (⟨i, hi⟩, ⟨j, hj⟩) ≠ ((1 : Fin 3), (1 : Fin 3)) := fun h ↦ hij
      ⟨congrArg Fin.val (congrArg Prod.fst h), congrArg Fin.val (congrArg Prod.snd h)⟩
    refine ⟨⟨(⟨i, hi⟩, ⟨j, hj⟩), hne⟩, (z.re, z.im),
      mem_planarCarpetStage_iff_complex.mpr (by simpa [Complex.re_add_im] using hz),
      Prod.ext ?_ ?_⟩
    · have hre := congrArg Complex.re hzx
      simpa [Complex.sierpinskiTileMap_re, add_comm] using hre
    · have him := congrArg Complex.im hzx
      simpa [Complex.sierpinskiTileMap_im, add_comm] using him
  · rintro ⟨⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hne⟩, ⟨x', y'⟩, hxy', hxy⟩
    have hx' := congrArg Prod.fst hxy
    have hy' := congrArg Prod.snd hxy
    refine ⟨i, hi, j, hj, fun ⟨hi1, hj1⟩ ↦ hne (Prod.ext (Fin.ext hi1) (Fin.ext hj1)),
      (x' : ℂ) + (y' : ℂ) * Complex.I, mem_planarCarpetStage_iff_complex.mp hxy', ?_⟩
    apply Complex.ext
    · simpa [Complex.sierpinskiTileMap_re, add_comm] using hx'
    · simpa [Complex.sierpinskiTileMap_im, add_comm] using hy'

private theorem iUnion_image_planarCarpetCompacts :
    (⋃ p : CarpetIndex, planarCarpetIFS p '' (planarCarpetCompacts : Set _)) =
      (planarCarpetCompacts : Set _) := by
  let f (p : CarpetIndex) (u : ℝ × ℝ) : ℝ × ℝ :=
    ((u.1 + ((p.1.1 : ℕ) : ℝ)) / 3, (u.2 + ((p.1.2 : ℕ) : ℝ)) / 3)
  have hf_inj (p : CarpetIndex) : Function.Injective (f p) := fun u v huv ↦ by
    have h1 := congrArg Prod.fst huv
    have h2 := congrArg Prod.snd huv
    exact Prod.ext (by dsimp only [f] at h1; linarith) (by dsimp only [f] at h2; linarith)
  have hcarpet_eq : planarCarpet = ⋃ p : CarpetIndex, f p '' planarCarpet := by
    ext u; constructor
    · intro hu
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_image, not_exists, not_and] at hnot
      have hex_m (p : CarpetIndex) : ∃ m : ℕ, u ∉ f p '' planarCarpetStage m := by
        by_contra hall; push Not at hall
        obtain ⟨v₀, hv₀, hv₀u⟩ := hall 0
        have hv₀_all : v₀ ∈ planarCarpet := mem_planarCarpet_iff.mpr fun m ↦ by
          obtain ⟨v, hv, hvu⟩ := hall m
          exact (hf_inj p (hvu.trans hv₀u.symm)) ▸ hv
        exact hnot p v₀ hv₀_all hv₀u
      choose m hm using hex_m
      let M : ℕ := Finset.univ.sup m
      have hu_stage : u ∈ planarCarpetStage (M + 1) := mem_planarCarpet_iff.mp hu (M + 1)
      rw [planarCarpetStage_succ_eq_iUnion M] at hu_stage
      obtain ⟨_, ⟨p, rfl⟩, v, hvM, rfl⟩ := hu_stage
      have hm_le : m p ≤ M := Finset.le_sup (Finset.mem_univ p)
      exact hm p ⟨v, planarCarpetStage_antitone hm_le hvM, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, v, hv, rfl⟩
      rw [mem_planarCarpet_iff]; intro m
      cases m with
      | zero =>
        have hv0 := (mem_planarCarpetStage_iff.mp (mem_planarCarpet_iff.mp hv 0))
        exact mem_planarCarpetStage_iff.mpr
          ⟨carpetCoordMap_mem_Icc p.1.1 hv0.1, carpetCoordMap_mem_Icc p.1.2 hv0.2.1,
            fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
      | succ m =>
        rw [planarCarpetStage_succ_eq_iUnion m]
        exact Set.mem_iUnion.mpr ⟨p, v, mem_planarCarpet_iff.mp hv m, rfl⟩
  ext u
  simp only [SetLike.mem_coe, mem_planarCarpetCompacts_iff, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨p, v, hv, rfl⟩
    have hv' : ((v.1 : ℝ), (v.2 : ℝ)) ∈ planarCarpet := hv
    rw [hcarpet_eq]
    exact Set.mem_iUnion.mpr ⟨p, ((v.1 : ℝ), (v.2 : ℝ)), hv', rfl⟩
  · intro hu
    have hu' : ((u.1 : ℝ), (u.2 : ℝ)) ∈ planarCarpet := hu
    rw [hcarpet_eq] at hu'
    obtain ⟨_, ⟨p, rfl⟩, v, hv, hvu⟩ := hu'
    have hv0 := mem_planarCarpetStage_iff.mp (mem_planarCarpet_iff.mp hv 0)
    refine ⟨p, ⟨⟨v.1, hv0.1⟩, ⟨v.2, hv0.2.1⟩⟩, hv, ?_⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hvu)) (Subtype.ext (congrArg Prod.snd hvu))

/-- The planar Sierpiński carpet $\mathbb{C}$ is a strict attractor with full basin of the
eight-map IFS $\mathcal{G} = ([0, 1]^2; g_{ij})$. -/
theorem isStrictAttractorFullBasin_planarCarpetIFS :
    IsStrictAttractorFullBasin planarCarpetIFS continuous_planarCarpetIFS planarCarpetCompacts := by
  let _ : CompleteSpace (Set.Icc (0 : ℝ) 1) :=
    completeSpace_coe_iff_isComplete.mpr isClosed_Icc.isComplete
  have hhyp : IsHyperbolicIFS planarCarpetIFS :=
    isHyperbolicIFS_of_isContractingSimilarity isContractingSimilarity_planarCarpetIFS
  exact isStrictAttractorFullBasin_of_isHyperbolicIFS_of_iUnion_image_eq hhyp
    iUnion_image_planarCarpetCompacts

/-! #### Connected open-rectangle hole-containment lemma -/

private lemma not_exists_middle_third_of_eq_div_pow_le {k k' : ℕ} (hk : k ≤ k') (c : ℤ) (x : ℝ)
    (hx : x = (c : ℝ) / 3 ^ (k + 1)) :
    ¬ ∃ a : ℤ, (3 * a + 1 : ℝ) / 3 ^ (k' + 1) < x ∧ x < (3 * a + 2 : ℝ) / 3 ^ (k' + 1) := by
  rintro ⟨a, h1, h2⟩
  rw [hx] at h1 h2
  have hpow : (0 : ℝ) < 3 ^ (k + 1) := by positivity
  have hpow' : (0 : ℝ) < 3 ^ (k' + 1) := by positivity
  have hmul : (c : ℝ) / 3 ^ (k + 1) * 3 ^ (k' + 1) = (c * 3 ^ (k' - k) : ℤ) := by
    have hk_add : k' + 1 = (k' - k) + (k + 1) := by omega
    have hexp : (3 : ℝ) ^ (k' + 1) = (3 : ℝ) ^ (k' - k) * (3 : ℝ) ^ (k + 1) := by
      rw [hk_add, pow_add]
    rw [hexp, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hpow.ne']; push_cast; rfl
  have h1z : 3 * a + 1 < c * 3 ^ (k' - k) := by
    exact_mod_cast (hmul ▸ (div_lt_iff₀ hpow').mp h1 : (3 * a + 1 : ℝ) < (c * 3 ^ (k' - k) : ℤ))
  have h2z : c * 3 ^ (k' - k) < 3 * a + 2 := by
    exact_mod_cast (hmul ▸ (lt_div_iff₀ hpow').mp h2 : ((c * 3 ^ (k' - k) : ℤ) : ℝ) < 3 * a + 2)
  omega

private lemma planarHole_frontier_notMem {k l m k' : ℕ} (hk : k ≤ k') {x y : ℝ}
    (hfr : (x, y) ∈ frontier
      (Set.Ioo ((3 * (l : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (l : ℝ) + 2) / 3 ^ (k + 1)) ×ˢ
       Set.Ioo ((3 * (m : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (m : ℝ) + 2) / 3 ^ (k + 1)))) :
    (x, y) ∉ planarHole k' := by
  have hpow : (0 : ℝ) < 3 ^ (k + 1) := by positivity
  have hlt1 : (3 * (l : ℝ) + 1) / 3 ^ (k + 1) < (3 * (l : ℝ) + 2) / 3 ^ (k + 1) :=
    div_lt_div_of_pos_right (by linarith) hpow
  have hlt2 : (3 * (m : ℝ) + 1) / 3 ^ (k + 1) < (3 * (m : ℝ) + 2) / 3 ^ (k + 1) :=
    div_lt_div_of_pos_right (by linarith) hpow
  have hcl :
      closure (Set.Ioo ((3 * (l : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (l : ℝ) + 2) / 3 ^ (k + 1)) ×ˢ
        Set.Ioo ((3 * (m : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (m : ℝ) + 2) / 3 ^ (k + 1))) =
      Set.Icc ((3 * (l : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (l : ℝ) + 2) / 3 ^ (k + 1)) ×ˢ
        Set.Icc ((3 * (m : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (m : ℝ) + 2) / 3 ^ (k + 1)) := by
    rw [closure_prod_eq, closure_Ioo hlt1.ne, closure_Ioo hlt2.ne]
  have hmem_fr := hfr
  rw [frontier, hcl, (isOpen_Ioo.prod isOpen_Ioo).interior_eq] at hmem_fr
  simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioo, not_and_or, not_lt]
    at hmem_fr
  rcases hmem_fr with ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hnot⟩
  intro hhole
  rw [mem_planarHole_iff] at hhole
  obtain ⟨l', _, m', _, hx1', hx2', hy1', hy2'⟩ := hhole
  rcases hnot with (hxl | hxr) | (hyl | hyr)
  · exact not_exists_middle_third_of_eq_div_pow_le hk (3 * (l : ℤ) + 1) x
      (by push_cast [le_antisymm hxl hx1]; rfl) ⟨(l' : ℤ), by simpa using hx1', by simpa using hx2'⟩
  · exact not_exists_middle_third_of_eq_div_pow_le hk (3 * (l : ℤ) + 2) x
      (by push_cast [le_antisymm hx2 hxr]; rfl) ⟨(l' : ℤ), by simpa using hx1', by simpa using hx2'⟩
  · exact not_exists_middle_third_of_eq_div_pow_le hk (3 * (m : ℤ) + 1) y
      (by push_cast [le_antisymm hyl hy1]; rfl) ⟨(m' : ℤ), by simpa using hy1', by simpa using hy2'⟩
  · exact not_exists_middle_third_of_eq_div_pow_le hk (3 * (m : ℤ) + 2) y
      (by push_cast [le_antisymm hy2 hyr]; rfl) ⟨(m' : ℤ), by simpa using hy1', by simpa using hy2'⟩

private lemma Ioo_subset_Ioo_bounds {a b a' b' : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ Set.Ioo a' b') : a' ≤ a ∧ b ≤ b' := by
  refine ⟨by_contra fun haa' ↦ ?_, by_contra fun hbb' ↦ ?_⟩
  · push Not at haa'
    have hm_mem : (a + min a' b) / 2 ∈ Set.Ioo a b :=
      ⟨by linarith [lt_min haa' hab], by linarith [min_le_right a' b]⟩
    have hm' := (hsub hm_mem).1
    linarith [min_le_left a' b]
  · push Not at hbb'
    have hm_mem : (max a b' + b) / 2 ∈ Set.Ioo a b :=
      ⟨by linarith [le_max_left a b'], by linarith [max_lt hab hbb']⟩
    have hm' := (hsub hm_mem).2
    linarith [le_max_right a b']

/-- If an open rectangle $(a, b) \times (c, d) \subseteq [0, 1]^2$ ($a < b, c < d$) is disjoint
from the planar Sierpiński carpet $\mathbb{C}$, then it sits inside a single excised middle-third
hole $\left(\frac{3l+1}{3^{k+1}}, \frac{3l+2}{3^{k+1}}\right) \times
\left(\frac{3m+1}{3^{k+1}}, \frac{3m+2}{3^{k+1}}\right)$ with $0 \le l, m < 3^k$. -/
theorem exists_hole_subset_of_Ioo_prod_disjoint_planarCarpet {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (hdisj : (Set.Ioo a b ×ˢ Set.Ioo c d ∩ planarCarpet) = ∅) :
    ∃ k l m : ℕ, l < 3 ^ k ∧ m < 3 ^ k ∧
      (3 * (l : ℝ) + 1) / 3 ^ (k + 1) ≤ a ∧ b ≤ (3 * (l : ℝ) + 2) / 3 ^ (k + 1) ∧
      (3 * (m : ℝ) + 1) / 3 ^ (k + 1) ≤ c ∧ d ≤ (3 * (m : ℝ) + 2) / 3 ^ (k + 1) := by
  classical
  let U : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo c d
  have hU_sub_unit : ∀ u ∈ U, (0 ≤ u.1 ∧ u.1 ≤ 1) ∧ (0 ≤ u.2 ∧ u.2 ≤ 1) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨⟨ha.trans hx.1.le, hx.2.le.trans hb⟩, ⟨hc.trans hy.1.le, hy.2.le.trans hd⟩⟩
  have hnot_carpet : ∀ u ∈ U, ∃ k : ℕ, u ∈ planarHole k := by
    intro u hu
    have hu_nmem : u ∉ planarCarpet := fun hc_mem ↦
      Set.notMem_empty u (hdisj ▸ ⟨hu, hc_mem⟩)
    rw [mem_planarCarpet_iff_bounds_and_notMem] at hu_nmem
    have hbounds := hU_sub_unit u hu
    by_contra hnot
    push Not at hnot
    exact hu_nmem ⟨hbounds.1, hbounds.2, hnot⟩
  have hu₀_mem : ((a + b) / 2, (c + d) / 2) ∈ U :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hex_k : ∃ k : ℕ, (U ∩ planarHole k).Nonempty := by
    obtain ⟨k, hk⟩ := hnot_carpet ((a + b) / 2, (c + d) / 2) hu₀_mem
    exact ⟨k, ((a + b) / 2, (c + d) / 2), hu₀_mem, hk⟩
  have hex_min : ∃ k₀ : ℕ, (U ∩ planarHole k₀).Nonempty ∧
      ∀ k < k₀, ¬ (U ∩ planarHole k).Nonempty :=
    ⟨Nat.find hex_k, Nat.find_spec hex_k, fun k hk ↦ Nat.find_min hex_k hk⟩
  obtain ⟨k₀, ⟨u₁, hu₁U, hu₁_hole⟩, hk₀_min⟩ := hex_min
  rw [mem_planarHole_iff] at hu₁_hole
  obtain ⟨l, hl, m, hm, hx1, hx2, hy1, hy2⟩ := hu₁_hole
  let H : Set (ℝ × ℝ) :=
    Set.Ioo ((3 * (l : ℝ) + 1) / 3 ^ (k₀ + 1)) ((3 * (l : ℝ) + 2) / 3 ^ (k₀ + 1)) ×ˢ
      Set.Ioo ((3 * (m : ℝ) + 1) / 3 ^ (k₀ + 1)) ((3 * (m : ℝ) + 2) / 3 ^ (k₀ + 1))
  have hH_open : IsOpen H := isOpen_Ioo.prod isOpen_Ioo
  have hU_union : U ⊆ H ∪ (closure H)ᶜ := by
    intro w hwU
    by_cases hwH : w ∈ H
    · exact Or.inl hwH
    · by_cases hwcl : w ∈ closure H
      · have hw_fr : w ∈ frontier H := ⟨hwcl, by rwa [hH_open.interior_eq]⟩
        obtain ⟨k', hwk'⟩ := hnot_carpet w hwU
        have hk₀_le : k₀ ≤ k' := by_contra fun hlt ↦
          hk₀_min k' (not_le.mp hlt) ⟨w, hwU, hwk'⟩
        exact absurd hwk' (planarHole_frontier_notMem hk₀_le hw_fr)
      · exact Or.inr hwcl
  have hU_pre : IsPreconnected U := isPreconnected_Ioo.prod isPreconnected_Ioo
  have hUH : U ⊆ H := hU_pre.subset_left_of_subset_union hH_open isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hU_union ⟨u₁, hu₁U, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩⟩
  have hxsub : Set.Ioo a b ⊆
      Set.Ioo ((3 * (l : ℝ) + 1) / 3 ^ (k₀ + 1)) ((3 * (l : ℝ) + 2) / 3 ^ (k₀ + 1)) := by
    intro x hx
    have hmem : (x, (c + d) / 2) ∈ U := ⟨hx, ⟨by linarith, by linarith⟩⟩
    exact (hUH hmem).1
  have hysub : Set.Ioo c d ⊆
      Set.Ioo ((3 * (m : ℝ) + 1) / 3 ^ (k₀ + 1)) ((3 * (m : ℝ) + 2) / 3 ^ (k₀ + 1)) := by
    intro y hy
    have hmem : ((a + b) / 2, y) ∈ U := ⟨⟨by linarith, by linarith⟩, hy⟩
    exact (hUH hmem).2
  have hxb := Ioo_subset_Ioo_bounds hab hxsub
  have hyb := Ioo_subset_Ioo_bounds hcd hysub
  exact ⟨k₀, l, m, hl, hm, hxb.1, hxb.2, hyb.1, hyb.2⟩

end Papers.arxiv_2208_14253
