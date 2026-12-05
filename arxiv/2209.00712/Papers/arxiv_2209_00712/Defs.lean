module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulrahman Alajmi, Sayok Chakravarty,
   Zachary Kaplan, Jenya Soprunova, "Lattice Size in Higher Dimension", arXiv:2209.00712 (v1),
   https://arxiv.org/abs/2209.00712, DOI: https://doi.org/10.2140/involve.2024.17.153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.LatticeSize

/-!
# The Family of Lattice Simplices $T_{p_1 \dots p_d}$

Core definitions, parameter bounds, vertex evaluations, and directional-width interfaces for the
$(d+1)$-dimensional family of lattice simplices
$T_{p_1 \dots p_d} = \mathrm{conv}\{e_1, \dots, e_{d+1}, (p_1, \dots, p_d, 1)\} \subseteq
\mathbb{R}^{d+1}$ parameterized by $p \in \mathbb{N}^d$.

## Main declarations

- `Papers.arxiv_2209_00712.simplexTApexInt`, `Papers.arxiv_2209_00712.simplexTVertexInt`,
  `Papers.arxiv_2209_00712.simplexT`: integer apex, vertex set, and real polytope
  $T_{p_1 \dots p_d}$.
- `Papers.arxiv_2209_00712.simplexTAlpha`, `Papers.arxiv_2209_00712.simplexTK`,
  `Papers.arxiv_2209_00712.intCast_simplexTK_eq_floor`: parameters $\alpha = \sum_{i < d} p_i$
  and $k = \lfloor (p_d - 2)/(\alpha + 1) \rfloor$.
- `Papers.arxiv_2209_00712.simplexTApexDot`,
  `Papers.arxiv_2209_00712.dirLatticeWidth_simplexT_le_iff`: vertex evaluation and
  directional-width interface on $T_{p_1 \dots p_d}$.

## Source correspondence

- `main.tex`:
  - Introduction matrix & prose (lines 239–248): `Papers.arxiv_2209_00712.simplexT`.
  - Section 3 definitions (lines 321–325): `Papers.arxiv_2209_00712.simplexT`,
    `Papers.arxiv_2209_00712.simplexTAlpha`, `Papers.arxiv_2209_00712.simplexTK`,
    `Papers.arxiv_2209_00712.intCast_simplexTK_eq_floor`.
-/

public section

namespace Papers.arxiv_2209_00712

open LatticePolytope
open scoped Matrix Pointwise

section Parameters

/-- The integer apex vertex $(p_1, \dots, p_d, 1) \in \mathbb{Z}^{d+1}$ of $T_{p_1 \dots p_d}$.
-/
def simplexTApexInt {d : ℕ} (p : Fin d → ℕ) : Fin (d + 1) → ℤ :=
  Fin.snoc (fun i : Fin d ↦ (p i : ℤ)) 1

/-- Definitional characterization of `Papers.arxiv_2209_00712.simplexTApexInt`. -/
theorem simplexTApexInt_def {d : ℕ} (p : Fin d → ℕ) :
    simplexTApexInt p = Fin.snoc (fun i : Fin d ↦ (p i : ℤ)) 1 := by
  rw [simplexTApexInt]

@[simp, grind =] theorem simplexTApexInt_castSucc {d : ℕ} (p : Fin d → ℕ) (i : Fin d) :
    simplexTApexInt p i.castSucc = (p i : ℤ) := by
  simp [simplexTApexInt]

@[simp, grind =] theorem simplexTApexInt_last {d : ℕ} (p : Fin d → ℕ) :
    simplexTApexInt p (Fin.last d) = 1 := by
  simp [simplexTApexInt]

/-- Evaluating `Papers.arxiv_2209_00712.simplexTApexInt` at any index below `d`. -/
theorem simplexTApexInt_apply_lt {d : ℕ} (p : Fin d → ℕ) {k : Fin (d + 1)} (hk : k.val < d) :
    simplexTApexInt p k = (p ⟨k.val, hk⟩ : ℤ) := by
  calc simplexTApexInt p k
      = simplexTApexInt p (⟨k.val, hk⟩ : Fin d).castSucc := congrArg _ (Fin.ext rfl)
    _ = (p ⟨k.val, hk⟩ : ℤ) := simplexTApexInt_castSucc p ⟨k.val, hk⟩

/-- Finite set of generating integer lattice vertices
$\{e_1, \dots, e_{d+1}, (p_1, \dots, p_d, 1)\} \subseteq \mathbb{Z}^{d+1}$ of
$T_{p_1 \dots p_d}$. -/
def simplexTVertexInt {d : ℕ} (p : Fin d → ℕ) : Finset (Fin (d + 1) → ℤ) :=
  insert (simplexTApexInt p) (Finset.univ.image fun j : Fin (d + 1) ↦ Pi.single j (1 : ℤ))

/-- Definitional characterization of `Papers.arxiv_2209_00712.simplexTVertexInt`. -/
theorem simplexTVertexInt_def {d : ℕ} (p : Fin d → ℕ) :
    simplexTVertexInt p =
      insert (simplexTApexInt p)
        (Finset.univ.image fun j : Fin (d + 1) ↦ Pi.single j (1 : ℤ)) := by
  rw [simplexTVertexInt]

/-- The integer apex vertex belongs to `Papers.arxiv_2209_00712.simplexTVertexInt`. -/
theorem simplexTApexInt_mem_simplexTVertexInt {d : ℕ} (p : Fin d → ℕ) :
    simplexTApexInt p ∈ simplexTVertexInt p :=
  Finset.mem_insert_self _ _

/-- Each standard basis integer vector belongs to `Papers.arxiv_2209_00712.simplexTVertexInt`.
-/
theorem pi_single_one_mem_simplexTVertexInt {d : ℕ} (p : Fin d → ℕ)
    (j : Fin (d + 1)) :
    Pi.single j (1 : ℤ) ∈ simplexTVertexInt p :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

/-- Membership criterion for `Papers.arxiv_2209_00712.simplexTVertexInt`. -/
@[simp, grind =] theorem mem_simplexTVertexInt_iff {d : ℕ} (p : Fin d → ℕ)
    (v : Fin (d + 1) → ℤ) :
    v ∈ simplexTVertexInt p ↔
      v = simplexTApexInt p ∨ ∃ j : Fin (d + 1), v = Pi.single j (1 : ℤ) := by
  rw [simplexTVertexInt_def, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, Finset.mem_univ j, rfl⟩

/-- The $(d+1)$-dimensional lattice simplex
$T_{p_1 \dots p_d} = \mathrm{conv}\{e_1, \dots, e_{d+1}, (p_1, \dots, p_d, 1)\} \subseteq
\mathbb{R}^{d+1}$. -/
def simplexT {d : ℕ} (p : Fin d → ℕ) : Set (Fin (d + 1) → ℝ) :=
  convexHull ℝ (intCast '' (simplexTVertexInt p : Set (Fin (d + 1) → ℤ)))

/-- Definitional characterization of `Papers.arxiv_2209_00712.simplexT`. -/
theorem simplexT_def {d : ℕ} (p : Fin d → ℕ) :
    simplexT p = convexHull ℝ (intCast '' (simplexTVertexInt p : Set (Fin (d + 1) → ℤ))) := by
  rw [simplexT]

/-- The generating vertex presentation of `Papers.arxiv_2209_00712.simplexT` in
$\mathbb{R}^{d+1}$. -/
theorem simplexT_eq_convexHull_insert {d : ℕ} (p : Fin d → ℕ) :
    simplexT p =
      convexHull ℝ (insert (intCast (simplexTApexInt p))
        (Set.range fun j : Fin (d + 1) ↦ Pi.single j (1 : ℝ))) := by
  rw [simplexT_def]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_simplexTVertexInt_iff, Set.mem_insert_iff,
    Set.mem_range]
  constructor
  · rintro ⟨v, rfl | ⟨j, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨j, ?_⟩
      funext k
      by_cases hkj : k = j <;> simp [intCast_apply, hkj]
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨simplexTApexInt p, Or.inl rfl, rfl⟩
    · refine ⟨Pi.single j 1, Or.inr ⟨j, rfl⟩, ?_⟩
      funext k
      by_cases hkj : k = j <;> simp [intCast_apply, hkj]

/-- The embedded apex vertex belongs to `Papers.arxiv_2209_00712.simplexT`. -/
theorem intCast_simplexTApexInt_mem_simplexT {d : ℕ} (p : Fin d → ℕ) :
    intCast (simplexTApexInt p) ∈ simplexT p :=
  subset_convexHull ℝ _ ⟨simplexTApexInt p, simplexTApexInt_mem_simplexTVertexInt p, rfl⟩

/-- Every standard basis vector $e_j \in \mathbb{R}^{d+1}$ belongs to
`Papers.arxiv_2209_00712.simplexT`. -/
theorem pi_single_one_mem_simplexT {d : ℕ} (p : Fin d → ℕ) (j : Fin (d + 1)) :
    Pi.single j (1 : ℝ) ∈ simplexT p := by
  rw [simplexT_eq_convexHull_insert]
  exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

/-- `Papers.arxiv_2209_00712.simplexT` is a nonempty subset of $\mathbb{R}^{d+1}$. -/
theorem simplexT_nonempty {d : ℕ} (p : Fin d → ℕ) : (simplexT p).Nonempty :=
  ⟨intCast (simplexTApexInt p), intCast_simplexTApexInt_mem_simplexT p⟩

/-- `Papers.arxiv_2209_00712.simplexT` is a lattice polytope in $\mathbb{R}^{d+1}$. -/
theorem simplexT_isLatticePolytope {d : ℕ} (p : Fin d → ℕ) : IsLatticePolytope (simplexT p) :=
  isLatticePolytope_convexHull (simplexTVertexInt p)

/-- `Papers.arxiv_2209_00712.simplexT` is convex over $\mathbb{R}$. -/
theorem simplexT_convex {d : ℕ} (p : Fin d → ℕ) : Convex ℝ (simplexT p) :=
  (simplexT_isLatticePolytope p).convex

/-- `Papers.arxiv_2209_00712.simplexT` is compact. -/
theorem simplexT_isCompact {d : ℕ} (p : Fin d → ℕ) : IsCompact (simplexT p) :=
  (simplexT_isLatticePolytope p).isCompact

/-- `Papers.arxiv_2209_00712.simplexT` is bounded. -/
theorem simplexT_isBounded {d : ℕ} (p : Fin d → ℕ) : Bornology.IsBounded (simplexT p) :=
  (simplexT_isLatticePolytope p).isBounded

/-- The parameter $\alpha = p_1 + \dots + p_{d-1}$. -/
def simplexTAlpha {d : ℕ} (p : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, if i.val + 1 < d then p i else 0

/-- Definitional characterization of `Papers.arxiv_2209_00712.simplexTAlpha`. -/
theorem simplexTAlpha_def {d : ℕ} (p : Fin d → ℕ) :
    simplexTAlpha p = ∑ i : Fin d, if i.val + 1 < d then p i else 0 := by
  rw [simplexTAlpha]

@[simp] theorem simplexTAlpha_one (p : Fin 1 → ℕ) : simplexTAlpha p = 0 := by
  simp [simplexTAlpha]

@[simp] theorem simplexTAlpha_two (p : Fin 2 → ℕ) : simplexTAlpha p = p 0 := by
  simp [simplexTAlpha]

/-- Adding the last parameter $p_d$ to `Papers.arxiv_2209_00712.simplexTAlpha p` yields the full
sum $\sum_i p_i$. -/
theorem simplexTAlpha_add_last {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    simplexTAlpha p + p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = ∑ i : Fin d, p i := by
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  change simplexTAlpha p + p lastIdx = ∑ i : Fin d, p i
  rw [simplexTAlpha_def, ← Finset.sum_erase_add (Finset.univ : Finset (Fin d)) p
    (Finset.mem_univ lastIdx)]
  congr 1
  have h0 : (if lastIdx.val + 1 < d then p lastIdx else 0) = 0 := by
    simp [lastIdx, show ¬ (d - 1 + 1 < d) by omega]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx), h0, zero_add]
  exact Finset.sum_congr rfl fun i hi ↦ by
    have hne : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
    have hlt : i.val + 1 < d := by
      have hlt_d := i.isLt
      have hval_ne : i.val ≠ d - 1 := fun h ↦ hne (Fin.ext h)
      omega
    simp [hlt]

/-- Each parameter $p_i$ with $i + 1 < d$ is bounded above by
`Papers.arxiv_2209_00712.simplexTAlpha p`. -/
theorem apply_le_simplexTAlpha {d : ℕ} (p : Fin d → ℕ) {i : Fin d} (hi : i.val + 1 < d) :
    p i ≤ simplexTAlpha p := by
  rw [simplexTAlpha_def]
  calc p i = if i.val + 1 < d then p i else 0 := by simp [hi]
    _ ≤ ∑ j : Fin d, if j.val + 1 < d then p j else 0 :=
      Finset.single_le_sum (f := fun j : Fin d ↦ if j.val + 1 < d then p j else 0)
        (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Cast identity showing `Papers.arxiv_2209_00712.simplexTAlpha p ^ 2 - simplexTAlpha p` never
truncates in $\mathbb{N}$. -/
theorem natCast_alpha_sq_sub {d : ℕ} (p : Fin d → ℕ) :
    ((simplexTAlpha p ^ 2 - simplexTAlpha p : ℕ) : ℤ) =
      (simplexTAlpha p : ℤ) ^ 2 - (simplexTAlpha p : ℤ) := by
  have hle : simplexTAlpha p ≤ simplexTAlpha p ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self _
  rw [Nat.cast_sub hle, Nat.cast_pow]

/-- The integer parameter $k = \lfloor (p_d - 2) / (\alpha + 1) \rfloor$ (valid when $p_d \ge 2$).
-/
def simplexTK {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) : ℕ :=
  (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ - 2) / (simplexTAlpha p + 1)

/-- Definitional characterization of `Papers.arxiv_2209_00712.simplexTK`. -/
theorem simplexTK_def {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    simplexTK hd p = (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ - 2) / (simplexTAlpha p + 1) := by
  rw [simplexTK]

/-- Lower floor bound $k(\alpha + 1) + 2 \le p_d$ under $p_d \ge 2$. -/
theorem simplexTK_mul_add_two_le {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    simplexTK hd p * (simplexTAlpha p + 1) + 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  have hmul : simplexTK hd p * (simplexTAlpha p + 1) ≤
      p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ - 2 := by
    rw [simplexTK_def, mul_comm]
    exact Nat.mul_div_le _ _
  omega

/-- Upper floor bound $p_d < (k + 1)(\alpha + 1) + 2$ under $p_d \ge 2$. -/
theorem lt_simplexTK_succ_mul_add_two {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ < (simplexTK hd p + 1) * (simplexTAlpha p + 1) + 2 := by
  have hlt : p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ - 2 <
      (simplexTK hd p + 1) * (simplexTAlpha p + 1) := by
    calc p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ - 2
        < (simplexTAlpha p).succ *
            ((p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ - 2) / (simplexTAlpha p).succ + 1) :=
          Nat.lt_mul_div_succ _ (Nat.succ_pos _)
      _ = (simplexTK hd p + 1) * (simplexTAlpha p + 1) := by
          rw [simplexTK_def, Nat.succ_eq_add_one, mul_comm]
  omega

/-- Under $p_d \ge 2$, `Papers.arxiv_2209_00712.simplexTK hd p` equals
$\lfloor (p_d - 2)/(\alpha + 1) \rfloor$ over $\mathbb{R}$. -/
theorem intCast_simplexTK_eq_floor {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    (simplexTK hd p : ℤ) =
      Int.floor (((p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℝ) - 2) /
        ((simplexTAlpha p : ℝ) + 1)) := by
  have hb_pos : (0 : ℝ) < (simplexTAlpha p : ℝ) + 1 := by positivity
  have hloN := simplexTK_mul_add_two_le hd hpd
  have hhiN := lt_simplexTK_succ_mul_add_two hd hpd
  have hlo : ((simplexTK hd p : ℤ) : ℝ) * ((simplexTAlpha p : ℝ) + 1) ≤
      (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℝ) - 2 := by
    have hlo' : ((simplexTK hd p * (simplexTAlpha p + 1) + 2 : ℕ) : ℝ) ≤
        (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℝ) := by exact_mod_cast hloN
    push_cast at hlo'
    rw [Int.cast_natCast]
    linarith
  have hhi : (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℝ) - 2 <
      ((simplexTK hd p : ℤ) + 1 : ℝ) * ((simplexTAlpha p : ℝ) + 1) := by
    have hhi' : (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℝ) <
        (((simplexTK hd p + 1) * (simplexTAlpha p + 1) + 2 : ℕ) : ℝ) := by
      exact_mod_cast hhiN
    push_cast at hhi'
    rw [Int.cast_natCast]
    linarith
  rw [eq_comm, Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ hb_pos).mpr hlo, (div_lt_iff₀ hb_pos).mpr hhi⟩

end Parameters

section ApexDotAndWidthBounds

/-- Inner product $\langle h, (p_1, \dots, p_d, 1) \rangle \in \mathbb{Z}$ at the apex vertex. -/
def simplexTApexDot {d : ℕ} (p : Fin d → ℕ) (h : Fin (d + 1) → ℤ) : ℤ :=
  (∑ i : Fin d, h i.castSucc * (p i : ℤ)) + h (Fin.last d)

/-- Definitional characterization of `Papers.arxiv_2209_00712.simplexTApexDot`. -/
theorem simplexTApexDot_def {d : ℕ} (p : Fin d → ℕ) (h : Fin (d + 1) → ℤ) :
    simplexTApexDot p h = (∑ i : Fin d, h i.castSucc * (p i : ℤ)) + h (Fin.last d) := by
  rw [simplexTApexDot]

private lemma dot_intCast_simplexTApexInt {d : ℕ} (p : Fin d → ℕ) (h : Fin (d + 1) → ℤ) :
    ∑ j : Fin (d + 1), (h j : ℝ) * intCast (simplexTApexInt p) j =
      (simplexTApexDot p h : ℝ) := by
  rw [Fin.sum_univ_castSucc]
  simp only [intCast_apply, simplexTApexInt_castSucc, Int.cast_natCast, simplexTApexInt_last,
    Int.cast_one, mul_one, simplexTApexDot_def, Int.cast_add, Int.cast_sum, Int.cast_mul]

private lemma dot_pi_single_one {d : ℕ} (h : Fin (d + 1) → ℤ) (j : Fin (d + 1)) :
    ∑ m : Fin (d + 1), (h m : ℝ) * Pi.single (M := fun _ ↦ ℝ) j 1 m = (h j : ℝ) := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hm
    simp [Pi.single_eq_of_ne hm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Lower bound $(h_j - h_k) \le \mathrm{w}_h(T_{p_1 \dots p_d})$. -/
theorem sub_le_dirLatticeWidth_simplexT {d : ℕ} (p : Fin d → ℕ) (h : Fin (d + 1) → ℤ)
    (j k : Fin (d + 1)) :
    ((h j - h k : ℤ) : ℝ) ≤ dirLatticeWidth h (simplexT p) := by
  have hupp := (isBounded_image_linear (fun m ↦ (h m : ℝ)) (simplexT_isBounded p)).1
  have hlow := (isBounded_image_linear (fun m ↦ (h m : ℝ)) (simplexT_isBounded p)).2
  have hj : (h j : ℝ) ∈ (fun x ↦ ∑ m, (h m : ℝ) * x m) '' simplexT p :=
    ⟨Pi.single j 1, pi_single_one_mem_simplexT p j, dot_pi_single_one h j⟩
  have hk : (h k : ℝ) ∈ (fun x ↦ ∑ m, (h m : ℝ) * x m) '' simplexT p :=
    ⟨Pi.single k 1, pi_single_one_mem_simplexT p k, dot_pi_single_one h k⟩
  rw [dirLatticeWidth_def, Int.cast_sub]
  exact sub_le_sub (le_csSup hupp hj) (csInf_le hlow hk)

/-- Lower bound $(\langle h, \mathrm{apex} \rangle - h_j) \le \mathrm{w}_h(T_{p_1 \dots p_d})$. -/
theorem apexDot_sub_le_dirLatticeWidth_simplexT {d : ℕ} (p : Fin d → ℕ) (h : Fin (d + 1) → ℤ)
    (j : Fin (d + 1)) :
    ((simplexTApexDot p h - h j : ℤ) : ℝ) ≤ dirLatticeWidth h (simplexT p) := by
  have hupp := (isBounded_image_linear (fun m ↦ (h m : ℝ)) (simplexT_isBounded p)).1
  have hlow := (isBounded_image_linear (fun m ↦ (h m : ℝ)) (simplexT_isBounded p)).2
  have ha : (simplexTApexDot p h : ℝ) ∈ (fun x ↦ ∑ m, (h m : ℝ) * x m) '' simplexT p :=
    ⟨intCast (simplexTApexInt p), intCast_simplexTApexInt_mem_simplexT p,
      dot_intCast_simplexTApexInt p h⟩
  have hj : (h j : ℝ) ∈ (fun x ↦ ∑ m, (h m : ℝ) * x m) '' simplexT p :=
    ⟨Pi.single j 1, pi_single_one_mem_simplexT p j, dot_pi_single_one h j⟩
  rw [dirLatticeWidth_def, Int.cast_sub]
  exact sub_le_sub (le_csSup hupp ha) (csInf_le hlow hj)

/-- Lower bound $(h_j - \langle h, \mathrm{apex} \rangle) \le \mathrm{w}_h(T_{p_1 \dots p_d})$. -/
theorem sub_apexDot_le_dirLatticeWidth_simplexT {d : ℕ} (p : Fin d → ℕ) (h : Fin (d + 1) → ℤ)
    (j : Fin (d + 1)) :
    ((h j - simplexTApexDot p h : ℤ) : ℝ) ≤ dirLatticeWidth h (simplexT p) := by
  have hupp := (isBounded_image_linear (fun m ↦ (h m : ℝ)) (simplexT_isBounded p)).1
  have hlow := (isBounded_image_linear (fun m ↦ (h m : ℝ)) (simplexT_isBounded p)).2
  have hj : (h j : ℝ) ∈ (fun x ↦ ∑ m, (h m : ℝ) * x m) '' simplexT p :=
    ⟨Pi.single j 1, pi_single_one_mem_simplexT p j, dot_pi_single_one h j⟩
  have ha : (simplexTApexDot p h : ℝ) ∈ (fun x ↦ ∑ m, (h m : ℝ) * x m) '' simplexT p :=
    ⟨intCast (simplexTApexInt p), intCast_simplexTApexInt_mem_simplexT p,
      dot_intCast_simplexTApexInt p h⟩
  rw [dirLatticeWidth_def, Int.cast_sub]
  exact sub_le_sub (le_csSup hupp hj) (csInf_le hlow ha)

/-- Characterization of integer upper bounds on
`LatticePolytope.dirLatticeWidth h (Papers.arxiv_2209_00712.simplexT p)` in terms of all
vertex pair differences. -/
theorem dirLatticeWidth_simplexT_le_iff {d : ℕ} (p : Fin d → ℕ) (h : Fin (d + 1) → ℤ) (M : ℤ) :
    dirLatticeWidth h (simplexT p) ≤ (M : ℝ) ↔
      (∀ j k : Fin (d + 1), h j - h k ≤ M) ∧
        (∀ j : Fin (d + 1), simplexTApexDot p h - h j ≤ M) ∧
        (∀ k : Fin (d + 1), h k - simplexTApexDot p h ≤ M) := by
  constructor
  · intro hw
    refine ⟨fun j k ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
    · exact_mod_cast (sub_le_dirLatticeWidth_simplexT p h j k).trans hw
    · exact_mod_cast (apexDot_sub_le_dirLatticeWidth_simplexT p h j).trans hw
    · exact_mod_cast (sub_apexDot_le_dirLatticeWidth_simplexT p h k).trans hw
  · rintro ⟨hjk, haj, hka⟩
    classical
    have hS : (simplexTVertexInt p).Nonempty := ⟨simplexTApexInt p, Finset.mem_insert_self _ _⟩
    let S' : Finset (Fin (d + 1) → ℝ) := simplexTVertexInt p |>.image intCast
    have hS' : S'.Nonempty := hS.image intCast
    have hconv : simplexT p = convexHull ℝ (S' : Set (Fin (d + 1) → ℝ)) := by
      rw [simplexT_def, Finset.coe_image]
    rw [hconv, dirLatticeWidth_convexHull_finset h hS']
    obtain ⟨u, huS, hu_eq⟩ := Finset.exists_mem_eq_sup' hS' (fun x ↦ ∑ m, (h m : ℝ) * x m)
    obtain ⟨v, hvS, hv_eq⟩ := Finset.exists_mem_eq_inf' hS' (fun x ↦ ∑ m, (h m : ℝ) * x m)
    rcases Finset.mem_image.mp huS with ⟨zu, hzu, rfl⟩
    rcases Finset.mem_image.mp hvS with ⟨zv, hzv, rfl⟩
    rw [hu_eq, hv_eq]
    rw [mem_simplexTVertexInt_iff] at hzu hzv
    have hval : ∀ z : Fin (d + 1) → ℤ,
        z = simplexTApexInt p ∨ (∃ j, z = Pi.single j 1) →
        (∑ m, (h m : ℝ) * intCast z m) = (simplexTApexDot p h : ℝ) ∨
          ∃ j, (∑ m, (h m : ℝ) * intCast z m) = (h j : ℝ) := fun z hz ↦ by
      rcases hz with rfl | ⟨j, rfl⟩
      · exact Or.inl (dot_intCast_simplexTApexInt p h)
      · exact Or.inr ⟨j, by
          have hcast : intCast (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℝ) := by
            funext m; by_cases hm : m = j <;> simp [intCast_apply, hm]
          rw [hcast, dot_pi_single_one h j]⟩
    rcases hval zu hzu with hau | ⟨ju, hju⟩ <;> rcases hval zv hzv with hav | ⟨jv, hjv⟩
    · rw [hau, hav, sub_self]
      have := hjk 0 0
      exact_mod_cast (show (0 : ℤ) ≤ M by omega)
    · rw [hau, hjv]
      exact_mod_cast haj jv
    · rw [hju, hav]
      exact_mod_cast hka ju
    · rw [hju, hjv]
      exact_mod_cast hjk ju jv

end ApexDotAndWidthBounds

end Papers.arxiv_2209_00712
