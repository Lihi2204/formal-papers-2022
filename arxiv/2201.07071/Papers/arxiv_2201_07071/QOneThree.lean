module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maria Loukaki, "Counting characters of small degree in upper unitriangular groups",
arXiv:2201.07071 (v1), https://arxiv.org/abs/2201.07071 (also J. Pure Appl. Algebra 215, no. 2,
154-160, 2011). Original paper copyright (c) 2011 Maria Loukaki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2201_07071.DualAction
public import Papers.arxiv_2201_07071.PatternGroup

/-!
# The Subgroup $Q_{n, 1, 3}$ and Its Degree-$q$ Irreducible Characters

For $n \ge 4$ and a finite field $\mathbf{F}$ of cardinality $q$, this module formalizes the
structure of the pattern subgroup $Q_{n, 1, 3} \le U_n(\mathbf{F})$ (0-indexed
`qSubgroup n ⟨0, _⟩ ⟨2, _⟩ _ F`) and computes the number $N_q(Q_{n, 1, 3})$ of its irreducible
complex characters of degree $q$:
$$
N_q(Q_{n, 1, 3}) = q^2 \cdot N_q(P_{n - 1, 2}),
$$
with the base case $N_q(P_{3, 2}) = N_q(Q_{4, 1, 3}) = 0$ at $n = 4$.

Writing $n = 1 + s$ with $s = n - 1 \ge 3$, $Q_{1 + s, 1, 3}$ consists of all upper-unitriangular
matrices whose $(1, 2)$-entry (1-indexed $(2, 3)$-entry) vanishes, and decomposes as a semidirect
product $M \rtimes H$, where $M \cong \mathbf{F}^{1 \times s}$ (`qOneThreeAbelianSubgroup`) is
the abelian normal subgroup `blockAbelianSubgroup 1 s F` and
$H \cong P_{s, 2}$ (`qOneThreeComplementSubgroup`) is its block-diagonal complement. Under
Marjoram's dual identification $\mathrm{Irr}(M) \cong \mathbf{F}^{s \times 1}$, the conjugation
action of $H$ transports to left multiplication on column vectors
$v : \mathrm{Fin}\ s \to \mathbf{F}$. Every character is either $H$-invariant (with $v_i = 0$ for
all $i \ge 2$, yielding $q^2$ characters of stabilizer index $1$) or has largest nonzero index
$k \ge 2$ and orbit size $q^k \ge q^2$, so no character has stabilizer of index $q$ in $H$.
Applying the Clifford–Gallagher degree-counting formula gives
$N_q(Q_{n, 1, 3}) = q^2 N_q(P_{n - 1, 2})$.

## Main declarations

* `Papers.arxiv_2201_07071.mem_qSubgroup_zero_two_iff`: characterization of $Q_{n, 1, 3}$
  for `4 ≤ n` as matrices in `U_n(F)` with vanishing `(1, 2)` entry.
* `Papers.arxiv_2201_07071.qOneThreeAbelianSubgroup`,
  `Papers.arxiv_2201_07071.qOneThreeAbelianEquiv`,
  `Papers.arxiv_2201_07071.qOneThreeComplementSubgroup`,
  `Papers.arxiv_2201_07071.qOneThreeComplementEquiv`,
  `Papers.arxiv_2201_07071.qOneThreeAbelianSubgroup_inf_complement`,
  `Papers.arxiv_2201_07071.qOneThreeAbelianSubgroup_sup_complement`,
  `Papers.arxiv_2201_07071.conjNormal_qOneThreeComplementEquiv_inv_qOneThreeAbelianEquiv`:
  the semidirect decomposition $Q_{1 + s, 1, 3} = M \rtimes H$ with
  $M \cong \mathbf{F}^{1 \times s}$, $H \cong P_{s, 2}$, and the conjugation action $C \mapsto C X$.
* `Papers.arxiv_2201_07071.trivialColVecStabilizer`,
  `Papers.arxiv_2201_07071.trivialColVecOrbit`,
  `Papers.arxiv_2201_07071.trivialColVecOrbit_eq_of_max_ne_zero`,
  `Papers.arxiv_2201_07071.card_trivialColVecOrbit_of_max_ne_zero`: the left-multiplication
  action of $P_{s, 2}$ on column vectors and exact orbit descriptions.
* `Papers.arxiv_2201_07071.qOneThreeTraceChar`,
  `Papers.arxiv_2201_07071.qOneThreeTraceCharEquiv`,
  `Papers.arxiv_2201_07071.qOneThreeTraceChar_conjNormal`,
  `Papers.arxiv_2201_07071.linearCharStabilizer_qOneThreeTraceChar_eq_top_iff`,
  `Papers.arxiv_2201_07071.card_invariant_qOneThreeAbelianSubgroup_char`,
  `Papers.arxiv_2201_07071.eq_top_or_sq_card_le_index_linearCharStabilizer`,
  `Papers.arxiv_2201_07071.index_linearCharStabilizer_ne_card`: dual action on
  $\mathrm{Irr}(M)$, invariant character count $q^2$, and absence of index-$q$ stabilizers.
* `Papers.arxiv_2201_07071.numIrredChar_qSubgroup_one_add`,
  `Papers.arxiv_2201_07071.numIrredChar_qSubgroup_zero_two`,
  `Papers.arxiv_2201_07071.numIrredChar_trivialColSubgroup_three_one`,
  `Papers.arxiv_2201_07071.numIrredChar_qSubgroup_four_zero_two`: the main identity
  $N_q(Q_{n, 1, 3}) = q^2 \cdot N_q(P_{n - 1, 2})$ for all $n \ge 4$ and vanishing at $n = 4$.

## Source correspondence

* Maria Loukaki, *Counting characters of small degree in upper unitriangular groups*,
  `arXiv:2201.07071v1`, Section 6 (The group $Q_{n, 1, 3}$):
  - Characterization of $Q_{n, 1, 3}$ (lines 499–500): `mem_qSubgroup_zero_two_iff`.
  - Semidirect decomposition $Q_{n, 1, 3} = M \rtimes H$ and conjugation action (lines 500–532):
    `qOneThreeAbelianSubgroup`, `qOneThreeAbelianEquiv`, `qOneThreeComplementSubgroup`,
    `qOneThreeComplementEquiv`, `qOneThreeAbelianSubgroup_inf_complement`,
    `qOneThreeAbelianSubgroup_sup_complement`,
    `conjNormal_qOneThreeComplementEquiv_inv_qOneThreeAbelianEquiv`.
  - Dual action of $P_{n - 1, 2}$ on $\mathrm{Irr}(M)$ and orbit sizes (lines 533–556):
    `qOneThreeTraceChar`, `qOneThreeTraceCharEquiv`, `qOneThreeTraceChar_conjNormal`,
    `linearCharStabilizer_qOneThreeTraceChar_eq_top_iff`,
    `card_invariant_qOneThreeAbelianSubgroup_char`, `trivialColVecOrbit_eq_of_max_ne_zero`,
    `card_trivialColVecOrbit_of_max_ne_zero`, `eq_top_or_sq_card_le_index_linearCharStabilizer`,
    `index_linearCharStabilizer_ne_card`.
  - Degree-$q$ character count and Eq. (6.1) (lines 557–563):
    `numIrredChar_qSubgroup_one_add`, `numIrredChar_qSubgroup_zero_two`,
    `numIrredChar_trivialColSubgroup_three_one`, `numIrredChar_qSubgroup_four_zero_two`.
-/

public section

namespace Papers.arxiv_2201_07071

open Matrix TauCeti TauCeti.UpperUnitriangularGroup

open Matrix

/-! ### 1. Membership Characterization of $Q_{n, 1, 3}$ and $P_{s, 2}$ -/

section Membership

variable {F : Type*} [Ring F]

/-- For `4 ≤ n` and any ring `F`, `Q_{n, 1, 3}` (0-indexed `qSubgroup n ⟨0, _⟩ ⟨2, _⟩ _ F`)
consists of all matrices in `U_n(F)` whose `(1, 2)` entry (1-indexed `(2, 3)` entry) is zero. -/
theorem mem_qSubgroup_zero_two_iff {n : ℕ} (hn : 4 ≤ n)
    {A : upperUnitriangularGroup (Fin n) F} :
    A ∈ qSubgroup n ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) F ↔
      ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 := by
  rw [mem_qSubgroup_iff]
  constructor
  · intro h
    exact h.2 ⟨1, by omega⟩ (by simp) (by simp [Fin.ext_iff])
  · intro h
    refine ⟨fun y hy ↦ absurd hy (Nat.not_lt_zero y.val), fun x hx hne ↦ ?_⟩
    have hval : x = ⟨1, by omega⟩ := by
      apply Fin.ext
      change x.val = 1
      have hx' : x.val < 2 := hx
      have hne' : x.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      omega
    rwa [hval]

/-- For `2 ≤ s` and any ring `F`, `P_{s, 2}` (0-indexed `trivialColSubgroup s ⟨1, _⟩ F`)
consists of all matrices in `U_s(F)` whose `(0, 1)` entry (1-indexed `(1, 2)` entry) is zero. -/
theorem mem_trivialColSubgroup_one_iff {s : ℕ} (hs : 2 ≤ s)
    {A : upperUnitriangularGroup (Fin s) F} :
    A ∈ trivialColSubgroup s ⟨1, by omega⟩ F ↔
      ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
  rw [mem_trivialColSubgroup_iff]
  constructor
  · intro h
    exact h ⟨0, by omega⟩ (by simp)
  · intro h y hy
    have hval : y = ⟨0, by omega⟩ := by
      apply Fin.ext
      change y.val = 0
      have hy' : y.val < 1 := hy
      omega
    rwa [hval]

end Membership

/-! ### 2. Semidirect Product Decomposition $Q_{1 + s, 1, 3} = M \rtimes H$ -/

section QOneThreeSemidirect

private lemma upperUnitriangularGroup_fin_one_eq_one {F : Type*} [Ring F]
    (B : upperUnitriangularGroup (Fin 1) F) : B = 1 := by
  ext i j hij
  omega

/-- For `3 ≤ s` and any ring `F`, the abelian normal block subgroup `blockAbelianSubgroup 1 s F`
lies inside `Q_{1 + s, 1, 3}`. -/
theorem blockAbelianSubgroup_one_le_qSubgroup (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    blockAbelianSubgroup 1 s F ≤
      qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F := by
  intro A hA
  rw [mem_qSubgroup_zero_two_iff (by omega)]
  exact (mem_blockAbelianSubgroup_iff.mp hA) ⟨1, by omega⟩ ⟨2, by omega⟩
    (by simp [Fin.lt_def]) (by simp)

/-- The abelian normal subgroup `M ≤ Q_{1 + s, 1, 3}` consisting of matrices in `Q_{1 + s, 1, 3}`
whose off-diagonal entries vanish outside row `0`. -/
def qOneThreeAbelianSubgroup (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    Subgroup (qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) :=
  (blockAbelianSubgroup 1 s F).subgroupOf
    (qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)

/-- Defining formula for `qOneThreeAbelianSubgroup`. -/
theorem qOneThreeAbelianSubgroup_def (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    qOneThreeAbelianSubgroup s hs F =
      (blockAbelianSubgroup 1 s F).subgroupOf
        (qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) := by
  rfl

/-- Membership characterization for `qOneThreeAbelianSubgroup`. -/
@[simp, grind =]
theorem mem_qOneThreeAbelianSubgroup_iff {s : ℕ} {hs : 3 ≤ s} {F : Type*} [Ring F]
    {x : qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F} :
    x ∈ qOneThreeAbelianSubgroup s hs F ↔
      (x : upperUnitriangularGroup (Fin (1 + s)) F) ∈ blockAbelianSubgroup 1 s F :=
  Iff.rfl

/-- `qOneThreeAbelianSubgroup s hs F` is abelian. -/
instance instIsMulCommutativeQOneThreeAbelianSubgroup (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    IsMulCommutative (qOneThreeAbelianSubgroup s hs F) :=
  ⟨⟨fun x y ↦ by
    apply Subtype.ext
    apply Subtype.ext
    have hxy := mul_comm'
      (⟨x.1.1, mem_qOneThreeAbelianSubgroup_iff.mp x.2⟩ : blockAbelianSubgroup 1 s F)
      (⟨y.1.1, mem_qOneThreeAbelianSubgroup_iff.mp y.2⟩ : blockAbelianSubgroup 1 s F)
    change x.1.1 * y.1.1 = y.1.1 * x.1.1
    exact congrArg Subtype.val hxy⟩⟩

/-- `qOneThreeAbelianSubgroup s hs F` is normal in `Q_{1 + s, 1, 3}`. -/
instance instNormalQOneThreeAbelianSubgroup (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    (qOneThreeAbelianSubgroup s hs F).Normal := by
  rw [qOneThreeAbelianSubgroup_def]
  infer_instance

/-- Canonical isomorphism identifying `qOneThreeAbelianSubgroup s hs F` with
`blockAbelianSubgroup 1 s F`. -/
def qOneThreeAbelianSubgroupEquivBlock (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    qOneThreeAbelianSubgroup s hs F ≃* blockAbelianSubgroup 1 s F where
  toFun x := ⟨x.1.1, mem_qOneThreeAbelianSubgroup_iff.mp x.2⟩
  invFun y := ⟨⟨y.1, blockAbelianSubgroup_one_le_qSubgroup s hs F y.2⟩,
    mem_qOneThreeAbelianSubgroup_iff.mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluating `qOneThreeAbelianSubgroupEquivBlock` preserves the underlying element of
`U_{1 + s}(F)`. -/
@[grind =]
theorem coe_qOneThreeAbelianSubgroupEquivBlock (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F]
    (x : qOneThreeAbelianSubgroup s hs F) :
    ((qOneThreeAbelianSubgroupEquivBlock s hs F x : blockAbelianSubgroup 1 s F) :
        upperUnitriangularGroup (Fin (1 + s)) F) =
      (x.1 : upperUnitriangularGroup (Fin (1 + s)) F) := by
  rfl

/-- Evaluating `(qOneThreeAbelianSubgroupEquivBlock s hs F).symm` preserves the underlying element
of `U_{1 + s}(F)`. -/
@[grind =]
theorem coe_qOneThreeAbelianSubgroupEquivBlock_symm (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F]
    (y : blockAbelianSubgroup 1 s F) :
    (((qOneThreeAbelianSubgroupEquivBlock s hs F).symm y :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) :
        upperUnitriangularGroup (Fin (1 + s)) F) =
      (y : upperUnitriangularGroup (Fin (1 + s)) F) := by
  rfl

/-- Group isomorphism `Multiplicative (Matrix (Fin 1) (Fin s) F) ≃* qOneThreeAbelianSubgroup s hs F`
sending a `1 × s` row matrix `C` to `[[1, C], [0, I_s]]` inside `Q_{1 + s, 1, 3}`. -/
noncomputable def qOneThreeAbelianEquiv (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    Multiplicative (Matrix (Fin 1) (Fin s) F) ≃* qOneThreeAbelianSubgroup s hs F :=
  (blockAbelianEquiv 1 s F).trans (qOneThreeAbelianSubgroupEquivBlock s hs F).symm

/-- Coercing `qOneThreeAbelianEquiv s hs F C` to `U_{1 + s}(F)` recovers
`blockAbelianEquiv 1 s F C`. -/
@[grind =]
theorem coe_qOneThreeAbelianEquiv (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F]
    (C : Multiplicative (Matrix (Fin 1) (Fin s) F)) :
    ((qOneThreeAbelianEquiv s hs F C :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) :
        upperUnitriangularGroup (Fin (1 + s)) F) =
      (blockAbelianEquiv 1 s F C : upperUnitriangularGroup (Fin (1 + s)) F) := by
  change (((qOneThreeAbelianSubgroupEquivBlock s hs F).symm (blockAbelianEquiv 1 s F C) :
      qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) :
      upperUnitriangularGroup (Fin (1 + s)) F) = _
  rw [coe_qOneThreeAbelianSubgroupEquivBlock_symm]

/-- Evaluating `(qOneThreeAbelianEquiv s hs F).symm` matches `(blockAbelianEquiv 1 s F).symm`. -/
@[grind =]
theorem qOneThreeAbelianEquiv_symm_apply (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F]
    (x : qOneThreeAbelianSubgroup s hs F) :
    (qOneThreeAbelianEquiv s hs F).symm x =
      (blockAbelianEquiv 1 s F).symm (qOneThreeAbelianSubgroupEquivBlock s hs F x) := by
  rfl

/-- The complement subgroup `H ≤ Q_{1 + s, 1, 3}` consisting of matrices in `Q_{1 + s, 1, 3}`
whose off-diagonal entries in row `0` vanish. -/
def qOneThreeComplementSubgroup (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    Subgroup (qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) :=
  (blockComplementSubgroup 1 s F).subgroupOf
    (qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)

/-- Defining formula for `qOneThreeComplementSubgroup`. -/
theorem qOneThreeComplementSubgroup_def (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    qOneThreeComplementSubgroup s hs F =
      (blockComplementSubgroup 1 s F).subgroupOf
        (qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) := by
  rfl

/-- Membership characterization for `qOneThreeComplementSubgroup`. -/
@[simp, grind =]
theorem mem_qOneThreeComplementSubgroup_iff {s : ℕ} {hs : 3 ≤ s} {F : Type*} [Ring F]
    {x : qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F} :
    x ∈ qOneThreeComplementSubgroup s hs F ↔
      (x : upperUnitriangularGroup (Fin (1 + s)) F) ∈ blockComplementSubgroup 1 s F :=
  Iff.rfl

/-- `qOneThreeComplementSubgroup s hs F` coincides with the subgroup of `Q_{1 + s, 1, 3}` induced
by `blockComplementSubgroup 1 s F ⊓ Q_{1 + s, 1, 3}`. -/
theorem qOneThreeComplementSubgroup_eq_inf_subgroupOf (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    qOneThreeComplementSubgroup s hs F =
      (blockComplementSubgroup 1 s F ⊓
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F).subgroupOf
          (qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) := by
  ext x
  exact ⟨fun h ↦ ⟨h, x.2⟩, fun h ↦ h.1⟩

/-- An element of `Q_{1 + s, 1, 3}` lies in `qOneThreeComplementSubgroup s hs F` if and only if
all of its strict upper-triangular entries in row `0` vanish. -/
theorem mem_qOneThreeComplementSubgroup_iff_row_zero {s : ℕ} {hs : 3 ≤ s} {F : Type*} [Ring F]
    {x : qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F} :
    x ∈ qOneThreeComplementSubgroup s hs F ↔
      ∀ j : Fin (1 + s), (⟨0, by omega⟩ : Fin (1 + s)) < j →
        ((x.1 : GL (Fin (1 + s)) F) : Matrix (Fin (1 + s)) (Fin (1 + s)) F)
          ⟨0, by omega⟩ j = 0 := by
  rw [mem_qOneThreeComplementSubgroup_iff, mem_blockComplementSubgroup_iff]
  constructor
  · intro h j hj
    exact h ⟨0, by omega⟩ j (by simp) hj
  · intro h i j hi hj
    have hi' : i.val < 1 := hi
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by change i.val = 0; omega)
    rw [hi0]
    exact h j hj

/-- `M` (`qOneThreeAbelianSubgroup`) and `H` (`qOneThreeComplementSubgroup`) intersect trivially in
`Q_{1 + s, 1, 3}`. -/
theorem qOneThreeAbelianSubgroup_inf_complement (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    qOneThreeAbelianSubgroup s hs F ⊓ qOneThreeComplementSubgroup s hs F = ⊥ := by
  ext x
  simp only [Subgroup.mem_inf, mem_qOneThreeAbelianSubgroup_iff,
    mem_qOneThreeComplementSubgroup_iff, Subgroup.mem_bot]
  constructor
  · rintro ⟨hm, hh⟩
    have hinf : (x : upperUnitriangularGroup (Fin (1 + s)) F) ∈
        blockAbelianSubgroup 1 s F ⊓ blockComplementSubgroup 1 s F := ⟨hm, hh⟩
    rw [blockAbelianSubgroup_inf_blockComplementSubgroup, Subgroup.mem_bot] at hinf
    exact Subtype.ext hinf
  · rintro rfl
    exact ⟨(blockAbelianSubgroup 1 s F).one_mem, (blockComplementSubgroup 1 s F).one_mem⟩

/-- `M` (`qOneThreeAbelianSubgroup`) and `H` (`qOneThreeComplementSubgroup`) generate
`Q_{1 + s, 1, 3}`. -/
theorem qOneThreeAbelianSubgroup_sup_complement (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    qOneThreeAbelianSubgroup s hs F ⊔ qOneThreeComplementSubgroup s hs F = ⊤ := by
  ext x
  refine ⟨fun _ ↦ Subgroup.mem_top x, fun _ ↦ ?_⟩
  have hsup : (x : upperUnitriangularGroup (Fin (1 + s)) F) ∈
      blockAbelianSubgroup 1 s F ⊔ blockComplementSubgroup 1 s F := by
    rw [blockAbelianSubgroup_sup_blockComplementSubgroup]
    exact Subgroup.mem_top _
  obtain ⟨m, hm, h, hh, hmh⟩ := Subgroup.mem_sup_of_normal_left.mp hsup
  let mQ : qOneThreeAbelianSubgroup s hs F :=
    (qOneThreeAbelianSubgroupEquivBlock s hs F).symm ⟨m, hm⟩
  have hhQ : ((mQ.1⁻¹ * x : _) : upperUnitriangularGroup (Fin (1 + s)) F) ∈
      blockComplementSubgroup 1 s F := by
    have heq : ((mQ.1⁻¹ * x : _) : upperUnitriangularGroup (Fin (1 + s)) F) = h := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, coe_qOneThreeAbelianSubgroupEquivBlock_symm,
        ← hmh, inv_mul_cancel_left]
    rwa [heq]
  rw [← mul_inv_cancel_left mQ.1 x]
  exact Subgroup.mul_mem_sup mQ.2 (mem_qOneThreeComplementSubgroup_iff.mpr hhQ)

/-- Group isomorphism `P_{s, 2} ≃* qOneThreeComplementSubgroup s hs F` sending `X ∈ P_{s, 2}` to
`diag(1, X)` inside `Q_{1 + s, 1, 3}`. -/
noncomputable def qOneThreeComplementEquiv (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F] :
    trivialColSubgroup s ⟨1, by omega⟩ F ≃* qOneThreeComplementSubgroup s hs F where
  toFun X :=
    let g := blockComplementEquiv 1 s F (X.1, 1)
    have hgQ : (g : upperUnitriangularGroup (Fin (1 + s)) F) ∈
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F := by
      rw [mem_qSubgroup_zero_two_iff (by omega)]
      have h1 : (⟨1, by omega⟩ : Fin (1 + s)) = Fin.natAdd 1 ⟨0, by omega⟩ := Fin.ext rfl
      have h2 : (⟨2, by omega⟩ : Fin (1 + s)) = Fin.natAdd 1 ⟨1, by omega⟩ := Fin.ext rfl
      rw [h1, h2, blockComplementEquiv_apply_natAdd_natAdd]
      exact (mem_trivialColSubgroup_one_iff (by omega)).mp X.2
    ⟨⟨g.1, hgQ⟩, mem_qOneThreeComplementSubgroup_iff.mpr g.2⟩
  invFun h :=
    let p := (blockComplementEquiv 1 s F).symm ⟨h.1.1, mem_qOneThreeComplementSubgroup_iff.mp h.2⟩
    have hp2 : p.2 = 1 := upperUnitriangularGroup_fin_one_eq_one p.2
    have hblk : (blockComplementEquiv 1 s F (p.1, 1) : upperUnitriangularGroup (Fin (1 + s)) F) =
        h.1.1 := by
      have hp_eq : (p.1, 1) = p := Prod.ext rfl hp2.symm
      rw [hp_eq]
      exact congrArg Subtype.val ((blockComplementEquiv 1 s F).apply_symm_apply
        ⟨h.1.1, mem_qOneThreeComplementSubgroup_iff.mp h.2⟩)
    have hp1 : p.1 ∈ trivialColSubgroup s ⟨1, by omega⟩ F := by
      rw [mem_trivialColSubgroup_one_iff (by omega)]
      have h01 := blockComplementEquiv_apply_natAdd_natAdd 1 s F p.1 1 ⟨0, by omega⟩ ⟨1, by omega⟩
      have h1 : Fin.natAdd 1 (⟨0, by omega⟩ : Fin s) = ⟨1, by omega⟩ := Fin.ext rfl
      have h2 : Fin.natAdd 1 (⟨1, by omega⟩ : Fin s) = ⟨2, by omega⟩ := Fin.ext rfl
      rw [← h01, h1, h2, hblk]
      exact (mem_qSubgroup_zero_two_iff (by omega)).mp h.1.2
    ⟨p.1, hp1⟩
  left_inv X := by
    apply Subtype.ext
    dsimp only
    have hp : (blockComplementEquiv 1 s F).symm
        ⟨(blockComplementEquiv 1 s F (X.1, 1) : upperUnitriangularGroup (Fin (1 + s)) F),
          (blockComplementEquiv 1 s F (X.1, 1)).2⟩ = (X.1, 1) :=
      (blockComplementEquiv 1 s F).symm_apply_apply (X.1, 1)
    exact congrArg Prod.fst hp
  right_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only
    let p := (blockComplementEquiv 1 s F).symm ⟨h.1.1, mem_qOneThreeComplementSubgroup_iff.mp h.2⟩
    have hp2 : p.2 = 1 := upperUnitriangularGroup_fin_one_eq_one p.2
    have hp_eq : (p.1, (1 : upperUnitriangularGroup (Fin 1) F)) = p := Prod.ext rfl hp2.symm
    change (blockComplementEquiv 1 s F (p.1, 1) : upperUnitriangularGroup (Fin (1 + s)) F) = h.1.1
    rw [hp_eq]
    exact congrArg Subtype.val ((blockComplementEquiv 1 s F).apply_symm_apply
      ⟨h.1.1, mem_qOneThreeComplementSubgroup_iff.mp h.2⟩)
  map_mul' X Y := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only
    have hmul : (X.1 * Y.1, (1 : upperUnitriangularGroup (Fin 1) F)) = (X.1, 1) * (Y.1, 1) := by
      simp
    change (blockComplementEquiv 1 s F (X.1 * Y.1, 1) :
        upperUnitriangularGroup (Fin (1 + s)) F) =
      (blockComplementEquiv 1 s F (X.1, 1) : upperUnitriangularGroup (Fin (1 + s)) F) *
        (blockComplementEquiv 1 s F (Y.1, 1) : upperUnitriangularGroup (Fin (1 + s)) F)
    rw [hmul, map_mul, Subgroup.coe_mul]

/-- Coercing `qOneThreeComplementEquiv s hs F X` to `U_{1 + s}(F)` gives
`blockComplementEquiv 1 s F (X.1, 1)`. -/
@[grind =]
theorem coe_qOneThreeComplementEquiv (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F]
    (X : trivialColSubgroup s ⟨1, by omega⟩ F) :
    ((qOneThreeComplementEquiv s hs F X :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) :
        upperUnitriangularGroup (Fin (1 + s)) F) =
      (blockComplementEquiv 1 s F (X.1, 1) : upperUnitriangularGroup (Fin (1 + s)) F) := by
  rfl

/-- Coercing `(qOneThreeComplementEquiv s hs F).symm h` to `U_s(F)` matches the first factor of
`(blockComplementEquiv 1 s F).symm`. -/
@[grind =]
theorem coe_qOneThreeComplementEquiv_symm (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F]
    (h : qOneThreeComplementSubgroup s hs F) :
    (((qOneThreeComplementEquiv s hs F).symm h : trivialColSubgroup s ⟨1, by omega⟩ F) :
        upperUnitriangularGroup (Fin s) F) =
      ((blockComplementEquiv 1 s F).symm
        ⟨h.1.1, mem_qOneThreeComplementSubgroup_iff.mp h.2⟩).1 := by
  rfl

/-- **Conjugation action of `H` on `M` inside `Q_{1 + s, 1, 3}`**: conjugating `[[1, C], [0, I_s]]`
by `diag(1, X)⁻¹` yields `[[1, C * X], [0, I_s]]`. -/
theorem conjNormal_qOneThreeComplementEquiv_inv_qOneThreeAbelianEquiv
    (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F]
    (X : trivialColSubgroup s ⟨1, by omega⟩ F) (C : Matrix (Fin 1) (Fin s) F) :
    MulAut.conjNormal
        ((qOneThreeComplementEquiv s hs F X :
          qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)⁻¹)
        (qOneThreeAbelianEquiv s hs F (Multiplicative.ofAdd C)) =
      qOneThreeAbelianEquiv s hs F (Multiplicative.ofAdd
        (C * ((X.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F))) := by
  apply Subtype.ext
  apply Subtype.ext
  have hconj := conjNormal_blockComplementEquiv_inv_blockAbelianEquiv 1 s F X.1 1 C
  have hval := congrArg (fun m : blockAbelianSubgroup 1 s F ↦
    (m : upperUnitriangularGroup (Fin (1 + s)) F)) hconj
  simp only [MulAut.conjNormal_apply, inv_one, OneMemClass.coe_one, Units.val_one,
    Matrix.one_mul] at hval
  change ((qOneThreeComplementEquiv s hs F X :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) :
        upperUnitriangularGroup (Fin (1 + s)) F)⁻¹ *
      ((qOneThreeAbelianEquiv s hs F (Multiplicative.ofAdd C) :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) :
        upperUnitriangularGroup (Fin (1 + s)) F) *
      ((qOneThreeComplementEquiv s hs F X :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) :
        upperUnitriangularGroup (Fin (1 + s)) F) = _
  rw [coe_qOneThreeComplementEquiv, coe_qOneThreeAbelianEquiv, coe_qOneThreeAbelianEquiv]
  exact hval

/-- Left-conjugation form of the action of `H` on `M` inside `Q_{1 + s, 1, 3}`: conjugating
`[[1, C], [0, I_s]]` by `diag(1, X)` yields `[[1, C * X⁻¹], [0, I_s]]`. -/
theorem conjNormal_qOneThreeComplementEquiv_qOneThreeAbelianEquiv
    (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F]
    (X : trivialColSubgroup s ⟨1, by omega⟩ F) (C : Matrix (Fin 1) (Fin s) F) :
    MulAut.conjNormal
        (qOneThreeComplementEquiv s hs F X :
          qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)
        (qOneThreeAbelianEquiv s hs F (Multiplicative.ofAdd C)) =
      qOneThreeAbelianEquiv s hs F (Multiplicative.ofAdd
        (C * (((X.1⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
          Matrix (Fin s) (Fin s) F))) := by
  have h := conjNormal_qOneThreeComplementEquiv_inv_qOneThreeAbelianEquiv s hs F X⁻¹ C
  have hinv :
      ((qOneThreeComplementEquiv s hs F X⁻¹ :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)⁻¹) =
      (qOneThreeComplementEquiv s hs F X :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) := by
    rw [map_inv, Subgroup.coe_inv, inv_inv]
  rw [hinv] at h
  simpa using h

private lemma qOneThreeAbelianSubgroupEquivBlock_conjNormal_inv
    (s : ℕ) (hs : 3 ≤ s) (F : Type*) [Ring F]
    (X : trivialColSubgroup s ⟨1, by omega⟩ F) (n : qOneThreeAbelianSubgroup s hs F) :
    qOneThreeAbelianSubgroupEquivBlock s hs F
        (MulAut.conjNormal ((qOneThreeComplementEquiv s hs F X :
          qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)⁻¹) n) =
      MulAut.conjNormal ((blockComplementEquiv 1 s F (X.1, 1) :
        upperUnitriangularGroup (Fin (1 + s)) F)⁻¹)
        (qOneThreeAbelianSubgroupEquivBlock s hs F n) := by
  apply Subtype.ext
  change (((qOneThreeComplementEquiv s hs F X :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)⁻¹ :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) :
        upperUnitriangularGroup (Fin (1 + s)) F) *
      (n.1 : upperUnitriangularGroup (Fin (1 + s)) F) *
      ((qOneThreeComplementEquiv s hs F X :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) :
        upperUnitriangularGroup (Fin (1 + s)) F) = _
  simp only [Subgroup.coe_inv, coe_qOneThreeComplementEquiv]
  rfl

end QOneThreeSemidirect

/-! ### 3. Left-Multiplication Action of $P_{s, 2}$ on Column Vectors and Orbits -/

section ColVecHelpers

/-- View a vector `v : Fin s → F` as an `s × 1` column matrix. -/
def colMatrix {s : ℕ} {F : Type*} (v : Fin s → F) : Matrix (Fin s) (Fin 1) F :=
  Matrix.of fun i _ ↦ v i

/-- Defining formula for `colMatrix`. -/
theorem colMatrix_def {s : ℕ} {F : Type*} (v : Fin s → F) :
    colMatrix v = Matrix.of fun i _ ↦ v i := by
  rfl

@[simp, grind =]
theorem colMatrix_apply {s : ℕ} {F : Type*} (v : Fin s → F) (i : Fin s) (j : Fin 1) :
    colMatrix v i j = v i := by
  rfl

private lemma colMatrix_add {s : ℕ} {F : Type*} [Add F] (u v : Fin s → F) :
    colMatrix (u + v) = colMatrix u + colMatrix v := by
  ext i j; simp

private lemma colMatrix_zero {s : ℕ} {F : Type*} [Zero F] :
    colMatrix (0 : Fin s → F) = 0 := by
  ext i j; simp

private lemma mul_colMatrix {s : ℕ} {F : Type*} [Semiring F]
    (M : Matrix (Fin s) (Fin s) F) (v : Fin s → F) :
    M * colMatrix v = colMatrix (M *ᵥ v) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma mulVec_inv_eq_iff {s : ℕ} {F : Type*} [Ring F]
    (X : upperUnitriangularGroup (Fin s) F) (u v : Fin s → F) :
    (((X⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
        Matrix (Fin s) (Fin s) F) *ᵥ v = u ↔
      ((X : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ u = v := by
  have h1 : (((X⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
        Matrix (Fin s) (Fin s) F) * ((X : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) = 1 := by
    change ((X⁻¹ * X : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F).val = 1
    rw [inv_mul_cancel, OneMemClass.coe_one, Units.val_one]
  have h2 : ((X : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *
      (((X⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
        Matrix (Fin s) (Fin s) F) = 1 := by
    change ((X * X⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F).val = 1
    rw [mul_inv_cancel, OneMemClass.coe_one, Units.val_one]
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  · intro h
    rw [← h, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

end ColVecHelpers

section TrivialColVecActionRing

variable {s : ℕ} (hs : 2 ≤ s) {F : Type*} [Ring F]

/-- The stabilizer subgroup in `P_{s, 2}` (`trivialColSubgroup s ⟨1, _⟩ F`) of a column vector
`v : Fin s → F` under left multiplication `X ↦ X *ᵥ v`. -/
def trivialColVecStabilizer (v : Fin s → F) :
    Subgroup (trivialColSubgroup s ⟨1, by omega⟩ F) where
  carrier := {X | ((X.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v = v}
  one_mem' := by simp
  mul_mem' {X Y} hX hY := by
    change ((X.1 * Y.1 : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F).val *ᵥ v = v
    rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hY, hX]
  inv_mem' {X} hX := (mulVec_inv_eq_iff X.1 v v).mpr hX

/-- Membership characterization for `trivialColVecStabilizer`. -/
@[simp, grind =]
theorem mem_trivialColVecStabilizer_iff {v : Fin s → F}
    {X : trivialColSubgroup s ⟨1, by omega⟩ F} :
    X ∈ trivialColVecStabilizer hs v ↔
      ((X.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v = v :=
  Iff.rfl

/-- Inverse-multiplication characterization for `trivialColVecStabilizer`. -/
theorem mem_trivialColVecStabilizer_inv_iff {v : Fin s → F}
    {X : trivialColSubgroup s ⟨1, by omega⟩ F} :
    X ∈ trivialColVecStabilizer hs v ↔
      (((X.1⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ
        v = v := by
  rw [← Subgroup.inv_mem_iff]
  rfl

/-- A column vector `v : Fin s → F` is fixed by all of `P_{s, 2}` if and only if `v i = 0` for
all `i ≥ 2`. -/
theorem trivialColVecStabilizer_eq_top_iff (v : Fin s → F) :
    trivialColVecStabilizer hs v = ⊤ ↔ ∀ i : Fin s, 2 ≤ i.val → v i = 0 := by
  constructor
  · intro htop i hi
    have h0i : (⟨0, by omega⟩ : Fin s) < i := by
      change (0 : ℕ) < i.val
      omega
    let u : upperUnitriangularGroup (Fin s) F := upperTransvection h0i (1 : F)
    have hu_mem : u ∈ trivialColSubgroup s ⟨1, by omega⟩ F := by
      rw [mem_trivialColSubgroup_one_iff hs]
      have hne : i ≠ ⟨1, by omega⟩ := by
        intro h
        have hval : i.val = 1 := congrArg Fin.val h
        omega
      simp [u, upperTransvection_apply, upperTransvectionMatrix_apply, hne]
    have hstab : (⟨u, hu_mem⟩ : _) ∈ trivialColVecStabilizer hs v := by
      rw [htop]
      exact Subgroup.mem_top _
    have hrow0 := congrFun ((mem_trivialColVecStabilizer_iff hs).mp hstab) ⟨0, by omega⟩
    have hsum : ∑ j : Fin s,
        ((u : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) ⟨0, by omega⟩ j * v j =
        ∑ j ∈ ({⟨0, by omega⟩, i} : Finset (Fin s)),
          ((u : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) ⟨0, by omega⟩ j * v j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : (⟨0, by omega⟩ : Fin s) ≠ j := Ne.symm hj.1
      have hji : i ≠ j := Ne.symm hj.2
      simp [u, upperTransvection_apply, upperTransvectionMatrix_apply, hj0, hji]
    change ∑ j : Fin s,
        ((u : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) ⟨0, by omega⟩ j * v j =
        v ⟨0, by omega⟩ at hrow0
    rw [hsum, Finset.sum_pair h0i.ne] at hrow0
    have h00 : ((u : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 :=
      apply_diag u ⟨0, by omega⟩
    have h0i_entry : ((u : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) ⟨0, by omega⟩ i = 1 :=
      upperTransvection_apply_same h0i 1
    rw [h00, h0i_entry, one_mul, one_mul] at hrow0
    exact add_left_cancel (hrow0.trans (add_zero (v ⟨0, by omega⟩)).symm)
  · intro hv
    rw [eq_top_iff]
    intro X _
    rw [mem_trivialColVecStabilizer_iff]
    ext r
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
    · rw [apply_diag X.1 r, one_mul]
    · intro j _ hjr
      rcases lt_or_gt_of_ne hjr with hjr' | hrj
      · rw [isUpperTriangular X.1 hjr', zero_mul]
      · by_cases hj1 : j = ⟨1, by omega⟩
        · rw [hj1]
          have hr1 : r < ⟨1, by omega⟩ := hj1 ▸ hrj
          rw [(mem_trivialColSubgroup_iff.mp X.2) r hr1, zero_mul]
        · have hj2 : 2 ≤ j.val := by
            have hr0 : r.val < j.val := hrj
            have hjne1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
            omega
          rw [hv j hj2, mul_zero]
    · intro hr
      exact absurd (Finset.mem_univ r) hr

/-- The `P_{s, 2}`-orbit of a column vector `v : Fin s → F` under left multiplication by `X⁻¹`. -/
def trivialColVecOrbit (v : Fin s → F) : Set (Fin s → F) :=
  {w | ∃ X : trivialColSubgroup s ⟨1, by omega⟩ F,
    (((X.1⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ
      v = w}

/-- Defining formula for `trivialColVecOrbit`. -/
theorem trivialColVecOrbit_def (v : Fin s → F) :
    trivialColVecOrbit hs v =
      {w | ∃ X : trivialColSubgroup s ⟨1, by omega⟩ F,
        (((X.1⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
          Matrix (Fin s) (Fin s) F) *ᵥ v = w} := by
  rfl

/-- Membership characterization for `trivialColVecOrbit`. -/
@[simp, grind =]
theorem mem_trivialColVecOrbit_iff {v w : Fin s → F} :
    w ∈ trivialColVecOrbit hs v ↔
      ∃ X : trivialColSubgroup s ⟨1, by omega⟩ F,
        (((X.1⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
          Matrix (Fin s) (Fin s) F) *ᵥ v = w :=
  Iff.rfl

/-- Membership in `trivialColVecOrbit` in terms of direct left multiplication `X *ᵥ v = w`. -/
theorem mem_trivialColVecOrbit_mul_iff {v w : Fin s → F} :
    w ∈ trivialColVecOrbit hs v ↔
      ∃ X : trivialColSubgroup s ⟨1, by omega⟩ F,
        ((X.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v = w := by
  rw [mem_trivialColVecOrbit_iff]
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨X⁻¹, hX⟩
  · rintro ⟨X, hX⟩
    refine ⟨X⁻¹, ?_⟩
    simpa using hX

/-- Every column vector belongs to its own `P_{s, 2}`-orbit. -/
theorem self_mem_trivialColVecOrbit (v : Fin s → F) : v ∈ trivialColVecOrbit hs v :=
  ⟨1, by simp⟩

/-- Canonical bijection between the `P_{s, 2}`-orbit of `v` and the left coset space of
`trivialColVecStabilizer hs v`. -/
noncomputable def trivialColVecOrbitEquivQuotient (v : Fin s → F) :
    trivialColVecOrbit hs v ≃
      trivialColSubgroup s ⟨1, by omega⟩ F ⧸ trivialColVecStabilizer hs v := by
  let H := trivialColVecStabilizer hs v
  let φ : _ ⧸ H → trivialColVecOrbit hs v := fun q ↦
    Quotient.liftOn' q
      (fun X ↦ (⟨((X.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v,
        (mem_trivialColVecOrbit_mul_iff hs).mpr ⟨X, rfl⟩⟩ : trivialColVecOrbit hs v)) <| by
      intro a b hab
      have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
      apply Subtype.ext
      change ((a.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v =
        ((b.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v
      have hstab : ((a.1⁻¹ * b.1 : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F).val *ᵥ v =
          v :=
        (mem_trivialColVecStabilizer_iff hs).mp hmem
      calc
        ((a.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v
            = ((a.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ
                (((a.1⁻¹ * b.1 : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F).val *ᵥ v) := by
              rw [hstab]
        _ = ((a.1 * (a.1⁻¹ * b.1) : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F).val *ᵥ
              v := by
              rw [Matrix.mulVec_mulVec]
              rfl
        _ = ((b.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v := by
              rw [mul_inv_cancel_left]
  have hbij : Function.Bijective φ := by
    constructor
    · refine Quotient.ind' fun a ↦ Quotient.ind' fun b h ↦ ?_
      have heq : ((a.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v =
          ((b.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v := congrArg Subtype.val h
      refine Quotient.sound' ?_
      rw [QuotientGroup.leftRel_apply]
      change a⁻¹ * b ∈ H
      rw [mem_trivialColVecStabilizer_iff]
      change (((a.1⁻¹ * b.1 : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
          Matrix (Fin s) (Fin s) F) *ᵥ v = v
      rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← heq]
      exact (mulVec_inv_eq_iff a.1 v _).mpr rfl
    · rintro ⟨w, hw⟩
      obtain ⟨X, rfl⟩ := (mem_trivialColVecOrbit_mul_iff hs).mp hw
      exact ⟨QuotientGroup.mk X, rfl⟩
  exact (Equiv.ofBijective φ hbij).symm

/-- Evaluation of the inverse of `trivialColVecOrbitEquivQuotient` on a left coset. -/
@[simp, grind =]
theorem trivialColVecOrbitEquivQuotient_symm_apply (v : Fin s → F)
    (X : trivialColSubgroup s ⟨1, by omega⟩ F) :
    ((trivialColVecOrbitEquivQuotient hs v).symm (QuotientGroup.mk X) : Fin s → F) =
      ((X.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v := by
  rfl

/-- Evaluation of `trivialColVecOrbitEquivQuotient` on `X *ᵥ v`. -/
@[simp, grind =]
theorem trivialColVecOrbitEquivQuotient_apply_mulVec (v : Fin s → F)
    (X : trivialColSubgroup s ⟨1, by omega⟩ F) :
    trivialColVecOrbitEquivQuotient hs v
        ⟨((X.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v,
          (mem_trivialColVecOrbit_mul_iff hs).mpr ⟨X, rfl⟩⟩ =
      QuotientGroup.mk X := by
  apply (trivialColVecOrbitEquivQuotient hs v).symm.injective
  apply Subtype.ext
  rw [Equiv.symm_apply_apply, trivialColVecOrbitEquivQuotient_symm_apply]

/-- Orbit-stabilizer formula for the `P_{s, 2}`-action on column vectors: the orbit size of `v`
equals the index of `trivialColVecStabilizer hs v` in `P_{s, 2}`. -/
theorem card_trivialColVecOrbit_eq_index (v : Fin s → F) :
    Nat.card (trivialColVecOrbit hs v) = (trivialColVecStabilizer hs v).index := by
  rw [Subgroup.index]
  exact Nat.card_congr (trivialColVecOrbitEquivQuotient hs v)

/-- If `v i = 0` for all `i ≥ 2`, then the `P_{s, 2}`-orbit of `v` is the singleton `{v}`. -/
theorem trivialColVecOrbit_eq_singleton_of_forall_two_le {v : Fin s → F}
    (hv : ∀ i : Fin s, 2 ≤ i.val → v i = 0) :
    trivialColVecOrbit hs v = {v} := by
  ext w
  rw [mem_trivialColVecOrbit_mul_iff, Set.mem_singleton_iff]
  have htop := (trivialColVecStabilizer_eq_top_iff hs v).mpr hv
  constructor
  · rintro ⟨X, rfl⟩
    have hX : X ∈ trivialColVecStabilizer hs v := by
      rw [htop]
      exact Subgroup.mem_top _
    exact (mem_trivialColVecStabilizer_iff hs).mp hX
  · rintro rfl
    exact ⟨1, by simp⟩

end TrivialColVecActionRing

section TrivialColVecActionField

variable {s : ℕ} (hs : 2 ≤ s) {F : Type*} [Field F]

/-- If `v : Fin s → F` has largest nonzero entry at `k` with `2 ≤ k.val`, then its
`P_{s, 2}`-orbit is `{w | w k = v k ∧ ∀ j > k, w j = 0}`. -/
theorem trivialColVecOrbit_eq_of_max_ne_zero {v : Fin s → F} {k : Fin s}
    (hk : 2 ≤ k.val) (hvk : v k ≠ 0) (hmax : ∀ j : Fin s, k < j → v j = 0) :
    trivialColVecOrbit hs v = {w : Fin s → F | w k = v k ∧ ∀ j : Fin s, k < j → w j = 0} := by
  ext w
  rw [mem_trivialColVecOrbit_mul_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, rfl⟩
    have hge : ∀ j : Fin s, k ≤ j →
        (((X.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v) j = v j := by
      intro j hj
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · rw [apply_diag X.1 j, one_mul]
      · intro r _ hrj
        rcases lt_or_gt_of_ne hrj with hrj' | hjr
        · rw [isUpperTriangular X.1 hrj', zero_mul]
        · rw [hmax r (lt_of_le_of_lt hj hjr), mul_zero]
      · intro hj_mem
        exact absurd (Finset.mem_univ j) hj_mem
    refine ⟨hge k le_rfl, fun j hkj ↦ ?_⟩
    rw [hge j hkj.le, hmax j hkj]
  · rintro ⟨hwk, hwmax⟩
    let M : Matrix (Fin s) (Fin s) F :=
      Matrix.of fun r j ↦
        if r = j then 1
        else if r < k ∧ j = k then (w r - v r) * (v k)⁻¹
        else 0
    have hM : M.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      constructor
      · intro r j hjr
        have hrj : r ≠ j := hjr.ne'
        have hnot : ¬ (r < k ∧ j = k) := by
          rintro ⟨hrk, rfl⟩
          exact hrk.asymm hjr
        simp [M, hrj, hnot]
      · intro r
        simp [M]
    let Y : upperUnitriangularGroup (Fin s) F :=
      ⟨hM.toGL, toGL_mem_upperUnitriangularGroup hM⟩
    have hY_coe : ((Y : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) = M := hM.coe_toGL
    have hY_mem : Y ∈ trivialColSubgroup s ⟨1, by omega⟩ F := by
      rw [mem_trivialColSubgroup_one_iff hs, hY_coe]
      have h01 : (⟨0, by omega⟩ : Fin s) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have h1k : (⟨1, by omega⟩ : Fin s) ≠ k := by
        intro h
        have hval : (1 : ℕ) = k.val := congrArg Fin.val h
        omega
      simp [M, h01, h1k]
    refine ⟨⟨Y, hY_mem⟩, ?_⟩
    rw [hY_coe]
    ext r
    rw [Matrix.mulVec, dotProduct]
    rcases lt_trichotomy r k with hrk | rfl | hkr
    · have hsum : ∑ j : Fin s, M r j * v j =
          ∑ j ∈ ({r, k} : Finset (Fin s)), M r j * v j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [M, Ne.symm hj.1, hj.2]
      rw [hsum, Finset.sum_pair hrk.ne]
      have hrr : M r r = 1 := by simp [M]
      have hrk_entry : M r k = (w r - v r) * (v k)⁻¹ := by simp [M, hrk.ne, hrk]
      rw [hrr, hrk_entry, one_mul, mul_assoc, inv_mul_cancel₀ hvk, mul_one, add_sub_cancel]
    · rw [Finset.sum_eq_single r]
      · have hrr : M r r = 1 := by simp [M]
        rw [hrr, one_mul, hwk]
      · intro j _ hjr
        simp [M, Ne.symm hjr]
      · intro hr_mem
        exact absurd (Finset.mem_univ r) hr_mem
    · rw [Finset.sum_eq_single r]
      · have hrr : M r r = 1 := by simp [M]
        rw [hrr, one_mul, hmax r hkr, hwmax r hkr]
      · intro j _ hjr
        have hnot : ¬ (r < k ∧ j = k) := fun ⟨h, _⟩ ↦ hkr.asymm h
        simp [M, Ne.symm hjr, hnot]
      · intro hr_mem
        exact absurd (Finset.mem_univ r) hr_mem

/-- Existence of a largest nonzero index `k` with `2 ≤ k.val` when `∃ i, 2 ≤ i.val ∧ v i ≠ 0`. -/
theorem exists_max_ne_zero_of_exists_two_le {v : Fin s → F}
    (hv : ∃ i : Fin s, 2 ≤ i.val ∧ v i ≠ 0) :
    ∃ k : Fin s, 2 ≤ k.val ∧ v k ≠ 0 ∧ ∀ j : Fin s, k < j → v j = 0 := by
  classical
  let S : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ v i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := hv
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k : Fin s := S.max' hS
  have hk_mem : k ∈ S := Finset.max'_mem S hS
  have hvk : v k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hk2 : 2 ≤ k.val := by
    obtain ⟨i, hi2, hi⟩ := hv
    have hik : i ≤ k := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    exact hi2.trans hik
  have hmax : ∀ j : Fin s, k < j → v j = 0 := by
    intro j hkj
    by_contra hj
    have hj_le : j ≤ k := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    exact (not_le_of_gt hkj) hj_le
  exact ⟨k, hk2, hvk, hmax⟩

section FiniteFieldOrbits

variable [Fintype F]

/-- Over a finite field `F`, if `v : Fin s → F` has largest nonzero entry at `k` (`2 ≤ k.val`),
then its `P_{s, 2}`-orbit has cardinality `|F| ^ k.val`. -/
theorem card_trivialColVecOrbit_of_max_ne_zero {v : Fin s → F} {k : Fin s}
    (hk : 2 ≤ k.val) (hvk : v k ≠ 0) (hmax : ∀ j : Fin s, k < j → v j = 0) :
    Nat.card (trivialColVecOrbit hs v) = Fintype.card F ^ k.val := by
  classical
  rw [trivialColVecOrbit_eq_of_max_ne_zero hs hk hvk hmax]
  let e : {w : Fin s → F | w k = v k ∧ ∀ j : Fin s, k < j → w j = 0} ≃ (Fin k.val → F) :=
    { toFun w i := w.1 ⟨i.val, lt_trans i.isLt k.isLt⟩
      invFun f :=
        ⟨fun j ↦ if h : j.val < k.val then f ⟨j.val, h⟩ else if j = k then v k else 0, by
          refine ⟨?_, ?_⟩
          · simp
          · intro j hkj
            have hnot : ¬ j.val < k.val := Nat.not_lt_of_ge (le_of_lt hkj)
            simp [hnot, hkj.ne']⟩
      left_inv w := by
        apply Subtype.ext
        funext j
        rcases lt_trichotomy j.val k.val with hjk | hjk | hkj
        · simp [hjk]
        · have hj : j = k := Fin.ext hjk
          rw [hj]
          simp [w.2.1]
        · have hnot : ¬ j.val < k.val := Nat.not_lt_of_ge hkj.le
          have hjne : j ≠ k := fun h ↦ (congrArg Fin.val h ▸ hkj).false
          simp [hnot, hjne, (w.2.2 j hkj)]
      right_inv f := by
        funext i
        simp [i.isLt] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Over a finite field `F`, if `v : Fin s → F` has largest nonzero entry at `k` (`2 ≤ k.val`),
then `[P_{s, 2} : Stab(v)] = |F| ^ k.val`. -/
theorem index_trivialColVecStabilizer_of_max_ne_zero {v : Fin s → F} {k : Fin s}
    (hk : 2 ≤ k.val) (hvk : v k ≠ 0) (hmax : ∀ j : Fin s, k < j → v j = 0) :
    (trivialColVecStabilizer hs v).index = Fintype.card F ^ k.val := by
  rw [← card_trivialColVecOrbit_eq_index hs v]
  exact card_trivialColVecOrbit_of_max_ne_zero hs hk hvk hmax

/-- If `v i ≠ 0` for some `i ≥ 2`, then the stabilizer index `[P_{s, 2} : Stab(v)]` is at least
`|F| ^ 2` and does not divide `|F|`. -/
theorem sq_card_le_index_trivialColVecStabilizer_of_exists {v : Fin s → F}
    (hv : ∃ i : Fin s, 2 ≤ i.val ∧ v i ≠ 0) :
    Fintype.card F ^ 2 ≤ (trivialColVecStabilizer hs v).index ∧
      ¬ (trivialColVecStabilizer hs v).index ∣ Fintype.card F := by
  obtain ⟨k, hk2, hvk, hmax⟩ := exists_max_ne_zero_of_exists_two_le hv
  rw [index_trivialColVecStabilizer_of_max_ne_zero hs hk2 hvk hmax]
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hsq : Fintype.card F ^ 2 ≤ Fintype.card F ^ k.val :=
    Nat.pow_le_pow_right (by omega) hk2
  have hlt : Fintype.card F < Fintype.card F ^ k.val := by
    have h1k : 1 < k.val := by omega
    simpa only [pow_one] using Nat.pow_lt_pow_right h1 h1k
  exact ⟨hsq, Nat.not_dvd_of_pos_of_lt (by omega) hlt⟩

end FiniteFieldOrbits

end TrivialColVecActionField

private def invariantVecEquivProd {s : ℕ} (hs : 3 ≤ s) (F : Type*) [Zero F] :
    {v : Fin s → F // ∀ i : Fin s, 2 ≤ i.val → v i = 0} ≃ (F × F) where
  toFun v := (v.1 ⟨0, by omega⟩, v.1 ⟨1, by omega⟩)
  invFun p :=
    ⟨fun i ↦ if i.val = 0 then p.1 else if i.val = 1 then p.2 else 0, fun i hi ↦ by
      have h0 : i.val ≠ 0 := by omega
      have h1 : i.val ≠ 1 := by omega
      simp [h0, h1]⟩
  left_inv v := Subtype.ext <| funext fun i ↦ by
    by_cases h0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; simp
    · by_cases h1 : i.val = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; simp
      · simp [h0, h1, v.2 i (by omega)]
  right_inv _ := by simp

/-! ### 4. Dual Action on $\mathrm{Irr}(M)$ and Orbit Classification -/

section QOneThreeDualAction

variable {s : ℕ} (hs : 3 ≤ s) {F : Type*} [Field F] [Fintype F]

/-- Linear character `qOneThreeTraceChar hs hω v : M →* ℂˣ` on `qOneThreeAbelianSubgroup s hs F`
corresponding to the column vector `v : Fin s → F` via Marjoram's `traceChar`. -/
noncomputable def qOneThreeTraceChar {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (v : Fin s → F) : qOneThreeAbelianSubgroup s hs F →* ℂˣ :=
  (traceChar (t := 1) (s := s) hω (colMatrix v)).comp
    (qOneThreeAbelianSubgroupEquivBlock s hs F).toMonoidHom

/-- Defining formula for `qOneThreeTraceChar`. -/
theorem qOneThreeTraceChar_def {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F)) (v : Fin s → F) :
    qOneThreeTraceChar hs hω v =
      (traceChar (t := 1) (s := s) hω (colMatrix v)).comp
        (qOneThreeAbelianSubgroupEquivBlock s hs F).toMonoidHom := by
  rfl

/-- Evaluation of `qOneThreeTraceChar` on `n : qOneThreeAbelianSubgroup s hs F`. -/
@[grind =]
theorem qOneThreeTraceChar_apply {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (v : Fin s → F) (n : qOneThreeAbelianSubgroup s hs F) :
    qOneThreeTraceChar hs hω v n =
      traceChar (t := 1) (s := s) hω (colMatrix v)
        (qOneThreeAbelianSubgroupEquivBlock s hs F n) := by
  rfl

/-- `qOneThreeTraceChar hs hω` turns vector addition into character multiplication. -/
theorem qOneThreeTraceChar_add {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (u v : Fin s → F) :
    qOneThreeTraceChar hs hω (u + v) =
      qOneThreeTraceChar hs hω u * qOneThreeTraceChar hs hω v := by
  apply MonoidHom.ext
  intro n
  rw [qOneThreeTraceChar_apply, MonoidHom.mul_apply, qOneThreeTraceChar_apply,
    qOneThreeTraceChar_apply, colMatrix_add, traceChar_add, MonoidHom.mul_apply]

/-- The zero vector maps to the trivial character under `qOneThreeTraceChar`. -/
@[simp, grind =]
theorem qOneThreeTraceChar_zero {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F)) :
    qOneThreeTraceChar hs hω (0 : Fin s → F) = 1 := by
  apply MonoidHom.ext
  intro n
  rw [qOneThreeTraceChar_apply, colMatrix_zero, traceChar_zero]
  rfl

/-- Group isomorphism `Multiplicative (Fin s → F) ≃* (qOneThreeAbelianSubgroup s hs F →* ℂˣ)`
parametrizing all linear characters of `M = qOneThreeAbelianSubgroup s hs F` by column vectors. -/
noncomputable def qOneThreeTraceCharEquiv {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F)) :
    Multiplicative (Fin s → F) ≃* (qOneThreeAbelianSubgroup s hs F →* ℂˣ) :=
  let eCol : Multiplicative (Fin s → F) ≃* Multiplicative (Matrix (Fin s) (Fin 1) F) :=
    { toFun v := Multiplicative.ofAdd (colMatrix (Multiplicative.toAdd v))
      invFun D := Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd D i 0)
      left_inv _ := Multiplicative.toAdd.injective (by ext i; rfl)
      right_inv _ := Multiplicative.toAdd.injective (by
        ext i j; rw [Fin.eq_zero j]; rfl)
      map_mul' _ _ := Multiplicative.toAdd.injective (by simp [colMatrix_add]) }
  let eBlock : (blockAbelianSubgroup 1 s F →* ℂˣ) ≃*
      (qOneThreeAbelianSubgroup s hs F →* ℂˣ) :=
    { toFun φ := φ.comp (qOneThreeAbelianSubgroupEquivBlock s hs F).toMonoidHom
      invFun ψ := ψ.comp (qOneThreeAbelianSubgroupEquivBlock s hs F).symm.toMonoidHom
      left_inv φ := MonoidHom.ext fun x ↦ by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      right_inv ψ := MonoidHom.ext fun x ↦ by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      map_mul' _ _ := rfl }
  eCol.trans ((traceCharEquiv (t := 1) (s := s) hω).trans eBlock)

/-- Evaluating `qOneThreeTraceCharEquiv hs hω` on `Multiplicative.ofAdd v` gives
`qOneThreeTraceChar hs hω v`. -/
@[grind =]
theorem qOneThreeTraceCharEquiv_apply {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (v : Fin s → F) :
    qOneThreeTraceCharEquiv hs hω (Multiplicative.ofAdd v) = qOneThreeTraceChar hs hω v := by
  apply MonoidHom.ext
  intro n
  change ((traceCharEquiv (t := 1) (s := s) hω) (Multiplicative.ofAdd (colMatrix v)))
      (qOneThreeAbelianSubgroupEquivBlock s hs F n) =
    traceChar (t := 1) (s := s) hω (colMatrix v)
      (qOneThreeAbelianSubgroupEquivBlock s hs F n)
  rw [traceCharEquiv_apply]

/-- `qOneThreeTraceChar hs hω` is injective on `Fin s → F`. -/
theorem qOneThreeTraceChar_injective {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F)) :
    Function.Injective (qOneThreeTraceChar hs hω) := by
  intro u v huv
  rw [← qOneThreeTraceCharEquiv_apply hs hω u, ← qOneThreeTraceCharEquiv_apply hs hω v] at huv
  exact Multiplicative.ofAdd.injective ((qOneThreeTraceCharEquiv hs hω).injective huv)

private lemma eq_qOneThreeTraceChar_symm {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (χ : qOneThreeAbelianSubgroup s hs F →* ℂˣ) :
    qOneThreeTraceChar hs hω
      (Multiplicative.toAdd ((qOneThreeTraceCharEquiv hs hω).symm χ)) = χ := by
  have h := (qOneThreeTraceCharEquiv hs hω).apply_symm_apply χ
  have hof : Multiplicative.ofAdd (Multiplicative.toAdd ((qOneThreeTraceCharEquiv hs hω).symm χ)) =
      (qOneThreeTraceCharEquiv hs hω).symm χ := ofAdd_toAdd _
  rw [← qOneThreeTraceCharEquiv_apply hs hω, hof, h]

/-- **Dual conjugation action (direct form)**: under `qOneThreeTraceChar hs hω`, conjugating by
`diag(1, X) ∈ H` acts on `v : Fin s → F` as left multiplication by `X⁻¹`. -/
theorem qOneThreeTraceChar_conjNormal {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (X : trivialColSubgroup s ⟨1, by omega⟩ F) (v : Fin s → F)
    (n : qOneThreeAbelianSubgroup s hs F) :
    qOneThreeTraceChar hs hω v
        (MulAut.conjNormal (qOneThreeComplementEquiv s hs F X :
          qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) n) =
      qOneThreeTraceChar hs hω
        ((((X.1⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
          Matrix (Fin s) (Fin s) F) *ᵥ v) n := by
  have hinv_eq :
      (qOneThreeComplementEquiv s hs F X :
          qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) =
        ((qOneThreeComplementEquiv s hs F X⁻¹ :
          qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)⁻¹) := by
    rw [map_inv, Subgroup.coe_inv, inv_inv]
  rw [hinv_eq, qOneThreeTraceChar_apply, qOneThreeAbelianSubgroupEquivBlock_conjNormal_inv,
    traceChar_conjNormal_inv, unitriangularAct_def, inv_inv]
  simp only [inv_one, OneMemClass.coe_one, Units.val_one, Matrix.mul_one, mul_colMatrix]
  rfl

/-- **Dual conjugation action (inverse form)**: conjugating by `diag(1, X)⁻¹` acts on
`v : Fin s → F` as left multiplication by `X`. -/
theorem qOneThreeTraceChar_conjNormal_inv {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (X : trivialColSubgroup s ⟨1, by omega⟩ F) (v : Fin s → F)
    (n : qOneThreeAbelianSubgroup s hs F) :
    qOneThreeTraceChar hs hω v
        (MulAut.conjNormal ((qOneThreeComplementEquiv s hs F X :
          qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)⁻¹) n) =
      qOneThreeTraceChar hs hω
        (((X.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v) n := by
  have h := qOneThreeTraceChar_conjNormal hs hω X⁻¹ v n
  have hinv :
      (qOneThreeComplementEquiv s hs F X⁻¹ :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F) =
      ((qOneThreeComplementEquiv s hs F X :
        qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)⁻¹) := by
    rw [map_inv, Subgroup.coe_inv]
  rw [hinv] at h
  simpa using h

/-- An element `qOneThreeComplementEquiv s hs F X` stabilizes `qOneThreeTraceChar hs hω v` in `H`
if and only if `X ∈ trivialColVecStabilizer (by omega : 2 ≤ s) v`. -/
theorem qOneThreeComplementEquiv_mem_linearCharStabilizer_iff
    {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F)) (v : Fin s → F)
    (X : trivialColSubgroup s ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_of_succ_le hs)⟩ F) :
    qOneThreeComplementEquiv s hs F X ∈
        linearCharStabilizer (qOneThreeComplementSubgroup s hs F)
          (qOneThreeTraceChar hs hω v) ↔
      X ∈ trivialColVecStabilizer (Nat.le_of_succ_le hs) v := by
  rw [mem_linearCharStabilizer_iff, mem_trivialColVecStabilizer_iff]
  constructor
  · intro h
    have hchar : qOneThreeTraceChar hs hω
        (((X.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ v) =
        qOneThreeTraceChar hs hω v := by
      apply MonoidHom.ext
      intro n
      rw [← qOneThreeTraceChar_conjNormal_inv hs hω X v n]
      exact h n
    exact qOneThreeTraceChar_injective hs hω hchar
  · intro h n
    rw [qOneThreeTraceChar_conjNormal_inv hs hω X v n, h]

/-- Group isomorphism identifying the stabilizer in `H` of `qOneThreeTraceChar hs hω v` with
`trivialColVecStabilizer (by omega : 2 ≤ s) v`. -/
noncomputable def linearCharStabilizerQOneThreeTraceCharEquiv
    {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F)) (v : Fin s → F) :
    linearCharStabilizer (qOneThreeComplementSubgroup s hs F)
        (qOneThreeTraceChar hs hω v) ≃*
      trivialColVecStabilizer (by omega : 2 ≤ s) v := by
  let e := (qOneThreeComplementEquiv s hs F).symm
  have hmap :
      (linearCharStabilizer (qOneThreeComplementSubgroup s hs F)
        (qOneThreeTraceChar hs hω v)).map e.toMonoidHom =
        trivialColVecStabilizer (by omega : 2 ≤ s) v := by
    ext X
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨h, hh, rfl⟩
      have heq : qOneThreeComplementEquiv s hs F (e h) = h :=
        (qOneThreeComplementEquiv s hs F).apply_symm_apply h
      rwa [← qOneThreeComplementEquiv_mem_linearCharStabilizer_iff hs hω v (e h), heq]
    · intro hX
      exact ⟨qOneThreeComplementEquiv s hs F X,
        (qOneThreeComplementEquiv_mem_linearCharStabilizer_iff hs hω v X).mpr hX,
        (qOneThreeComplementEquiv s hs F).symm_apply_apply X⟩
  exact (e.subgroupMap _).trans (MulEquiv.subgroupCongr hmap)

/-- The stabilizer index of `qOneThreeTraceChar hs hω v` in `H` equals
`(trivialColVecStabilizer (by omega : 2 ≤ s) v).index`. -/
theorem index_linearCharStabilizer_qOneThreeTraceChar
    {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F)) (v : Fin s → F) :
    (linearCharStabilizer (qOneThreeComplementSubgroup s hs F)
      (qOneThreeTraceChar hs hω v)).index =
      (trivialColVecStabilizer (by omega : 2 ≤ s) v).index := by
  let e := qOneThreeComplementEquiv s hs F
  have hcomap :
      (linearCharStabilizer (qOneThreeComplementSubgroup s hs F)
        (qOneThreeTraceChar hs hω v)).comap e.toMonoidHom =
        trivialColVecStabilizer (by omega : 2 ≤ s) v := by
    ext X
    exact qOneThreeComplementEquiv_mem_linearCharStabilizer_iff hs hω v X
  rw [← hcomap, Subgroup.index_comap_of_surjective _ e.surjective]

/-- A linear character `qOneThreeTraceChar hs hω v` is `H`-invariant if and only if `v i = 0` for
all `i ≥ 2`. -/
theorem linearCharStabilizer_qOneThreeTraceChar_eq_top_iff
    {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F)) (v : Fin s → F) :
    linearCharStabilizer (qOneThreeComplementSubgroup s hs F)
        (qOneThreeTraceChar hs hω v) = ⊤ ↔
      ∀ i : Fin s, 2 ≤ i.val → v i = 0 := by
  rw [← trivialColVecStabilizer_eq_top_iff (by omega : 2 ≤ s) v]
  constructor
  · intro htop
    rw [eq_top_iff]
    intro X _
    rw [← qOneThreeComplementEquiv_mem_linearCharStabilizer_iff hs hω v X, htop]
    exact Subgroup.mem_top _
  · intro htop
    rw [eq_top_iff]
    intro h _
    obtain ⟨X, rfl⟩ := (qOneThreeComplementEquiv s hs F).surjective h
    rw [qOneThreeComplementEquiv_mem_linearCharStabilizer_iff, htop]
    exact Subgroup.mem_top _

/-- There are exactly `|F| ^ 2` `H`-invariant linear characters in `Hom(M, ℂˣ)`. -/
theorem card_invariant_qOneThreeAbelianSubgroup_char :
    Nat.card {μ : qOneThreeAbelianSubgroup s hs F →* ℂˣ //
      linearCharStabilizer (qOneThreeComplementSubgroup s hs F) μ = ⊤} =
      Fintype.card F ^ 2 := by
  have hp : ringChar F ≠ 0 := (CharP.char_is_prime F (ringChar F)).ne_zero
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (ringChar F : ℂ))
  have hω : IsPrimitiveRoot ω (ringChar F) := Complex.isPrimitiveRoot_exp (ringChar F) hp
  let e1 : {μ : qOneThreeAbelianSubgroup s hs F →* ℂˣ //
        linearCharStabilizer (qOneThreeComplementSubgroup s hs F) μ = ⊤} ≃
      {v : Fin s → F // ∀ i : Fin s, 2 ≤ i.val → v i = 0} :=
    { toFun μ :=
        ⟨Multiplicative.toAdd ((qOneThreeTraceCharEquiv hs hω).symm μ.1), by
          rw [← linearCharStabilizer_qOneThreeTraceChar_eq_top_iff hs hω,
            eq_qOneThreeTraceChar_symm]
          exact μ.2⟩
      invFun v :=
        ⟨qOneThreeTraceChar hs hω v.1,
          (linearCharStabilizer_qOneThreeTraceChar_eq_top_iff hs hω v.1).mpr v.2⟩
      left_inv μ := Subtype.ext (eq_qOneThreeTraceChar_symm hs hω μ.1)
      right_inv v := by
        apply Subtype.ext
        change Multiplicative.toAdd
            ((qOneThreeTraceCharEquiv hs hω).symm (qOneThreeTraceChar hs hω v.1)) = v.1
        rw [← qOneThreeTraceCharEquiv_apply hs hω,
          (qOneThreeTraceCharEquiv hs hω).symm_apply_apply]
        rfl }
  rw [Nat.card_congr (e1.trans (invariantVecEquivProd hs F)), Nat.card_eq_fintype_card,
    Fintype.card_prod, sq]

/-- **Orbit dichotomy for `Irr(M)`**: every linear character `μ : M →* ℂˣ` is either
`H`-invariant (stabilizer equal to `⊤`, index `1`) or has stabilizer index at least `|F| ^ 2`
(which does not divide `|F|`). -/
theorem eq_top_or_sq_card_le_index_linearCharStabilizer
    (μ : qOneThreeAbelianSubgroup s hs F →* ℂˣ) :
    linearCharStabilizer (qOneThreeComplementSubgroup s hs F) μ = ⊤ ∨
      (Fintype.card F ^ 2 ≤
          (linearCharStabilizer (qOneThreeComplementSubgroup s hs F) μ).index ∧
        ¬ (linearCharStabilizer (qOneThreeComplementSubgroup s hs F) μ).index ∣
          Fintype.card F) := by
  have hp : ringChar F ≠ 0 := (CharP.char_is_prime F (ringChar F)).ne_zero
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (ringChar F : ℂ))
  have hω : IsPrimitiveRoot ω (ringChar F) := Complex.isPrimitiveRoot_exp (ringChar F) hp
  let v : Fin s → F := Multiplicative.toAdd ((qOneThreeTraceCharEquiv hs hω).symm μ)
  rw [← eq_qOneThreeTraceChar_symm hs hω μ]
  change linearCharStabilizer (qOneThreeComplementSubgroup s hs F)
      (qOneThreeTraceChar hs hω v) = ⊤ ∨ _
  by_cases hv : ∀ i : Fin s, 2 ≤ i.val → v i = 0
  · left
    exact (linearCharStabilizer_qOneThreeTraceChar_eq_top_iff hs hω v).mpr hv
  · right
    push Not at hv
    rw [index_linearCharStabilizer_qOneThreeTraceChar hs hω v]
    exact sq_card_le_index_trivialColVecStabilizer_of_exists (by omega : 2 ≤ s) hv

/-- No linear character `μ : M →* ℂˣ` has stabilizer of index `q = |F|` in `H`. -/
theorem index_linearCharStabilizer_ne_card (μ : qOneThreeAbelianSubgroup s hs F →* ℂˣ) :
    (linearCharStabilizer (qOneThreeComplementSubgroup s hs F) μ).index ≠
      Fintype.card F := by
  rcases eq_top_or_sq_card_le_index_linearCharStabilizer hs μ with htop | ⟨_, hndvd⟩
  · rw [htop, Subgroup.index_top]
    exact Fintype.one_lt_card.ne
  · intro heq
    apply hndvd
    rw [heq]

end QOneThreeDualAction

/-! ### 5. Computing $N_q(Q_{n, 1, 3})$ and Vanishing at $n = 4$ -/

section QOneThreeCount

private lemma mem_trivialColVecOrbit_of_qOneThreeTraceChar_eq {s : ℕ} (hs : 3 ≤ s)
    {F : Type*} [Field F] [Fintype F] {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    {v u : Fin s → F} (h : qOneThreeComplementSubgroup s hs F)
    (hh : ∀ n : qOneThreeAbelianSubgroup s hs F,
      qOneThreeTraceChar hs hω v n = qOneThreeTraceChar hs hω u
        (MulAut.conjNormal (h :
          qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)⁻¹ n)) :
    u ∈ trivialColVecOrbit (by omega : 2 ≤ s) v := by
  obtain ⟨X, rfl⟩ := (qOneThreeComplementEquiv s hs F).surjective h
  have hchar : qOneThreeTraceChar hs hω v =
      qOneThreeTraceChar hs hω
        (((X.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ u) := by
    apply MonoidHom.ext
    intro n
    rw [hh n, qOneThreeTraceChar_conjNormal_inv hs hω X u n]
  have hvu : ((X.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *ᵥ u = v :=
    (qOneThreeTraceChar_injective hs hω hchar).symm
  exact (mem_trivialColVecOrbit_iff (by omega : 2 ≤ s)).mpr
    ⟨X, (mulVec_inv_eq_iff X.1 u v).mpr hvu⟩

/-- For `s ≥ 3` and any finite field `F` of cardinality `q`,
`N_q(Q_{1 + s, 1, 3}) = q ^ 2 * N_q(P_{s, 2})`. -/
theorem numIrredChar_qSubgroup_one_add {s : ℕ} (hs : 3 ≤ s) {F : Type*} [Field F] [Fintype F] :
    numIrredCharOfDegree
        (qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F)
        (Fintype.card F) =
      Fintype.card F ^ 2 *
        numIrredCharOfDegree (trivialColSubgroup s ⟨1, by omega⟩ F) (Fintype.card F) := by
  classical
  let Q := qSubgroup (1 + s) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F
  let M := qOneThreeAbelianSubgroup s hs F
  let H := qOneThreeComplementSubgroup s hs F
  have hp : ringChar F ≠ 0 := (CharP.char_is_prime F (ringChar F)).ne_zero
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (ringChar F : ℂ))
  have hω : IsPrimitiveRoot ω (ringChar F) := Complex.isPrimitiveRoot_exp (ringChar F) hp
  let ΩVec : Finset (Fin s → F) :=
    Finset.univ.filter fun v : Fin s → F ↦
      (∀ i : Fin s, 2 ≤ i.val → v i = 0) ∨
      (∃ k : Fin s, 2 ≤ k.val ∧ v k ≠ 0 ∧ ∀ i : Fin s, i ≠ k → v i = 0)
  let Ω : Finset (M →* ℂˣ) := ΩVec.image (qOneThreeTraceChar hs hω)
  have hΩ : ∀ χ : M →* ℂˣ, ∃! μ ∈ Ω, ∃ h : H, ∀ n : M,
      χ n = μ (MulAut.conjNormal (h : Q)⁻¹ n) := by
    intro χ
    let v : Fin s → F := Multiplicative.toAdd ((qOneThreeTraceCharEquiv hs hω).symm χ)
    have hχ : χ = qOneThreeTraceChar hs hω v := (eq_qOneThreeTraceChar_symm hs hω χ).symm
    by_cases hv : ∀ i : Fin s, 2 ≤ i.val → v i = 0
    · have hvΩ : v ∈ ΩVec := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl hv⟩
      refine ⟨qOneThreeTraceChar hs hω v,
        ⟨Finset.mem_image_of_mem _ hvΩ, 1, fun n ↦ by
          rw [hχ, OneMemClass.coe_one, inv_one, map_one, MulAut.one_apply]⟩, ?_⟩
      rintro μ ⟨hμΩ, h, hh⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hμΩ
      have hu_orb : u ∈ trivialColVecOrbit (by omega : 2 ≤ s) v :=
        mem_trivialColVecOrbit_of_qOneThreeTraceChar_eq hs hω h fun n ↦ by
          rw [← hχ]; exact hh n
      rw [trivialColVecOrbit_eq_singleton_of_forall_two_le (by omega : 2 ≤ s) hv,
        Set.mem_singleton_iff] at hu_orb
      rw [hu_orb]
    · push Not at hv
      obtain ⟨k, hk2, hvk, hmax⟩ := exists_max_ne_zero_of_exists_two_le hv
      let u : Fin s → F := fun i ↦ if i = k then v k else 0
      have huΩ : u ∈ ΩVec :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u,
          Or.inr ⟨k, hk2, by simp [u, hvk], fun i hik ↦ by simp [u, hik]⟩⟩
      have hu_orb : u ∈ trivialColVecOrbit (by omega : 2 ≤ s) v := by
        rw [trivialColVecOrbit_eq_of_max_ne_zero (by omega : 2 ≤ s) hk2 hvk hmax]
        exact ⟨by simp [u], fun j hkj ↦ by simp [u, hkj.ne']⟩
      obtain ⟨X, hXu⟩ := (mem_trivialColVecOrbit_iff (by omega : 2 ≤ s)).mp hu_orb
      refine ⟨qOneThreeTraceChar hs hω u,
        ⟨Finset.mem_image_of_mem _ huΩ, qOneThreeComplementEquiv s hs F X, fun n ↦ ?_⟩, ?_⟩
      · rw [qOneThreeTraceChar_conjNormal_inv hs hω X u n, hχ, (mulVec_inv_eq_iff X.1 u v).mp hXu]
      · rintro μ' ⟨hμ'Ω, h', hh'⟩
        obtain ⟨u', hu'Ω, rfl⟩ := Finset.mem_image.mp hμ'Ω
        have hu'_orb : u' ∈ trivialColVecOrbit (by omega : 2 ≤ s) v :=
          mem_trivialColVecOrbit_of_qOneThreeTraceChar_eq hs hω h' fun n ↦ by
            rw [← hχ]; exact hh' n
        rw [trivialColVecOrbit_eq_of_max_ne_zero (by omega : 2 ≤ s) hk2 hvk hmax] at hu'_orb
        rcases (Finset.mem_filter.mp hu'Ω).2 with hu'_inv | ⟨k', _, _, hu'_zero⟩
        · exact absurd (hu'_inv k hk2) (hu'_orb.1.symm ▸ hvk)
        · have hkk' : k = k' := by
            by_contra hne
            exact hvk (hu'_orb.1.symm.trans (hu'_zero k hne))
          subst hkk'
          have hu'_eq : u' = u := by
            funext i
            by_cases hik : i = k
            · rw [hik]; exact hu'_orb.1.trans (by simp [u])
            · rw [hu'_zero i hik]; simp [u, hik]
          rw [hu'_eq]
  have hcg := numIrredCharOfDegree_eq_sum_of_abelian_normal_complement
    (G := Q) (N := M) (H := H)
    (qOneThreeAbelianSubgroup_inf_complement s hs F)
    (qOneThreeAbelianSubgroup_sup_complement s hs F) Ω hΩ (Fintype.card F)
  rw [hcg, Finset.sum_image (fun _ _ _ _ h ↦ qOneThreeTraceChar_injective hs hω h)]
  have hterm : ∀ u ∈ ΩVec,
      (if (linearCharStabilizer H (qOneThreeTraceChar hs hω u)).index ∣ Fintype.card F then
        numIrredCharOfDegree
          (linearCharStabilizer H (qOneThreeTraceChar hs hω u))
          (Fintype.card F /
            (linearCharStabilizer H (qOneThreeTraceChar hs hω u)).index)
      else 0) =
      if (∀ i : Fin s, 2 ≤ i.val → u i = 0) then
        numIrredCharOfDegree (trivialColSubgroup s ⟨1, by omega⟩ F) (Fintype.card F)
      else 0 := by
    intro u _
    by_cases hu : ∀ i : Fin s, 2 ≤ i.val → u i = 0
    · have htop : linearCharStabilizer H (qOneThreeTraceChar hs hω u) = ⊤ :=
        (linearCharStabilizer_qOneThreeTraceChar_eq_top_iff hs hω u).mpr hu
      have hidx : (linearCharStabilizer H (qOneThreeTraceChar hs hω u)).index = 1 := by
        rw [htop, Subgroup.index_top]
      rw [hidx, ite_eq_left (one_dvd _), Nat.div_one, ite_eq_left hu]
      have eStab : linearCharStabilizer H (qOneThreeTraceChar hs hω u) ≃*
          trivialColSubgroup s ⟨1, by omega⟩ F :=
        ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).trans
          (qOneThreeComplementEquiv s hs F).symm
      exact numIrredCharOfDegree_congr eStab (Fintype.card F)
    · have hu_ex : ∃ i : Fin s, 2 ≤ i.val ∧ u i ≠ 0 := by
        push Not at hu
        exact hu
      have hndvd :
          ¬ (linearCharStabilizer H (qOneThreeTraceChar hs hω u)).index ∣
            Fintype.card F := by
        rw [index_linearCharStabilizer_qOneThreeTraceChar hs hω u]
        exact (sq_card_le_index_trivialColVecStabilizer_of_exists (by omega : 2 ≤ s) hu_ex).2
      rw [ite_eq_right hndvd, ite_eq_right hu]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  let InvFinset : Finset (Fin s → F) := Finset.univ.filter fun u ↦ ∀ i : Fin s, 2 ≤ i.val → u i = 0
  have hfilt : ΩVec.filter (fun u ↦ ∀ i : Fin s, 2 ≤ i.val → u i = 0) = InvFinset := by
    ext u
    simp only [ΩVec, InvFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Or.inl h, h⟩⟩
  rw [hfilt, Finset.sum_const, smul_eq_mul]
  congr 1
  let eInv : {u : Fin s → F // u ∈ InvFinset} ≃
      {u : Fin s → F // ∀ i : Fin s, 2 ≤ i.val → u i = 0} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [InvFinset]
  rw [← Fintype.card_coe InvFinset, ← Nat.card_eq_fintype_card (α := ↥InvFinset),
    Nat.card_congr (eInv.trans (invariantVecEquivProd hs F)), Nat.card_eq_fintype_card,
    Fintype.card_prod, sq]

/-- Order-preserving reindexing isomorphism identifying `Q_{n, 1, 3}` with `Q_{1 + (n - 1), 1, 3}`
for every `4 ≤ n`. -/
def qSubgroupZeroTwoEquivOneAdd {n : ℕ} (hn : 4 ≤ n) (F : Type*) [Ring F] :
    qSubgroup n ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) F ≃*
      qSubgroup (1 + (n - 1)) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F := by
  let iso : Fin n ≃o Fin (1 + (n - 1)) :=
    Fin.castOrderIso (Nat.add_sub_of_le (by omega : 1 ≤ n)).symm
  let e : upperUnitriangularGroup (Fin n) F ≃* upperUnitriangularGroup (Fin (1 + (n - 1))) F :=
    iso.reindexUpperUnitriangularGroup F
  have hmap :
      (qSubgroup n ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) F).map e.toMonoidHom =
        qSubgroup (1 + (n - 1)) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def]) F := by
    ext B
    rw [Subgroup.mem_map_equiv, mem_qSubgroup_zero_two_iff hn,
      mem_qSubgroup_zero_two_iff (by omega : 4 ≤ 1 + (n - 1))]
    have hsymm : ((e.symm B : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
        ((B : GL (Fin (1 + (n - 1))) F) :
          Matrix (Fin (1 + (n - 1))) (Fin (1 + (n - 1))) F).submatrix iso iso := by
      have he : e.symm = iso.symm.reindexUpperUnitriangularGroup F :=
        (iso.reindexUpperUnitriangularGroup_symm F).symm
      rw [he, OrderIso.coe_reindexUpperUnitriangularGroup]
      rfl
    rw [hsymm, Matrix.submatrix_apply]
    have h1 : iso ⟨1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext rfl
    have h2 : iso ⟨2, by omega⟩ = ⟨2, by omega⟩ := Fin.ext rfl
    rw [h1, h2]
  exact (e.subgroupMap _).trans (MulEquiv.subgroupCongr hmap)

/-- **Main theorem of Section 6**: for any finite field `F` of cardinality `q` and every `n ≥ 4`,
$$
N_q(Q_{n, 1, 3}) = q^2 \cdot N_q(P_{n - 1, 2}).
$$ -/
theorem numIrredChar_qSubgroup_zero_two {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 4 ≤ n) :
    numIrredCharOfDegree
        (qSubgroup n ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) F) (Fintype.card F) =
      Fintype.card F ^ 2 *
        numIrredCharOfDegree (trivialColSubgroup (n - 1) ⟨1, by omega⟩ F)
          (Fintype.card F) := by
  rw [numIrredCharOfDegree_congr (qSubgroupZeroTwoEquivOneAdd hn F)]
  exact numIrredChar_qSubgroup_one_add (by omega : 3 ≤ n - 1)

/-- For any finite field `F` of cardinality `q`, the abelian group `P_{3, 2}` has no irreducible
characters of degree `q`: `N_q(P_{3, 2}) = 0`. -/
theorem numIrredChar_trivialColSubgroup_three_one {F : Type*} [Field F] [Fintype F] :
    numIrredCharOfDegree (trivialColSubgroup 3 ⟨1, by decide⟩ F) (Fintype.card F) = 0 := by
  have _ := isMulCommutative_trivialColSubgroup_three_one F
  exact numIrredCharOfDegree_eq_zero_of_isMulCommutative_of_ne_one
    (Fintype.one_lt_card.ne')

/-- For any finite field `F` of cardinality `q`, the group `Q_{4, 1, 3}` has no irreducible
characters of degree `q`: `N_q(Q_{4, 1, 3}) = 0`. -/
theorem numIrredChar_qSubgroup_four_zero_two {F : Type*} [Field F] [Fintype F] :
    numIrredCharOfDegree
        (qSubgroup 4 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) F) (Fintype.card F) = 0 := by
  rw [numIrredChar_qSubgroup_zero_two (by decide : 4 ≤ 4),
    numIrredChar_trivialColSubgroup_three_one, mul_zero]

end QOneThreeCount

end Papers.arxiv_2201_07071
