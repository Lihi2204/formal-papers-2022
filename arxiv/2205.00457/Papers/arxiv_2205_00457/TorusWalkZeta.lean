module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, Takashi Komatsu, Norio Konno,
   Iwao Sato, "Metzler/Zeta Correspondence", arXiv:2205.00457, https://arxiv.org/abs/2205.00457,
   DOI: https://doi.org/10.1016/j.disc.2023.113418. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2205_00457.DiscreteWalkZetaLimit
public import Papers.arxiv_2205_00457.MetzlerDeterminant
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Walk-Type Zeta Function of the SIS Metzler Matrix on the Finite Torus

This module formalizes Section 7 of Ide, Komatsu, Konno, and Sato, *Metzler/Zeta Correspondence*
(`arXiv:2205.00457`), developing the walk-type zeta function
$\overline{\zeta}(\mathcal{A}, T^d_N, u)$ for the symmetric digraph of the $d$-dimensional finite
torus $T^d_N = (\mathbb{Z}/N\mathbb{Z})^d$ with homogeneous infection rate $\beta > 0$ and
recovery rate $\delta > 0$, under standard Lean axioms.

## Main declarations

- `torusAdj`, `torusGraph`: the $d$-dimensional finite torus graph $T^d_N$ on `Fin d → ZMod N`,
  with proofs that it is connected for $N \ge 1$ (`connected_torusGraph`), and for $N \ge 3$ has
  $N^d$ vertices (`card_torusVertex`), is $2d$-regular (`isRegularOfDegree_torusGraph`), has
  $d N^d$ undirected edges (`card_edgeFinset_torusGraph`), and has $2d N^d$ symmetric arcs
  (`card_arcSet_torusGraph_toDigraph`), while for $N = 2$ it degenerates to the $d$-regular
  hypercube $Q_d$ (`isRegularOfDegree_torusGraph_two`).
- `torusFourierChar`, `torusAdjEigval`, `torusDftMatrix`,
  `conjTranspose_torusDftMatrix_mul_adjMatrix_mul_torusDftMatrix`, `spectrum_adjMatrix_torusGraph`:
  unitary discrete Fourier diagonalization and exact complex spectrum of $\mathbf{A}(T^d_N)$ with
  eigenvalues $2 \sum_{j=1}^d \cos(2\pi k_j / N)$.
- `metzlerWalkZetaInv`, `metzlerWalkZeta`, `torusPairPoly`, `torusVertexPoly`: the reciprocal
  walk-type zeta function $\overline{\zeta}(\mathcal{A}, T^d_N, u)^{-1}$ and spectral polynomials.
- `theorem6_finite_prod`, `theorem6_finite_log_of_real_re_pos`, `theorem6_limit_tendsto`: sharp
  repaired Theorem 6 (finite-$N$ product, principal-logarithm formula, and $N \to \infty$ limit).
- `erratum7_N2_not_2d_regular`, `erratum7_exponent_2d_minus_1`,
  `erratum7_typo_missing_u_and_delta_plus_1`, `erratum7_branch_cut_and_pole`: Section 7 errata.
- `joint_nonvacuity_torus2_3`: joint intended-domain non-vacuity witness on $T^2_3$.
-/

@[expose] public section
namespace Papers.arxiv_2205_00457
open Finset Matrix MeasureTheory
open scoped BigOperators

/-! ### 1. The $d$-Dimensional Finite Torus Graph $T^d_N$ -/
section TorusGraph
/-- Adjacency relation on `Fin d → ZMod N`: two torus vertices are adjacent when they are distinct
and differ by $\pm \mathbf{e}_j$ in some coordinate $j \in \mathrm{Fin}\, d$. -/
def torusAdj (d N : ℕ) (x y : Fin d → ZMod N) : Prop :=
  ∃ j : Fin d, (y = x + Pi.single j 1 ∨ y = x - Pi.single j 1) ∧ y ≠ x
/-- Definitional unfolding of `torusAdj`. -/
lemma torusAdj_def (d N : ℕ) (x y : Fin d → ZMod N) :
    torusAdj d N x y = ∃ j : Fin d, (y = x + Pi.single j 1 ∨ y = x - Pi.single j 1) ∧ y ≠ x := rfl
/-- Characterization of `torusAdj`. -/
@[simp] theorem torusAdj_iff (d N : ℕ) (x y : Fin d → ZMod N) :
    torusAdj d N x y ↔
      ∃ j : Fin d, (y = x + Pi.single j 1 ∨ y = x - Pi.single j 1) ∧ y ≠ x := Iff.rfl
/-- The $d$-dimensional finite torus graph $T^d_N$ on vertex set `Fin d → ZMod N`. -/
def torusGraph (d N : ℕ) : SimpleGraph (Fin d → ZMod N) where
  Adj := torusAdj d N
  symm := ⟨by
    rintro x y ⟨j, rfl | rfl, hne⟩
    · exact ⟨j, Or.inr (add_sub_cancel_right x (Pi.single j 1)).symm, hne.symm⟩
    · exact ⟨j, Or.inl (sub_add_cancel x (Pi.single j 1)).symm, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne⟩ ↦ hne rfl⟩
/-- Definitional unfolding of `torusGraph`. -/
lemma torusGraph_def (d N : ℕ) : (torusGraph d N).Adj = torusAdj d N := rfl
/-- Adjacency in `torusGraph d N` coincides with `torusAdj d N`. -/
@[simp] theorem torusGraph_adj (d N : ℕ) (x y : Fin d → ZMod N) :
    (torusGraph d N).Adj x y ↔ torusAdj d N x y := Iff.rfl
/-- Decidable adjacency on `torusGraph d N`. -/
instance instDecidableRelTorusGraphAdj (d N : ℕ) : DecidableRel (torusGraph d N).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (∃ j : Fin d, (y = x + Pi.single j 1 ∨ y = x - Pi.single j 1) ∧ y ≠ x))
/-- Decidable adjacency on the bidirected digraph `(torusGraph d N).toDigraph`. -/
instance instDecidableRelTorusGraphToDigraphAdj (d N : ℕ) :
    DecidableRel (torusGraph d N).toDigraph.Adj :=
  fun x y ↦ instDecidableRelTorusGraphAdj d N x y
/-- For $N \ge 1$, the finite torus $T^d_N$ has $N^d$ vertices. -/
theorem card_torusVertex (d N : ℕ) [NeZero N] :
    Fintype.card (Fin d → ZMod N) = N ^ d := by simp [ZMod.card]

/-- For $N \ge 1$, the finite torus graph $T^d_N$ is connected. -/
theorem connected_torusGraph (d N : ℕ) [NeZero N] : (torusGraph d N).Connected := by
  have hr : ∀ (m : ℕ) (x : Fin d → ZMod N),
      (∑ j : Fin d, (x j).val) = m → (torusGraph d N).Reachable 0 x := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have hx0 : x = 0 := by
        ext j
        exact (ZMod.val_eq_zero (x j)).mp (Finset.sum_eq_zero_iff.mp hx j (Finset.mem_univ j))
      rw [hx0]
    | succ m ih =>
      intro x hx
      have hex : ∃ j₀ : Fin d, (x j₀).val ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at hx
      obtain ⟨j₀, hj₀⟩ := hex
      let k := (x j₀).val
      have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hj₀
      have hk_lt : k < N := ZMod.val_lt (x j₀)
      let y : Fin d → ZMod N := Function.update x j₀ ((k - 1 : ℕ) : ZMod N)
      have hyj₀_val : (y j₀).val = k - 1 := by
        dsimp only [y]
        rw [Function.update_self, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hxy : x = y + Pi.single j₀ 1 := by
        ext i
        by_cases hij : i = j₀
        · subst hij
          simp only [y, Pi.add_apply, Function.update_self, Pi.single_eq_same]
          calc (x i) = ((k : ℕ) : ZMod N) := (ZMod.natCast_zmod_val (x i)).symm
            _ = (((k - 1) + 1 : ℕ) : ZMod N) := congrArg Nat.cast (by omega)
            _ = ((k - 1 : ℕ) : ZMod N) + 1 := by push_cast; rfl
        · simp [y, hij]
      have hne : x ≠ y := by
        intro heq
        have hv : (x j₀).val = (y j₀).val := congrArg (fun f ↦ (f j₀).val) heq
        rw [hyj₀_val] at hv
        change k = k - 1 at hv
        omega
      have hadj : (torusGraph d N).Adj y x := ⟨j₀, Or.inl hxy, hne⟩
      have hy_sum : (∑ j : Fin d, (y j).val) = m := by
        have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ (y j).val)
          (Finset.mem_univ j₀)
        have h2 := Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ (x j).val)
          (Finset.mem_univ j₀)
        have herase : ∑ j ∈ Finset.univ.erase j₀, (y j).val =
            ∑ j ∈ Finset.univ.erase j₀, (x j).val :=
          Finset.sum_congr rfl fun j hj ↦ by
            simp [y, Finset.ne_of_mem_erase hj]
        rw [hyj₀_val, herase] at h1
        change k + ∑ j ∈ Finset.univ.erase j₀, (x j).val = _ at h2
        omega
      exact (ih y hy_sum).trans hadj.reachable
  exact ⟨fun u v ↦ (hr _ u rfl).symm.trans (hr _ v rfl)⟩
private lemma zmod_one_ne_zero_of_three_le {N : ℕ} (hN : 3 ≤ N) : (1 : ZMod N) ≠ 0 := by
  have : NeZero N := ⟨by omega⟩; intro h
  have := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h)); omega
private lemma zmod_two_ne_zero_of_three_le {N : ℕ} (hN : 3 ≤ N) : (2 : ZMod N) ≠ 0 := by
  have : NeZero N := ⟨by omega⟩; intro h
  have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h))
  omega

private lemma torus_add_single_ne_self {d N : ℕ} (hN : 3 ≤ N) (x : Fin d → ZMod N) (j : Fin d) :
    x + Pi.single j 1 ≠ x := by
  intro h; have hj := congrFun h j; simp only [Pi.add_apply, Pi.single_eq_same] at hj
  exact zmod_one_ne_zero_of_three_le hN (by linear_combination hj)

private lemma torus_sub_single_ne_self {d N : ℕ} (hN : 3 ≤ N) (x : Fin d → ZMod N) (j : Fin d) :
    x - Pi.single j 1 ≠ x := by
  intro h; have hj := congrFun h j; simp only [Pi.sub_apply, Pi.single_eq_same] at hj
  exact zmod_one_ne_zero_of_three_le hN (sub_eq_self.mp hj)

private lemma torus_add_single_injective {d N : ℕ} (hN : 3 ≤ N) (x : Fin d → ZMod N) :
    Function.Injective (fun j : Fin d ↦ x + Pi.single j 1) := by
  intro j₁ j₂ h; by_contra hne; have hj := congrFun h j₁
  simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, hne, add_zero] at hj
  exact zmod_one_ne_zero_of_three_le hN (by linear_combination hj)

private lemma torus_sub_single_injective {d N : ℕ} (hN : 3 ≤ N) (x : Fin d → ZMod N) :
    Function.Injective (fun j : Fin d ↦ x - Pi.single j 1) := by
  intro j₁ j₂ h; by_contra hne; have hj := congrFun h j₁
  simp only [Pi.sub_apply, Pi.single_apply, ↓reduceIte, hne, sub_zero] at hj
  exact zmod_one_ne_zero_of_three_le hN (sub_eq_self.mp hj)

private lemma torus_add_single_ne_sub_single {d N : ℕ} (hN : 3 ≤ N) (x : Fin d → ZMod N)
    (j₁ j₂ : Fin d) : x + Pi.single j₁ 1 ≠ x - Pi.single j₂ 1 := by
  intro h; by_cases h12 : j₁ = j₂
  · subst h12; have hj := congrFun h j₁
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hj
    exact zmod_two_ne_zero_of_three_le hN
      (by calc (2 : ZMod N) = (x j₁ + 1) - (x j₁ - 1) := by ring
            _ = 0 := sub_eq_zero.mpr hj)
  · have hj := congrFun h j₁
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, ↓reduceIte, h12, sub_zero] at hj
    exact zmod_one_ne_zero_of_three_le hN (by linear_combination hj)

/-- For $N \ge 3$, the neighbor finset of any vertex $x \in V(T^d_N)$ is the disjoint union of
the $d$ forward neighbors $x + \mathbf{e}_j$ and the $d$ backward neighbors $x - \mathbf{e}_j$. -/
theorem neighborFinset_torusGraph (d N : ℕ) [NeZero N] (hN : 3 ≤ N) (x : Fin d → ZMod N) :
    (torusGraph d N).neighborFinset x =
      Finset.univ.image (fun j : Fin d ↦ x + Pi.single j 1) ∪
        Finset.univ.image (fun j : Fin d ↦ x - Pi.single j 1) := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, torusGraph_adj, torusAdj_iff,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hor, _⟩ ↦ hor.imp (fun h ↦ ⟨j, h.symm⟩) (fun h ↦ ⟨j, h.symm⟩),
    fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j, Or.inl hj.symm, hj ▸ torus_add_single_ne_self hN x j⟩)
      (fun ⟨j, hj⟩ ↦ ⟨j, Or.inr hj.symm, hj ▸ torus_sub_single_ne_self hN x j⟩)⟩

private lemma disjoint_torus_single_images {d N : ℕ} (hN : 3 ≤ N) (x : Fin d → ZMod N) :
    Disjoint (Finset.univ.image (fun j : Fin d ↦ x + Pi.single j 1))
      (Finset.univ.image (fun j : Fin d ↦ x - Pi.single j 1)) := by
  rw [Finset.disjoint_left]; rintro _ h1 h2
  obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨j₂, _, h2'⟩ := Finset.mem_image.mp h2
  exact torus_add_single_ne_sub_single hN x j₁ j₂ h2'.symm

/-- For $N \ge 3$, every vertex of $T^d_N$ has degree $2d$. -/
theorem degree_torusGraph (d N : ℕ) [NeZero N] (hN : 3 ≤ N) (x : Fin d → ZMod N) :
    (torusGraph d N).degree x = 2 * d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_torusGraph d N hN x,
    Finset.card_union_of_disjoint (disjoint_torus_single_images hN x),
    Finset.card_image_of_injective _ (torus_add_single_injective hN x),
    Finset.card_image_of_injective _ (torus_sub_single_injective hN x), Finset.card_fin]
  omega

/-- For $N \ge 3$, $T^d_N$ is $2d$-regular. -/
theorem isRegularOfDegree_torusGraph (d N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    (torusGraph d N).IsRegularOfDegree (2 * d) := fun x ↦ degree_torusGraph d N hN x

/-- For $N \ge 3$, $T^d_N$ has $d N^d$ undirected edges. -/
theorem card_edgeFinset_torusGraph (d N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    #(torusGraph d N).edgeFinset = d * N ^ d := by
  have hhand := (torusGraph d N).sum_degrees_eq_twice_card_edges
  simp only [degree_torusGraph d N hN, Finset.sum_const, Finset.card_univ,
    card_torusVertex, smul_eq_mul] at hhand
  linarith

private lemma card_arcSet_toDigraph_of_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.toDigraph.Adj]
    (r : ℕ) (hreg : G.IsRegularOfDegree r) :
    Fintype.card G.toDigraph.arcSet = r * Fintype.card V := by
  let e : G.toDigraph.arcSet ≃ Σ x : V, G.neighborFinset x :=
    { toFun := fun a ↦ ⟨a.1.1, ⟨a.1.2, (SimpleGraph.mem_neighborFinset _ _ _).mpr a.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1), (SimpleGraph.mem_neighborFinset _ _ _).mp s.2.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hdeg : ∀ x : V, G.degree x = r := hreg
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

/-- For $N \ge 3$, the bidirected digraph `(torusGraph d N).toDigraph` has $2d N^d$ arcs. -/
theorem card_arcSet_torusGraph_toDigraph (d N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    Fintype.card (torusGraph d N).toDigraph.arcSet = 2 * d * N ^ d := by
  rw [card_arcSet_toDigraph_of_regular _ (2 * d) (isRegularOfDegree_torusGraph d N hN),
    card_torusVertex]

/-- For $N = 2$, $+1 = -1$ in $\mathbb{Z}/2\mathbb{Z}$, so `torusGraph d 2` degenerates to the
$d$-regular hypercube $Q_d$ rather than a $2d$-regular graph. -/
theorem isRegularOfDegree_torusGraph_two (d : ℕ) : (torusGraph d 2).IsRegularOfDegree d := by
  intro x; rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hneigh : (torusGraph d 2).neighborFinset x =
      Finset.univ.image (fun j : Fin d ↦ x + Pi.single j 1) := by
    ext y; simp only [SimpleGraph.mem_neighborFinset, torusGraph_adj, torusAdj_iff,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hor, _⟩ ↦ hor.elim (fun h ↦ ⟨j, h.symm⟩) (fun h ↦ ⟨j, ?_⟩),
      fun ⟨j, hj⟩ ↦ ⟨j, Or.inl hj.symm, fun h ↦ ?_⟩⟩
    · ext i; by_cases hij : i = j
      · rw [hij, h]; simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]
        generalize hz : x j = z; fin_cases z <;> decide
      · rw [h]; simp [hij]
    · have hj' := congrFun (hj.trans h) j; simp only [Pi.add_apply, Pi.single_eq_same] at hj'
      generalize hz : x j = z; fin_cases z <;> simp at hj'
  rw [hneigh, Finset.card_image_of_injective, Finset.card_fin]
  intro j₁ j₂ h; by_contra hne; have hj := congrFun h j₁
  simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, hne, add_zero] at hj
  generalize hz : x j₁ = z; fin_cases z <;> simp at hj

end TorusGraph

/-! ### 2. Discrete Fourier Diagonalization of $\mathbf{A}(T^d_N)$ -/

section TorusFourier

/-- Discrete Fourier character $\chi_k(x) = \prod_{j=1}^d \exp(2\pi i k_j x_j / N)$ on $T^d_N$
for frequency $k : \mathrm{Fin}\, d \to \mathrm{Fin}\, N$. -/
noncomputable def torusFourierChar (d N : ℕ) (x : Fin d → ZMod N) (k : Fin d → Fin N) : ℂ :=
  ∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) * ((x j).val : ℂ) / (N : ℂ))

/-- Exponential-of-sum form of `torusFourierChar`. -/
theorem torusFourierChar_eq_exp_sum (d N : ℕ) (x : Fin d → ZMod N) (k : Fin d → Fin N) :
    torusFourierChar d N x k =
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ j : Fin d, ((k j : ℕ) : ℂ) * ((x j).val : ℂ) / (N : ℂ)) := by
  simp only [torusFourierChar, ← Complex.exp_sum, Finset.mul_sum]
  exact congrArg Complex.exp (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Eigenvalue $\mu_k = 2 \sum_{j=1}^d \cos(2\pi k_j / N)$ of $\mathbf{A}(T^d_N)$ associated to
frequency $k : \mathrm{Fin}\, d \to \mathrm{Fin}\, N$. -/
noncomputable def torusAdjEigval (d N : ℕ) (k : Fin d → Fin N) : ℝ :=
  2 * ∑ j : Fin d, Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ))

private theorem exp_two_pi_I_mul_int_torus (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

private theorem torusFourierChar_add_single (d N : ℕ) [NeZero N]
    (x : Fin d → ZMod N) (k : Fin d → Fin N) (j : Fin d) :
    torusFourierChar d N (x + Pi.single j 1) k =
      Complex.exp (2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) / (N : ℂ)) *
        torusFourierChar d N x k := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let x' : Fin d → ZMod N := x + Pi.single j 1
  have hprod : torusFourierChar d N x' k =
      (Complex.exp (2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) * ((x j + 1).val : ℂ) / (N : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) * ((x j).val : ℂ) / (N : ℂ)))⁻¹) *
        torusFourierChar d N x k := by
    simp only [torusFourierChar]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hxj : x' j = x j + 1 := by simp [x']
    have hrest :
        ∏ i ∈ Finset.univ.erase j,
          Complex.exp (2 * Real.pi * Complex.I * ((k i : ℕ) : ℂ) * ((x' i).val : ℂ) / (N : ℂ)) =
        ∏ i ∈ Finset.univ.erase j,
          Complex.exp (2 * Real.pi * Complex.I * ((k i : ℕ) : ℂ) * ((x i).val : ℂ) / (N : ℂ)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hxi : x' i = x i := by simp [x', hij]
      rw [hxi]
    rw [hxj, hrest, ← mul_assoc]; congr 1
    exact (inv_mul_cancel_right₀ (Complex.exp_ne_zero _) _).symm
  rw [show torusFourierChar d N (x + Pi.single j 1) k = torusFourierChar d N x' k from rfl, hprod]
  congr 1; rw [← Complex.exp_neg, ← Complex.exp_add]
  have hmod : ((x j + 1).val : ℤ) ≡ ((x j).val : ℤ) + 1 [ZMOD N] := by
    rw [ZMod.val_add, Int.natCast_emod]
    have hval1 : ((1 : ZMod N).val : ℤ) ≡ 1 [ZMOD N] := by
      have h1nat : (1 : ZMod N) = ((1 : ℕ) : ZMod N) := Nat.cast_one.symm
      rw [h1nat, ZMod.val_natCast, Int.natCast_emod]; exact Int.mod_modEq 1 N
    exact (Int.mod_modEq _ _).trans (hval1.add_left ((x j).val : ℤ))
  obtain ⟨q, hq⟩ := hmod.symm.dvd
  have hq' : ((x j + 1).val : ℂ) - ((x j).val : ℂ) = 1 + (N : ℂ) * (q : ℂ) := by
    have : ((x j + 1).val : ℤ) - ((x j).val : ℤ) = 1 + (N : ℤ) * q := by linarith
    exact_mod_cast this
  have hexp :
      2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) * ((x j + 1).val : ℂ) / (N : ℂ) +
      -(2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) * ((x j).val : ℂ) / (N : ℂ)) =
      2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) / (N : ℂ) +
        2 * Real.pi * Complex.I * (((k j : ℕ) : ℤ) * q : ℤ) := by
    rw [show 2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) * ((x j + 1).val : ℂ) / (N : ℂ) +
        -(2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) * ((x j).val : ℂ) / (N : ℂ)) =
        2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) *
          (((x j + 1).val : ℂ) - ((x j).val : ℂ)) / (N : ℂ) by ring, hq']
    push_cast; field_simp [hN0]
  rw [hexp, Complex.exp_add, exp_two_pi_I_mul_int_torus, mul_one]

private theorem torusFourierChar_sub_single (d N : ℕ) [NeZero N]
    (x : Fin d → ZMod N) (k : Fin d → Fin N) (j : Fin d) :
    torusFourierChar d N (x - Pi.single j 1) k =
      Complex.exp (-(2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) / (N : ℂ))) *
        torusFourierChar d N x k := by
  have h := torusFourierChar_add_single d N (x - Pi.single j 1) k j
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- **Fourier eigenvector theorem (`main.tex:1122`)**: for $N \ge 3$ and every frequency
$k : \mathrm{Fin}\, d \to \mathrm{Fin}\, N$, $\chi_k$ is an eigenvector of $\mathbf{A}(T^d_N)$ with
eigenvalue $\mu_k = 2 \sum_{j=1}^d \cos(2\pi k_j / N)$. -/
theorem adjMatrix_torusGraph_mulVec_torusFourierChar (d N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (k : Fin d → Fin N) :
    (torusGraph d N).adjMatrix ℂ *ᵥ (fun x ↦ torusFourierChar d N x k) =
      (torusAdjEigval d N k : ℂ) • (fun x ↦ torusFourierChar d N x k) := by
  ext x; simp only [Pi.smul_apply, smul_eq_mul]
  change (∑ y : Fin d → ZMod N,
    (if (torusGraph d N).Adj x y then (1 : ℂ) else 0) * torusFourierChar d N y k) = _
  simp only [boole_mul]
  have hsum_neigh :
      (∑ y : Fin d → ZMod N, if (torusGraph d N).Adj x y then torusFourierChar d N y k else 0) =
      ∑ y ∈ (torusGraph d N).neighborFinset x, torusFourierChar d N y k := by
    rw [← Finset.sum_filter]; congr 1; ext y; simp
  rw [hsum_neigh, neighborFinset_torusGraph d N hN x,
    Finset.sum_union (disjoint_torus_single_images hN x),
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ torus_add_single_injective hN x h),
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ torus_sub_single_injective hN x h),
    ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin d,
      torusFourierChar d N (x + Pi.single j 1) k + torusFourierChar d N (x - Pi.single j 1) k =
        2 * ((Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          torusFourierChar d N x k := fun j ↦ by
    rw [torusFourierChar_add_single, torusFourierChar_sub_single]
    have hcos :
        Complex.exp (2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) / (N : ℂ)) +
          Complex.exp (-(2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) / (N : ℂ))) =
        2 * ((Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
      rw [show 2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) / (N : ℂ) =
            ((2 * Real.pi * (k j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.ofReal_cos, Complex.cos,
        show -((2 * Real.pi * (k j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I =
          -(((2 * Real.pi * (k j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) by ring]
      field_simp
    calc
      _ = (Complex.exp (2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) / (N : ℂ)) +
            Complex.exp (-(2 * Real.pi * Complex.I * ((k j : ℕ) : ℂ) / (N : ℂ)))) *
            torusFourierChar d N x k := by ring
      _ = _ := by rw [hcos]
  simp_rw [hterm, ← Finset.sum_mul, torusAdjEigval, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.mul_sum]

/-- Normalized discrete Fourier transform matrix
$U_{x, k} = N^{-d/2} \chi_k(x)$ on $T^d_N$. -/
noncomputable def torusDftMatrix (d N : ℕ) :
    Matrix (Fin d → ZMod N) (Fin d → Fin N) ℂ :=
  Matrix.of fun x k ↦ (N : ℂ) ^ (-(d : ℂ) / 2) * torusFourierChar d N x k

/-- Column orthonormality $U^H U = I$ of the discrete Fourier matrix on $T^d_N$. -/
theorem conjTranspose_torusDftMatrix_mul_torusDftMatrix (d N : ℕ) [NeZero N] :
    (torusDftMatrix d N)ᴴ * torusDftMatrix d N = 1 :=
  conjTranspose_dftMatrix_mul_dftMatrix d N

private def torusIdxEquiv (d N : ℕ) [NeZero N] : (Fin d → Fin N) ≃ (Fin d → ZMod N) :=
  Equiv.piCongrRight fun (_ : Fin d) ↦ (ZMod.finEquiv N).toEquiv

private noncomputable def torusUnitFourierMatrix (d N : ℕ) [NeZero N] :
    Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℂ :=
  (torusDftMatrix d N).submatrix id (torusIdxEquiv d N).symm

private theorem torusUnitFourierMatrix_mul_conjTranspose (d N : ℕ) [NeZero N] :
    torusUnitFourierMatrix d N * (torusUnitFourierMatrix d N)ᴴ = 1 := by
  refine mul_eq_one_comm.mp ?_
  ext a b; rw [Matrix.mul_apply]
  have h := congrFun (congrFun
    (conjTranspose_torusDftMatrix_mul_torusDftMatrix d N)
    ((torusIdxEquiv d N).symm a)) ((torusIdxEquiv d N).symm b)
  rw [Matrix.mul_apply] at h
  simpa [torusUnitFourierMatrix, Matrix.submatrix_apply, Matrix.one_apply,
    (torusIdxEquiv d N).symm.injective.eq_iff] using h

/-- Unitarity $U U^H = I$ of the discrete Fourier matrix on $T^d_N$. -/
theorem torusDftMatrix_mul_conjTranspose_torusDftMatrix (d N : ℕ) [NeZero N] :
    torusDftMatrix d N * (torusDftMatrix d N)ᴴ = 1 :=
  dftMatrix_mul_conjTranspose_dftMatrix d N

/-- **Unitary Fourier diagonalization of $\mathbf{A}(T^d_N)$ (`main.tex:1122`)**: for $N \ge 3$,
$U^H \mathbf{A}(T^d_N) U = \mathrm{diag}(\mu_k)_{k \in (\mathrm{Fin}\, N)^d}$. -/
theorem conjTranspose_torusDftMatrix_mul_adjMatrix_mul_torusDftMatrix
    (d N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    (torusDftMatrix d N)ᴴ * (torusGraph d N).adjMatrix ℂ * torusDftMatrix d N =
      Matrix.diagonal (fun k ↦ (torusAdjEigval d N k : ℂ)) := by
  have hcol : ∀ k : Fin d → Fin N,
      (torusGraph d N).adjMatrix ℂ *ᵥ (fun x ↦ torusDftMatrix d N x k) =
        (torusAdjEigval d N k : ℂ) • (fun x ↦ torusDftMatrix d N x k) := fun k ↦ by
    have heig := adjMatrix_torusGraph_mulVec_torusFourierChar d N hN k
    ext x; have hx := congrFun heig x
    simp only [Matrix.mulVec, dotProduct, torusDftMatrix, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul] at hx ⊢
    calc
      _ = (N : ℂ) ^ (-(d : ℂ) / 2) *
            ∑ j : Fin d → ZMod N, (torusGraph d N).adjMatrix ℂ x j * torusFourierChar d N j k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (N : ℂ) ^ (-(d : ℂ) / 2) * ((torusAdjEigval d N k : ℂ) * torusFourierChar d N x k) := by
          rw [hx]
      _ = _ := by ring
  have hmul :
      ((torusGraph d N).adjMatrix ℂ * torusDftMatrix d N) =
        torusDftMatrix d N * Matrix.diagonal (fun k ↦ (torusAdjEigval d N k : ℂ)) := by
    ext x k; have hxk := congrFun (hcol k) x
    rw [Matrix.mul_apply, Matrix.mul_diagonal]; exact hxk.trans (mul_comm _ _)
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc,
    conjTranspose_torusDftMatrix_mul_torusDftMatrix, Matrix.one_mul]

/-- Determinant of any linear combination $a I_{N^d} - b \mathbf{A}(T^d_N)$ for $N \ge 3$. -/
theorem det_sub_smul_adjMatrix_torusGraph (d N : ℕ) [NeZero N] (hN : 3 ≤ N) (a b : ℂ) :
    (a • (1 : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℂ) -
        b • (torusGraph d N).adjMatrix ℂ).det =
      ∏ k : Fin d → Fin N, (a - b * (torusAdjEigval d N k : ℂ)) := by
  let e := torusIdxEquiv d N
  let U := torusUnitFourierMatrix d N
  let M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℂ :=
    a • 1 - b • (torusGraph d N).adjMatrix ℂ
  let D : Matrix (Fin d → Fin N) (Fin d → Fin N) ℂ :=
    Matrix.diagonal fun k ↦ (torusAdjEigval d N k : ℂ)
  have hUU : U * Uᴴ = 1 := torusUnitFourierMatrix_mul_conjTranspose d N
  have hconj_A : Uᴴ * (torusGraph d N).adjMatrix ℂ * U = D.submatrix e.symm e.symm := by
    ext x y
    have h := congrFun (congrFun
      (conjTranspose_torusDftMatrix_mul_adjMatrix_mul_torusDftMatrix d N hN)
      (e.symm x)) (e.symm y)
    simpa [U, D, torusUnitFourierMatrix, Matrix.mul_apply, Matrix.submatrix_apply] using h
  have hU_one : Uᴴ * (1 : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℂ) * U = 1 := by
    rw [Matrix.mul_one]; ext x y
    have h := congrFun (congrFun
      (conjTranspose_torusDftMatrix_mul_torusDftMatrix d N) (e.symm x)) (e.symm y)
    simpa [U, torusUnitFourierMatrix, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply,
      e.symm.injective.eq_iff] using h
  have hdet_eq : M.det = (Uᴴ * M * U).det := by
    calc M.det = (M * (U * Uᴴ)).det := by rw [hUU, Matrix.mul_one]
      _ = ((M * U) * Uᴴ).det := by rw [Matrix.mul_assoc]
      _ = (Uᴴ * (M * U)).det := by rw [Matrix.det_mul_comm]
      _ = (Uᴴ * M * U).det := by rw [Matrix.mul_assoc]
  rw [hdet_eq]; dsimp only [M]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, hU_one, hconj_A]
  have hdiag_sub :
      a • (1 : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℂ) - b • (D.submatrix e.symm e.symm) =
      (Matrix.diagonal fun k : Fin d → Fin N ↦ a - b * (torusAdjEigval d N k : ℂ)).submatrix
        e.symm e.symm := by
    ext x y; by_cases hxy : x = y
    · subst hxy; simp [D, Matrix.submatrix_apply]
    · simp [D, Matrix.submatrix_apply, hxy]
  rw [hdiag_sub, Matrix.det_submatrix_equiv_self, Matrix.det_diagonal]

/-- **Exact complex spectrum of $\mathbf{A}(T^d_N)$ (`main.tex:1122`)**: for $N \ge 3$,
$$\mathrm{Spec}(\mathbf{A}(T^d_N)) =
  \left\{ 2 \sum_{j=1}^d \cos\!\left(\frac{2\pi k_j}{N}\right) \;\middle|\;
  k \in (\mathrm{Fin}\, N)^d \right\}.$$ -/
theorem spectrum_adjMatrix_torusGraph (d N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    spectrum ℂ ((torusGraph d N).adjMatrix ℂ) =
      Set.range fun k : Fin d → Fin N ↦ (torusAdjEigval d N k : ℂ) := by
  ext μ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one]
  have hdet := det_sub_smul_adjMatrix_torusGraph d N hN μ 1
  simp only [one_smul, one_mul] at hdet
  rw [hdet, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Set.mem_range, sub_eq_zero]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

end TorusFourier

/-! ### 3. Torus Metzler Walk-Type Zeta Function and Spectral Polynomials -/

section TorusWalkZetaDefs

/-- Reciprocal walk-type zeta function
$\overline{\zeta}(\mathcal{A}, T^d_N, u)^{-1} = \det(I_{(2d+1)N^d} - u\mathcal{A})^{1/N^d}$
(`main.tex:1117, 1126`) for homogeneous rates $\delta, \beta$ on $T^d_N$ (with $0$ convention at
degenerate $N = 0$). -/
noncomputable def metzlerWalkZetaInv (d N : ℕ) (δ β : ℝ) (u : ℂ) : ℂ :=
  if hN : N = 0 then 0
  else
    have : NeZero N := ⟨hN⟩
    ((1 : Matrix _ _ ℂ) -
      u • sisMetzlerMatrix (torusGraph d N).toDigraph
        (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ))).det ^ ((1 : ℂ) / (N : ℂ) ^ d)

/-- Unfolding of `metzlerWalkZetaInv` whenever `[NeZero N]`. -/
theorem metzlerWalkZetaInv_of_neZero (d N : ℕ) [NeZero N] (δ β : ℝ) (u : ℂ) :
    metzlerWalkZetaInv d N δ β u =
      ((1 : Matrix _ _ ℂ) -
        u • sisMetzlerMatrix (torusGraph d N).toDigraph
          (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ))).det ^ ((1 : ℂ) / (N : ℂ) ^ d) := by
  simp [metzlerWalkZetaInv, NeZero.ne N]

/-- Walk-type zeta function
$\overline{\zeta}(\mathcal{A}, T^d_N, u) = \det(I_{(2d+1)N^d} - u\mathcal{A})^{-1/N^d}$
(`main.tex:1117`). -/
noncomputable def metzlerWalkZeta (d N : ℕ) (δ β : ℝ) (u : ℂ) : ℂ :=
  (metzlerWalkZetaInv d N δ β u)⁻¹

/-- Symmetric edge-pair quadratic polynomial
$G(u) = 1 + 2(\beta + 2\delta)u + 4\delta(\delta + \beta)u^2$ over $\mathbb{C}$. -/
def torusPairPoly (δ β : ℝ) (u : ℂ) : ℂ :=
  1 + 2 * ((β : ℂ) + 2 * (δ : ℂ)) * u + 4 * (δ : ℂ) * ((δ : ℂ) + (β : ℂ)) * u ^ 2

/-- Real-valued symmetric edge-pair quadratic polynomial
$G(u) = 1 + 2(\beta + 2\delta)u + 4\delta(\delta + \beta)u^2$. -/
def torusPairPolyReal (δ β u : ℝ) : ℝ :=
  1 + 2 * (β + 2 * δ) * u + 4 * δ * (δ + β) * u ^ 2

@[simp] theorem torusPairPoly_ofReal (δ β u : ℝ) :
    torusPairPoly δ β (u : ℂ) = ((torusPairPolyReal δ β u : ℝ) : ℂ) := by
  simp only [torusPairPoly, torusPairPolyReal]; push_cast; ring

/-- Vertex spectral cubic polynomial on $T^d_N$:
$$V_d(\delta, \beta, u, \theta_{\mathrm{sum}}) =
  1 + (2\beta + 5\delta)u + \big(2\delta(\beta + 4\delta + 2\beta) + 2d\beta^2\big)u^2
  + 2\delta\big(2\delta(\delta + \beta) + 2d\beta^2\big)u^3
  - 2 u \beta (1 + 2\delta u)(1 + (\beta + 2\delta)u)\,\theta_{\mathrm{sum}},$$
where $\theta_{\mathrm{sum}} = \sum_{j=1}^d \cos\theta_j$. -/
def torusVertexPoly (d : ℕ) (δ β : ℝ) (u θ_sum : ℂ) : ℂ :=
  1 + (2 * (β : ℂ) + 5 * (δ : ℂ)) * u +
    (2 * (δ : ℂ) * ((β : ℂ) + 4 * (δ : ℂ) + 2 * (β : ℂ)) + 2 * (d : ℂ) * (β : ℂ) ^ 2) * u ^ 2 +
    2 * (δ : ℂ) * (2 * (δ : ℂ) * ((δ : ℂ) + (β : ℂ)) + 2 * (d : ℂ) * (β : ℂ) ^ 2) * u ^ 3 -
    2 * u * (β : ℂ) * (1 + 2 * (δ : ℂ) * u) * (1 + ((β : ℂ) + 2 * (δ : ℂ)) * u) * θ_sum

/-- Real-valued vertex spectral polynomial on $T^d_N$. -/
def torusVertexPolyReal (d : ℕ) (δ β u θ_sum : ℝ) : ℝ :=
  1 + (2 * β + 5 * δ) * u +
    (2 * δ * (β + 4 * δ + 2 * β) + 2 * d * β ^ 2) * u ^ 2 +
    2 * δ * (2 * δ * (δ + β) + 2 * d * β ^ 2) * u ^ 3 -
    2 * u * β * (1 + 2 * δ * u) * (1 + (β + 2 * δ) * u) * θ_sum

@[simp] theorem torusVertexPoly_ofReal (d : ℕ) (δ β u θ_sum : ℝ) :
    torusVertexPoly d δ β (u : ℂ) (θ_sum : ℂ) =
      ((torusVertexPolyReal d δ β u θ_sum : ℝ) : ℂ) := by
  simp only [torusVertexPoly, torusVertexPolyReal]; push_cast; ring

end TorusWalkZetaDefs

/-! ### 4. Sharp Repaired Theorem 6 (Finite-$N$ and $N \to \infty$ Limit) -/

section Theorem6

private lemma torusDigraph_adj_symm {d N : ℕ} {u v : Fin d → ZMod N}
    (h : (torusGraph d N).toDigraph.Adj u v) : (torusGraph d N).toDigraph.Adj v u :=
  SimpleGraph.Adj.symm ((SimpleGraph.toDigraph_adj _ _ _).mp h)

private lemma arcPairPoly_torusGraph_eq (d N : ℕ) (δ β : ℝ) (u : ℂ)
    (e : (torusGraph d N).toDigraph.arcSet)
    (hrev : (torusGraph d N).toDigraph.Adj e.1.2 e.1.1) :
    arcPairPoly (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) e hrev u =
      torusPairPoly δ β u := by
  simp only [arcPairPoly_def, arcGamma_def, torusPairPoly]; ring

private lemma pairPoly_torusGraph_eq (d N : ℕ) [NeZero N] (δ β : ℝ) (u : ℂ)
    {p : Sym2 (Fin d → ZMod N)} (hp : p ∈ symArcPairs (torusGraph d N).toDigraph) :
    pairPoly (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u p =
      torusPairPoly δ β u := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
  rw [pairPoly_mk _ _ _ _ e.2 (torusDigraph_adj_symm e.2), arcPairPoly_torusGraph_eq]

private lemma symArcPairs_torusGraph_eq_edgeFinset (d N : ℕ) [NeZero N] :
    symArcPairs (torusGraph d N).toDigraph = (torusGraph d N).edgeFinset := by
  ext p
  induction p using Sym2.ind with
  | _ x y =>
    change s(x, y) ∈ ((Finset.univ.filter fun e : (torusGraph d N).toDigraph.arcSet ↦
        (torusGraph d N).toDigraph.Adj e.1.2 e.1.1).image fun e ↦ s(e.1.1, e.1.2)) ↔ _
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, SimpleGraph.mem_edgeFinset, SimpleGraph.toDigraph_adj]
    refine ⟨?_, fun hxy ↦ ⟨⟨(x, y), hxy⟩, hxy.symm, rfl⟩⟩
    rintro ⟨⟨⟨a, b⟩, hab⟩, _, hxy⟩
    have hab' : (torusGraph d N).Adj a b := hab
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab'
    · exact hab'.symm

private lemma card_symArcPairs_torusGraph (d N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    #(symArcPairs (torusGraph d N).toDigraph) = d * N ^ d := by
  rw [symArcPairs_torusGraph_eq_edgeFinset, card_edgeFinset_torusGraph d N hN]

private lemma symNeighbors_torusGraph_eq (d N : ℕ) [NeZero N] (w : Fin d → ZMod N) :
    symNeighbors (torusGraph d N).toDigraph w = (torusGraph d N).neighborFinset w := by
  ext x
  change x ∈ (Finset.univ.filter fun y ↦
    (torusGraph d N).toDigraph.Adj w y ∧ (torusGraph d N).toDigraph.Adj y w) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.toDigraph_adj, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

private lemma inAsymNeighbors_torusGraph_eq_empty (d N : ℕ) [NeZero N] (w : Fin d → ZMod N) :
    inAsymNeighbors (torusGraph d N).toDigraph w = ∅ := by
  ext x
  change x ∈ (Finset.univ.filter fun y ↦
    (torusGraph d N).toDigraph.Adj y w ∧ ¬ (torusGraph d N).toDigraph.Adj w y) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.toDigraph_adj, Finset.notMem_empty, iff_false, not_and, not_not]
  exact fun h ↦ h.symm

private lemma prod_erase_pairPoly_torusGraph (d N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (δ β : ℝ) (u : ℂ) {w x : Fin d → ZMod N} (hx : x ∈ (torusGraph d N).neighborFinset w) :
    (∏ y ∈ ((torusGraph d N).neighborFinset w).erase x,
      pairPoly (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u s(w, y)) =
    (torusPairPoly δ β u) ^ (2 * d - 1) := by
  have hcongr :
      (∏ y ∈ ((torusGraph d N).neighborFinset w).erase x,
        pairPoly (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u s(w, y)) =
      ∏ _ ∈ ((torusGraph d N).neighborFinset w).erase x, torusPairPoly δ β u := by
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    have hyw : (torusGraph d N).toDigraph.Adj w y :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hy)
    rw [pairPoly_mk _ _ _ _ hyw (torusDigraph_adj_symm hyw), arcPairPoly_torusGraph_eq]
  rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hx,
    SimpleGraph.card_neighborFinset_eq_degree, degree_torusGraph d N hN w]

private lemma sisClearedPolyMatrix_torusGraph_eq (d N : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    (δ β : ℝ) (u : ℂ) :
    sisClearedPolyMatrix (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u =
      (torusPairPoly δ β u) ^ (2 * d - 1) •
        (torusVertexPoly d δ β u 0 •
            (1 : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℂ) -
          (u * (β : ℂ) * (1 + 2 * (δ : ℂ) * u) * (1 + ((β : ℂ) + 2 * (δ : ℂ)) * u)) •
            (torusGraph d N).adjMatrix ℂ) := by
  ext w v
  have hAsym :
      rowAsymDenom (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u w = 1 := by
    change (∏ x ∈ inAsymNeighbors (torusGraph d N).toDigraph w, _) = 1
    simp [inAsymNeighbors_torusGraph_eq_empty]
  have hSym :
      rowSymDenom (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u w =
      (torusPairPoly δ β u) ^ (2 * d) := by
    change (∏ x ∈ symNeighbors (torusGraph d N).toDigraph w,
      pairPoly (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u s(w, x)) = _
    rw [symNeighbors_torusGraph_eq]
    have hcongr :
        ∏ x ∈ (torusGraph d N).neighborFinset w,
          pairPoly (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u s(w, x) =
        ∏ _ ∈ (torusGraph d N).neighborFinset w, torusPairPoly δ β u :=
      Finset.prod_congr rfl fun x hx ↦ by
        have hadj : (torusGraph d N).toDigraph.Adj w x :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp hx
        rw [pairPoly_mk _ _ _ _ hadj (torusDigraph_adj_symm hadj), arcPairPoly_torusGraph_eq]
    rw [hcongr, Finset.prod_const, SimpleGraph.card_neighborFinset_eq_degree,
      degree_torusGraph d N hN w]
  have hDenom :
      rowDenomPoly (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u w =
      (torusPairPoly δ β u) ^ (2 * d) := by
    change rowAsymDenom (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u w *
      rowSymDenom (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u w = _
    rw [hAsym, hSym, one_mul]
  have hpow : (torusPairPoly δ β u) ^ (2 * d) =
      (torusPairPoly δ β u) ^ (2 * d - 1) * torusPairPoly δ β u := by
    conv_lhs => rw [show 2 * d = (2 * d - 1) + 1 by omega, pow_succ]
  change (if w = v then _
    else if h : (torusGraph d N).toDigraph.Adj v w ∧ ¬ (torusGraph d N).toDigraph.Adj w v then _
    else if h : (torusGraph d N).toDigraph.Adj w v ∧ (torusGraph d N).toDigraph.Adj v w then _
    else 0) = _
  simp only [Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  by_cases hwv : w = v
  · subst hwv
    simp only [↓reduceIte, mul_one, hAsym, hDenom, symNeighbors_torusGraph_eq,
      (torusGraph d N).loopless.irrefl w]
    have hterm : ∀ x ∈ (torusGraph d N).neighborFinset w,
        (∏ y ∈ ((torusGraph d N).neighborFinset w).erase x,
          pairPoly (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u s(w, y)) *
          (if h : (torusGraph d N).toDigraph.Adj w x ∧ (torusGraph d N).toDigraph.Adj x w then
            (β : ℂ) * (β : ℂ) * (1 + arcEpsilon (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ))
              ⟨(w, x), h.1⟩ * u)
          else 0) =
        (torusPairPoly δ β u) ^ (2 * d - 1) * ((β : ℂ) * (β : ℂ) * (1 + 2 * (δ : ℂ) * u)) := by
      intro x hx
      have hadj : (torusGraph d N).Adj w x := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
      rw [prod_erase_pairPoly_torusGraph d N hN δ β u hx, dite_eq_left ⟨hadj, hadj.symm⟩]
      simp only [arcEpsilon_def]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      degree_torusGraph d N hN w, nsmul_eq_mul, hpow]
    simp only [torusPairPoly, torusVertexPoly]; push_cast; ring
  · simp only [hwv, ↓reduceIte, mul_zero, zero_sub]
    rw [dite_eq_right (fun h : (torusGraph d N).toDigraph.Adj v w ∧
        ¬ (torusGraph d N).toDigraph.Adj w v ↦ h.2 (torusDigraph_adj_symm h.1))]
    by_cases hadj : (torusGraph d N).Adj w v
    · have hmem : v ∈ (torusGraph d N).neighborFinset w :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      rw [dite_eq_left ⟨hadj, hadj.symm⟩, ite_eq_left_iff.mpr (fun hn ↦ absurd hadj hn), mul_one,
        hAsym, symNeighbors_torusGraph_eq, prod_erase_pairPoly_torusGraph d N hN δ β u hmem]
      simp only [arcGamma_def, arcEpsilon_def]; ring
    · rw [dite_eq_right (fun h ↦ hadj h.1), ite_eq_right_iff.mpr (fun h ↦ absurd h hadj),
        mul_zero, neg_zero, mul_zero]

/-- **Cleared-denominator characteristic determinant on $T^d_N$**: for $d \ge 1$, $N \ge 3$, and
**every** $u \in \mathbb{C}$,
$$G(u)^{d N^d} \det\big(I_{(2d+1)N^d} - u\mathcal{A}\big) =
  G(u)^{(2d - 1) N^d} \prod_{k \in (\mathrm{Fin}\, N)^d}
    V_d\!\left(\delta, \beta, u, \sum_{j=1}^d \cos\frac{2\pi k_j}{N}\right).$$ -/
theorem det_one_sub_smul_sisMetzlerMatrix_torusGraph_poly
    (d N : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N) (δ β : ℝ) (u : ℂ) :
    (torusPairPoly δ β u) ^ (d * N ^ d) *
      ((1 : Matrix _ _ ℂ) -
        u • sisMetzlerMatrix (torusGraph d N).toDigraph
          (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ))).det =
      (torusPairPoly δ β u) ^ ((2 * d - 1) * N ^ d) *
        ∏ k : Fin d → Fin N,
          torusVertexPoly d δ β u
            (∑ j : Fin d, ((Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ)) : ℝ) : ℂ)) := by
  have hpoly := det_one_sub_smul_sisMetzlerMatrix_poly
    ((torusGraph d N).isLoopless_toDigraph) (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u
  have hprod_pair :
      (∏ p ∈ symArcPairs (torusGraph d N).toDigraph,
        pairPoly (torusGraph d N).toDigraph (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) u p) =
      (torusPairPoly δ β u) ^ (d * N ^ d) := by
    rw [Finset.prod_congr rfl fun _ hp ↦ pairPoly_torusGraph_eq d N δ β u hp,
      Finset.prod_const, card_symArcPairs_torusGraph d N hN]
  rw [hprod_pair, sisClearedPolyMatrix_torusGraph_eq d N hd hN, Matrix.det_smul,
    Fintype.card_pi, Finset.prod_const, Finset.card_fin, ZMod.card, ← pow_mul,
    det_sub_smul_adjMatrix_torusGraph d N hN] at hpoly
  rw [hpoly]; congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [torusVertexPoly, torusAdjEigval, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.mul_sum]
  have hsum2 :
      (∑ i : Fin d, u * (β : ℂ) * (1 + 2 * (δ : ℂ) * u) * (1 + ((β : ℂ) + 2 * (δ : ℂ)) * u) *
        (2 * ((Real.cos (2 * Real.pi * ((k i).1 : ℝ) / (N : ℝ)) : ℝ) : ℂ))) =
      ∑ i : Fin d, 2 * u * (β : ℂ) * (1 + 2 * (δ : ℂ) * u) * (1 + ((β : ℂ) + 2 * (δ : ℂ)) * u) *
        ((Real.cos (2 * Real.pi * (k i : ℝ) / (N : ℝ)) : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hc : Real.cos (2 * Real.pi * ((k i).1 : ℝ) / (N : ℝ)) =
          Real.cos (2 * Real.pi * (k i : ℝ) / (N : ℝ)) := congrArg Real.cos (by ring)
      rw [hc]; ring
  rw [hsum2]; ring

/-- Characteristic determinant factorization on $T^d_N$ whenever $G(u) \neq 0$: for $d \ge 1$ and
$N \ge 3$,
$$\det\big(I_{(2d+1)N^d} - u\mathcal{A}\big) =
  G(u)^{(d - 1) N^d} \prod_{k \in (\mathrm{Fin}\, N)^d}
    V_d\!\left(\delta, \beta, u, \sum_{j=1}^d \cos\frac{2\pi k_j}{N}\right).$$ -/
theorem det_one_sub_smul_sisMetzlerMatrix_torusGraph
    (d N : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    (δ β : ℝ) (u : ℂ) (hpair : torusPairPoly δ β u ≠ 0) :
    ((1 : Matrix _ _ ℂ) -
        u • sisMetzlerMatrix (torusGraph d N).toDigraph
          (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ))).det =
      (torusPairPoly δ β u) ^ ((d - 1) * N ^ d) *
        ∏ k : Fin d → Fin N,
          torusVertexPoly d δ β u
            (∑ j : Fin d, ((Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ)) : ℝ) : ℂ)) := by
  have hpoly := det_one_sub_smul_sisMetzlerMatrix_torusGraph_poly d N hd hN δ β u
  rw [show (2 * d - 1) * N ^ d = d * N ^ d + (d - 1) * N ^ d by rw [← Nat.add_mul]; congr 1; omega,
    pow_add, mul_assoc] at hpoly
  exact mul_left_cancel₀ (pow_ne_zero (d * N ^ d) hpair) hpoly

private lemma real_pos_cpow_nat_mul_inv (r : ℝ) (hr : 0 < r) (m k : ℕ) (hk : 0 < k) :
    (((r : ℂ) ^ (m * k)) ^ ((1 : ℂ) / (k : ℂ))) = (r : ℂ) ^ m := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hr_pow_pos : 0 < r ^ (m * k) := pow_pos hr (m * k)
  rw [show ((r : ℂ) ^ (m * k)) = (((r ^ (m * k) : ℝ) : ℂ)) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pow_pos.ne'),
    ← Complex.ofReal_log hr_pow_pos.le, Real.log_pow, Nat.cast_mul,
    show ((((m : ℝ) * (k : ℝ)) * Real.log r : ℝ) : ℂ) * ((1 : ℂ) / (k : ℂ)) =
      ((m : ℂ) * ((Real.log r : ℝ) : ℂ)) by push_cast; field_simp [hk0],
    Complex.exp_nat_mul, Complex.ofReal_log hr.le,
    Complex.exp_log (Complex.ofReal_ne_zero.mpr hr.ne')]

private lemma real_pos_mul_cpow (r : ℝ) (hr : 0 < r) (w z : ℂ) :
    ((r : ℂ) * w) ^ z = (r : ℂ) ^ z * w ^ z := by
  by_cases hz : z = 0
  · subst hz; simp
  · by_cases hw : w = 0
    · subst hw; simp [Complex.zero_cpow hz]
    · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hw),
        Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hw,
        Complex.log_ofReal_mul hr hw, add_mul, Complex.exp_add, Complex.ofReal_log hr.le]

/-- **Sharp Repaired Theorem 6 (Finite-$N$ product formula)**: for $d \ge 1$, $N \ge 3$, and any
$u \in \mathbb{C}$ such that $G(u)$ is real and strictly positive,
$$\overline{\zeta}(\mathcal{A}, T^d_N, u)^{-1} =
  G(u)^{d - 1} \left(\prod_{k \in (\mathrm{Fin}\, N)^d}
    V_d\!\left(\delta, \beta, u, \sum_{j=1}^d \cos\frac{2\pi k_j}{N}\right)\right)^{1/N^d}.$$ -/
theorem theorem6_finite_prod (d N : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    (δ β : ℝ) (u : ℂ)
    (hpair : (torusPairPoly δ β u).im = 0 ∧ 0 < (torusPairPoly δ β u).re) :
    metzlerWalkZetaInv d N δ β u =
      (torusPairPoly δ β u) ^ (d - 1) *
        (∏ k : Fin d → Fin N,
          torusVertexPoly d δ β u
            (∑ j : Fin d, ((Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ)) : ℝ) : ℂ))) ^
          ((1 : ℂ) / (N : ℂ) ^ d) := by
  have hpair_ne : torusPairPoly δ β u ≠ 0 := by
    intro h0; have := hpair.2; rw [h0] at this; simp at this
  have hpair_eq : torusPairPoly δ β u = (((torusPairPoly δ β u).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hpair.1]
  rw [metzlerWalkZetaInv_of_neZero,
    det_one_sub_smul_sisMetzlerMatrix_torusGraph d N hd hN δ β u hpair_ne, hpair_eq]
  have hr_pow :
      ((((torusPairPoly δ β u).re : ℝ) : ℂ) ^ ((d - 1) * N ^ d)) =
        (((((torusPairPoly δ β u).re) ^ ((d - 1) * N ^ d) : ℝ) : ℂ)) := by push_cast; rfl
  rw [hr_pow, real_pos_mul_cpow _ (pow_pos hpair.2 _), ← hr_pow,
    show ((N : ℂ) ^ d) = ((N ^ d : ℕ) : ℂ) by push_cast; rfl,
    real_pos_cpow_nat_mul_inv _ hpair.2 (d - 1) (N ^ d) (pow_pos (by omega : 0 < N) d)]

/-- **Sharp Repaired Theorem 6 (Finite-$N$ principal-logarithm formula)**: for $d \ge 1$, $N \ge 3$,
and real $u \in \mathbb{R}$ such that $G(u) > 0$ and every Fourier mode polynomial
$V_d(\delta, \beta, u, \sum_{j=1}^d \cos(2\pi k_j / N)) > 0$,
$$\overline{\zeta}(\mathcal{A}, T^d_N, u)^{-1} =
  G(u)^{d - 1} \exp\!\left(\frac{1}{N^d} \sum_{k \in (\mathrm{Fin}\, N)^d}
    \log V_d\!\left(\delta, \beta, u, \sum_{j=1}^d \cos\frac{2\pi k_j}{N}\right)\right).$$ -/
theorem theorem6_finite_log_of_real_re_pos (d N : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    (δ β u : ℝ)
    (hpair : 0 < (torusPairPoly δ β (u : ℂ)).re)
    (hvert : ∀ k : Fin d → Fin N,
      0 < (torusVertexPoly d δ β (u : ℂ)
        (∑ j : Fin d, ((Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ)) : ℝ) : ℂ))).re) :
    metzlerWalkZetaInv d N δ β (u : ℂ) =
      (torusPairPoly δ β (u : ℂ)) ^ (d - 1) *
        Complex.exp (((1 : ℂ) / (N : ℂ) ^ d) *
          ∑ k : Fin d → Fin N,
            Complex.log (torusVertexPoly d δ β (u : ℂ)
              (∑ j : Fin d, ((Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ)) : ℝ) : ℂ)))) := by
  rw [theorem6_finite_prod d N hd hN δ β (u : ℂ) ⟨by simp, hpair⟩]; congr 1
  let f : (Fin d → Fin N) → ℝ := fun k ↦
    torusVertexPolyReal d δ β u (∑ j : Fin d, Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ)))
  have hf_eq : ∀ k : Fin d → Fin N,
      torusVertexPoly d δ β (u : ℂ)
        (∑ j : Fin d, ((Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ)) : ℝ) : ℂ)) =
      ((f k : ℝ) : ℂ) := fun k ↦ by rw [← Complex.ofReal_sum, torusVertexPoly_ofReal]
  have hf_pos : ∀ k : Fin d → Fin N, 0 < f k := fun k ↦ by
    have hk := hvert k; rw [hf_eq k, Complex.ofReal_re] at hk; exact hk
  have hprod_pos : 0 < ∏ k : Fin d → Fin N, f k := Finset.prod_pos fun k _ ↦ hf_pos k
  simp_rw [hf_eq]
  rw [← Complex.ofReal_prod, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hprod_pos.ne'),
    ← Complex.ofReal_log hprod_pos.le, Real.log_prod (fun k _ ↦ (hf_pos k).ne'),
    Complex.ofReal_sum, mul_comm]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Complex.ofReal_log (hf_pos k).le]

private lemma setIntegral_Icc_eq_setIntegral_pi_Ico (d : ℕ) (g : (Fin d → ℝ) → ℝ) :
    (∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi), g θ) =
      ∫ θ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico 0 (2 * Real.pi)), g θ := by
  refine setIntegral_congr_set ?_
  have hsub : Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico 0 (2 * Real.pi)) ⊆
      Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi) := fun θ hθ ↦
    ⟨fun j ↦ (hθ j (Set.mem_univ j)).1, fun j ↦ (hθ j (Set.mem_univ j)).2.le⟩
  have hnull :
      volume (Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi) \
        Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico 0 (2 * Real.pi))) = 0 := by
    let slice : Fin d → Fin d → Set ℝ := fun j i ↦ if i = j then {2 * Real.pi} else Set.univ
    refine measure_mono_null (fun θ ⟨hIcc, hnot⟩ ↦ ?_)
      (measure_iUnion_null fun j ↦ by
        rw [volume_pi_pi (slice j)]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [slice]))
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico, not_forall,
      not_and_or, not_lt] at hnot
    obtain ⟨j, hj | hge⟩ := hnot
    · exact absurd (hIcc.1 j) hj
    · refine Set.mem_iUnion.mpr ⟨j, fun i _ ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; simp only [slice, ↓reduceIte, Set.mem_singleton_iff]
        exact le_antisymm (hIcc.2 i) hge
      · simp only [slice, hij, ↓reduceIte, Set.mem_univ]
  rw [ae_eq_set]
  exact ⟨hnull, measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset measure_empty⟩

/-- **Sharp Repaired Theorem 6 ($N \to \infty$ torus integral limit,
`main.tex:1141–1148, 1167–1173`)**: for $d \ge 1$, $\delta, \beta \in \mathbb{R}$, and
$u \in \mathbb{R}$ in the positive-value regime ($G(u) > 0$ and
$V_d(\delta, \beta, u, \sum_{j=1}^d \cos\theta_j) > 0$ for all $\theta \in \mathbb{R}^d$),
$$\lim_{N \to \infty} \overline{\zeta}(\mathcal{A}, T^d_N, u)^{-1} =
  G(u)^{d - 1} \exp\!\left(\frac{1}{(2\pi)^d} \int_{[0, 2\pi]^d}
    \log V_d\!\left(\delta, \beta, u, \sum_{j=1}^d \cos\theta_j\right) d\theta\right).$$ -/
theorem theorem6_limit_tendsto (d : ℕ) (hd : 1 ≤ d) (δ β u : ℝ)
    (hpair : 0 < torusPairPolyReal δ β u)
    (hvert : ∀ θ : Fin d → ℝ,
      0 < torusVertexPolyReal d δ β u (∑ j : Fin d, Real.cos (θ j))) :
    Filter.Tendsto (fun N : ℕ ↦ metzlerWalkZetaInv d N δ β (u : ℂ)) Filter.atTop
      (nhds ((torusPairPoly δ β (u : ℂ)) ^ (d - 1) *
        Complex.exp ((1 / (2 * Real.pi) ^ d : ℂ) *
          ∫ θ : Fin d → ℝ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi),
            Complex.log (torusVertexPoly d δ β (u : ℂ)
              (∑ j : Fin d, ((Real.cos (θ j) : ℝ) : ℂ)))))) := by
  let g : (Fin d → ℝ) → ℝ := fun θ ↦
    Real.log (torusVertexPolyReal d δ β u (∑ j : Fin d, Real.cos (θ j)))
  let G : (Fin d → ℝ) → ℂ := fun θ ↦
    Complex.log (torusVertexPoly d δ β (u : ℂ)
      (∑ j : Fin d, ((Real.cos (θ j) : ℝ) : ℂ)))
  have hG_eq : ∀ θ : Fin d → ℝ, G θ = ((g θ : ℝ) : ℂ) := fun θ ↦ by
    dsimp only [G, g]
    rw [← Complex.ofReal_sum, torusVertexPoly_ofReal, Complex.ofReal_log (hvert θ).le]
  have hg_cont : Continuous g :=
    (by
      dsimp only [torusVertexPolyReal]
      fun_prop : Continuous fun θ : Fin d → ℝ ↦
        torusVertexPolyReal d δ β u (∑ j : Fin d, Real.cos (θ j))).log fun θ ↦ (hvert θ).ne'
  have hG_cont : Continuous G :=
    (Complex.continuous_ofReal.comp hg_cont).congr fun θ ↦ (hG_eq θ).symm
  have hlim :
      Filter.Tendsto
        (fun N : ℕ ↦
          (torusPairPoly δ β (u : ℂ)) ^ (d - 1) *
            Complex.exp (((1 : ℂ) / (N : ℂ) ^ d) *
              ∑ k : Fin d → Fin N, G (fourierFreq d N k)))
        Filter.atTop
        (nhds ((torusPairPoly δ β (u : ℂ)) ^ (d - 1) *
          Complex.exp (torusUniformIntegral d G))) :=
    Filter.Tendsto.const_mul _
      (Complex.continuous_exp.continuousAt.tendsto.comp
        (riemannSum_tendsto_torusUniformIntegral d G hG_cont.continuousOn))
  have hint_eq :
      torusUniformIntegral d G =
        (1 / (2 * Real.pi) ^ d : ℂ) *
          ∫ θ : Fin d → ℝ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi), G θ := by
    have hint_half :
        (∫ θ in torusHalfOpenCube d, G θ) = ((∫ θ in torusHalfOpenCube d, g θ : ℝ) : ℂ) := by
      simp_rw [hG_eq]; exact integral_ofReal (𝕜 := ℂ)
    have hint_icc :
        (∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi), G θ) =
          ((∫ θ in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi), g θ : ℝ) : ℂ) := by
      simp_rw [hG_eq]; exact integral_ofReal (𝕜 := ℂ)
    change (((2 * Real.pi)⁻¹ ^ d : ℝ) : ℂ) * ∫ θ in torusHalfOpenCube d, G θ = _
    rw [hint_half, hint_icc,
      show torusHalfOpenCube d = Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico 0 (2 * Real.pi))
        from rfl, ← setIntegral_Icc_eq_setIntegral_pi_Ico d g]
    push_cast; rw [inv_pow, one_div]
  rw [hint_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  have : NeZero N := ⟨by omega⟩
  have hpair_c : 0 < (torusPairPoly δ β (u : ℂ)).re := by
    rw [torusPairPoly_ofReal, Complex.ofReal_re]; exact hpair
  have hvert_c : ∀ k : Fin d → Fin N,
      0 < (torusVertexPoly d δ β (u : ℂ)
        (∑ j : Fin d, ((Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ)) : ℝ) : ℂ))).re := by
    intro k; rw [← Complex.ofReal_sum, torusVertexPoly_ofReal, Complex.ofReal_re]
    exact hvert (fourierFreq d N k)
  rw [theorem6_finite_log_of_real_re_pos d N hd hN δ β u hpair_c hvert_c]
  rfl

end Theorem6

/-! ### 5. Compiling Counterexamples for Erratum 7 -/

section Erratum7

/-- Paper's printed pair polynomial $1 + 2(\beta + 2\delta)u + 4\delta(\delta + 1)u^2$
(`main.tex:1127, 1130, 1133, 1143, 1159, 1168`), replacing $\delta + \beta$ with $\delta + 1$. -/
def paperTorusPairPoly (δ β : ℝ) (u : ℂ) : ℂ :=
  1 + 2 * ((β : ℂ) + 2 * (δ : ℂ)) * u + 4 * (δ : ℂ) * ((δ : ℂ) + 1) * u ^ 2

/-- Paper's printed vertex spectral expression (`main.tex:1130–1136, 1159–1163`), omitting $u$
before the $\cos$ sum, replacing $\delta + \beta$ with $\delta + 1$ and $\beta + 4\delta + 2\beta$
with $\beta + 4\delta + 2$, and misstating the $u^3$ coefficient. -/
def paperTorusVertexPoly (d : ℕ) (δ β : ℝ) (u θ_sum : ℂ) : ℂ :=
  1 + (2 * (β : ℂ) + 5 * (δ : ℂ)) * u +
    2 * ((δ : ℂ) * ((β : ℂ) + 4 * (δ : ℂ) + 2) + (d : ℂ) * (β : ℂ) ^ 2) * u ^ 2 +
    (4 * (δ : ℂ) * ((δ : ℂ) + 1) + (d : ℂ) * (β : ℂ) ^ 2) * u ^ 3 -
    2 * (β : ℂ) * (1 + 2 * (δ : ℂ) * u) * (1 + ((β : ℂ) + 2 * (δ : ℂ)) * u) * θ_sum

/-- Paper's literal finite-$N$ walk-zeta expression (`main.tex:1133–1136`). -/
noncomputable def paperTorusZetaInv (d N : ℕ) (δ β : ℝ) (u : ℂ) : ℂ :=
  (paperTorusPairPoly δ β u) ^ (2 * d - 1) *
    Complex.exp (((1 : ℂ) / (N : ℂ) ^ d) *
      ∑ k : Fin d → Fin N,
        Complex.log (paperTorusVertexPoly d δ β u
          (∑ j : Fin d, ((Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ)) : ℝ) : ℂ))))

/-- Unguarded principal-logarithm torus formula using the corrected polynomials and exponent
$d - 1$, without non-vanishing or branch-cut hypotheses. -/
noncomputable def unguardedTorusZetaInv (d N : ℕ) (δ β : ℝ) (u : ℂ) : ℂ :=
  (torusPairPoly δ β u) ^ (d - 1) *
    Complex.exp (((1 : ℂ) / (N : ℂ) ^ d) *
      ∑ k : Fin d → Fin N,
        Complex.log (torusVertexPoly d δ β u
          (∑ j : Fin d, ((Real.cos (2 * Real.pi * (k j : ℝ) / (N : ℝ)) : ℝ) : ℂ))))

/-- **Erratum 7a counterexample ($N = 2$ hypercube degeneration, `main.tex:1105–1111`)**: on
$T^1_2$ ($d = 1, N = 2$), `torusGraph 1 2` is $1$-regular (NOT $2d = 2$-regular) with $1$
undirected edge and $2$ symmetric arcs (NOT $d N^d = 2$ edges and $4$ arcs). -/
theorem erratum7_N2_not_2d_regular :
    (torusGraph 1 2).IsRegularOfDegree 1 ∧
      ¬ (torusGraph 1 2).IsRegularOfDegree (2 * 1) ∧
      #(torusGraph 1 2).edgeFinset = 1 ∧
      Fintype.card (torusGraph 1 2).toDigraph.arcSet = 2 := by
  have hreg1 : (torusGraph 1 2).IsRegularOfDegree 1 := isRegularOfDegree_torusGraph_two 1
  have hhand := (torusGraph 1 2).sum_degrees_eq_twice_card_edges
  simp only [hreg1 _, Finset.sum_const, Finset.card_univ, card_torusVertex, smul_eq_mul] at hhand
  refine ⟨hreg1, fun h2 ↦ ?_, by omega, ?_⟩
  · have := hreg1 (fun _ ↦ 0); have := h2 (fun _ ↦ 0); omega
  · rw [card_arcSet_toDigraph_of_regular _ 1 hreg1, card_torusVertex]; norm_num

private lemma pi_fin1_eq_const {α : Type*} (x : Fin 1 → α) : x = fun _ ↦ x 0 := by
  ext i; fin_cases i; rfl
private lemma cos_two_pi_mul_fin3 (m : Fin 3) :
    Real.cos (2 * Real.pi * (m : ℝ) / (3 : ℝ)) = if m = 0 then 1 else -1 / 2 := by
  have h2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  fin_cases m
  · simp
  · simpa using h2pi3
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_ofNat]
    have h4pi3 : 2 * Real.pi * (2 : ℝ) / 3 = -(2 * Real.pi / 3 - 2 * Real.pi) := by ring
    rw [h4pi3, Real.cos_neg, Real.cos_sub_two_pi, h2pi3]
private lemma sum_fin1_fin3 (f : (Fin 1 → Fin 3) → ℂ) :
    (∑ k : Fin 1 → Fin 3, f k) = f (fun _ ↦ 0) + f (fun _ ↦ 1) + f (fun _ ↦ 2) := by
  let e : Fin 3 ≃ (Fin 1 → Fin 3) := (Equiv.piUnique fun _ : Fin 1 ↦ Fin 3).symm
  have hk : ∀ m : Fin 3, e m = fun _ ↦ m := fun m ↦ by ext i; fin_cases i; rfl
  rw [← Equiv.sum_comp e, Fin.sum_univ_three, hk 0, hk 1, hk 2, add_assoc]
private lemma cos_sum_fin1_fin3 (m : Fin 3) :
    (∑ j : Fin 1, ((Real.cos (2 * Real.pi * ((fun _ : Fin 1 ↦ m) j : ℝ) / (3 : ℝ)) : ℝ) : ℂ)) =
      if m = 0 then 1 else -1 / 2 := by
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, cos_two_pi_mul_fin3]
  split_ifs <;> simp

/-- **Erratum 7b counterexample (Exponent $2d - 1$ vs $d - 1$, `main.tex:1127–1173`)**: on
$T^1_3$ ($d = 1, N = 3, \delta = 1, \beta = 1, u = 1/10$), the true exponent $d - 1 = 0$ gives
$G(1/10)^0 = 1$ and matches $\overline{\zeta}(\mathcal{A}, T^1_3, 1/10)^{-1}$, whereas the paper's
exponent $2d - 1 = 1$ introduces an extraneous factor $G(1/10) = 168/100 \neq 1$. -/
theorem erratum7_exponent_2d_minus_1 :
    let u : ℝ := 1 / 10
    torusPairPoly 1 1 (u : ℂ) = 168 / 100 ∧
      (torusPairPoly 1 1 (u : ℂ)) ^ (1 - 1) = 1 ∧
      (torusPairPoly 1 1 (u : ℂ)) ^ (2 * 1 - 1) = 168 / 100 ∧
      (torusPairPoly 1 1 (u : ℂ)) ^ (2 * 1 - 1) *
        Complex.exp (((1 : ℂ) / (3 : ℂ) ^ 1) *
          ∑ k : Fin 1 → Fin 3,
            Complex.log (torusVertexPoly 1 1 1 (u : ℂ)
              (∑ j : Fin 1, ((Real.cos (2 * Real.pi * (k j : ℝ) / (3 : ℝ)) : ℝ) : ℂ)))) ≠
      metzlerWalkZetaInv 1 3 1 1 (u : ℂ) := by
  intro u
  have hpair_val : torusPairPoly 1 1 (u : ℂ) = 168 / 100 := by
    simp only [torusPairPoly, u]; push_cast; norm_num
  have hvert_pos : ∀ k : Fin 1 → Fin 3,
      0 < (torusVertexPoly 1 1 1 (u : ℂ)
        (∑ j : Fin 1, ((Real.cos (2 * Real.pi * (k j : ℝ) / (3 : ℝ)) : ℝ) : ℂ))).re := by
    intro k; rw [pi_fin1_eq_const k, cos_sum_fin1_fin3]
    split_ifs <;> (simp only [torusVertexPoly, u]; push_cast; norm_num)
  have htrue := theorem6_finite_log_of_real_re_pos 1 3 le_rfl le_rfl 1 1 u
    (by rw [hpair_val]; norm_num) hvert_pos
  have hpow0 : (torusPairPoly 1 1 (u : ℂ)) ^ (1 - 1) = 1 := pow_zero _
  have hpow1 : (torusPairPoly 1 1 (u : ℂ)) ^ (2 * 1 - 1) = 168 / 100 := by simpa using hpair_val
  refine ⟨hpair_val, hpow0, hpow1, fun h ↦ ?_⟩
  rw [htrue, hpow0, hpow1, one_mul] at h
  have h1 : (168 / 100 : ℂ) = 1 :=
    mul_right_cancel₀ (Complex.exp_ne_zero _) (h.trans (one_mul _).symm)
  norm_num at h1

/-- **Erratum 7c counterexample (Missing $u$ factor and $\delta + 1$ typo, `main.tex:1127–1173`)**:
on $T^1_3$ ($d = 1, N = 3, \delta = 1, \beta = 2, u = 1/10$), the paper's printed pair polynomial
evaluates to $188/100$ instead of $192/100$, and its printed formula disagrees with
$\overline{\zeta}(\mathcal{A}, T^1_3, 1/10)^{-1}$. -/
theorem erratum7_typo_missing_u_and_delta_plus_1 :
    let u : ℝ := 1 / 10
    paperTorusPairPoly 1 2 (u : ℂ) = 188 / 100 ∧
      torusPairPoly 1 2 (u : ℂ) = 192 / 100 ∧
      paperTorusPairPoly 1 2 (u : ℂ) ≠ torusPairPoly 1 2 (u : ℂ) ∧
      paperTorusZetaInv 1 3 1 2 (u : ℂ) ≠ metzlerWalkZetaInv 1 3 1 2 (u : ℂ) := by
  intro u
  have hp_paper : paperTorusPairPoly 1 2 (u : ℂ) = 188 / 100 := by
    simp only [paperTorusPairPoly, u]; push_cast; norm_num
  have hp_true : torusPairPoly 1 2 (u : ℂ) = 192 / 100 := by
    simp only [torusPairPoly, u]; push_cast; norm_num
  have htv : ∀ m : Fin 3, torusVertexPoly 1 1 2 (u : ℂ)
      (∑ j : Fin 1, ((Real.cos (2 * Real.pi * ((fun _ : Fin 1 ↦ m) j : ℝ) / (3 : ℝ)) : ℝ) : ℂ)) =
      if m = 0 then 192 / 125 else 318 / 125 := fun m ↦ by
    rw [cos_sum_fin1_fin3]; split_ifs <;> (simp only [torusVertexPoly, u]; push_cast; norm_num)
  have hpv : ∀ m : Fin 3, paperTorusVertexPoly 1 1 2 (u : ℂ)
      (∑ j : Fin 1, ((Real.cos (2 * Real.pi * ((fun _ : Fin 1 ↦ m) j : ℝ) / (3 : ℝ)) : ℝ) : ℂ)) =
      if m = 0 then -571 / 125 else 689 / 125 := fun m ↦ by
    rw [cos_sum_fin1_fin3]; split_ifs <;> (simp only [paperTorusVertexPoly, u]; push_cast; norm_num)
  have hvert_pos : ∀ k : Fin 1 → Fin 3,
      0 < (torusVertexPoly 1 1 2 (u : ℂ)
        (∑ j : Fin 1, ((Real.cos (2 * Real.pi * (k j : ℝ) / (3 : ℝ)) : ℝ) : ℂ))).re := by
    intro k; rw [pi_fin1_eq_const k, htv]; split_ifs <;> norm_num
  have htrue := theorem6_finite_log_of_real_re_pos 1 3 le_rfl le_rfl 1 2 u
    (by rw [hp_true]; norm_num) hvert_pos
  have htrue_cube : 0 < ((metzlerWalkZetaInv 1 3 1 2 (u : ℂ)) ^ 3).re := by
    rw [htrue, hp_true, sum_fin1_fin3]; simp only [Nat.cast_ofNat]; rw [htv 0, htv 1, htv 2]
    simp only [pow_one, tsub_self, pow_zero, one_mul, ↓reduceIte, Fin.reduceEq,
      ← Complex.exp_nat_mul,
      show (↑(3 : ℕ) : ℂ) * (((1 : ℂ) / 3) *
        (Complex.log (192 / 125) + Complex.log (318 / 125) + Complex.log (318 / 125))) =
        Complex.log (192 / 125) + Complex.log (318 / 125) + Complex.log (318 / 125) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_log (by norm_num : (192 / 125 : ℂ) ≠ 0),
      Complex.exp_log (by norm_num : (318 / 125 : ℂ) ≠ 0)]; norm_num
  have hpaper_cube : ((paperTorusZetaInv 1 3 1 2 (u : ℂ)) ^ 3).re < 0 := by
    dsimp only [paperTorusZetaInv]; simp only [Nat.cast_ofNat, pow_one]
    rw [hp_paper, sum_fin1_fin3]; simp only
    rw [hpv 0, hpv 1, hpv 2, mul_pow, ← Complex.exp_nat_mul]
    simp only [↓reduceIte, Fin.reduceEq,
      show (↑(3 : ℕ) : ℂ) * (((1 : ℂ) / 3) *
        (Complex.log (-571 / 125) + Complex.log (689 / 125) + Complex.log (689 / 125))) =
        Complex.log (-571 / 125) + Complex.log (689 / 125) + Complex.log (689 / 125) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_log (by norm_num : (-571 / 125 : ℂ) ≠ 0),
      Complex.exp_log (by norm_num : (689 / 125 : ℂ) ≠ 0)]; norm_num
  refine ⟨hp_paper, hp_true, by rw [hp_paper, hp_true]; norm_num, fun heq ↦ ?_⟩
  have hcube := congrArg (fun z : ℂ ↦ (z ^ 3).re) heq; linarith

/-- **Erratum 7d counterexample (Pole and principal-logarithm branch cut, `main.tex:1133–1173`)**:
for $\delta = 1, \beta = 1$:
1. At $u = -1/2$, $G(-1/2) = 0$, so $\overline{\zeta}(\mathcal{A}, T^1_3, -1/2)^{-1} = 0$ and the
   walk-zeta function has a pole.
2. On $T^1_3$ at $u = -2$, $G(-2) = 21 \neq 0$ and the three Fourier mode polynomials take the
   values $+15, -75, -75$, so $\det(I_9 - (-2)\mathcal{A}) = 84375 > 0$ and
   $\overline{\zeta}(\mathcal{A}, T^1_3, -2)^{-1} = 84375^{1/3} > 0$, whereas the unguarded
   principal-logarithm formula picks up an $e^{2\pi i / 3}$ phase factor. -/
theorem erratum7_branch_cut_and_pole :
    torusPairPoly 1 1 ((-1 / 2 : ℝ) : ℂ) = 0 ∧
      metzlerWalkZetaInv 1 3 1 1 ((-1 / 2 : ℝ) : ℂ) = 0 ∧
      metzlerWalkZeta 1 3 1 1 ((-1 / 2 : ℝ) : ℂ) = 0 ∧
      torusPairPoly 1 1 ((-2 : ℝ) : ℂ) = 21 ∧
      metzlerWalkZetaInv 1 3 1 1 ((-2 : ℝ) : ℂ) = (84375 : ℂ) ^ ((1 : ℂ) / 3) ∧
      unguardedTorusZetaInv 1 3 1 1 ((-2 : ℝ) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / 3) * metzlerWalkZetaInv 1 3 1 1 ((-2 : ℝ) : ℂ) ∧
      unguardedTorusZetaInv 1 3 1 1 ((-2 : ℝ) : ℂ) ≠
        metzlerWalkZetaInv 1 3 1 1 ((-2 : ℝ) : ℂ) := by
  have hpole_pair : torusPairPoly 1 1 ((-1 / 2 : ℝ) : ℂ) = 0 := by
    simp only [torusPairPoly]; push_cast; norm_num
  let v3 : Fin 3 → (Fin 1 → ZMod 3) := fun i _ ↦ (i : ZMod 3)
  have hv0 : v3 0 0 = (0 : ZMod 3) := rfl; have hv1 : v3 1 0 = (1 : ZMod 3) := rfl
  have hv2 : v3 2 0 = (2 : ZMod 3) := rfl
  have hpi1_eq : ∀ u v : Fin 1 → ZMod 3, u = v ↔ u 0 = v 0 :=
    fun u v ↦ ⟨fun h ↦ congrFun h 0, fun h ↦ by ext j; fin_cases j; exact h⟩
  have hv_inj : ∀ i j : Fin 3, v3 i = v3 j ↔ i = j := fun i j ↦
    ⟨fun h ↦ by
      have h0 : (i : ZMod 3) = (j : ZMod 3) := congrFun h 0
      fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h0; decide),
     congrArg v3⟩
  have hz20 : ((2 : ZMod 3) = 0) = False := by decide
  have hz21 : ((2 : ZMod 3) = 1) = False := by decide
  have hz02 : ((0 : ZMod 3) = 2) = False := by decide
  have hz12 : ((1 : ZMod 3) = 2) = False := by decide
  have hadj_iff : ∀ u v : Fin 1 → ZMod 3, (torusGraph 1 3).Adj u v ↔ u ≠ v := by
    intro u v; refine ⟨fun ⟨_, _, hne⟩ ↦ hne.symm, fun hne ↦ ⟨0, ?_, hne.symm⟩⟩
    have h0 : u 0 ≠ v 0 := fun h ↦ hne (by ext i; fin_cases i; exact h)
    have hcases : v 0 = u 0 + 1 ∨ v 0 = u 0 - 1 := by
      generalize hx : u 0 = x, hy : v 0 = y at h0
      fin_cases x <;> fin_cases y
      all_goals first | exact False.elim (h0 rfl) | (left; rfl) | (right; rfl)
    rcases hcases with h1 | h2
    · exact Or.inl (by ext i; fin_cases i; simp [h1])
    · exact Or.inr (by ext i; fin_cases i; simp [h2])
  let wVert : (Fin 1 → ZMod 3) → ℂ := fun x ↦
    if x 0 = 0 then 1 else if x 0 = 1 then -1 else 0
  let wPair : (Fin 1 → ZMod 3) → (Fin 1 → ZMod 3) → ℂ := fun u v ↦
    if u 0 = 0 ∧ v 0 = 1 then 1 else if u 0 = 1 ∧ v 0 = 0 then -1 else 0
  let wArc : (torusGraph 1 3).toDigraph.arcSet → ℂ := fun a ↦ wPair a.1.1 a.1.2
  let w : (Fin 1 → ZMod 3) ⊕ (torusGraph 1 3).toDigraph.arcSet → ℂ := Sum.elim wVert wArc
  have hw_ne : w ≠ 0 := by
    intro h0; have hval := congrFun h0 (Sum.inl (fun _ ↦ 0)); simp [w, wVert] at hval
  have sum_arcSet : ∀ g : (Fin 1 → ZMod 3) → (Fin 1 → ZMod 3) → ℂ,
      (∑ a : (torusGraph 1 3).toDigraph.arcSet, g a.1.1 a.1.2) =
        ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then g (v3 i) (v3 j) else 0 := by
    intro g
    let S_arc := Finset.univ.filter (fun p : (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) ↦
      (torusGraph 1 3).Adj p.1 p.2)
    let S_idx := Finset.univ.filter (fun ij : Fin 3 × Fin 3 ↦ ij.1 ≠ ij.2)
    have hsub :
        (∑ a : (torusGraph 1 3).toDigraph.arcSet, g a.1.1 a.1.2) = ∑ p ∈ S_arc, g p.1 p.2 :=
      Finset.sum_nbij (fun a ↦ a.1)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hbij :
        ∑ ij ∈ S_idx, g (v3 ij.1) (v3 ij.2) = ∑ p ∈ S_arc, g p.1 p.2 :=
      Finset.sum_nbij (fun ij : Fin 3 × Fin 3 ↦ (v3 ij.1, v3 ij.2))
        (fun ij hij ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj_iff _ _).mpr
          (fun h ↦ (Finset.mem_filter.mp hij).2 ((hv_inj _ _).mp h))⟩)
        (fun _ _ _ _ h ↦ Prod.ext ((hv_inj _ _).mp (Prod.mk.inj h).1)
          ((hv_inj _ _).mp (Prod.mk.inj h).2))
        (fun p hp ↦ by
          have hadj : p.1 ≠ p.2 := (hadj_iff p.1 p.2).mp (Finset.mem_filter.mp hp).2
          refine ⟨(p.1 0, p.2 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hadj ?_⟩, ?_⟩
          · ext k; fin_cases k; exact h
          · ext k <;> fin_cases k <;> rfl)
        (fun _ _ ↦ rfl)
    rw [hsub, ← hbij, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hpole_det :
      ((1 : Matrix _ _ ℂ) -
        ((-1 / 2 : ℝ) : ℂ) • sisMetzlerMatrix (torusGraph 1 3).toDigraph
          (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ))).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, ?_⟩
    ext i; rcases i with x | a
    · have hx_eq : x = v3 (x 0) := by ext j; fin_cases j; rfl
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr,
        Sum.inl.injEq, reduceCtorEq, ↓reduceIte, zero_sub, sisMetzlerMatrix_def,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.neg_apply, recoveryMatrix_def,
        diagonal_apply, headIncidenceMatrix_mul_arcInfectionDiag, Pi.zero_apply]
      have hterm_x : ∀ a₁ : Fin 1 → ZMod 3,
          ((if x = a₁ then (1 : ℂ) else 0) -
            ((-1 / 2 : ℝ) : ℂ) * -(if x = a₁ then (1 : ℂ) else 0)) * wVert a₁ =
          if a₁ = x then (1 / 2 : ℂ) * wVert a₁ else 0 := fun a₁ ↦ by
        by_cases h : a₁ = x
        · subst h; simp only [↓reduceIte]; push_cast; ring
        · have h' : x ≠ a₁ := Ne.symm h
          simp only [h, h', ↓reduceIte]; ring
      simp_rw [hterm_x]; rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
      dsimp only [wArc]
      rw [sum_arcSet (fun u v ↦
        -(((-1 / 2 : ℝ) : ℂ) * if v = x then (1 : ℂ) else 0) * wPair u v), hx_eq]
      generalize hx0 : x 0 = m
      fin_cases m <;>
        (simp only [Fin.sum_univ_three, Fin.reduceFinMk, hpi1_eq]
         dsimp only [wVert, wPair]
         rw [hv0, hv1, hv2]
         simp only [zero_ne_one, one_ne_zero, hz20, hz21, hz02, hz12, and_false, and_self,
           and_true, ↓reduceIte]
         norm_num)
    · have hu_eq : a.1.1 = v3 (a.1.1 0) := by ext j; fin_cases j; rfl
      have hv_eq : a.1.2 = v3 (a.1.2 0) := by ext j; fin_cases j; rfl
      have huv : a.1.1 0 ≠ a.1.2 0 := fun h ↦
        (torusGraph 1 3).isLoopless_toDigraph.ne_of_adj a.2
          (hu_eq.trans ((congrArg v3 h).trans hv_eq.symm))
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr,
        Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_sub, sisMetzlerMatrix_def,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        arcTargetRecovDiag_mul_transpose_tailIncidenceMatrix,
        transpose_nonBacktrackingMatrix_mul_arcInfectionDiag, Subtype.ext_iff, Pi.zero_apply]
      simp only [arcInfectionDiag_def, arcOriginRecovDiag_def, arcTargetRecovDiag_def,
        diagonal_apply, Subtype.ext_iff]
      have hterm_v : ∀ a₁ : Fin 1 → ZMod 3,
          -(((-1 / 2 : ℝ) : ℂ) * if a.1.1 = a₁ then (1 : ℂ) else 0) * wVert a₁ =
          if a₁ = a.1.1 then (1 / 2 : ℂ) * wVert a₁ else 0 := fun a₁ ↦ by
        by_cases h : a₁ = a.1.1
        · subst h; simp only [↓reduceIte]; push_cast; ring
        · have h' : a.1.1 ≠ a₁ := Ne.symm h
          simp only [h, h', ↓reduceIte]; ring
      simp_rw [hterm_v]; rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
      dsimp only [wArc]
      have ha_pair : a.1 = (v3 (a.1.1 0), v3 (a.1.2 0)) := Prod.ext hu_eq hv_eq
      rw [sum_arcSet (fun u v ↦
        ((if a.1 = (u, v) then (1 : ℂ) else 0) -
          ((-1 / 2 : ℝ) : ℂ) *
            ((if v = a.1.1 ∧ a.1 ≠ (v, u) then (1 : ℂ) else 0) -
              (if a.1 = (u, v) then 1 else 0) - (if a.1 = (u, v) then 1 else 0) -
              (if a.1 = (u, v) then 1 else 0))) * wPair u v), ha_pair]
      generalize hz1 : a.1.1 0 = z1, hz2 : a.1.2 0 = z2 at huv ⊢
      fin_cases z1 <;> fin_cases z2 <;>
        first | exact False.elim (huv rfl) |
          (simp only [Fin.sum_univ_three, Fin.reduceFinMk, ne_eq, Prod.mk.injEq, hpi1_eq]
           dsimp only [wVert, wPair]
           rw [hv0, hv1, hv2]
           simp only [eq_self, zero_ne_one, one_ne_zero, hz20, hz21, hz02, hz12,
             and_false, and_self, and_true, not_false_eq_true, ↓reduceIte]
           norm_num)
  have hpole_zetaInv : metzlerWalkZetaInv 1 3 1 1 ((-1 / 2 : ℝ) : ℂ) = 0 := by
    rw [metzlerWalkZetaInv_of_neZero]; simp only [Complex.ofReal_one]
    rw [hpole_det, Complex.zero_cpow (by norm_num)]
  have hm2_pair : torusPairPoly 1 1 ((-2 : ℝ) : ℂ) = 21 := by
    simp only [torusPairPoly]; push_cast; norm_num
  have hmv : ∀ m : Fin 3, torusVertexPoly 1 1 1 ((-2 : ℝ) : ℂ)
      (∑ j : Fin 1, ((Real.cos (2 * Real.pi * ((fun _ : Fin 1 ↦ m) j : ℝ) / (3 : ℝ)) : ℝ) : ℂ)) =
      if m = 0 then 15 else -75 := fun m ↦ by
    rw [cos_sum_fin1_fin3]; split_ifs <;> (simp only [torusVertexPoly]; push_cast; norm_num)
  have hm2_det :
      ((1 : Matrix _ _ ℂ) -
        ((-2 : ℝ) : ℂ) • sisMetzlerMatrix (torusGraph 1 3).toDigraph
          (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ))).det = 84375 := by
    have hdet := det_one_sub_smul_sisMetzlerMatrix_torusGraph 1 3 le_rfl le_rfl 1 1 ((-2 : ℝ) : ℂ)
      (by rw [hm2_pair]; norm_num)
    simp only [Complex.ofReal_one, hm2_pair] at hdet; rw [hdet]
    let e : Fin 3 ≃ (Fin 1 → Fin 3) := (Equiv.piUnique fun _ : Fin 1 ↦ Fin 3).symm
    have hk : ∀ m : Fin 3, e m = fun _ ↦ m := fun m ↦ by ext i; fin_cases i; rfl
    rw [← Equiv.prod_comp e, Fin.prod_univ_three]
    simp only [Nat.cast_ofNat]; rw [hk 0, hk 1, hk 2, hmv 0, hmv 1, hmv 2]; norm_num
  have hm2_zetaInv : metzlerWalkZetaInv 1 3 1 1 ((-2 : ℝ) : ℂ) = (84375 : ℂ) ^ ((1 : ℂ) / 3) := by
    rw [metzlerWalkZetaInv_of_neZero]; simp only [Complex.ofReal_one]
    rw [hm2_det]; push_cast; norm_num
  have hm2_unguarded :
      unguardedTorusZetaInv 1 3 1 1 ((-2 : ℝ) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / 3) * metzlerWalkZetaInv 1 3 1 1 ((-2 : ℝ) : ℂ) := by
    rw [hm2_zetaInv]; dsimp only [unguardedTorusZetaInv]
    simp only [Nat.cast_ofNat, pow_one]; rw [hm2_pair, sum_fin1_fin3]; simp only
    rw [hmv 0, hmv 1, hmv 2]; simp only [tsub_self, pow_zero, one_mul, ↓reduceIte, Fin.reduceEq]
    have hlog_neg75 : Complex.log (-75 : ℂ) = Complex.log (75 : ℂ) + (Real.pi : ℂ) * Complex.I := by
      rw [show (-75 : ℂ) = ((75 : ℝ) : ℂ) * (-1 : ℂ) by push_cast; norm_num,
        Complex.log_mul (by norm_num) (by norm_num)
          (by rw [Complex.arg_ofReal_of_nonneg (by norm_num), Complex.arg_neg_one, zero_add]
              exact ⟨neg_lt_self Real.pi_pos, le_rfl⟩), Complex.log_neg_one]
      push_cast; rfl
    have hlog_84375 :
        Complex.log (15 : ℂ) + (Complex.log (75 : ℂ) + (Real.pi : ℂ) * Complex.I) +
          (Complex.log (75 : ℂ) + (Real.pi : ℂ) * Complex.I) =
        Complex.log (84375 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
      have hreal : Real.log 15 + Real.log 75 + Real.log 75 = Real.log 84375 := by
        rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hcast : ((Real.log 15 + Real.log 75 + Real.log 75 : ℝ) : ℂ) =
          ((Real.log 84375 : ℝ) : ℂ) := congrArg _ hreal
      push_cast at hcast
      rw [Complex.ofReal_log (by norm_num), Complex.ofReal_log (by norm_num),
        Complex.ofReal_log (by norm_num)] at hcast
      norm_num at hcast; linear_combination hcast
    rw [hlog_neg75, Complex.cpow_def_of_ne_zero (by norm_num : (84375 : ℂ) ≠ 0), hlog_84375,
      show ((1 : ℂ) / 3) * (Complex.log (84375 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * Complex.I / 3 + Complex.log (84375 : ℂ) * ((1 : ℂ) / 3) by ring,
      Complex.exp_add]
  have hexp_ne_one : Complex.exp (2 * Real.pi * Complex.I / 3) ≠ 1 := by
    intro h1; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm' : (1 : ℂ) = (3 : ℂ) * (m : ℂ) := by
      have hmul : (2 : ℂ) * Real.pi * Complex.I / 3 * 3 =
          ((m : ℂ) * (2 * Real.pi * Complex.I)) * 3 := by rw [hm]
      exact mul_right_cancel₀ h2pi (by linear_combination hmul)
    have hmint : (1 : ℤ) = 3 * m := by exact_mod_cast hm'
    omega
  refine ⟨hpole_pair, hpole_zetaInv, by rw [metzlerWalkZeta, hpole_zetaInv, _root_.inv_zero],
    hm2_pair, hm2_zetaInv, hm2_unguarded, fun h ↦ ?_⟩
  rw [hm2_unguarded, hm2_zetaInv] at h
  have hne0 : ((84375 : ℂ) ^ ((1 : ℂ) / 3)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  exact hexp_ne_one (mul_right_cancel₀ hne0 (h.trans (one_mul _).symm))

end Erratum7

/-! ### 6. Joint Intended-Domain Non-Vacuity Witness on $T^2_3$ -/
section JointNonVacuity
/-- **Joint intended-domain non-vacuity witness on $T^2_3$**: for $d = 2, N = 3$, $\delta = 1 > 0$,
$\beta = 2 > 0$, and $u = 1/20$:
1. $T^2_3$ has $9$ vertices, is $4$-regular, has $18$ undirected edges, and has $36$ symmetric arcs.
2. $(T^2_3).\mathrm{toDigraph}$ is loopless and the $45 \times 45$ SIS matrix $\mathcal{A}$ is
   Metzler (`Matrix.IsMetzler`).
3. Every denominator $1 + \gamma_e u$ and $G_e(u)$ is nonzero, so Theorem 5
   (`det_one_sub_smul_sisMetzlerMatrix`) applies.
4. $G(u) > 0$ and every Fourier mode polynomial $V_2(1, 2, u, \sum_{j=1}^2 \cos(2\pi k_j / 3)) > 0$,
   so Theorem 6 (`theorem6_finite_log_of_real_re_pos`) applies simultaneously and agrees with
   Theorem 5 and $\overline{\zeta}(\mathcal{A}, T^2_3, 1/20)^{-1}$. -/
theorem joint_nonvacuity_torus2_3 :
    let G := torusGraph 2 3; let D := G.toDigraph
    let δ : ℝ := 1; let β : ℝ := 2; let u : ℝ := 1 / 20
    Fintype.card (Fin 2 → ZMod 3) = 9 ∧ G.Connected ∧ G.IsRegularOfDegree (2 * 2) ∧
      #G.edgeFinset = 18 ∧ Fintype.card D.arcSet = 36 ∧ D.IsLoopless ∧
      (sisMetzlerMatrix D (fun _ ↦ δ) (fun _ ↦ β)).IsMetzler ∧
      (∀ e : D.arcSet, 1 + arcGamma D (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) e * (u : ℂ) ≠ 0) ∧
      (∀ (e : D.arcSet) (hrev : D.Adj e.1.2 e.1.1),
        arcPairPoly D (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) e hrev (u : ℂ) ≠ 0) ∧
      0 < (torusPairPoly δ β (u : ℂ)).re ∧
      (∀ k : Fin 2 → Fin 3,
        0 < (torusVertexPoly 2 δ β (u : ℂ)
          (∑ j : Fin 2, ((Real.cos (2 * Real.pi * (k j : ℝ) / (3 : ℝ)) : ℝ) : ℂ))).re) ∧
      metzlerWalkZetaInv 2 3 δ β (u : ℂ) =
        ((∏ e ∈ asymArcs D, (1 + arcGamma D (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) e * (u : ℂ))) *
          (∏ p ∈ symArcPairs D, pairPoly D (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) (u : ℂ) p) *
          (1 + (u : ℂ) • recoveryMatrix (fun _ ↦ (δ : ℂ)) -
            (u : ℂ) • asymAdjMatrix D (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) (u : ℂ) -
            (u : ℂ) • symAdjMatrix D (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) (u : ℂ) +
            (u : ℂ) ^ 2 • symReturnDiag D (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) (u : ℂ)).det) ^
          ((1 : ℂ) / (3 : ℂ) ^ 2) ∧
      metzlerWalkZetaInv 2 3 δ β (u : ℂ) =
        (torusPairPoly δ β (u : ℂ)) ^ (2 - 1) *
          Complex.exp (((1 : ℂ) / (3 : ℂ) ^ 2) *
            ∑ k : Fin 2 → Fin 3,
              Complex.log (torusVertexPoly 2 δ β (u : ℂ)
                (∑ j : Fin 2, ((Real.cos (2 * Real.pi * (k j : ℝ) / (3 : ℝ)) : ℝ) : ℂ)))) := by
  intro G D δ β u
  have hγ : ∀ e : D.arcSet,
      1 + arcGamma D (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) e * (u : ℂ) ≠ 0 := fun _ ↦ by
    simp only [arcGamma_def, δ, β, u]; push_cast; norm_num
  have hG : ∀ (e : D.arcSet) (hrev : D.Adj e.1.2 e.1.1),
      arcPairPoly D (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) e hrev (u : ℂ) ≠ 0 := fun _ _ ↦ by
    rw [arcPairPoly_torusGraph_eq]; simp only [torusPairPoly, δ, β, u]; push_cast; norm_num
  have hpair_pos : 0 < (torusPairPoly δ β (u : ℂ)).re := by
    simp only [torusPairPoly, δ, β, u]; push_cast; norm_num
  have hvert_pos : ∀ k : Fin 2 → Fin 3,
      0 < (torusVertexPoly 2 δ β (u : ℂ)
        (∑ j : Fin 2, ((Real.cos (2 * Real.pi * (k j : ℝ) / (3 : ℝ)) : ℝ) : ℂ))).re := by
    intro k; rw [Fin.sum_univ_two]; simp only [cos_two_pi_mul_fin3]
    rcases k 0 with ⟨_ | _ | _ | a, ha⟩ <;> rcases k 1 with ⟨_ | _ | _ | b, hb⟩ <;>
      first | omega | (simp only [Fin.mk_eq_zero, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, torusVertexPoly, δ, β, u]; push_cast; norm_num)
  refine ⟨by rw [card_torusVertex]; norm_num, connected_torusGraph 2 3,
    isRegularOfDegree_torusGraph 2 3 le_rfl,
    by rw [card_edgeFinset_torusGraph 2 3 le_rfl]; norm_num,
    by rw [card_arcSet_torusGraph_toDigraph 2 3 le_rfl]; norm_num, G.isLoopless_toDigraph,
    isMetzler_sisMetzlerMatrix D (fun _ ↦ by norm_num [δ]) (fun _ ↦ by norm_num [β]),
    hγ, hG, hpair_pos, hvert_pos, ?_,
    theorem6_finite_log_of_real_re_pos 2 3 (by omega) le_rfl δ β u hpair_pos hvert_pos⟩
  rw [metzlerWalkZetaInv_of_neZero, det_one_sub_smul_sisMetzlerMatrix G.isLoopless_toDigraph
    (fun _ ↦ (δ : ℂ)) (fun _ ↦ (β : ℂ)) (u : ℂ) hγ hG]; push_cast; rfl
end JointNonVacuity
end Papers.arxiv_2205_00457
