module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André Pedroso Kowacs, "Exponential Taylor Series", arXiv:2212.03171 (v5),
https://arxiv.org/abs/2212.03171. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_03171.Operators
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Multi-Dimensional Exponential Differential Operators and Boxes (`arXiv:2212.03171v5`)

This module proves the recursion, directional-derivative, open-domain $C^k$/$C^\infty$ regularity,
Schwarz-type commutativity, and last-coordinate slicing identities for the coordinate and
multi-index $\lambda$-exponential differential operators $D_{x_i}^{\lambda,(j)}$ and
$D^{\lambda,(\gamma)}$, together with splitting and norm bounds for exponential monomials
$(e^{\lambda x} - 1)^\gamma$, compactness and contraction properties of coordinate boxes
$Q(x, \tilde{x})$, and cardinality and recursive decompositions of multi-index degree finsets.

## Source correspondence

- `main.tex` (`arXiv:2212.03171v5`):
  - Definition 3 & Theorem 3 setup (lines 201–222): `coordExpDeriv_succ_apply`,
    `coordExpDeriv_one_apply_of_differentiableAt`, `contDiffOn_coordExpDeriv`,
    `contDiffOn_coordExpDeriv_infty`, `contDiffOn_coordExpDeriv_top`, `coordExpDeriv_comm`,
    `contDiffOn_multiExpDeriv`, `contDiffOn_multiExpDeriv_infty`,
    `contDiffOn_multiExpDeriv_top`, `multiExpDeriv_snoc_zero_apply`,
    `iterExpDeriv_multiExpDeriv_snoc_zero`, `multiIndex_degree_snoc`,
    `multiIndex_factorial_snoc`, `expSubOneMonomial_snoc`, `expSubOneMonomial_snoc_zero`,
    `expSubOneMonomial_sub_snoc`, `norm_expSubOneMonomial_le`, `mem_coordBox_iff`,
    `coordBox_eq_univ_pi`, `coordBox_comm`, `isCompact_coordBox`, `left_mem_coordBox`,
    `right_mem_coordBox`, `nonempty_coordBox`, `snoc_mem_coordBox`,
    `norm_sub_right_le_of_mem_coordBox`, `card_multiDegEqFinset_le`,
    `sum_multiDegLtFinset_succ`, `sum_multiDegEqFinset_succ`.
-/

namespace Papers.arxiv_2212_03171

public section

open Filter Finset Function Set
open scoped ContDiff Topology

noncomputable section

/-! ### 1. Coordinate and multi-index exponential differential operators -/

section MultiDimOperators

/-- Step decomposition $D_{x_i}^{\lambda,(j+1)} a(x) = D_{x_i}^{\lambda,(1)}(D_{x_i}^{\lambda,(j)}
a)(x) - j\, D_{x_i}^{\lambda,(j)} a(x)$. -/
theorem coordExpDeriv_succ_apply {n : ℕ} (lam : ℂ) (i : Fin n) (j : ℕ)
    (a : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    coordExpDeriv lam i (j + 1) a x =
      coordExpDeriv lam i 1 (coordExpDeriv lam i j a) x - (j : ℂ) * coordExpDeriv lam i j a x := by
  have hslice : (fun s : ℝ ↦ coordExpDeriv lam i j a (Function.update x i s)) =
      iterExpDeriv lam j (fun t : ℝ ↦ a (Function.update x i t)) := by
    ext s; simp [coordExpDeriv_def]
  rw [coordExpDeriv_def, iterExpDeriv_succ_apply, coordExpDeriv_def (j := 1),
    iterExpDeriv_one_apply, hslice, coordExpDeriv_def]

/-- If $a : (\mathrm{Fin}\, n \to \mathbb{R}) \to \mathbb{C}$ is differentiable over $\mathbb{R}$
at $x$, then $D_{x_i}^{\lambda,(1)} a(x) = \frac{1}{\lambda} (da)_x(e_i)$. -/
theorem coordExpDeriv_one_apply_of_differentiableAt {n : ℕ} (lam : ℂ) (i : Fin n)
    {a : (Fin n → ℝ) → ℂ} {x : Fin n → ℝ} (ha : DifferentiableAt ℝ a x) :
    coordExpDeriv lam i 1 a x = (1 / lam) * fderiv ℝ a x (Pi.single i 1) := by
  rw [coordExpDeriv_def, iterExpDeriv_one_apply]
  have hupd : (fun t : ℝ ↦ Function.update x i t) =
      fun t : ℝ ↦ x + (t - x i) • Pi.single i (1 : ℝ) := by
    ext t m
    by_cases hm : m = i
    · subst hm; simp
    · simp [hm]
  have hlin : HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
    rw [hupd]
    simpa using (((hasDerivAt_id (x i)).sub_const (x i)).smul_const
      (Pi.single i (1 : ℝ))).const_add x
  have hbase : HasFDerivAt a (fderiv ℝ a x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact ha.hasFDerivAt
  have hderiv : deriv (a ∘ Function.update x i) (x i) = fderiv ℝ a x (Pi.single i 1) :=
    (hbase.comp_hasDerivAt (x i) hlin).deriv
  exact congrArg ((1 / lam) * ·) hderiv

private lemma eventuallyEq_coordExpDeriv_apply {n : ℕ} {lam : ℂ} {i : Fin n} {j : ℕ}
    {a b : (Fin n → ℝ) → ℂ} {x : Fin n → ℝ} (h : a =ᶠ[𝓝 x] b) :
    coordExpDeriv lam i j a x = coordExpDeriv lam i j b x := by
  have hcont : ContinuousAt (fun t : ℝ ↦ Function.update x i t) (x i) := by
    refine continuousAt_pi.mpr fun m ↦ ?_
    by_cases hm : m = i
    · subst hm; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hm]; exact continuousAt_const
  have hslice : (fun t : ℝ ↦ a (Function.update x i t)) =ᶠ[𝓝 (x i)]
      fun t : ℝ ↦ b (Function.update x i t) := by
    have hx : Function.update x i (x i) = x := Function.update_eq_self i x
    exact hcont.eventually (hx ▸ h)
  exact iterExpDeriv_eventuallyEq_apply hslice

private lemma contDiffOn_coordExpDeriv_one {n k : ℕ} {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ}
    (ha : ContDiffOn ℝ k a U) (hU : IsOpen U) (lam : ℂ) (i : Fin n) (hk : 1 ≤ k) :
    ContDiffOn ℝ ((k - 1 : ℕ)) (coordExpDeriv lam i 1 a) U := by
  have hle : ((k - 1 : ℕ) : ℕ∞ω) + 1 ≤ (k : ℕ∞ω) := by
    exact_mod_cast (by omega : (k - 1) + 1 ≤ k)
  let ev : ((Fin n → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))
  have hmain : ContDiffOn ℝ ((k - 1 : ℕ))
      (fun x ↦ (1 / lam) * ev (fderiv ℝ a x)) U :=
    contDiffOn_const.mul (ev.contDiff.comp_contDiffOn (ha.fderiv_of_isOpen hU hle))
  refine hmain.congr fun x hx ↦ ?_
  have hdiff : DifferentiableAt ℝ a x :=
    (ha.contDiffAt (hU.mem_nhds hx)).differentiableAt (by exact_mod_cast (by omega : k ≠ 0))
  exact coordExpDeriv_one_apply_of_differentiableAt lam i hdiff

/-- Open-domain $C^k$ regularity preservation for `coordExpDeriv`: if $U$ is open, $j \le k$, and
$a \in C^k(U)$, then $D_{x_i}^{\lambda,(j)} a \in C^{k - j}(U)$. -/
theorem contDiffOn_coordExpDeriv {n k j : ℕ} {U : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ k a U) (hU : IsOpen U) (lam : ℂ) (i : Fin n)
    (hjk : j ≤ k) : ContDiffOn ℝ ((k - j : ℕ)) (coordExpDeriv lam i j a) U := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    have ihj : ContDiffOn ℝ ((k - j : ℕ)) (coordExpDeriv lam i j a) U :=
      ih (Nat.le_of_succ_le hjk)
    have h1 := contDiffOn_coordExpDeriv_one ihj hU lam i (by omega)
    have hsub : k - j - 1 = k - (j + 1) := by omega
    rw [hsub] at h1
    have hle : ((k - (j + 1) : ℕ) : ℕ∞ω) ≤ ((k - j : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : k - (j + 1) ≤ k - j)
    exact (h1.sub (contDiffOn_const.mul (ihj.of_le hle))).congr fun x _ ↦
      coordExpDeriv_succ_apply lam i j a x

/-- Open-domain $C^\infty$ regularity preservation for `coordExpDeriv`. -/
theorem contDiffOn_coordExpDeriv_infty {n : ℕ} {U : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ ∞ a U) (hU : IsOpen U) (lam : ℂ) (i : Fin n)
    (j : ℕ) : ContDiffOn ℝ ∞ (coordExpDeriv lam i j a) U := by
  rw [contDiffOn_infty] at ha ⊢
  intro m
  simpa using contDiffOn_coordExpDeriv (ha (m + j)) hU lam i (Nat.le_add_left j m)

/-- Open-domain `ContDiffOn ℝ ⊤` regularity preservation for `coordExpDeriv`. -/
theorem contDiffOn_coordExpDeriv_top {n : ℕ} {U : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ ⊤ a U) (hU : IsOpen U) (lam : ℂ) (i : Fin n)
    (j : ℕ) : ContDiffOn ℝ ⊤ (coordExpDeriv lam i j a) U := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    let ev : ((Fin n → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))
    have h1 : ContDiffOn ℝ ⊤
        (fun x ↦ (1 / lam) * ev (fderiv ℝ (coordExpDeriv lam i j a) x)) U :=
      contDiffOn_const.mul (ev.contDiff.comp_contDiffOn (ih.fderiv_of_isOpen hU (by simp)))
    have h1' : ContDiffOn ℝ ⊤ (coordExpDeriv lam i 1 (coordExpDeriv lam i j a)) U := by
      refine h1.congr fun x hx ↦ ?_
      have hdiff : DifferentiableAt ℝ (coordExpDeriv lam i j a) x :=
        (ih.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      exact coordExpDeriv_one_apply_of_differentiableAt lam i hdiff
    exact (h1'.sub (contDiffOn_const.mul ih)).congr fun x _ ↦
      coordExpDeriv_succ_apply lam i j a x

private lemma coordExpDeriv_const_mul {n : ℕ} (lam : ℂ) (i : Fin n) (j : ℕ) (c : ℂ)
    (a : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    coordExpDeriv lam i j (fun y ↦ c * a y) x = c * coordExpDeriv lam i j a x :=
  iterExpDeriv_const_mul lam j c (fun t ↦ a (Function.update x i t)) (x i)

private lemma coordExpDeriv_sub_of_contDiffOn {n k j : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (lam : ℂ) (i : Fin n) (hjk : j ≤ k)
    {a b : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ k a U) (hb : ContDiffOn ℝ k b U)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    coordExpDeriv lam i j (a - b) x = coordExpDeriv lam i j a x - coordExpDeriv lam i j b x := by
  have hupd : ContDiff ℝ k (fun t : ℝ ↦ Function.update x i t) := by
    refine contDiff_pi.mpr fun m ↦ ?_
    by_cases hm : m = i
    · subst hm; simp only [Function.update_self]; exact contDiff_fun_id
    · simp only [Function.update_of_ne hm]; exact contDiff_const
  have hxa : ContDiffAt ℝ j (fun t : ℝ ↦ a (Function.update x i t)) (x i) := by
    have h1 : ContDiffAt ℝ k a (Function.update x i (x i)) := by
      rw [Function.update_eq_self]; exact ha.contDiffAt (hU.mem_nhds hx)
    exact (h1.comp (x i) hupd.contDiffAt).of_le (by exact_mod_cast hjk)
  have hxb : ContDiffAt ℝ j (fun t : ℝ ↦ b (Function.update x i t)) (x i) := by
    have h1 : ContDiffAt ℝ k b (Function.update x i (x i)) := by
      rw [Function.update_eq_self]; exact hb.contDiffAt (hU.mem_nhds hx)
    exact (h1.comp (x i) hupd.contDiffAt).of_le (by exact_mod_cast hjk)
  exact iterExpDeriv_sub lam hxa hxb

private lemma coordExpDeriv_one_comm {n k : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (lam : ℂ) (i i' : Fin n) (hk : 2 ≤ k) {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ k a U)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    coordExpDeriv lam i 1 (coordExpDeriv lam i' 1 a) x =
      coordExpDeriv lam i' 1 (coordExpDeriv lam i 1 a) x := by
  have compute (p q : Fin n) :
      coordExpDeriv lam p 1 (coordExpDeriv lam q 1 a) x =
        (1 / lam) * ((1 / lam) * fderiv ℝ (fderiv ℝ a) x (Pi.single p 1) (Pi.single q 1)) := by
    have hq_cd : ContDiffOn ℝ ((k - 1 : ℕ)) (coordExpDeriv lam q 1 a) U :=
      contDiffOn_coordExpDeriv ha hU lam q (by omega)
    have hq_diff : DifferentiableAt ℝ (coordExpDeriv lam q 1 a) x :=
      (hq_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt
        (by exact_mod_cast (by omega : k - 1 ≠ 0))
    rw [coordExpDeriv_one_apply_of_differentiableAt lam p hq_diff]
    let evq : ((Fin n → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single q 1)
    have hev : coordExpDeriv lam q 1 a =ᶠ[𝓝 x] fun y ↦ (1 / lam) * evq (fderiv ℝ a y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hay : DifferentiableAt ℝ a y :=
        (ha.contDiffAt (hU.mem_nhds hy)).differentiableAt (by exact_mod_cast (by omega : k ≠ 0))
      exact coordExpDeriv_one_apply_of_differentiableAt lam q hay
    have hfa_cd : ContDiffAt ℝ 2 a x :=
      (ha.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hk)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ a) x :=
      (hfa_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hmul : HasFDerivAt (fun y ↦ (1 / lam) * evq (fderiv ℝ a y))
        ((1 / lam) • (evq.comp (fderiv ℝ (fderiv ℝ a) x))) x :=
      (evq.hasFDerivAt.comp x hfd_diff.hasFDerivAt).const_mul (1 / lam)
    rw [hev.fderiv_eq, hmul.fderiv]
    rfl
  have hfa_cd : ContDiffAt ℝ 2 a x :=
    (ha.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hk)
  have hsymm : IsSymmSndFDerivAt ℝ a x := hfa_cd.isSymmSndFDerivAt (by simp)
  rw [compute i i', compute i' i, hsymm.eq (Pi.single i 1) (Pi.single i' 1)]

private lemma coordExpDeriv_comm_one_right {n k r : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (lam : ℂ) (i i' : Fin n) (hrk : r + 1 ≤ k) {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ k a U)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    coordExpDeriv lam i r (coordExpDeriv lam i' 1 a) x =
      coordExpDeriv lam i' 1 (coordExpDeriv lam i r a) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    have hf_cd : ContDiffOn ℝ ((k - r : ℕ)) (coordExpDeriv lam i r a) U :=
      contDiffOn_coordExpDeriv ha hU lam i (by omega)
    have hev_on_U : coordExpDeriv lam i r (coordExpDeriv lam i' 1 a) =ᶠ[𝓝 x]
        coordExpDeriv lam i' 1 (coordExpDeriv lam i r a) := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih (by omega) hy
    have hlhs : coordExpDeriv lam i (r + 1) (coordExpDeriv lam i' 1 a) x =
        coordExpDeriv lam i 1 (coordExpDeriv lam i' 1 (coordExpDeriv lam i r a)) x -
          (r : ℂ) * coordExpDeriv lam i' 1 (coordExpDeriv lam i r a) x := by
      rw [coordExpDeriv_succ_apply, eventuallyEq_coordExpDeriv_apply hev_on_U, ih (by omega) hx]
    have hsucc_eq : coordExpDeriv lam i (r + 1) a =
        coordExpDeriv lam i 1 (coordExpDeriv lam i r a) -
          fun y ↦ (r : ℂ) * coordExpDeriv lam i r a y :=
      funext fun y ↦ coordExpDeriv_succ_apply lam i r a y
    have h1_cd : ContDiffOn ℝ 1 (coordExpDeriv lam i 1 (coordExpDeriv lam i r a)) U :=
      (contDiffOn_coordExpDeriv (j := 1) hf_cd hU lam i (by omega)).of_le
        (by exact_mod_cast (by omega : 1 ≤ k - r - 1))
    have h0_cd : ContDiffOn ℝ 1 (fun y ↦ (r : ℂ) * coordExpDeriv lam i r a y) U :=
      contDiffOn_const.mul (hf_cd.of_le (by exact_mod_cast (by omega : 1 ≤ k - r)))
    have hrhs : coordExpDeriv lam i' 1 (coordExpDeriv lam i (r + 1) a) x =
        coordExpDeriv lam i' 1 (coordExpDeriv lam i 1 (coordExpDeriv lam i r a)) x -
          (r : ℂ) * coordExpDeriv lam i' 1 (coordExpDeriv lam i r a) x := by
      rw [hsucc_eq, coordExpDeriv_sub_of_contDiffOn hU lam i' le_rfl h1_cd h0_cd hx,
        coordExpDeriv_const_mul]
    rw [hlhs, hrhs, coordExpDeriv_one_comm hU lam i i' (by omega : 2 ≤ k - r) hf_cd hx]

/-- Coordinate exponential differential operators commute on open $C^k$ domains whenever the total
order satisfies $r + s \le k$:
$D_{x_i}^{\lambda,(r)}(D_{x_{i'}}^{\lambda,(s)} a)(x) =
D_{x_{i'}}^{\lambda,(s)}(D_{x_i}^{\lambda,(r)} a)(x)$. -/
theorem coordExpDeriv_comm {n k r s : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (lam : ℂ) (i i' : Fin n) (hrs : r + s ≤ k) {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ k a U)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    coordExpDeriv lam i r (coordExpDeriv lam i' s a) x =
      coordExpDeriv lam i' s (coordExpDeriv lam i r a) x := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    let g := coordExpDeriv lam i' s a
    have hg_cd : ContDiffOn ℝ ((k - s : ℕ)) g U := contDiffOn_coordExpDeriv ha hU lam i' (by omega)
    have hsucc_eq : coordExpDeriv lam i' (s + 1) a =
        coordExpDeriv lam i' 1 g - fun y ↦ (s : ℂ) * g y :=
      funext fun y ↦ coordExpDeriv_succ_apply lam i' s a y
    have h1_cd : ContDiffOn ℝ r (coordExpDeriv lam i' 1 g) U :=
      (contDiffOn_coordExpDeriv (j := 1) hg_cd hU lam i' (by omega)).of_le
        (by exact_mod_cast (by omega : r ≤ k - s - 1))
    have h0_cd : ContDiffOn ℝ r (fun y ↦ (s : ℂ) * g y) U :=
      contDiffOn_const.mul (hg_cd.of_le (by exact_mod_cast (by omega : r ≤ k - s)))
    rw [hsucc_eq, coordExpDeriv_sub_of_contDiffOn hU lam i le_rfl h1_cd h0_cd hx,
      coordExpDeriv_const_mul,
      coordExpDeriv_comm_one_right hU lam i i' (by omega : r + 1 ≤ k - s) hg_cd hx]
    have hev : coordExpDeriv lam i r g =ᶠ[𝓝 x]
        coordExpDeriv lam i' s (coordExpDeriv lam i r a) := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih (by omega) hy
    rw [eventuallyEq_coordExpDeriv_apply hev, ih (by omega) hx, ← coordExpDeriv_succ_apply]

private def foldCoord {d : ℕ} (lam : ℂ) :
    List (Fin d × ℕ) → ((Fin d → ℝ) → ℂ) → ((Fin d → ℝ) → ℂ)
  | [], f => f
  | (i, r) :: rest, f => coordExpDeriv lam i r (foldCoord lam rest f)

private lemma fin_foldr_eq_list_foldr {α : Type*} :
    ∀ (m : ℕ) (g : Fin m → α → α) (init : α),
      Fin.foldr m g init = (List.finRange m).foldr g init
  | 0, _, _ => rfl
  | m + 1, g, init => by
    rw [Fin.foldr_succ, List.finRange_succ, List.foldr_cons, List.foldr_map,
      fin_foldr_eq_list_foldr m (fun i ↦ g i.succ) init]

private lemma multiExpDeriv_eq_foldCoord {n : ℕ} (lam : ℂ) (γ : MultiIndex n)
    (a : (Fin n → ℝ) → ℂ) :
    multiExpDeriv lam γ a = foldCoord lam ((List.finRange n).map fun i ↦ (i, γ i)) a := by
  rw [multiExpDeriv_def, fin_foldr_eq_list_foldr]
  generalize List.finRange n = L
  induction L with
  | nil => rfl
  | cons i rest ih => simp only [List.foldr_cons, List.map_cons, foldCoord, ih]

private lemma sum_map_snd_finRange_eq_degree {n : ℕ} (γ : MultiIndex n) :
    (((List.finRange n).map fun i ↦ (i, γ i)).map Prod.snd).sum = γ.degree := by
  rw [List.map_map, MultiIndex.degree_def, ← Fin.sum_univ_def]; rfl

private lemma contDiffOn_foldCoord {d k : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U) (lam : ℂ) :
    ∀ (L : List (Fin d × ℕ)) {a : (Fin d → ℝ) → ℂ},
      ContDiffOn ℝ k a U → (L.map Prod.snd).sum ≤ k →
      ContDiffOn ℝ ((k - (L.map Prod.snd).sum : ℕ)) (foldCoord lam L a) U
  | [], _, ha, _ => by simpa [foldCoord] using ha
  | (i, r) :: rest, a, ha, hsum => by
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    have hrest := contDiffOn_foldCoord hU lam rest ha (by omega)
    have hstep := contDiffOn_coordExpDeriv (j := r) hrest hU lam i (by omega)
    have hsub : k - (rest.map Prod.snd).sum - r = k - (r + (rest.map Prod.snd).sum) := by omega
    simpa [foldCoord, hsub] using hstep

private lemma coordExpDeriv_foldCoord_comm {d k m : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (lam : ℂ) (j : Fin d) :
    ∀ (L : List (Fin d × ℕ)) {a : (Fin d → ℝ) → ℂ},
      ContDiffOn ℝ k a U → (L.map Prod.snd).sum + m ≤ k →
      ∀ {x : Fin d → ℝ}, x ∈ U →
        coordExpDeriv lam j m (foldCoord lam L a) x =
          foldCoord lam L (coordExpDeriv lam j m a) x
  | [], _, _, _, _, _ => rfl
  | (i, r) :: rest, a, ha, hsum, x, hx => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have hrest_cd := contDiffOn_foldCoord hU lam rest ha (by omega)
    have hcomm := coordExpDeriv_comm hU lam j i
      (by omega : m + r ≤ k - (rest.map Prod.snd).sum) hrest_cd hx
    have hev : coordExpDeriv lam j m (foldCoord lam rest a) =ᶠ[𝓝 x]
        foldCoord lam rest (coordExpDeriv lam j m a) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact coordExpDeriv_foldCoord_comm hU lam j rest ha (by omega) hy
    simpa only [foldCoord] using hcomm.trans (eventuallyEq_coordExpDeriv_apply hev)

/-- Open-domain $C^k$ regularity preservation for `multiExpDeriv`: if $U$ is open,
$|\gamma| \le k$, and $a \in C^k(U)$, then $D^{\lambda,(\gamma)} a \in C^{k - |\gamma|}(U)$. -/
theorem contDiffOn_multiExpDeriv {n k : ℕ} {U : Set (Fin n → ℝ)} {γ : MultiIndex n}
    {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ k a U) (hU : IsOpen U) (lam : ℂ)
    (hγ : γ.degree ≤ k) :
    ContDiffOn ℝ ((k - γ.degree : ℕ)) (multiExpDeriv lam γ a) U := by
  rw [multiExpDeriv_eq_foldCoord]
  have h := contDiffOn_foldCoord hU lam ((List.finRange n).map fun i ↦ (i, γ i)) ha
    (by rwa [sum_map_snd_finRange_eq_degree])
  rwa [sum_map_snd_finRange_eq_degree] at h

/-- Open-domain $C^\infty$ regularity preservation for `multiExpDeriv`. -/
theorem contDiffOn_multiExpDeriv_infty {n : ℕ} {U : Set (Fin n → ℝ)} (γ : MultiIndex n)
    {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ ∞ a U) (hU : IsOpen U) (lam : ℂ) :
    ContDiffOn ℝ ∞ (multiExpDeriv lam γ a) U := by
  rw [contDiffOn_infty] at ha ⊢
  intro m
  simpa using contDiffOn_multiExpDeriv (ha (m + γ.degree)) hU lam (Nat.le_add_left γ.degree m)

/-- Open-domain `ContDiffOn ℝ ⊤` regularity preservation for `multiExpDeriv`. -/
theorem contDiffOn_multiExpDeriv_top {n : ℕ} {U : Set (Fin n → ℝ)} (γ : MultiIndex n)
    {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ ⊤ a U) (hU : IsOpen U) (lam : ℂ) :
    ContDiffOn ℝ ⊤ (multiExpDeriv lam γ a) U := by
  rw [multiExpDeriv_eq_foldCoord]
  generalize (List.finRange n).map (fun i ↦ (i, γ i)) = L
  induction L with
  | nil => exact ha
  | cons p rest ih => exact contDiffOn_coordExpDeriv_top ih hU lam p.1 p.2

private lemma foldr_castSucc_snoc_apply {n : ℕ} (lam : ℂ) (γ : MultiIndex n)
    (b : (Fin (n + 1) → ℝ) → ℂ) (x' : Fin n → ℝ) (t : ℝ) :
    Fin.foldr n (fun i f ↦ coordExpDeriv lam i.castSucc (γ i) f) b (Fin.snoc x' t) =
      multiExpDeriv lam γ (fun y ↦ b (Fin.snoc y t)) x' := by
  rw [multiExpDeriv_def, fin_foldr_eq_list_foldr, fin_foldr_eq_list_foldr]
  have hstep : ∀ (L : List (Fin n)) (y : Fin n → ℝ),
      (L.foldr (fun i f ↦ coordExpDeriv lam i.castSucc (γ i) f) b)
          (Fin.snoc y t : Fin (n + 1) → ℝ) =
        (L.foldr (fun i f ↦ coordExpDeriv lam i (γ i) f)
          (fun z ↦ b (Fin.snoc z t : Fin (n + 1) → ℝ))) y := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons i rest ih =>
      intro y
      simp only [List.foldr_cons, coordExpDeriv_def, Fin.snoc_castSucc]
      congr 2
      ext s
      have hupd : Function.update (Fin.snoc y t : Fin (n + 1) → ℝ) i.castSucc s =
          (Fin.snoc (Function.update y i s) t : Fin (n + 1) → ℝ) := by
        ext k
        refine Fin.lastCases ?_ ?_ k
        · rw [Function.update_of_ne (Fin.castSucc_ne_last i).symm, Fin.snoc_last, Fin.snoc_last]
        · intro m
          by_cases hm : m = i
          · subst hm; simp
          · simp [hm, Fin.castSucc_inj]
      rw [hupd, ih]
  exact hstep (List.finRange n) x'

/-- Slicing identity $D^{\lambda,(\gamma, 0)} a(x', t) = D^{\lambda,(\gamma)}(a(\cdot, t))(x')$ for
any multi-index $\gamma \in \mathbb{N}_0^n$. -/
theorem multiExpDeriv_snoc_zero_apply {n : ℕ} (lam : ℂ) (γ : MultiIndex n)
    (a : (Fin (n + 1) → ℝ) → ℂ) (x' : Fin n → ℝ) (t : ℝ) :
    multiExpDeriv lam (Fin.snoc γ 0) a (Fin.snoc x' t) =
      multiExpDeriv lam γ (fun y ↦ a (Fin.snoc y t)) x' := by
  rw [multiExpDeriv_def, Fin.foldr_succ_last, Fin.snoc_last, coordExpDeriv_zero]
  have hfg : (fun i : Fin n ↦ fun f ↦
        coordExpDeriv lam i.castSucc ((Fin.snoc γ 0 : MultiIndex (n + 1)) i.castSucc) f) =
      fun i f ↦ coordExpDeriv lam i.castSucc (γ i) f := by
    ext i f y; simp
  rw [hfg]
  exact foldr_castSucc_snoc_apply lam γ a x' t

/-- Applying one-dimensional `iterExpDeriv` of order $m$ in the last coordinate to
$s \mapsto D^{\lambda,(\gamma, 0)} a(x', s)$ at $t$ equals $D^{\lambda,(\gamma, m)} a(x', t)$
whenever $U$ is open, $a \in C^k(U)$, $|\gamma| + m \le k$, and $(x', t) \in U$. -/
theorem iterExpDeriv_multiExpDeriv_snoc_zero {n k m : ℕ} {U : Set (Fin (n + 1) → ℝ)}
    (hU : IsOpen U) (lam : ℂ) (γ : MultiIndex n) {a : (Fin (n + 1) → ℝ) → ℂ}
    (ha : ContDiffOn ℝ k a U) (hγm : γ.degree + m ≤ k) {x' : Fin n → ℝ} {t : ℝ}
    (hx : Fin.snoc x' t ∈ U) :
    iterExpDeriv lam m (fun s ↦ multiExpDeriv lam (Fin.snoc γ 0) a (Fin.snoc x' s)) t =
      multiExpDeriv lam (Fin.snoc γ m) a (Fin.snoc x' t) := by
  have hupd_last : ∀ s : ℝ,
      Function.update (Fin.snoc x' t : Fin (n + 1) → ℝ) (Fin.last n) s =
        (Fin.snoc x' s : Fin (n + 1) → ℝ) := by
    intro s; ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro _; simp [Fin.castSucc_ne_last]
  have hlhs : iterExpDeriv lam m (fun s ↦ multiExpDeriv lam (Fin.snoc γ 0) a (Fin.snoc x' s)) t =
      coordExpDeriv lam (Fin.last n) m (multiExpDeriv lam (Fin.snoc γ 0) a) (Fin.snoc x' t) := by
    simp [coordExpDeriv_def, hupd_last]
  let L : List (Fin (n + 1) × ℕ) := (List.finRange n).map fun i ↦ (i.castSucc, γ i)
  have hfold_eq : ∀ b : (Fin (n + 1) → ℝ) → ℂ,
      Fin.foldr n (fun i f ↦ coordExpDeriv lam i.castSucc (γ i) f) b = foldCoord lam L b := by
    intro b; rw [fin_foldr_eq_list_foldr]; dsimp [L]
    generalize List.finRange n = M
    induction M with
    | nil => rfl
    | cons i rest ih => simp only [List.foldr_cons, List.map_cons, foldCoord, ih]
  have hsnoc_eq : ∀ r : ℕ,
      multiExpDeriv lam (Fin.snoc γ r) a =
        foldCoord lam L (coordExpDeriv lam (Fin.last n) r a) := by
    intro r
    rw [multiExpDeriv_def, Fin.foldr_succ_last, Fin.snoc_last]
    have hfg : (fun i : Fin n ↦ fun f ↦
          coordExpDeriv lam i.castSucc ((Fin.snoc γ r : MultiIndex (n + 1)) i.castSucc) f) =
        fun i f ↦ coordExpDeriv lam i.castSucc (γ i) f := by
      ext i f y; simp
    rw [hfg, hfold_eq]
  have hsumL : (L.map Prod.snd).sum = γ.degree := by
    dsimp [L]; rw [List.map_map, MultiIndex.degree_def, ← Fin.sum_univ_def]; rfl
  rw [hlhs, hsnoc_eq 0, coordExpDeriv_zero, hsnoc_eq m]
  exact coordExpDeriv_foldCoord_comm hU lam (Fin.last n) L ha (by omega) hx

end MultiDimOperators

/-! ### 2. Multi-index snoc formulas, exponential monomials, coordinate boxes, and degree finsets -/

section MultiDimPolynomials

/-- Total degree of `Fin.snoc γ' j` equals `γ'.degree + j`. -/
theorem multiIndex_degree_snoc {n : ℕ} (γ' : MultiIndex n) (j : ℕ) :
    MultiIndex.degree (Fin.snoc γ' j : MultiIndex (n + 1)) = γ'.degree + j := by
  rw [MultiIndex.degree_def, Fin.sum_univ_castSucc]; simp [MultiIndex.degree_def]

/-- Multi-index factorial of `Fin.snoc γ' j` equals `γ'.factorial * j.factorial`. -/
theorem multiIndex_factorial_snoc {n : ℕ} (γ' : MultiIndex n) (j : ℕ) :
    MultiIndex.factorial (Fin.snoc γ' j : MultiIndex (n + 1)) = γ'.factorial * j.factorial := by
  rw [MultiIndex.factorial_def, Fin.prod_univ_castSucc]; simp [MultiIndex.factorial_def]

/-- Splitting off the last coordinate of `expSubOneMonomial` on `Fin.snoc`. -/
theorem expSubOneMonomial_snoc {n : ℕ} (lam : ℂ) (x' : Fin n → ℝ) (t : ℝ)
    (γ' : MultiIndex n) (j : ℕ) :
    expSubOneMonomial lam (Fin.snoc x' t) (Fin.snoc γ' j) =
      expSubOneMonomial lam x' γ' * (Complex.exp (lam * t) - 1) ^ j := by
  rw [expSubOneMonomial_def, expSubOneMonomial_def, MultiIndex.monomial_def,
    MultiIndex.monomial_def, Fin.prod_univ_castSucc]
  simp

/-- Extending the exponent by zero in the last coordinate leaves `expSubOneMonomial` unchanged on
`Fin.snoc x' t`. -/
theorem expSubOneMonomial_snoc_zero {n : ℕ} (lam : ℂ) (x' : Fin n → ℝ) (t : ℝ)
    (γ' : MultiIndex n) :
    expSubOneMonomial lam (Fin.snoc x' t) (Fin.snoc γ' 0) = expSubOneMonomial lam x' γ' := by
  rw [expSubOneMonomial_snoc, pow_zero, mul_one]

/-- Splitting off the last coordinate of `expSubOneMonomial` on a difference of `Fin.snoc` tuples.
-/
theorem expSubOneMonomial_sub_snoc {n : ℕ} (lam : ℂ) (x' xTilde' : Fin n → ℝ) (t tTilde : ℝ)
    (γ' : MultiIndex n) (j : ℕ) :
    expSubOneMonomial lam
        ((Fin.snoc x' t : Fin (n + 1) → ℝ) - (Fin.snoc xTilde' tTilde : Fin (n + 1) → ℝ))
        (Fin.snoc γ' j) =
      expSubOneMonomial lam (x' - xTilde') γ' * (Complex.exp (lam * (t - tTilde)) - 1) ^ j := by
  have hsub : ((Fin.snoc x' t : Fin (n + 1) → ℝ) - (Fin.snoc xTilde' tTilde : Fin (n + 1) → ℝ)) =
      Fin.snoc (x' - xTilde') (t - tTilde) := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro i; simp
  rw [hsub, expSubOneMonomial_snoc, Complex.ofReal_sub]

/-- Norm bound $|(e^{\lambda x} - 1)^\gamma| \le \epsilon(\lambda, \|x\|_\infty)^{|\gamma|}$. -/
theorem norm_expSubOneMonomial_le {n : ℕ} (lam : ℂ) (x : Fin n → ℝ) (γ : MultiIndex n) :
    ‖expSubOneMonomial lam x γ‖ ≤ expModulusSup lam ‖x‖ ^ γ.degree := by
  rw [expSubOneMonomial_def, MultiIndex.monomial_def, norm_prod]
  have hprod : ∏ i : Fin n, ‖(Complex.exp (lam * x i) - 1) ^ γ i‖ ≤
      ∏ i : Fin n, expModulusSup lam ‖x‖ ^ γ i := by
    gcongr with i
    rw [norm_pow]
    have hxi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_exp_sub_one_le_expModulusSup_of_abs_le lam hxi) (γ i)
  calc
    ∏ i : Fin n, ‖(Complex.exp (lam * x i) - 1) ^ γ i‖
        ≤ ∏ i : Fin n, expModulusSup lam ‖x‖ ^ γ i := hprod
    _ = expModulusSup lam ‖x‖ ^ γ.degree := by
      rw [Finset.prod_pow_eq_pow_sum, MultiIndex.degree_def]

@[simp, grind =]
theorem mem_coordBox_iff {n : ℕ} {x xTilde y : Fin n → ℝ} :
    y ∈ coordBox x xTilde ↔ ∀ i : Fin n, y i ∈ Set.uIcc (x i) (xTilde i) := by
  simp only [coordBox_def, Set.mem_ofPred_eq, closure_openSegment_real]

/-- Representation of `coordBox x xTilde` as `Set.pi Set.univ`. -/
theorem coordBox_eq_univ_pi {n : ℕ} (x xTilde : Fin n → ℝ) :
    coordBox x xTilde = Set.pi Set.univ fun i ↦ Set.uIcc (x i) (xTilde i) := by
  ext y; simp only [mem_coordBox_iff, Set.mem_univ_pi]

/-- Symmetry $Q(x, \tilde{x}) = Q(\tilde{x}, x)$. -/
theorem coordBox_comm {n : ℕ} (x xTilde : Fin n → ℝ) :
    coordBox x xTilde = coordBox xTilde x := by
  ext y; simp only [mem_coordBox_iff, Set.uIcc_comm]

/-- Every coordinate box $Q(x, \tilde{x})$ is compact. -/
theorem isCompact_coordBox {n : ℕ} (x xTilde : Fin n → ℝ) :
    IsCompact (coordBox x xTilde) := by
  rw [coordBox_eq_univ_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_uIcc

/-- The left endpoint $x$ belongs to $Q(x, \tilde{x})$. -/
theorem left_mem_coordBox {n : ℕ} (x xTilde : Fin n → ℝ) : x ∈ coordBox x xTilde :=
  mem_coordBox_iff.mpr fun _ ↦ Set.left_mem_uIcc

/-- The right endpoint $\tilde{x}$ belongs to $Q(x, \tilde{x})$. -/
theorem right_mem_coordBox {n : ℕ} (x xTilde : Fin n → ℝ) : xTilde ∈ coordBox x xTilde :=
  mem_coordBox_iff.mpr fun _ ↦ Set.right_mem_uIcc

/-- Every coordinate box $Q(x, \tilde{x})$ is nonempty. -/
theorem nonempty_coordBox {n : ℕ} (x xTilde : Fin n → ℝ) : (coordBox x xTilde).Nonempty :=
  ⟨x, left_mem_coordBox x xTilde⟩

/-- Appending $s \in [t \wedge \tilde{t}, t \vee \tilde{t}]$ to $y' \in Q(x', \tilde{x}')$ lands in
$Q((x', t), (\tilde{x}', \tilde{t}))$. -/
theorem snoc_mem_coordBox {n : ℕ} {x' xTilde' y' : Fin n → ℝ} {t tTilde s : ℝ}
    (hy' : y' ∈ coordBox x' xTilde') (hs : s ∈ Set.uIcc t tTilde) :
    Fin.snoc y' s ∈ coordBox (Fin.snoc x' t) (Fin.snoc xTilde' tTilde) := by
  rw [mem_coordBox_iff] at hy' ⊢
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simpa using hs
  · intro j; simpa using hy' j

/-- Sup-norm contraction $\|y - \tilde{x}\|_\infty \le \|x - \tilde{x}\|_\infty$ for every
$y \in Q(x, \tilde{x})$. -/
theorem norm_sub_right_le_of_mem_coordBox {n : ℕ} {x xTilde y : Fin n → ℝ}
    (hy : y ∈ coordBox x xTilde) : ‖y - xTilde‖ ≤ ‖x - xTilde‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (x - xTilde))]
  intro i
  have hyi : y i ∈ Set.uIcc (x i) (xTilde i) := mem_coordBox_iff.mp hy i
  have habs : |y i - xTilde i| ≤ |x i - xTilde i| := by
    rcases le_total (x i) (xTilde i) with hle | hge
    · rw [Set.uIcc_of_le hle] at hyi
      rw [abs_of_nonpos (by linarith [hyi.2]), abs_of_nonpos (by linarith)]
      linarith [hyi.1]
    · rw [Set.uIcc_of_ge hge] at hyi
      rw [abs_of_nonneg (by linarith [hyi.1]), abs_of_nonneg (by linarith)]
      linarith [hyi.2]
  have hxi : |x i - xTilde i| ≤ ‖x - xTilde‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - xTilde) i
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using habs.trans hxi

/-- Cardinality bound $\#\{\gamma \in \mathbb{N}_0^n \mid |\gamma| = N\} \le (N + 1)^n$. -/
theorem card_multiDegEqFinset_le (n N : ℕ) :
    (multiDegEqFinset n N).card ≤ (N + 1) ^ n := by
  calc
    (multiDegEqFinset n N).card
        ≤ (MultiIndex.iicFinset fun _ : Fin n ↦ N).card := Finset.card_filter_le _ _
    _ = (N + 1) ^ n := by simp [MultiIndex.card_iicFinset]

/-- Recursive decomposition of sums over $\{\gamma \in \mathbb{N}_0^{n+1} \mid |\gamma| < N\}$ by
splitting off the last coordinate $j \in \{0, \dots, N - |\gamma'| - 1\}$. -/
theorem sum_multiDegLtFinset_succ {M : Type*} [AddCommMonoid M] (n N : ℕ)
    (F : MultiIndex (n + 1) → M) :
    ∑ γ ∈ multiDegLtFinset (n + 1) N, F γ =
      ∑ γ' ∈ multiDegLtFinset n N, ∑ j ∈ Finset.range (N - γ'.degree), F (Fin.snoc γ' j) := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    simp only [Finset.mem_sigma, mem_multiDegLtFinset, Finset.mem_range] at hp
    rw [mem_multiDegLtFinset, multiIndex_degree_snoc]
    omega
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.1 = p₂.1 := by simpa only [Fin.init_snoc] using congrArg Fin.init heq
    have h2 : p₁.2 = p₂.2 := by simpa only [Fin.snoc_last] using congrFun heq (Fin.last n)
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro γ hγ
    rw [mem_multiDegLtFinset] at hγ
    let γ' : MultiIndex n := Fin.init γ
    have hsnoc : (Fin.snoc γ' (γ (Fin.last n)) : MultiIndex (n + 1)) = γ := Fin.snoc_init_self γ
    have hdeg : γ'.degree + γ (Fin.last n) < N := by
      rw [← multiIndex_degree_snoc, hsnoc]; exact hγ
    refine ⟨⟨γ', γ (Fin.last n)⟩, ?_, hsnoc⟩
    simp only [Finset.mem_sigma, mem_multiDegLtFinset, Finset.mem_range]
    omega

/-- Recursive decomposition of sums over $\{\gamma \in \mathbb{N}_0^{n+1} \mid |\gamma| = N\}$ into
the positive-last-coordinate slice $\{(\gamma', N - |\gamma'|) \mid |\gamma'| < N\}$ and the
zero-last-coordinate slice $\{(\gamma', 0) \mid |\gamma'| = N\}$. -/
theorem sum_multiDegEqFinset_succ {M : Type*} [AddCommMonoid M] (n N : ℕ)
    (F : MultiIndex (n + 1) → M) :
    ∑ γ ∈ multiDegEqFinset (n + 1) N, F γ =
      (∑ γ' ∈ multiDegLtFinset n N, F (Fin.snoc γ' (N - γ'.degree))) +
        (∑ γ' ∈ multiDegEqFinset n N, F (Fin.snoc γ' 0)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (multiDegEqFinset (n + 1) N)
    (fun γ : MultiIndex (n + 1) ↦ γ (Fin.last n) ≠ 0) F]
  congr 1
  · symm
    refine Finset.sum_bij (fun γ' _ ↦ Fin.snoc γ' (N - γ'.degree)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro γ' hγ'
      rw [mem_multiDegLtFinset] at hγ'
      simp only [Finset.mem_filter, mem_multiDegEqFinset, multiIndex_degree_snoc, Fin.snoc_last,
        ne_eq]
      omega
    · intro γ₁ _ γ₂ _ heq
      simpa only [Fin.init_snoc] using congrArg Fin.init heq
    · intro γ hγ
      simp only [Finset.mem_filter, mem_multiDegEqFinset, ne_eq] at hγ
      let γ' : MultiIndex n := Fin.init γ
      have hsnoc : (Fin.snoc γ' (γ (Fin.last n)) : MultiIndex (n + 1)) = γ := Fin.snoc_init_self γ
      have hdeg : γ'.degree + γ (Fin.last n) = N := by
        rw [← multiIndex_degree_snoc, hsnoc]; exact hγ.1
      refine ⟨γ', ?_, ?_⟩
      · rw [mem_multiDegLtFinset]; omega
      · have hlast : N - γ'.degree = γ (Fin.last n) := by omega
        rw [hlast, hsnoc]
  · symm
    refine Finset.sum_bij (fun γ' _ ↦ Fin.snoc γ' 0) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro γ' hγ'
      rw [mem_multiDegEqFinset] at hγ'
      simp [hγ', multiIndex_degree_snoc]
    · intro γ₁ _ γ₂ _ heq
      simpa only [Fin.init_snoc] using congrArg Fin.init heq
    · intro γ hγ
      simp only [Finset.mem_filter, mem_multiDegEqFinset, not_not] at hγ
      let γ' : MultiIndex n := Fin.init γ
      have hsnoc : (Fin.snoc γ' 0 : MultiIndex (n + 1)) = γ := by
        simpa only [hγ.2] using (Fin.snoc_init_self γ : Fin.snoc γ' (γ (Fin.last n)) = γ)
      refine ⟨γ', ?_, hsnoc⟩
      rw [mem_multiDegEqFinset]
      have hdeg : γ'.degree + 0 = N := by
        rw [← multiIndex_degree_snoc, hsnoc]; exact hγ.1
      omega

end MultiDimPolynomials

end

end

end Papers.arxiv_2212_03171
