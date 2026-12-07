module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Larki, "Exel-Pardo algebras of
   self-similar $k$-graphs", arXiv:2202.06906, https://arxiv.org/abs/2202.06906. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06906.UnitalCase
import all Papers.arxiv_2202_06906.ExelPardoAlgebra
public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Section 4: $\mathbb{Z}^k$-Grading and the Graded Uniqueness Theorem

This module formalizes Section 4 of Hossein Larki,
*Exel-Pardo algebras of self-similar $k$-graphs* (`arXiv:2202.06906v2`, `main.tex:378-425`):

* Lemma 4.1 (`ExelPardoAlgebra.homogProjLinear`, `ExelPardoAlgebra.decomposeHomog`,
  `ExelPardoAlgebra.directSumDecomposition`, `main.tex:386-396`):
  $(\mathrm{EP}_R(G, \Lambda)_n)_{n \in \mathbb{Z}^k}$ is a $\mathbb{Z}^k$-grading on
  $\mathrm{EP}_R(G, \Lambda)$.
* Theorem 4.2 (`ExelPardoAlgebra.graded_uniqueness`,
  `ExelPardoAlgebra.graded_uniqueness_of_decomposition`, `main.tex:398-425`,
  ): The Graded Uniqueness Theorem for $\mathrm{EP}_R(G, \Lambda)$.
-/

namespace Papers.arxiv_2202_06906

open scoped BigOperators

universe u v w

public section

namespace ExelPardoAlgebra

variable {R : Type w} [CommRing R] [StarRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ}

private theorem homogeneousSubmodule_induction {n : Fin k → ℤ}
    {motive : ExelPardoAlgebra R S → Prop}
    {a : ExelPardoAlgebra R S} (ha : a ∈ homogeneousSubmodule R S n)
    (mem : ∀ (μ : Λ) (g : G) (ν : Λ),
      Γ.s μ = S.act g (Γ.s ν) → degToInt (Γ.d μ) - degToInt (Γ.d ν) = n →
      motive (monomial R S μ g ν))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (r : R) x, motive x → motive (r • x)) : motive a := by
  change a ∈ Submodule.span R
    { x | ∃ (μ : Λ) (g : G) (ν : Λ),
      Γ.s μ = S.act g (Γ.s ν) ∧ degToInt (Γ.d μ) - degToInt (Γ.d ν) = n ∧
      x = monomial R S μ g ν } at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨μ, g, ν, hs, hd, rfl⟩
    exact mem μ g ν hs hd
  | zero => exact zero
  | add x y _ _ ihx ihy => exact add x y ihx ihy
  | smul r x _ ih => exact smul r x ih

variable (R S)

/-- Degree-$n$ homogeneous projection $\mathrm{EP}_R(G, \Lambda) \toₗ[R] \mathrm{EP}_R(G, \Lambda)$
induced by `FreeEPAlgebra.projDeg Γ n` (`main.tex:393-396`). -/
noncomputable def homogProjLinear (n : Fin k → ℤ) :
    ExelPardoAlgebra R S →ₗ[R] ExelPardoAlgebra R S where
  toFun a := Quotient.liftOn' a.quot (fun x ↦ mk (FreeEPAlgebra.projDeg Γ n x)) fun x y h ↦ by
    rw [mk_eq_mk_iff, ← map_sub]
    exact epRelIdeal_projDeg n ((Submodule.quotientRel_def (epRelIdeal R S)).mp h)
  map_add' a b := induction_on a fun x ↦ induction_on b fun y ↦ by
    change mk (FreeEPAlgebra.projDeg Γ n (x + y)) =
      mk (FreeEPAlgebra.projDeg Γ n x) + mk (FreeEPAlgebra.projDeg Γ n y)
    rw [map_add, mk_add]
  map_smul' r a := induction_on a fun x ↦ by
    change mk (FreeEPAlgebra.projDeg Γ n (r • x)) = r • mk (FreeEPAlgebra.projDeg Γ n x)
    rw [map_smul, mk_smul]

@[simp]
theorem homogProjLinear_mk (n : Fin k → ℤ) (x : FreeEPAlgebra R Λ G) :
    homogProjLinear R S n (mk x) = mk (FreeEPAlgebra.projDeg Γ n x) := by rfl

variable {R S}

theorem homogProjLinear_mem (n : Fin k → ℤ) (a : ExelPardoAlgebra R S) :
    homogProjLinear R S n a ∈ homogeneousSubmodule R S n :=
  induction_on a fun x ↦ mk_projDeg_mem_homogeneousSubmodule n x

theorem homogProjLinear_monomial (n : Fin k → ℤ) (μ : Λ) (g : G) (ν : Λ) :
    homogProjLinear R S n (monomial R S μ g ν) =
      if degToInt (Γ.d μ) - degToInt (Γ.d ν) = n then monomial R S μ g ν else 0 := by
  let w : EPWord Λ G := .cons (.s μ) (.cons (.u (Γ.s μ) g) (.ofSym (.sStar ν)))
  have hs_mk : ∀ μ' : Λ, s R S μ' = mk (MonoidAlgebra.single (.ofSym (.s μ')) 1) := fun _ ↦ rfl
  have hu_mk : ∀ (v : Λ) (g' : G),
      u R S v g' = mk (MonoidAlgebra.single (.ofSym (.u v g')) 1) := fun _ _ ↦ rfl
  have hinv_s : (EPSymbol.s ν : EPSymbol Λ G).inv = .sStar ν := rfl
  have hw_mk : monomial R S μ g ν = mk (MonoidAlgebra.single w 1) := by
    rw [monomial_def, hs_mk μ, hs_mk ν, hu_mk (Γ.s μ) g,
      ← mk_star, FreeEPAlgebra.star_single, star_one, EPWord.star_ofSym, hinv_s,
      ← mk_mul, ← mk_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      one_mul, one_mul, EPWord.ofSym_mul, EPWord.cons_mul, EPWord.ofSym_mul]
  have hdeg_s : (EPSymbol.s μ : EPSymbol Λ G).deg Γ = degToInt (Γ.d μ) := rfl
  have hdeg_u : (EPSymbol.u (Γ.s μ) g : EPSymbol Λ G).deg Γ = 0 := rfl
  have hdeg_sStar : (EPSymbol.sStar ν : EPSymbol Λ G).deg Γ = -degToInt (Γ.d ν) := rfl
  have hw_deg : w.deg Γ = degToInt (Γ.d μ) - degToInt (Γ.d ν) := by
    rw [EPWord.deg_cons, EPWord.deg_cons, EPWord.deg_ofSym, hdeg_s, hdeg_u, hdeg_sStar, zero_add,
      sub_eq_add_neg]
  rw [hw_mk, homogProjLinear_mk, FreeEPAlgebra.projDeg_single, hw_deg]
  split_ifs <;> simp

theorem homogProjLinear_of_mem {m : Fin k → ℤ} {a : ExelPardoAlgebra R S}
    (ha : a ∈ homogeneousSubmodule R S m) (n : Fin k → ℤ) :
    homogProjLinear R S n a = if m = n then a else 0 := by
  refine homogeneousSubmodule_induction
    (motive := fun x ↦ homogProjLinear R S n x = if m = n then x else 0) ha ?_ ?_ ?_ ?_
  · intro μ g ν _ hd
    rw [homogProjLinear_monomial, hd]
  · simp
  · intro x y ihx ihy
    rw [map_add, ihx, ihy]
    split_ifs <;> simp
  · intro r x ih
    rw [map_smul, ih]
    split_ifs <;> simp

omit [StarRing R] [Group G] in
private theorem projDeg_coeff (n : Fin k → ℤ) (y : FreeEPAlgebra R Λ G) (w : EPWord Λ G) :
    (FreeEPAlgebra.projDeg Γ n y).coeff w = if w.deg Γ = n then y.coeff w else 0 := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y₁ y₂ ih₁ ih₂ =>
    rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂, MonoidAlgebra.coeff_add,
      Finsupp.add_apply]
    split_ifs <;> simp
  | single w' r =>
    rw [FreeEPAlgebra.projDeg_single]
    by_cases hwn : w'.deg Γ = n
    · simp only [hwn, ↓reduceIte, MonoidAlgebra.coeff_single]
      by_cases hww : w' = w
      · subst hww; simp [hwn]
      · simp [Ne.symm hww]
    · simp only [hwn, ↓reduceIte, MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_single,
        Finsupp.zero_apply]
      by_cases hww : w' = w
      · subst hww; simp [hwn]
      · simp [Ne.symm hww]

omit [StarRing R] [Group G] in
private theorem free_eq_sum_projDeg (x : FreeEPAlgebra R Λ G) :
    x = ∑ n ∈ x.coeff.support.image (EPWord.deg Γ), FreeEPAlgebra.projDeg Γ n x := by
  have hsum_coeff : ∀ (T : Finset (Fin k → ℤ)) (f : (Fin k → ℤ) → FreeEPAlgebra R Λ G)
      (w : EPWord Λ G), (∑ n ∈ T, f n).coeff w = ∑ n ∈ T, (f n).coeff w := by
    intro T f w
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
        Finset.sum_insert ha]
  ext w
  rw [hsum_coeff]
  simp only [projDeg_coeff, Finset.sum_ite_eq]
  by_cases hw : w.deg Γ ∈ x.coeff.support.image (EPWord.deg Γ)
  · simp [hw]
  · simp only [hw, ↓reduceIte]
    exact Finsupp.notMem_support_iff.mp fun hmem ↦
      hw (Finset.mem_image_of_mem (EPWord.deg Γ) hmem)

/-- Every element of $\mathrm{EP}_R(G, \Lambda)$ has only finitely many nonzero homogeneous
components. -/
theorem homogProjLinear_finite_support (a : ExelPardoAlgebra R S) :
    ∃ F : Finset (Fin k → ℤ),
      (∀ n : Fin k → ℤ, n ∉ F → homogProjLinear R S n a = 0) ∧
        a = ∑ n ∈ F, homogProjLinear R S n a := by
  refine induction_on a fun x ↦ ⟨x.coeff.support.image (EPWord.deg Γ), ?_, ?_⟩
  · intro n hn
    rw [homogProjLinear_mk]
    have hzero : FreeEPAlgebra.projDeg Γ n x = 0 := by
      ext w
      rw [projDeg_coeff, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hwn
      · exact Finsupp.notMem_support_iff.mp fun hmem ↦
          hn (hwn ▸ Finset.mem_image_of_mem (EPWord.deg Γ) hmem)
      · rfl
    rw [hzero, mk_zero]
  · conv_lhs => rw [free_eq_sum_projDeg (Γ := Γ) x]
    rw [mk_sum]
    rfl

variable (R S)

/-- Decomposition map $\mathrm{EP}_R(G, \Lambda) \to \bigoplus_{n \in \mathbb{Z}^k}
\mathrm{EP}_R(G, \Lambda)_n$ (`main.tex:386-396`). -/
noncomputable def decomposeHomog (a : ExelPardoAlgebra R S) :
    DirectSum (Fin k → ℤ) (fun n ↦ homogeneousSubmodule R S n) :=
  DFinsupp.mk (homogProjLinear_finite_support a).choose
    (fun n ↦ ⟨homogProjLinear R S n.1 a, homogProjLinear_mem n.1 a⟩)

@[simp]
theorem decomposeHomog_apply (a : ExelPardoAlgebra R S) (n : Fin k → ℤ) :
    (decomposeHomog R S a n : ExelPardoAlgebra R S) = homogProjLinear R S n a := by
  classical
  dsimp [decomposeHomog]
  split_ifs with h
  · rfl
  · exact ((homogProjLinear_finite_support a).choose_spec.1 n h).symm

/-- Lemma 4.1 (`main.tex:386-396`):
The family of submodules `homogeneousSubmodule R S` gives a $\mathbb{Z}^k$-grading
(`DirectSum.Decomposition`) of $\mathrm{EP}_R(G, \Lambda)$. -/
noncomputable instance directSumDecomposition :
    DirectSum.Decomposition (homogeneousSubmodule R S) where
  decompose' := decomposeHomog R S
  left_inv a := by
    classical
    have hspec := (homogProjLinear_finite_support a).choose_spec
    let F := (homogProjLinear_finite_support a).choose
    change DirectSum.coeAddMonoidHom (homogeneousSubmodule R S) (decomposeHomog R S a) = a
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
    dsimp [DFinsupp.sum]
    have hsupp : (decomposeHomog R S a).support ⊆ F := fun n hn ↦ by
      rw [DFinsupp.mem_support_toFun] at hn
      by_contra hnot
      exact hn (Subtype.ext (by rw [decomposeHomog_apply]; exact hspec.1 n hnot))
    rw [Finset.sum_subset hsupp fun n _ hn ↦ by rw [DFinsupp.notMem_support_iff.mp hn]; rfl,
      Finset.sum_congr rfl fun n _ ↦ decomposeHomog_apply R S a n]
    exact hspec.2.symm
  right_inv d := by
    classical
    ext n
    refine congrArg ExelPardoAlgebra.quot ?_
    change (decomposeHomog R S
      (DirectSum.coeAddMonoidHom (homogeneousSubmodule R S) d) n : ExelPardoAlgebra R S) =
      (d n : ExelPardoAlgebra R S)
    rw [decomposeHomog_apply, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
    dsimp [DFinsupp.sum]
    rw [map_sum, Finset.sum_congr rfl fun m _ ↦ homogProjLinear_of_mem (d m).2 n,
      Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [DFinsupp.notMem_support_iff.mp h]; rfl

variable {R S}

/-- Key expansion identity in the proof of Theorem 4.2 (`main.tex:408-418`):
for any $\mu, \nu \in \Lambda$, $g \in G$ with $s(\mu) = g \cdot s(\nu)$, and any degree
$m \in \mathbb{N}^k$,
$$s_\mu u_{s(\mu), g} s_\nu^* =
  \sum_{\lambda \in s(\mu)\Lambda^m}
    s_{\mu\lambda} u_{s(\mu\lambda), \varphi(g^{-1}, \lambda)^{-1}}
      s_{\nu(g^{-1} \cdot \lambda)}^*.$$ -/
theorem monomial_expand_degree {μ ν : Λ} {g : G} (hμν : Γ.s μ = S.act g (Γ.s ν))
    (m : Fin k → ℕ) :
    monomial R S μ g ν =
      ∑ l ∈ Γ.rowSlice (Γ.s μ) m,
        monomial R S (Γ.comp μ l) (S.phi g⁻¹ l)⁻¹ (Γ.comp ν (S.act g⁻¹ l)) := by
  have hEP := isExelPardoFamily R S
  rw [monomial_def]
  calc
    s R S μ * u R S (Γ.s μ) g * star (s R S ν)
        = (s R S μ * s R S (Γ.s μ)) * u R S (Γ.s μ) g * star (s R S ν) := by
          rw [hEP.kp.s_mul_s_source]
    _ = s R S μ * (∑ l ∈ Γ.rowSlice (Γ.s μ) m, s R S l * star (s R S l)) *
          u R S (Γ.s μ) g * star (s R S ν) := by
          rw [← hEP.kp.ck4 (Γ.d_s μ) m]
    _ = ∑ l ∈ Γ.rowSlice (Γ.s μ) m,
          (s R S μ * s R S l) * (star (s R S l) * u R S (Γ.s μ) g) * star (s R S ν) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by noncomm_ring
    _ = ∑ l ∈ Γ.rowSlice (Γ.s μ) m,
          monomial R S (Γ.comp μ l) (S.phi g⁻¹ l)⁻¹ (Γ.comp ν (S.act g⁻¹ l)) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Γ.mem_rowSlice] at hl
          have hμl : Γ.s μ = Γ.r l := hl.2.1.symm
          have hνl : Γ.s ν = Γ.r (S.act g⁻¹ l) := by
            rw [S.r_act, ← hμl, hμν, S.act_inv_act]
          rw [← hEP.kp.ck2 hμl, hEP.star_s_mul_u (Γ.d_s μ) g l]
          simp only [hμl, ↓reduceIte]
          have hs_vert : S.act (S.phi g⁻¹ l)⁻¹ (S.act g⁻¹ (Γ.s l)) = Γ.s (Γ.comp μ l) := by
            rw [Γ.s_comp hμl, ← S.phi_act_s g⁻¹ l, S.act_inv_act]
          rw [hs_vert, monomial_def, hEP.kp.ck2 hνl, star_mul]
          noncomm_ring

private theorem homogeneousSubmodule_exists_uniform_sum {n : Fin k → ℤ}
    {b : ExelPardoAlgebra R S} (hb : b ∈ homogeneousSubmodule R S n) :
    b = 0 ∨
      ∃ (n' m' : Fin k → ℕ) (L : List (R × Λ × G × Λ)),
        degToInt n' - degToInt m' = n ∧
        (∀ t ∈ L, Γ.s t.2.1 = S.act t.2.2.1 (Γ.s t.2.2.2) ∧
          Γ.d t.2.1 = n' ∧ Γ.d t.2.2.2 = m') ∧
        b = (L.map fun t ↦ t.1 • monomial R S t.2.1 t.2.2.1 t.2.2.2).sum := by
  have hexpand : ∀ (n₁ n₂ m₁ : Fin k → ℕ) (L : List (R × Λ × G × Λ)),
      n₁ ≤ n₂ →
      (∀ t ∈ L, Γ.s t.2.1 = S.act t.2.2.1 (Γ.s t.2.2.2) ∧
        Γ.d t.2.1 = n₁ ∧ Γ.d t.2.2.2 = m₁) →
      ∃ L' : List (R × Λ × G × Λ),
        (∀ t ∈ L', Γ.s t.2.1 = S.act t.2.2.1 (Γ.s t.2.2.2) ∧
          Γ.d t.2.1 = n₂ ∧ Γ.d t.2.2.2 = m₁ + (n₂ - n₁)) ∧
        (L.map fun t ↦ t.1 • monomial R S t.2.1 t.2.2.1 t.2.2.2).sum =
          (L'.map fun t ↦ t.1 • monomial R S t.2.1 t.2.2.1 t.2.2.2).sum := by
    intro n₁ n₂ m₁ L hle hL
    induction L with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons hd tl ih =>
      rcases hd with ⟨r, μ, g, ν⟩
      have hhd := hL (r, μ, g, ν) List.mem_cons_self
      obtain ⟨Ltl, hLtl_spec, hLtl_sum⟩ :=
        ih (fun t ht ↦ hL t (List.mem_cons_of_mem _ ht))
      let sliceList : List Λ := (Γ.rowSlice (Γ.s μ) (n₂ - n₁)).toList
      let Lhd : List (R × Λ × G × Λ) :=
        sliceList.map fun l ↦ (r, Γ.comp μ l, (S.phi g⁻¹ l)⁻¹, Γ.comp ν (S.act g⁻¹ l))
      refine ⟨Lhd ++ Ltl, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · rcases List.mem_map.mp ht with ⟨l, hl, rfl⟩
          have hl' := Γ.mem_rowSlice.mp (Finset.mem_toList.mp hl)
          have hμl : Γ.s μ = Γ.r l := hl'.2.1.symm
          have hνl : Γ.s ν = Γ.r (S.act g⁻¹ l) := by
            rw [S.r_act, ← hμl, hhd.1, S.act_inv_act]
          refine ⟨by rw [Γ.s_comp hμl, Γ.s_comp hνl, S.s_act, ← S.phi_act_s g⁻¹ l,
            S.act_inv_act], ?_, by rw [Γ.d_comp hνl, S.d_act, hhd.2.2, hl'.2.2]⟩
          rw [Γ.d_comp hμl, hhd.2.1, hl'.2.2]
          ext i; exact Nat.add_sub_of_le (hle i)
        · exact hLtl_spec t ht
      · rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, ← hLtl_sum]
        refine congrArg (· + _) ?_
        rw [monomial_expand_degree hhd.1 (n₂ - n₁), Finset.smul_sum]
        dsimp [Lhd, sliceList]
        rw [List.map_map]
        exact (Finset.sum_map_toList (Γ.rowSlice (Γ.s μ) (n₂ - n₁))
          (fun l ↦ r • monomial R S (Γ.comp μ l) (S.phi g⁻¹ l)⁻¹ (Γ.comp ν (S.act g⁻¹ l)))).symm
  refine homogeneousSubmodule_induction
    (motive := fun x ↦ x = 0 ∨ ∃ (n' m' : Fin k → ℕ) (L : List (R × Λ × G × Λ)),
      degToInt n' - degToInt m' = n ∧
      (∀ t ∈ L, Γ.s t.2.1 = S.act t.2.2.1 (Γ.s t.2.2.2) ∧
        Γ.d t.2.1 = n' ∧ Γ.d t.2.2.2 = m') ∧
      x = (L.map fun t ↦ t.1 • monomial R S t.2.1 t.2.2.1 t.2.2.2).sum) hb ?_ ?_ ?_ ?_
  · intro μ g ν hs hd
    exact Or.inr ⟨Γ.d μ, Γ.d ν, [(1, μ, g, ν)], hd,
      fun t ht ↦ by rw [List.mem_singleton.mp ht]; exact ⟨hs, rfl, rfl⟩, by simp⟩
  · exact Or.inl rfl
  · intro x y ihx ihy
    rcases ihx with rfl | ⟨nx, mx, Lx, hdx, hLx, hx_eq⟩
    · simpa using ihy
    rcases ihy with rfl | ⟨ny, my, Ly, hdy, hLy, hy_eq⟩
    · exact Or.inr ⟨nx, mx, Lx, hdx, hLx, by simpa using hx_eq⟩
    let N := nx ⊔ ny
    obtain ⟨Lx', hLx', hLx_sum⟩ := hexpand nx N mx Lx le_sup_left hLx
    obtain ⟨Ly', hLy', hLy_sum⟩ := hexpand ny N my Ly le_sup_right hLy
    have hm_eq : mx + (N - nx) = my + (N - ny) := by
      apply degToInt_injective k
      rw [degToInt_add, degToInt_sub_of_le le_sup_left, degToInt_add,
        degToInt_sub_of_le le_sup_right]
      ext i
      have hx_i := congrFun hdx i
      have hy_i := congrFun hdy i
      simp only [Pi.add_apply, Pi.sub_apply] at hx_i hy_i ⊢
      omega
    refine Or.inr ⟨N, mx + (N - nx), Lx' ++ Ly', ?_, ?_,
      by rw [hx_eq, hy_eq, hLx_sum, hLy_sum, List.map_append, List.sum_append]⟩
    · rw [degToInt_add, degToInt_sub_of_le le_sup_left, ← hdx]
      ext i
      simp only [N, Pi.add_apply, Pi.sub_apply]
      omega
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hLx' t ht
      · have hty := hLy' t ht
        exact ⟨hty.1, hty.2.1, hty.2.2.trans hm_eq.symm⟩
  · intro c x ihx
    rcases ihx with rfl | ⟨nx, mx, Lx, hdx, hLx, hx_eq⟩
    · exact Or.inl (smul_zero c)
    refine Or.inr ⟨nx, mx, Lx.map (fun t ↦ (c * t.1, t.2)), hdx, ?_, ?_⟩
    · intro t ht
      rcases List.mem_map.mp ht with ⟨t', ht', rfl⟩
      exact hLx t' ht'
    · rw [hx_eq, List.map_map]
      clear hdx hLx hx_eq
      induction Lx with
      | nil => simp
      | cons _ _ ih => simp [smul_add, mul_smul, ih]

/-- Compression identity (`main.tex:419`):
for fixed paths $\mu_0, \nu_0$ of degrees $n'$ and $m'$, multiplying a monomial
$s_\mu u_{s(\mu), g} s_\nu^*$ with $d(\mu) = n'$, $d(\nu) = m'$, and $s(\mu) = g \cdot s(\nu)$
on the left by $s_{\mu_0}^*$ and on the right by $s_{\nu_0}$ gives $u_{s(\mu_0), g}$ if
$(\mu, \nu) = (\mu_0, \nu_0)$ and $0$ otherwise. -/
theorem star_s_mul_monomial_mul_s {μ₀ ν₀ μ ν : Λ} {g : G}
    (hμν : Γ.s μ = S.act g (Γ.s ν))
    (hdμ : Γ.d μ = Γ.d μ₀) (hdν : Γ.d ν = Γ.d ν₀) :
    star (s R S μ₀) * monomial R S μ g ν * s R S ν₀ =
      if μ = μ₀ ∧ ν = ν₀ then u R S (Γ.s μ₀) g else 0 := by
  have hEP := isExelPardoFamily R S
  rw [monomial_def]
  have hassoc : star (s R S μ₀) * (s R S μ * u R S (Γ.s μ) g * star (s R S ν)) * s R S ν₀ =
      (star (s R S μ₀) * s R S μ) * u R S (Γ.s μ) g * (star (s R S ν) * s R S ν₀) := by
    noncomm_ring
  rw [hassoc]
  by_cases hμ : μ = μ₀
  · subst hμ
    by_cases hν : ν = ν₀
    · subst hν
      simp only [and_self, ↓reduceIte, hEP.kp.ck3]
      rw [hEP.s_mul_u (Γ.d_s μ) (Γ.d_s μ) g]
      simp only [↓reduceIte]
      rw [hEP.u_mul_s_vertex (Γ.d_s μ) (Γ.d_s ν) g]
      simp [hμν]
    · simp only [hν, and_false, ↓reduceIte, hEP.kp.ck3_orth hdν hν, mul_zero]
  · simp only [hμ, false_and, ↓reduceIte, hEP.kp.ck3_orth hdμ.symm (Ne.symm hμ), zero_mul]

/-- Theorem 4.2 (Graded Uniqueness, `main.tex:398-425`, ):
Let $(G, \Lambda)$ be a self-similar $k$-graph and let
$\phi : \mathrm{EP}_R(G, \Lambda) \to⋆ₙₐ[R] B$ be a $*$-algebra homomorphism into a $*$-algebra
$B$ over $R$ whose kernel is $\mathbb{Z}^k$-graded (i.e. $\phi(a) = 0 \implies \phi(\pi_n(a)) = 0$
for every $n \in \mathbb{Z}^k$). If $\phi(a) \neq 0$ for every nonzero element of the form
$a = \sum_{g \in F} r(g) u_{v, g}$ with $v \in \Lambda^0$ and a common target vertex
$w \in \Lambda^0$ satisfying $g^{-1} \cdot v = w$ for all $g \in F$, then $\phi$ is injective. -/
theorem graded_uniqueness {B : Type*} [NonUnitalRing B] [StarRing B] [Module R B]
    (φ : ExelPardoAlgebra R S →⋆ₙₐ[R] B)
    (hgraded : ∀ a : ExelPardoAlgebra R S, φ a = 0 →
      ∀ n : Fin k → ℤ, φ (homogProjLinear R S n a) = 0)
    (hfaithful : ∀ {v w : Λ}, Γ.d v = 0 → ∀ (F : Finset G) (r : G → R),
      (∀ g ∈ F, S.act g⁻¹ v = w) →
      (∑ g ∈ F, r g • u R S v g) ≠ 0 →
      φ (∑ g ∈ F, r g • u R S v g) ≠ 0) :
    Function.Injective φ := by
  classical
  have hinj_homog : ∀ (n : Fin k → ℤ) (b : ExelPardoAlgebra R S),
      b ∈ homogeneousSubmodule R S n → φ b = 0 → b = 0 := by
    intro n b hb hφb
    rcases homogeneousSubmodule_exists_uniform_sum hb with rfl | ⟨n', m', L, _, hL, hb_eq⟩
    · rfl
    let pairs : Finset (Λ × Λ) := (L.map fun t ↦ (t.2.1, t.2.2.2)).toFinset
    let fiber (p : Λ × Λ) : List (R × Λ × G × Λ) :=
      L.filter fun t ↦ decide (t.2.1 = p.1 ∧ t.2.2.2 = p.2)
    have hfiber_sum : ∀ (M : List (R × Λ × G × Λ)) (P : Finset (Λ × Λ)),
        (∀ t ∈ M, (t.2.1, t.2.2.2) ∈ P) →
        (M.map fun t ↦ t.1 • monomial R S t.2.1 t.2.2.1 t.2.2.2).sum =
          ∑ p ∈ P,
            ((M.filter fun t ↦ decide (t.2.1 = p.1 ∧ t.2.2.2 = p.2)).map
              fun t ↦ t.1 • monomial R S t.2.1 t.2.2.1 t.2.2.2).sum := by
      intro M P hMP
      induction M with
      | nil => simp
      | cons hd tl ih =>
        rw [List.map_cons, List.sum_cons, ih fun t ht ↦ hMP t (List.mem_cons_of_mem _ ht)]
        have hterm : ∀ p ∈ P,
            (((hd :: tl).filter fun t ↦ decide (t.2.1 = p.1 ∧ t.2.2.2 = p.2)).map
              fun t ↦ t.1 • monomial R S t.2.1 t.2.2.1 t.2.2.2).sum =
              (if p = (hd.2.1, hd.2.2.2) then
                hd.1 • monomial R S hd.2.1 hd.2.2.1 hd.2.2.2 else 0) +
              ((tl.filter fun t ↦ decide (t.2.1 = p.1 ∧ t.2.2.2 = p.2)).map
                fun t ↦ t.1 • monomial R S t.2.1 t.2.2.1 t.2.2.2).sum := by
          intro p _
          rw [List.filter_cons]
          by_cases hp : p = (hd.2.1, hd.2.2.2)
          · subst hp; simp
          · have hneq : ¬ (hd.2.1 = p.1 ∧ hd.2.2.2 = p.2) :=
              fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
            simp [hp, hneq]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [hMP hd List.mem_cons_self]
    have hgroup : ∀ (p : Λ × Λ),
        ∃ (F : Finset G) (r : G → R),
          (∀ g ∈ F, S.act g⁻¹ (Γ.s p.1) = Γ.s p.2) ∧
          ((fiber p).map fun t ↦ t.1 • u R S (Γ.s p.1) t.2.2.1).sum =
            ∑ g ∈ F, r g • u R S (Γ.s p.1) g := by
      intro p
      let F : Finset G := ((fiber p).map fun t ↦ t.2.2.1).toFinset
      let r : G → R := fun g ↦
        (((fiber p).filter fun t ↦ decide (t.2.2.1 = g)).map fun t ↦ t.1).sum
      refine ⟨F, r, ?_, ?_⟩
      · intro g hg
        rcases List.mem_map.mp (List.mem_toFinset.mp hg) with ⟨t, ht, rfl⟩
        rcases List.mem_filter.mp ht with ⟨htL, htdec⟩
        have hp_eq := of_decide_eq_true htdec
        rw [← hp_eq.1, ← hp_eq.2, (hL t htL).1, S.act_inv_act]
      · have hsum_g : ∀ (M : List (R × Λ × G × Λ)) (Fg : Finset G),
            (∀ t ∈ M, t.2.2.1 ∈ Fg) →
            (M.map fun t ↦ t.1 • u R S (Γ.s p.1) t.2.2.1).sum =
              ∑ g ∈ Fg,
                (((M.filter fun t ↦ decide (t.2.2.1 = g)).map fun t ↦ t.1).sum) •
                  u R S (Γ.s p.1) g := by
          intro M Fg hMFg
          induction M with
          | nil => simp
          | cons hd tl ih =>
            rw [List.map_cons, List.sum_cons, ih fun t ht ↦ hMFg t (List.mem_cons_of_mem _ ht)]
            have hterm : ∀ g ∈ Fg,
                ((((hd :: tl).filter fun t ↦ decide (t.2.2.1 = g)).map fun t ↦ t.1).sum) •
                    u R S (Γ.s p.1) g =
                  (if g = hd.2.2.1 then hd.1 • u R S (Γ.s p.1) hd.2.2.1 else 0) +
                  (((tl.filter fun t ↦ decide (t.2.2.1 = g)).map fun t ↦ t.1).sum) •
                    u R S (Γ.s p.1) g := by
              intro g _
              rw [List.filter_cons]
              by_cases hg : g = hd.2.2.1
              · subst hg; simp [add_smul]
              · simp [hg, Ne.symm hg]
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp [hMFg hd List.mem_cons_self]
        exact hsum_g (fiber p) F fun t ht ↦ List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hfiber_zero : ∀ p ∈ pairs,
        ((fiber p).map fun t ↦ t.1 • monomial R S t.2.1 t.2.2.1 t.2.2.2).sum = 0 := by
      intro p hp
      have hp_deg : Γ.d p.1 = n' ∧ Γ.d p.2 = m' := by
        rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨t, ht, htp⟩
        exact ⟨congrArg Prod.fst htp ▸ (hL t ht).2.1, congrArg Prod.snd htp ▸ (hL t ht).2.2⟩
      have hcompress : star (s R S p.1) * b * s R S p.2 =
          ((fiber p).map fun t ↦ t.1 • u R S (Γ.s p.1) t.2.2.1).sum := by
        rw [hb_eq]
        have hcomp_list : ∀ (M : List (R × Λ × G × Λ)),
            (∀ t ∈ M, Γ.s t.2.1 = S.act t.2.2.1 (Γ.s t.2.2.2) ∧
              Γ.d t.2.1 = n' ∧ Γ.d t.2.2.2 = m') →
            star (s R S p.1) *
                (M.map fun t ↦ t.1 • monomial R S t.2.1 t.2.2.1 t.2.2.2).sum *
                s R S p.2 =
              ((M.filter fun t ↦ decide (t.2.1 = p.1 ∧ t.2.2.2 = p.2)).map
                fun t ↦ t.1 • u R S (Γ.s p.1) t.2.2.1).sum := by
          intro M hM
          induction M with
          | nil => simp
          | cons hd tl ih =>
            have hhd := hM hd List.mem_cons_self
            rw [List.map_cons, List.sum_cons, mul_add, add_mul,
              ih fun t ht ↦ hM t (List.mem_cons_of_mem _ ht), List.filter_cons,
              mul_smul_comm, smul_mul_assoc,
              star_s_mul_monomial_mul_s hhd.1 (hhd.2.1.trans hp_deg.1.symm)
                (hhd.2.2.trans hp_deg.2.symm)]
            by_cases hmatch : hd.2.1 = p.1 ∧ hd.2.2.2 = p.2 <;> simp [hmatch]
        exact hcomp_list L hL
      have hφ_compress : φ (((fiber p).map fun t ↦ t.1 • u R S (Γ.s p.1) t.2.2.1).sum) = 0 := by
        rw [← hcompress, map_mul, map_mul, hφb, mul_zero, zero_mul]
      obtain ⟨F, r, hF_act, hF_eq⟩ := hgroup p
      have hu_zero : ((fiber p).map fun t ↦ t.1 • u R S (Γ.s p.1) t.2.2.1).sum = 0 := by
        rw [hF_eq] at hφ_compress ⊢
        by_contra hne
        exact hfaithful (Γ.d_s p.1) F r hF_act hne hφ_compress
      have hfactor : ∀ (M : List (R × Λ × G × Λ)),
          (∀ t ∈ M, t.2.1 = p.1 ∧ t.2.2.2 = p.2) →
          (M.map fun t ↦ t.1 • monomial R S t.2.1 t.2.2.1 t.2.2.2).sum =
            s R S p.1 * (M.map fun t ↦ t.1 • u R S (Γ.s p.1) t.2.2.1).sum * star (s R S p.2) := by
        intro M hM
        induction M with
        | nil => simp
        | cons hd tl ih =>
          have hhd := hM hd List.mem_cons_self
          rw [List.map_cons, List.sum_cons, ih fun t ht ↦ hM t (List.mem_cons_of_mem _ ht),
            List.map_cons, List.sum_cons, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
            monomial_def, hhd.1, hhd.2]
      rw [hfactor (fiber p) (fun t ht ↦ of_decide_eq_true (List.mem_filter.mp ht).2),
        hu_zero, mul_zero, zero_mul]
    rw [hb_eq, hfiber_sum L pairs fun t ht ↦ List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)]
    exact Finset.sum_eq_zero hfiber_zero
  intro a₁ a₂ hφ
  have hsub : φ (a₁ - a₂) = 0 := by rw [map_sub, hφ, sub_self]
  obtain ⟨F, _, hF_sum⟩ := homogProjLinear_finite_support (a₁ - a₂)
  exact sub_eq_zero.mp <| hF_sum.trans <| Finset.sum_eq_zero fun n _ ↦
    hinj_homog n _ (homogProjLinear_mem n (a₁ - a₂)) (hgraded (a₁ - a₂) hsub n)

/-- Corollary of Theorem 4.2 (`main.tex:398-425`, ) for any
$\mathbb{Z}^k$-graded $*$-algebra $B$ presented via `DirectSum.Decomposition`. -/
theorem graded_uniqueness_of_decomposition {B : Type*} [NonUnitalRing B] [StarRing B] [Module R B]
    (Bgrad : (Fin k → ℤ) → Submodule R B) [DirectSum.Decomposition Bgrad]
    (φ : ExelPardoAlgebra R S →⋆ₙₐ[R] B)
    (hmap : ∀ (n : Fin k → ℤ) (a : ExelPardoAlgebra R S),
      a ∈ homogeneousSubmodule R S n → φ a ∈ Bgrad n)
    (hfaithful : ∀ {v w : Λ}, Γ.d v = 0 → ∀ (F : Finset G) (r : G → R),
      (∀ g ∈ F, S.act g⁻¹ v = w) →
      (∑ g ∈ F, r g • u R S v g) ≠ 0 →
      φ (∑ g ∈ F, r g • u R S v g) ≠ 0) :
    Function.Injective φ := by
  refine graded_uniqueness φ (fun a hφa n ↦ ?_) hfaithful
  obtain ⟨F, hF_out, hF_sum⟩ := homogProjLinear_finite_support a
  let elem (m : Fin k → ℤ) : Bgrad m :=
    ⟨φ (homogProjLinear R S m a), hmap m _ (homogProjLinear_mem m a)⟩
  let d : DirectSum (Fin k → ℤ) (fun m ↦ Bgrad m) :=
    ∑ m ∈ F, DirectSum.of (fun m ↦ Bgrad m) m (elem m)
  have hd_coe : DirectSum.coeAddMonoidHom Bgrad d = 0 := by
    dsimp [d]
    rw [map_sum, Finset.sum_congr rfl fun m _ ↦ DirectSum.coeAddMonoidHom_of Bgrad m (elem m)]
    change (∑ m ∈ F, φ (homogProjLinear R S m a)) = 0
    rw [← map_sum, ← hF_sum, hφa]
  have hd_zero : d = 0 :=
    (DirectSum.decompose Bgrad).symm.injective
      (hd_coe.trans (map_zero (DirectSum.coeAddMonoidHom Bgrad)).symm)
  have hdn : (d n : B) = 0 := by rw [hd_zero]; rfl
  have hsum_apply : ∀ (T : Finset (Fin k → ℤ))
      (f : (Fin k → ℤ) → DirectSum (Fin k → ℤ) (fun m ↦ Bgrad m)),
      ((∑ m ∈ T, f m) n : B) = ∑ m ∈ T, (f m n : B) := by
    intro T f
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert m T hm ih =>
      rw [Finset.sum_insert hm, DFinsupp.add_apply, Submodule.coe_add, ih, Finset.sum_insert hm]
  dsimp [d] at hdn
  rw [hsum_apply] at hdn
  have hterm : ∀ m ∈ F,
      ((DirectSum.of (fun m ↦ Bgrad m) m (elem m)) n : B) =
        if m = n then φ (homogProjLinear R S n a) else 0 := by
    intro m _
    by_cases hmn : m = n
    · subst hmn; simp [DirectSum.of_eq_same, elem]
    · simp only [hmn, ↓reduceIte,
        DirectSum.of_eq_of_ne (β := fun m ↦ Bgrad m) m n (elem m) (Ne.symm hmn),
        ZeroMemClass.coe_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hdn
  by_cases hn : n ∈ F
  · simpa [hn] using hdn
  · rw [hF_out n hn, map_zero]

end ExelPardoAlgebra

end

end Papers.arxiv_2202_06906
