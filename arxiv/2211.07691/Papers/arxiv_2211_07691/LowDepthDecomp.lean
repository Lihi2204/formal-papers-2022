module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.DerivativeStructure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Low-Depth Homogeneous Formula Decomposition

Formalization of Section 4.1 (`sec_low_depth_lb.tex:1-91`) of `arXiv:2211.07691`:

- `HasManyLowDegFactors` and `low_depth_formula_decomp` (Lemma 4.1, `lem:low-depth-structural`,
  `sec_low_depth_lb.tex:9-90`): decomposition of any homogeneous formula of product-depth `≤ Δ`
  and degree `D ≥ r ≥ 1` into `s ≤ C.nodeCount` homogeneous products each having many low-degree
  factors at some scale `r^{2^{1 - δ}}`.
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib.Circuits.Arithmetic

variable {K : Type*} [Field K]

/-! ### Helper lemmas for homogeneous formulas and factor merging -/

section HomogHelpers

/-- Two homogeneity degrees of a nonzero polynomial must coincide. -/
theorem eq_of_isHomogeneous_ne_zero {σ : Type*} {P : MvPolynomial σ K} {d₁ d₂ : ℕ}
    (hP : P ≠ 0) (h₁ : P.IsHomogeneous d₁) (h₂ : P.IsHomogeneous d₂) : d₁ = d₂ := by
  classical
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hm⟩ := hsupp
  have hc : P.coeff m ≠ 0 := mem_support_iff.mp hm
  exact (h₁ hc).symm.trans (h₂ hc)

/-- A formula of `productDepth = 0` computes a polynomial of `totalDegree ≤ 1`. -/
theorem totalDegree_le_one_of_productDepth_zero {n : ℕ} {F : SPFormula K n}
    (hpd : F.productDepth = 0) : F.polynomial.totalDegree ≤ 1 := by
  induction F with
  | input i =>
    rw [SPFormula.polynomial_input]
    simp [totalDegree_X]
  | gate op args ih =>
    cases op with
    | const a =>
      simp [SPFormula.polynomial, Cslib.Circuits.Formula.eval, sigmaPiInterpretationWith]
    | add m c =>
      rw [SPFormula.polynomial_add]
      refine totalDegree_finsetSum_le fun j _ => ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      have hpdj : SPFormula.productDepth (args j) = 0 := by
        have hle : SPFormula.productDepth (args j) ≤ (SPFormula.add c args).productDepth := by
          rw [SPFormula.productDepth_add]
          exact Finset.le_sup (f := fun i => SPFormula.productDepth (args i)) (Finset.mem_univ j)
        change (SPFormula.add c args).productDepth = 0 at hpd
        omega
      exact ih j hpdj
    | mul m =>
      have : (SPFormula.mul args).productDepth ≠ 0 := by
        rw [SPFormula.productDepth_mul]
        omega
      exact absurd hpd this

private theorem list_perm_filter_append_filter_not {α : Type*} (p : α → Bool) :
    ∀ L : List α, (L.filter p ++ L.filter fun x => !p x).Perm L
  | [] => by simp
  | a :: as => by
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans ((list_perm_filter_append_filter_not p as).cons a)
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact (list_perm_filter_append_filter_not p as).cons a

/-- Helper: merge pairs of homogeneous factors of degree `< B / 2` in a list until at most one
factor has degree `< B / 2`, preserving the product, total degree, positivity of factor degrees,
and the upper bound `< B`. -/
private theorem merge_small_factors {n : ℕ} {B : ℝ}
    (L : List (ℕ × MvPolynomial (Fin n) K))
    (hpos : ∀ x ∈ L, 1 ≤ x.1)
    (hlt : ∀ x ∈ L, (x.1 : ℝ) < B)
    (hhom : ∀ x ∈ L, x.2.IsHomogeneous x.1) :
    ∃ L' : List (ℕ × MvPolynomial (Fin n) K),
      (L'.map Prod.snd).prod = (L.map Prod.snd).prod ∧
      (L'.map Prod.fst).sum = (L.map Prod.fst).sum ∧
      (∀ x ∈ L', 1 ≤ x.1) ∧
      (∀ x ∈ L', (x.1 : ℝ) < B) ∧
      (∀ x ∈ L', x.2.IsHomogeneous x.1) ∧
      (L'.filter fun x => decide ((x.1 : ℝ) < B / 2)).length ≤ 1 := by
  classical
  suffices h : ∀ m (L : List (ℕ × MvPolynomial (Fin n) K)), L.length = m →
      (∀ x ∈ L, 1 ≤ x.1) → (∀ x ∈ L, (x.1 : ℝ) < B) → (∀ x ∈ L, x.2.IsHomogeneous x.1) →
      ∃ L' : List (ℕ × MvPolynomial (Fin n) K),
        (L'.map Prod.snd).prod = (L.map Prod.snd).prod ∧
        (L'.map Prod.fst).sum = (L.map Prod.fst).sum ∧
        (∀ x ∈ L', 1 ≤ x.1) ∧
        (∀ x ∈ L', (x.1 : ℝ) < B) ∧
        (∀ x ∈ L', x.2.IsHomogeneous x.1) ∧
        (L'.filter fun x => decide ((x.1 : ℝ) < B / 2)).length ≤ 1 from
    h L.length L rfl hpos hlt hhom
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro L hlen hpos hlt hhom
    let p : ℕ × MvPolynomial (Fin n) K → Bool := fun x => decide ((x.1 : ℝ) < B / 2)
    by_cases hsmall : (L.filter p).length ≤ 1
    · exact ⟨L, rfl, rfl, hpos, hlt, hhom, hsmall⟩
    · have h2 : 2 ≤ (L.filter p).length := by omega
      -- Split `L` into `small = L.filter p` and `large = L.filter (fun x => !p x)`.
      have hperm : L.Perm (L.filter p ++ L.filter (fun x => !p x)) :=
        (list_perm_filter_append_filter_not p L).symm
      rcases hsf : L.filter p with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · simp [hsf] at h2
      · simp [hsf] at h2
      · let merged : ℕ × MvPolynomial (Fin n) K := (x.1 + y.1, x.2 * y.2)
        let L₁ : List (ℕ × MvPolynomial (Fin n) K) :=
          merged :: (rest ++ L.filter (fun z => !p z))
        have hx_mem : x ∈ L.filter p := by rw [hsf]; exact List.mem_cons_self ..
        have hy_mem : y ∈ L.filter p := by
          rw [hsf]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have hxL : x ∈ L := (List.mem_filter.mp hx_mem).1
        have hyL : y ∈ L := (List.mem_filter.mp hy_mem).1
        have hxp : (x.1 : ℝ) < B / 2 := of_decide_eq_true (List.mem_filter.mp hx_mem).2
        have hyp : (y.1 : ℝ) < B / 2 := of_decide_eq_true (List.mem_filter.mp hy_mem).2
        have hlen₁ : L₁.length < m := by
          have hplen := hperm.length_eq
          rw [List.length_append, hsf] at hplen
          simp only [L₁, List.length_cons, List.length_append] at hplen ⊢
          omega
        have hprod₁ : (L₁.map Prod.snd).prod = (L.map Prod.snd).prod := by
          have hp := (hperm.map Prod.snd).prod_eq
          rw [hp, List.map_append, List.prod_append, hsf]
          simp only [L₁, merged, List.map_cons, List.map_append, List.prod_cons, List.prod_append]
          ring
        have hsum₁ : (L₁.map Prod.fst).sum = (L.map Prod.fst).sum := by
          have hp := (hperm.map Prod.fst).sum_eq
          rw [hp, List.map_append, List.sum_append, hsf]
          simp only [L₁, merged, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
          omega
        have hmem_orig : ∀ z ∈ rest ++ L.filter (fun w => !p w), z ∈ L := by
          intro z hz
          rw [List.mem_append] at hz
          rcases hz with hz | hz
          · have hz' : z ∈ L.filter p := by
              rw [hsf]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
            exact (List.mem_filter.mp hz').1
          · exact (List.mem_filter.mp hz).1
        have hpos₁ : ∀ z ∈ L₁, 1 ≤ z.1 := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · have := hpos x hxL; have := hpos y hyL; dsimp [merged]; omega
          · exact hpos z (hmem_orig z hz)
        have hlt₁ : ∀ z ∈ L₁, (z.1 : ℝ) < B := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · dsimp [merged]; push_cast; linarith
          · exact hlt z (hmem_orig z hz)
        have hhom₁ : ∀ z ∈ L₁, z.2.IsHomogeneous z.1 := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact (hhom x hxL).mul (hhom y hyL)
          · exact hhom z (hmem_orig z hz)
        obtain ⟨L', hprod', hsum', hpos', hlt', hhom', hsmall'⟩ :=
          ih L₁.length hlen₁ L₁ rfl hpos₁ hlt₁ hhom₁
        exact ⟨L', hprod'.trans hprod₁, hsum'.trans hsum₁, hpos', hlt', hhom', hsmall'⟩

/-- Elementary exponent identity: `(√r) ^ (2 ^ (1 - δ)) = r ^ (2 ^ (1 - (δ + 1)))`. -/
private theorem sqrt_rpow_two_zpow {r : ℝ} (hr : 0 ≤ r) (δ : ℕ) :
    (Real.sqrt r) ^ ((2 : ℝ) ^ (1 - (δ : ℤ))) = r ^ ((2 : ℝ) ^ (1 - ((δ + 1 : ℕ) : ℤ))) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr]
  congr 1
  have h1 : (1 - ((δ + 1 : ℕ) : ℤ)) = (1 - (δ : ℤ)) - 1 := by push_cast; ring
  rw [h1, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

end HomogHelpers

/-! ### Lemma 4.1: Decomposition of low-depth homogeneous formulas -/

section LowDepthDecomp

/-- The low-degree factor condition (Item 2 of Lemma 4.1, `sec_low_depth_lb.tex:16-19`):
either at least `r^{2^{1 - Δ}}` factors have degree `1`, or for some `δ ∈ [2..Δ]`,
at least `r^{2^{1 - δ}} - 1` factors have degree `≈_2 r^{2^{1 - δ}}`. -/
@[expose]
def HasManyLowDegFactors (Δ : ℕ) (r : ℝ) {t : ℕ} (ds : Fin t → ℕ) : Prop :=
  r ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) ≤ ((Finset.univ.filter fun j : Fin t => ds j = 1).card : ℝ) ∨
    ∃ δ ∈ Finset.Icc 2 Δ,
      let _ := Classical.propDecidable
      r ^ ((2 : ℝ) ^ (1 - (δ : ℤ))) - 1 ≤
        ((Finset.univ.filter fun j : Fin t =>
          approxFactor 2 (ds j : ℝ) (r ^ ((2 : ℝ) ^ (1 - (δ : ℤ))))).card : ℝ)

/-- Appending a factor preserves `HasManyLowDegFactors`. -/
private theorem hasManyLowDegFactors_snoc {Δ t : ℕ} {r : ℝ} {ds : Fin t → ℕ} (dextra : ℕ)
    (h : HasManyLowDegFactors Δ r ds) :
    HasManyLowDegFactors Δ r (Fin.snoc (α := fun _ => ℕ) ds dextra) := by
  classical
  have hcard_le : ∀ (P : ℕ → Prop) [DecidablePred P],
      (Finset.univ.filter fun j : Fin t => P (ds j)).card ≤
        (Finset.univ.filter fun j : Fin (t + 1) =>
          P (Fin.snoc (α := fun _ => ℕ) ds dextra j)).card := by
    intro P _
    refine Finset.card_le_card_of_injOn Fin.castSucc (fun j hj => ?_)
      (fun a _ b _ hab => Fin.castSucc_injective t hab)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.snoc_castSucc] at hj ⊢
    exact hj
  rcases h with h1 | ⟨δ, hδ, h2⟩
  · left
    exact h1.trans (by exact_mod_cast hcard_le (fun d => d = 1))
  · right
    refine ⟨δ, hδ, h2.trans ?_⟩
    exact_mod_cast hcard_le (fun d => approxFactor 2 (d : ℝ) (r ^ ((2 : ℝ) ^ (1 - (δ : ℤ)))))

/-- **Lemma 4.1 (Decomposition of low-depth homogeneous formulas)** (`lem:low-depth-structural`,
`sec_low_depth_lb.tex:9-90`): for any `Δ ≥ 1`, real threshold `1 ≤ r ≤ D`, and homogeneous
formula `C : SPFormula K n` of product-depth `≤ Δ` computing a homogeneous polynomial of degree
`D`, there exist `s ≤ C.nodeCount` homogeneous products `∏_{j : Fin (ts i)} Q i j` summing to
`C.polynomial`, where each factor `Q i j` is homogeneous of positive degree `ds i j` summing to `D`
(so `ts i ≤ D`) and satisfies `HasManyLowDegFactors Δ r (ds i)`. -/
theorem low_depth_formula_decomp {n : ℕ} :
    ∀ (Δ : ℕ), 1 ≤ Δ →
    ∀ (r : ℝ), 1 ≤ r →
    ∀ {D : ℕ}, r ≤ (D : ℝ) →
    ∀ (C : SPFormula K n),
      IsHomogeneousFormula C →
      C.productDepth ≤ Δ →
      C.polynomial.IsHomogeneous D →
      ∃ (s : ℕ) (ts : Fin s → ℕ) (ds : (i : Fin s) → Fin (ts i) → ℕ)
        (Q : (i : Fin s) → Fin (ts i) → MvPolynomial (Fin n) K),
        s ≤ C.nodeCount ∧
        C.polynomial = ∑ i : Fin s, ∏ j : Fin (ts i), Q i j ∧
        ∀ i : Fin s,
          (∀ j, (Q i j).IsHomogeneous (ds i j)) ∧
          (∀ j, 1 ≤ ds i j) ∧
          (∑ j, ds i j = D) ∧
          HasManyLowDegFactors Δ r (ds i) := by
  classical
  intro Δ hΔ
  induction Δ with
  | zero => omega
  | succ Δ' ihΔ =>
    intro r hr D hrD C hhom hpd hD
    induction C with
    | input v =>
      have hXne : (X v : MvPolynomial (Fin n) K) ≠ 0 := X_ne_zero v
      have hD1 : D = 1 :=
        (eq_of_isHomogeneous_ne_zero hXne (by simpa using hD) (isHomogeneous_X K v))
      have hr1 : r = 1 := by subst hD1; simp only [Nat.cast_one] at hrD; linarith
      refine ⟨1, fun _ => 1, fun _ _ => 1, fun _ _ => X v, by simp, by simp, fun i => ?_⟩
      refine ⟨fun _ => isHomogeneous_X K v, fun _ => le_rfl, by simp [hD1], Or.inl ?_⟩
      simp [hr1]
    | gate op args ihC =>
      by_cases hzero : SPFormula.polynomial (.gate op args : SPFormula K n) = 0
      · exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
          Nat.zero_le _, by simp [hzero], fun i => i.elim0⟩
      · have hDpos : 1 ≤ D := by
          have : (1 : ℝ) ≤ (D : ℝ) := hr.trans hrD
          exact_mod_cast this
        cases op with
        | const a =>
          have hC0 :
              (SPFormula.polynomial (.gate (.const a) args : SPFormula K n)).IsHomogeneous 0 := by
            have heq : SPFormula.polynomial (.gate (.const a) args : SPFormula K n) = C a := rfl
            rw [heq]
            exact isHomogeneous_C _ _
          have hD0 : D = 0 := eq_of_isHomogeneous_ne_zero hzero hD hC0
          omega
        | add m c =>
          -- Drop summands whose degree differs from `D` via `homogeneousComponent D`.
          have hargs_hom : ∀ j : Fin m, IsHomogeneousFormula (args j) := hhom.2
          have hargs_pd : ∀ j : Fin m, SPFormula.productDepth (args j) ≤ Δ' + 1 := fun j =>
            (Finset.le_sup (f :=
              fun i => SPFormula.productDepth (args i)) (Finset.mem_univ j)).trans
              (by simpa [SPFormula.productDepth_add] using hpd)
          have hchild_deg : ∀ j : Fin m, ∃ d, (SPFormula.polynomial (args j)).IsHomogeneous d :=
            fun j => by
            cases harg : args j with
            | input v => exact ⟨1, by simp [isHomogeneous_X]⟩
            | gate op' args' =>
              have h' := hargs_hom j
              rw [harg] at h'
              exact h'.1
          let J : Finset (Fin m) :=
            Finset.univ.filter fun j => (SPFormula.polynomial (args j)).IsHomogeneous D
          have hhc_self : ∀ {p : MvPolynomial (Fin n) K}, p.IsHomogeneous D →
              homogeneousComponent D p = p := fun {p} hp => by
            ext m'
            rw [coeff_homogeneousComponent]
            split_ifs with hm'
            · rfl
            · by_contra hne
              exact hm' (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hp (Ne.symm hne))
          have hpoly_eq : (SPFormula.add c args).polynomial =
              ∑ j ∈ J, C (c j) * SPFormula.polynomial (args j) := by
            have hhc := (hhc_self hD).symm
            rw [SPFormula.polynomial_add] at hhc ⊢
            rw [hhc, map_sum]
            rw [← Finset.sum_subset (Finset.subset_univ J)]
            · refine Finset.sum_congr rfl fun j hj => ?_
              have hjD : (SPFormula.polynomial (args j)).IsHomogeneous D :=
                (Finset.mem_filter.mp hj).2
              exact hhc_self (hjD.C_mul (c j))
            · intro j _ hjJ
              have hnotD : ¬ (SPFormula.polynomial (args j)).IsHomogeneous D := by
                simpa [J] using hjJ
              obtain ⟨d_j, hdj⟩ := hchild_deg j
              have hne : d_j ≠ D := fun heq => hnotD (heq ▸ hdj)
              exact homogeneousComponent_eq_zero' D
                  (C (c j) * SPFormula.polynomial (args j)) fun m' hm' => by
                have hm_deg : m'.degree = d_j := by
                  simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                    (hdj.C_mul (c j)) (mem_support_iff.mp hm')
                omega
          -- Apply inner IH to each `j ∈ J`.
          have hdecomp_j : ∀ j : Fin m, j ∈ J →
              ∃ (s_j : ℕ) (ts_j : Fin s_j → ℕ) (ds_j : (i : Fin s_j) → Fin (ts_j i) → ℕ)
                (Q_j : (i : Fin s_j) → Fin (ts_j i) → MvPolynomial (Fin n) K),
                s_j ≤ (args j).nodeCount ∧
                SPFormula.polynomial (args j) = ∑ i : Fin s_j, ∏ u : Fin (ts_j i), Q_j i u ∧
                ∀ i : Fin s_j,
                  (∀ u, (Q_j i u).IsHomogeneous (ds_j i u)) ∧
                  (∀ u, 1 ≤ ds_j i u) ∧
                  (∑ u, ds_j i u = D) ∧
                  HasManyLowDegFactors (Δ' + 1) r (ds_j i) :=
            fun j hj => ihC j (hargs_hom j) (hargs_pd j) (Finset.mem_filter.mp hj).2
          -- Pack into a `Sigma` over `j : J` and reindex by `Fin s`.
          let sF : J → ℕ := fun j => (hdecomp_j j.1 j.2).choose
          let tsF : (j : J) → Fin (sF j) → ℕ :=
            fun j => (hdecomp_j j.1 j.2).choose_spec.choose
          let dsF : (j : J) → (i : Fin (sF j)) → Fin (tsF j i) → ℕ :=
            fun j => (hdecomp_j j.1 j.2).choose_spec.choose_spec.choose
          let QF : (j : J) → (i : Fin (sF j)) → Fin (tsF j i) → MvPolynomial (Fin n) K :=
            fun j => (hdecomp_j j.1 j.2).choose_spec.choose_spec.choose_spec.choose
          have hspecF : ∀ j : J,
              sF j ≤ (args j.1).nodeCount ∧
              SPFormula.polynomial (args j.1) = ∑ i : Fin (sF j), ∏ u : Fin (tsF j i), QF j i u ∧
              ∀ i : Fin (sF j),
                (∀ u, (QF j i u).IsHomogeneous (dsF j i u)) ∧
                (∀ u, 1 ≤ dsF j i u) ∧
                (∑ u, dsF j i u = D) ∧
                HasManyLowDegFactors (Δ' + 1) r (dsF j i) :=
            fun j => (hdecomp_j j.1 j.2).choose_spec.choose_spec.choose_spec.choose_spec
          let Idx := Σ j : J, Fin (sF j)
          let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
          -- Scale the first factor (index `0`) of each term by `C (c j)`.
          let Qscaled (idx : Idx) (u : Fin (tsF idx.1 idx.2)) : MvPolynomial (Fin n) K :=
            if u.1 = 0 then C (c idx.1.1) * QF idx.1 idx.2 u else QF idx.1 idx.2 u
          have hts_pos : ∀ idx : Idx, 0 < tsF idx.1 idx.2 := by
            intro idx
            have hsum := ((hspecF idx.1).2.2 idx.2).2.2.1
            by_contra h0
            have htz : tsF idx.1 idx.2 = 0 := by omega
            have : ∑ u : Fin (tsF idx.1 idx.2), dsF idx.1 idx.2 u = 0 :=
              Finset.sum_eq_zero fun u _ => absurd u.isLt (by omega)
            omega
          refine ⟨Fintype.card Idx, fun i => tsF (e i).1 (e i).2,
            fun i => dsF (e i).1 (e i).2, fun i => Qscaled (e i), ?_, ?_, ?_⟩
          · rw [Cslib.Circuits.Formula.nodeCount_gate]
            have hcard : Fintype.card Idx = ∑ j : J, sF j := by
              simp [Idx, Fintype.card_sigma]
            calc Fintype.card Idx = ∑ j : J, sF j := hcard
              _ ≤ ∑ j : J, (args j.1).nodeCount :=
                  Finset.sum_le_sum fun j _ => (hspecF j).1
              _ = ∑ j ∈ J, (args j).nodeCount :=
                  Finset.sum_coe_sort J fun j => (args j).nodeCount
              _ ≤ ∑ j : Fin m, (args j).nodeCount :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
              _ ≤ (∑ j : Fin m, (args j).nodeCount) + 1 := Nat.le_succ _
          · rw [hpoly_eq, ← Finset.sum_coe_sort J]
            trans ∑ idx : Idx, ∏ u : Fin (tsF idx.1 idx.2), Qscaled idx u
            · rw [Fintype.sum_sigma]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [(hspecF j).2.1, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              let u₀ : Fin (tsF j i) := ⟨0, hts_pos ⟨j, i⟩⟩
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀)]
              simp only [Qscaled, u₀, ↓reduceIte, mul_assoc]
              congr 2
              refine Finset.prod_congr rfl fun u hu => ?_
              have hne : u.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hu).1 (Fin.ext h0)
              simp [hne]
            · exact (Equiv.sum_comp e fun idx =>
                ∏ u : Fin (tsF idx.1 idx.2), Qscaled idx u).symm
          · intro i
            have hsp := (hspecF (e i).1).2.2 (e i).2
            refine ⟨fun u => ?_, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
            dsimp only [Qscaled]
            split_ifs
            · exact (hsp.1 u).C_mul _
            · exact hsp.1 u
        | mul m =>
          -- Every factor `SPFormula.polynomial (args j)` is nonzero and homogeneous of some degree
          -- `d_j`.
          rw [SPFormula.polynomial_mul] at hzero hD
          have harg_ne : ∀ j : Fin m, SPFormula.polynomial (args j) ≠ 0 := fun j h0 =>
            hzero (Finset.prod_eq_zero (Finset.mem_univ j) h0)
          have hargs_hom : ∀ j : Fin m, IsHomogeneousFormula (args j) := hhom.2
          have hchild_deg : ∀ j : Fin m, ∃ d, (SPFormula.polynomial (args j)).IsHomogeneous d :=
            fun j => by
            cases harg : args j with
            | input v => exact ⟨1, by simp [isHomogeneous_X]⟩
            | gate op' args' =>
              have h' := hargs_hom j
              rw [harg] at h'
              exact h'.1
          choose dchild hdchild using hchild_deg
          have hsum_d : ∑ j : Fin m, dchild j = D :=
            eq_of_isHomogeneous_ne_zero hzero
              (IsHomogeneous.prod Finset.univ _ dchild fun j _ => hdchild j) hD
          have hpd_child : ∀ j : Fin m, SPFormula.productDepth (args j) ≤ Δ' := fun j => by
            have hle : SPFormula.productDepth (args j) + 1 ≤ (SPFormula.mul args).productDepth := by
              rw [SPFormula.productDepth_mul]
              exact Nat.add_le_add_right
                (Finset.le_sup (f :=
                  fun i => SPFormula.productDepth (args i)) (Finset.mem_univ j)) 1
            change (SPFormula.mul args).productDepth ≤ Δ' + 1 at hpd
            omega
          -- Split `Fin m` into positive-degree factors `J₊` and degree-0 factors `J₀`.
          let Jpos : Finset (Fin m) := Finset.univ.filter fun j => 1 ≤ dchild j
          have hJpos_ne : Jpos.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hall0 : ∀ j : Fin m, dchild j = 0 := fun j => by
              by_contra hne
              have : j ∈ Jpos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
              rw [hempty] at this
              exact Finset.notMem_empty j this
            have : ∑ j : Fin m, dchild j = 0 := Finset.sum_eq_zero fun j _ => hall0 j
            omega
          let c₀ : MvPolynomial (Fin n) K := ∏ j ∈ Jposᶜ, SPFormula.polynomial (args j)
          have hc₀_hom : c₀.IsHomogeneous 0 := by
            have h0 : (∑ j ∈ Jposᶜ, dchild j) = 0 := Finset.sum_eq_zero fun j hj => by
              have hnot : ¬ (1 ≤ dchild j) := by
                simpa [Jpos, Finset.mem_compl, Finset.mem_filter] using hj
              omega
            rw [← h0]
            exact IsHomogeneous.prod Jposᶜ _ dchild fun j _ => hdchild j
          have hprod_split : ∏ j : Fin m, SPFormula.polynomial (args j) =
              c₀ * ∏ j ∈ Jpos, SPFormula.polynomial (args j) := by
            rw [mul_comm, ← Finset.prod_mul_prod_compl Jpos]
          have hsum_Jpos : ∑ j ∈ Jpos, dchild j = D := by
            rw [← hsum_d, ← Finset.sum_add_sum_compl Jpos]
            have h0 : ∑ j ∈ Jposᶜ, dchild j = 0 := Finset.sum_eq_zero fun j hj => by
              have hnot : ¬ (1 ≤ dchild j) := by
                simpa [Jpos, Finset.mem_compl, Finset.mem_filter] using hj
              omega
            omega
          -- Branch on `Δ' = 0` (so `Δ = 1`) vs `Δ' ≥ 1` (so `Δ ≥ 2`).
          rcases Nat.eq_zero_or_pos Δ' with rfl | hΔ'pos
          · -- `Δ = 1`: every child has `productDepth = 0`, hence `dchild j ≤ 1`.
            have hle1 : ∀ j : Fin m, dchild j ≤ 1 := fun j => by
              have htd := totalDegree_le_one_of_productDepth_zero
                (Nat.eq_zero_of_le_zero (hpd_child j))
              have hsupp := MvPolynomial.support_nonempty.mpr (harg_ne j)
              obtain ⟨e, he⟩ := hsupp
              have hdeg : e.degree = dchild j := by
                simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                  hdchild j (mem_support_iff.mp he)
              have hle_td : e.sum (fun _ v => v) ≤ (SPFormula.polynomial (args j)).totalDegree :=
                le_totalDegree he
              change e.sum (fun _ v => v) = dchild j at hdeg
              omega
            have hd1_Jpos : ∀ j ∈ Jpos, dchild j = 1 := fun j hj => by
              have := (Finset.mem_filter.mp hj).2
              have := hle1 j
              omega
            have hcard_Jpos : Jpos.card = D := by
              rw [← hsum_Jpos]
              simpa using (Finset.sum_congr rfl fun j hj => hd1_Jpos j hj).symm
            let eJ : Fin Jpos.card ≃ Jpos :=
              (Fintype.equivFinOfCardEq (Fintype.card_coe Jpos)).symm
            -- Absorb `c₀` into factor `0` (possible since `Jpos.card = D ≥ 1`).
            let Q1 (u : Fin Jpos.card) : MvPolynomial (Fin n) K :=
              if u.1 = 0 then c₀ * SPFormula.polynomial (args (eJ u).1)
              else SPFormula.polynomial (args (eJ u).1)
            refine ⟨1, fun _ => Jpos.card, fun _ _ => 1, fun _ => Q1, ?_, ?_, ?_⟩
            · rw [Cslib.Circuits.Formula.nodeCount_gate]; omega
            · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
                SPFormula.polynomial_mul, hprod_split]
              let u₀ : Fin Jpos.card := ⟨0, by omega⟩
              rw [← Finset.mul_prod_erase Finset.univ Q1 (Finset.mem_univ u₀)]
              have hrest : ∏ u ∈ Finset.univ.erase u₀, Q1 u =
                  ∏ u ∈ Finset.univ.erase u₀, SPFormula.polynomial (args (eJ u).1) := by
                refine Finset.prod_congr rfl fun u hu => ?_
                have hne : u.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hu).1 (Fin.ext h0)
                simp [Q1, hne]
              rw [hrest]
              simp only [Q1, u₀, ↓reduceIte, mul_assoc]
              rw [Finset.mul_prod_erase Finset.univ (fun u => SPFormula.polynomial (args (eJ u).1))
                (Finset.mem_univ u₀)]
              congr 1
              rw [Equiv.prod_comp eJ (fun j : Jpos => SPFormula.polynomial (args j.1)),
                Finset.prod_coe_sort Jpos fun j => SPFormula.polynomial (args j)]
            · intro _
              refine ⟨fun u => ?_, fun _ => le_rfl, by simp [hcard_Jpos], Or.inl ?_⟩
              · dsimp only [Q1]
                split_ifs
                · simpa [hd1_Jpos (eJ u).1 (eJ u).2] using hc₀_hom.mul (hdchild (eJ u).1)
                · simpa [hd1_Jpos (eJ u).1 (eJ u).2] using hdchild (eJ u).1
              · simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin,
                  hcard_Jpos]
                have hexp : (1 - ((0 + 1 : ℕ) : ℤ)) = 0 := by omega
                rw [hexp, zpow_zero, Real.rpow_one]
                exact hrD
          · -- `Δ = Δ' + 1 ≥ 2`: split into Case 1 (`∃ j* ∈ Jpos, √r ≤ d_{j*}`) and Case 2.
            by_cases hcase1 : ∃ j ∈ Jpos, Real.sqrt r ≤ (dchild j : ℝ)
            · obtain ⟨jstar, hjstar, hdeg_big⟩ := hcase1
              have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr
              obtain ⟨s', ts', ds', Q', hs'_le, hpoly', hspec'⟩ :=
                ihΔ hΔ'pos (Real.sqrt r) hsqrt_ge1 hdeg_big (args jstar)
                  (hargs_hom jstar) (hpd_child jstar) (hdchild jstar)
              have hs'_node : s' ≤ (SPFormula.mul args).nodeCount := by
                rw [Cslib.Circuits.Formula.nodeCount_gate]
                have hjle : (args jstar).nodeCount ≤ ∑ j : Fin m, (args j).nodeCount :=
                  Finset.single_le_sum (f := fun j : Fin m => (args j).nodeCount)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ jstar)
                have hsum_eq : (∑ j, (args j).nodeCount) = ∑ j : Fin m, (args j).nodeCount := rfl
                rw [hsum_eq]
                omega
              let rest : MvPolynomial (Fin n) K :=
                ∏ j ∈ Finset.univ.erase jstar, SPFormula.polynomial (args j)
              have hrest_hom : rest.IsHomogeneous (D - dchild jstar) := by
                have hsum_er : ∑ j ∈ Finset.univ.erase jstar, dchild j = D - dchild jstar := by
                  have h1 := Finset.add_sum_erase Finset.univ dchild (Finset.mem_univ jstar)
                  omega
                rw [← hsum_er]
                exact IsHomogeneous.prod _ _ dchild fun j _ => hdchild j
              have hmul_eq : (SPFormula.mul args).polynomial =
                  SPFormula.polynomial (args jstar) * rest := by
                rw [SPFormula.polynomial_mul]
                exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jstar)).symm
              -- Transfer `HasManyLowDegFactors Δ' (√r)` to `HasManyLowDegFactors (Δ' + 1) r`.
              have htransfer : ∀ {t : ℕ} {ds : Fin t → ℕ},
                  HasManyLowDegFactors Δ' (Real.sqrt r) ds →
                  HasManyLowDegFactors (Δ' + 1) r ds := by
                intro t ds h
                rcases h with h1 | ⟨δ, hδ, h2⟩
                · left
                  rwa [sqrt_rpow_two_zpow (by linarith)] at h1
                · right
                  refine ⟨δ + 1, ?_, ?_⟩
                  · rw [Finset.mem_Icc] at hδ ⊢; omega
                  · rwa [sqrt_rpow_two_zpow (by linarith)] at h2
              by_cases hrem0 : D - dchild jstar = 0
              · -- `rest` has degree `0`: multiply into factor `0` of each term.
                have hdj_eq : dchild jstar = D := by
                  have hle : dchild jstar ≤ D := by
                    rw [← hsum_d]
                    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ jstar)
                  omega
                have hts'_pos : ∀ i : Fin s', 0 < ts' i := fun i => by
                  have hsum := (hspec' i).2.2.1
                  have hdj1 : 1 ≤ dchild jstar := (Finset.mem_filter.mp hjstar).2
                  by_contra h0
                  have htz : ts' i = 0 := by omega
                  have : ∑ u : Fin (ts' i), ds' i u = 0 :=
                    Finset.sum_eq_zero fun u _ => absurd u.isLt (by omega)
                  omega
                let Qfinal (i : Fin s') (u : Fin (ts' i)) : MvPolynomial (Fin n) K :=
                  if u.1 = 0 then Q' i u * rest else Q' i u
                refine ⟨s', ts', ds', Qfinal, hs'_node, ?_, ?_⟩
                · rw [hmul_eq, hpoly', Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  let u₀ : Fin (ts' i) := ⟨0, hts'_pos i⟩
                  rw [← Finset.mul_prod_erase Finset.univ (Q' i) (Finset.mem_univ u₀),
                    ← Finset.mul_prod_erase Finset.univ (Qfinal i) (Finset.mem_univ u₀)]
                  have hrest_prod : ∏ u ∈ Finset.univ.erase u₀, Qfinal i u =
                      ∏ u ∈ Finset.univ.erase u₀, Q' i u := by
                    refine Finset.prod_congr rfl fun u hu => ?_
                    have hne : u.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hu).1 (Fin.ext h0)
                    simp [Qfinal, hne]
                  rw [hrest_prod]
                  simp only [Qfinal, u₀, ↓reduceIte]
                  ring
                · intro i
                  refine ⟨fun u => ?_, (hspec' i).2.1, (hspec' i).2.2.1.trans hdj_eq,
                    htransfer (hspec' i).2.2.2⟩
                  dsimp only [Qfinal]
                  split_ifs
                  · simpa [hrem0] using ((hspec' i).1 u).mul hrest_hom
                  · exact (hspec' i).1 u
              · -- `D - dchild jstar ≥ 1`: append `rest` as an extra factor via `Fin.snoc`.
                have hrem_pos : 1 ≤ D - dchild jstar := by omega
                have hdj_le : dchild jstar ≤ D := by
                  rw [← hsum_d]
                  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ jstar)
                refine ⟨s', fun i => ts' i + 1,
                  fun i => Fin.snoc (ds' i) (D - dchild jstar),
                  fun i => Fin.snoc (Q' i) rest, hs'_node, ?_, ?_⟩
                · rw [hmul_eq, hpoly', Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Fin.prod_univ_castSucc]
                  simp
                · intro i
                  refine ⟨fun u => ?_, fun u => ?_, ?_,
                    hasManyLowDegFactors_snoc (D - dchild jstar) (htransfer (hspec' i).2.2.2)⟩
                  · refine Fin.lastCases ?_ (fun u => ?_) u
                    · simpa using hrest_hom
                    · simpa using (hspec' i).1 u
                  · refine Fin.lastCases ?_ (fun u => ?_) u
                    · simpa using hrem_pos
                    · simpa using (hspec' i).2.1 u
                  · rw [Fin.sum_univ_castSucc]
                    simp only [Fin.snoc_castSucc, Fin.snoc_last, (hspec' i).2.2.1]
                    omega
            · -- Case 2: every `j ∈ Jpos` has `(dchild j : ℝ) < Real.sqrt r`.
              push Not at hcase1
              -- Absorb `c₀` into one element `j₀ ∈ Jpos` and build list `L`.
              obtain ⟨j₀, hj₀⟩ := hJpos_ne
              let L : List (ℕ × MvPolynomial (Fin n) K) :=
                Jpos.toList.map fun j =>
                  (dchild j, if j = j₀ then c₀ * SPFormula.polynomial (args j)
                    else SPFormula.polynomial (args j))
              have hLpos : ∀ x ∈ L, 1 ≤ x.1 := by
                intro x hx
                rw [List.mem_map] at hx
                obtain ⟨j, hj, rfl⟩ := hx
                exact (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
              have hLlt : ∀ x ∈ L, (x.1 : ℝ) < Real.sqrt r := by
                intro x hx
                rw [List.mem_map] at hx
                obtain ⟨j, hj, rfl⟩ := hx
                exact hcase1 j (Finset.mem_toList.mp hj)
              have hLhom : ∀ x ∈ L, x.2.IsHomogeneous x.1 := by
                intro x hx
                rw [List.mem_map] at hx
                obtain ⟨j, hj, rfl⟩ := hx
                dsimp only
                split_ifs
                · simpa using hc₀_hom.mul (hdchild j)
                · exact hdchild j
              obtain ⟨L', hprod', hsum', hpos', hlt', hhom', hsmall'⟩ :=
                merge_small_factors L hLpos hLlt hLhom
              have hLprod : (L.map Prod.snd).prod = (SPFormula.mul args).polynomial := by
                rw [SPFormula.polynomial_mul, hprod_split]
                simp only [L, List.map_map, Function.comp_def]
                have hprod_fin :
                    (Jpos.toList.map fun j =>
                      if j = j₀ then c₀ * SPFormula.polynomial (args j)
                      else SPFormula.polynomial (args j)).prod =
                    ∏ j ∈ Jpos,
                      (if j = j₀ then c₀ * SPFormula.polynomial (args j)
                       else SPFormula.polynomial (args j)) := by
                  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
                  rfl
                rw [hprod_fin, ← Finset.mul_prod_erase Jpos _ hj₀,
                  ← Finset.mul_prod_erase Jpos (fun j => SPFormula.polynomial (args j)) hj₀]
                simp only [↓reduceIte, mul_assoc]
                congr 2
                refine Finset.prod_congr rfl fun j hj => ?_
                have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
                simp [hne]
              have hLsum : (L.map Prod.fst).sum = D := by
                simp only [L, List.map_map, Function.comp_def]
                rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
                exact hsum_Jpos
              let dsL : Fin L'.length → ℕ := fun u => (L'.get u).1
              let QL : Fin L'.length → MvPolynomial (Fin n) K := fun u => (L'.get u).2
              refine ⟨1, fun _ => L'.length, fun _ => dsL, fun _ => QL, ?_, ?_, ?_⟩
              · rw [Cslib.Circuits.Formula.nodeCount_gate]; omega
              · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
                rw [← hLprod, ← hprod']
                have h1 : ∏ u : Fin L'.length, QL u = (L'.map Prod.snd).prod := by
                  rw [← List.prod_ofFn]
                  congr 1
                  exact List.ext_get (by simp) fun i hi₁ hi₂ => by simp [QL]
                exact h1.symm
              · intro _
                have hsumL' : ∑ u : Fin L'.length, dsL u = D := by
                  rw [← hLsum, ← hsum', ← List.sum_ofFn]
                  congr 1
                  exact List.ext_get (by simp) fun i hi₁ hi₂ => by simp [dsL]
                refine ⟨fun u => hhom' (L'.get u) (List.get_mem L' u),
                  fun u => hpos' (L'.get u) (List.get_mem L' u), hsumL', Or.inr ⟨2, ?_, ?_⟩⟩
                · rw [Finset.mem_Icc]; omega
                · -- Count indices `u` with `approxFactor 2 (dsL u) (r ^ (2 ^ (1 - 2)))`.
                  have hpow2 : r ^ ((2 : ℝ) ^ (1 - ((2 : ℕ) : ℤ))) = Real.sqrt r := by
                    have h1 : (1 - ((2 : ℕ) : ℤ)) = (-1 : ℤ) := by omega
                    rw [h1, zpow_neg_one, Real.sqrt_eq_rpow]
                    norm_num
                  rw [hpow2]
                  have hsqrt_pos : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
                  have hlen_ge : Real.sqrt r ≤ (L'.length : ℝ) := by
                    have hDle : (D : ℝ) ≤ (L'.length : ℝ) * Real.sqrt r := by
                      rw [← hsumL', Nat.cast_sum]
                      calc ∑ u : Fin L'.length, (dsL u : ℝ)
                          ≤ ∑ _u : Fin L'.length, Real.sqrt r :=
                            Finset.sum_le_sum fun u _ => (hlt' (L'.get u) (List.get_mem L' u)).le
                        _ = (L'.length : ℝ) * Real.sqrt r := by simp
                    have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (by linarith)
                    nlinarith
                  -- Every `u` NOT in the `< √r / 2` filter satisfies `approxFactor 2 (dsL u) (√r)`.
                  let bad : Finset (Fin L'.length) :=
                    Finset.univ.filter fun u => (dsL u : ℝ) < Real.sqrt r / 2
                  have hbad_le : bad.card ≤ 1 := by
                    have hlen_filt :
                        bad.card =
                          (L'.filter fun x => decide ((x.1 : ℝ) < Real.sqrt r / 2)).length := by
                      have hof : L' = List.ofFn (fun u : Fin L'.length => L'.get u) :=
                        (List.ofFn_get L').symm
                      have hlen_eq :
                          ((List.finRange L'.length).map (fun u => L'.get u)).filter
                            (fun x => decide ((x.1 : ℝ) < Real.sqrt r / 2)) =
                          ((List.finRange L'.length).filter
                            (fun u => decide ((dsL u : ℝ) < Real.sqrt r / 2))).map
                              (fun u => L'.get u) := by
                        rw [List.filter_map]
                        rfl
                      conv_rhs => rw [hof, List.ofFn_eq_map, hlen_eq, List.length_map]
                      have hnd : (List.finRange L'.length).Nodup := List.nodup_finRange _
                      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
                      congr 1
                      ext u
                      simp [bad]
                    omega
                  have hgood_sub : badᶜ ⊆ Finset.univ.filter fun u : Fin L'.length =>
                      approxFactor 2 (dsL u : ℝ) (Real.sqrt r) := by
                    intro u hu
                    simp only [bad, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
                      true_and, not_lt] at hu
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, approxFactor_iff]
                    exact ⟨hu, (hlt' (L'.get u) (List.get_mem L' u)).le⟩
                  have hcard_compl : L'.length - 1 ≤ badᶜ.card := by
                    have h1 : bad.card + badᶜ.card = L'.length := by
                      rw [Finset.card_add_card_compl, Fintype.card_fin]
                    omega
                  have hcard_good : L'.length - 1 ≤
                      (Finset.univ.filter fun u : Fin L'.length =>
                        approxFactor 2 (dsL u : ℝ) (Real.sqrt r)).card :=
                    hcard_compl.trans (Finset.card_le_card hgood_sub)
                  have hR : (L'.length : ℝ) - 1 ≤
                      ((Finset.univ.filter fun u : Fin L'.length =>
                        approxFactor 2 (dsL u : ℝ) (Real.sqrt r)).card : ℝ) := by
                    by_cases h0 : L'.length = 0
                    · simp only [h0, Nat.cast_zero, zero_sub]
                      linarith [Nat.cast_nonneg (α := ℝ)
                        (Finset.univ.filter fun u : Fin L'.length =>
                          approxFactor 2 (dsL u : ℝ) (Real.sqrt r)).card]
                    · have h1 : 1 ≤ L'.length := by omega
                      have hcast : ((L'.length - 1 : ℕ) : ℝ) = (L'.length : ℝ) - 1 := by
                        simpa using Nat.cast_sub (R := ℝ) h1
                      rw [← hcast]
                      exact_mod_cast hcard_good
                  linarith

end LowDepthDecomp

end Papers.arxiv_2211_07691
