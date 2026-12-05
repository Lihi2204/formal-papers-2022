module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "Embedding Kozen-Tiuryn Logic into Residuated One-Sorted Kleene Algebra with Tests",
   arXiv:2209.10610, https://arxiv.org/abs/2209.10610, DOI:
   https://doi.org/10.1007/978-3-031-15298-6_14. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10610.Completeness

/-!
# Embedding Kozen-Tiuryn Logic $\mathsf{S}$ into $\mathsf{SKAT}^{*}$ (Section 6)

This module formalizes Section 6 (`sec:embedding`, `main.tex:464-595`) of Sedlár and Wannenburg
(`arXiv:2209.10610`), proving that Kozen-Tiuryn logic $\mathsf{S}$ embeds faithfully into the
equational theory of `SKAT*` (`*`-continuous residuated Kleene algebras with codomain and upper
adjoint):

- Term language `SKATTerm` (`Tm`, `main.tex:469`) and algebraic evaluation `evalTerm`.
- Equational validity in `SKAT` (`EqValidInSKAT`) and `SKAT*` (`EqValidInSKATStar`,
  `LeValidInSKATStar`).
- Translation `tr*` (`trTest`, `trProg`, `trForm`, `trItem`, `trEnv`, Definition 8,
  `main.tex:471-485`).
- **Lemma 1** (`lem_embedding_1`, `lem:embedding-1`, `main.tex:493-498`): transforming any
  Kozen-Tiuryn model `M` into a relational `SKAT*`-valuation agreeing with `M` along `tr*`.
- **Lemma 2** (`lem_embedding_2`, `lem:embedding-2`, `main.tex:517-519`): every sequent provable
  in $\mathsf{S}$ translates to an inequality valid in `SKAT*`.
- **Theorem 2** (`thm_embedding`, `thm:embedding`, `main.tex:487-489`):
  `Provable Γ f ↔ LeValidInSKATStar.{u} (.cod (trEnv Γ)) (trForm f)`.

## Main definitions

- `Papers.arxiv_2209_10610.SKATTerm`, `evalTerm`
- `Papers.arxiv_2209_10610.EqValidInSKAT`, `EqValidInSKATStar`, `LeValidInSKATStar`
- `Papers.arxiv_2209_10610.trTest`, `trProg`, `trForm`, `trItem`, `trEnv`

## Main results

- `Papers.arxiv_2209_10610.lem_embedding_1` (Lemma 1, `main.tex:493-498`)
- `Papers.arxiv_2209_10610.lem_embedding_2` (Lemma 2, `main.tex:517-519`)
- `Papers.arxiv_2209_10610.thm_embedding` (Theorem 2, `main.tex:487-489`)
-/

public section

namespace Papers.arxiv_2209_10610

open scoped Computability

universe u

/-! ### `SKAT` term language and equational theories (`main.tex:468-470`) -/

/-- Terms `Tm` in the language of `SKAT` (`main.tex:469`):
`p, q ::= x_i | 1 | 0 | p · q | p + q | p → q | p* | c(p) | e(p)`. -/
inductive SKATTerm : Type where
  /-- Variable `x_i`. -/
  | var (n : ℕ)
  /-- Multiplicative unit `1`. -/
  | one
  /-- Additive zero `0`. -/
  | zero
  /-- Sequential product `p · q`. -/
  | mul (p q : SKATTerm)
  /-- Join / sum `p + q`. -/
  | add (p q : SKATTerm)
  /-- Right residual `p → q`. -/
  | rres (p q : SKATTerm)
  /-- Kleene star `p*`. -/
  | kstar (p : SKATTerm)
  /-- Codomain `c(p)`. -/
  | cod (p : SKATTerm)
  /-- Upper adjoint `e(p)` of codomain. -/
  | adj (p : SKATTerm)
  deriving DecidableEq

/-- Homomorphic evaluation of a `SKATTerm` under a valuation `v : ℕ → K` in a `SKAT`-algebra `K`
(`main.tex:469`). -/
@[expose] def evalTerm {K : Type u} [SKAT K] (v : ℕ → K) : SKATTerm → K
  | .var n => v n
  | .one => 1
  | .zero => 0
  | .mul p q => evalTerm v p * evalTerm v q
  | .add p q => evalTerm v p + evalTerm v q
  | .rres p q => RightResiduatedIdemSemiring.rres (evalTerm v p) (evalTerm v q)
  | .kstar p => (evalTerm v p)∗
  | .cod p => cod (evalTerm v p)
  | .adj p => SKAT.adj (evalTerm v p)

/-- Equational validity `p ≈ q` in the class `SKAT` (`main.tex:469`). -/
@[expose] def EqValidInSKAT (p q : SKATTerm) : Prop :=
  ∀ (K : Type u) [SKAT K] (v : ℕ → K), evalTerm v p = evalTerm v q

/-- Equational validity `p ≈ q` in the class `SKAT*` of `*`-continuous `SKAT`-algebras
(`main.tex:469`). -/
@[expose] def EqValidInSKATStar (p q : SKATTerm) : Prop :=
  ∀ (K : Type u) [SKAT K] [StarContinuous K] (v : ℕ → K), evalTerm v p = evalTerm v q

/-- Inequality validity `p ⪯ q` in `SKAT*`, defined as the equation `p + q ≈ q`
(`main.tex:469`). -/
@[expose] def LeValidInSKATStar (p q : SKATTerm) : Prop :=
  EqValidInSKATStar.{u} (.add p q) q

/-- `LeValidInSKATStar p q` holds iff `evalTerm v p ≤ evalTerm v q` in every `SKAT*`-algebra. -/
theorem leValidInSKATStar_iff (p q : SKATTerm) :
    LeValidInSKATStar.{u} p q ↔
      ∀ (K : Type u) [SKAT K] [StarContinuous K] (v : ℕ → K), evalTerm v p ≤ evalTerm v q := by
  constructor
  · intro h K _ _ v
    have heq : evalTerm v p + evalTerm v q = evalTerm v q := h K v
    rw [← heq, add_eq_sup]
    exact le_sup_left
  · intro h K _ _ v
    change evalTerm v p + evalTerm v q = evalTerm v q
    rw [add_eq_sup]
    exact sup_eq_right.mpr (h K v)

/-! ### Translation `tr*` from $\mathsf{S}$ into `Tm` (Definition 8, `main.tex:471-485`) -/

/-- Translation `tr*(b)` of a test `b : STest` into `SKATTerm` (Definition 8,
`main.tex:475-477`). -/
@[expose] def trTest : STest → SKATTerm
  | .var n => .cod (.var (2 * n + 1))
  | .zero => .cod .zero
  | .imp b c => .cod (.rres (trTest b) (.adj (trTest c)))

/-- Translation `tr*(p)` of a program `p : SProg` into `SKATTerm` (Definition 8,
`main.tex:474,478-480`). -/
@[expose] def trProg : SProg → SKATTerm
  | .var n => .var (2 * n)
  | .ofTest b => trTest b
  | .choice p q => .add (trProg p) (trProg q)
  | .seq p q => .mul (trProg p) (trProg q)
  | .plus p => .mul (trProg p) (.kstar (trProg p))

/-- Translation `tr*(f)` of a formula `f : SForm` into `SKATTerm` (Definition 8,
`main.tex:475-477,481`). -/
@[expose] def trForm : SForm → SKATTerm
  | .testVar n => .cod (.var (2 * n + 1))
  | .zero => .cod .zero
  | .imp p f => .cod (.rres (trProg p) (.adj (trForm f)))

/-- Translation `tr*(x)` of an environment item `x : SItem` into `SKATTerm`. -/
@[expose] def trItem : SItem → SKATTerm
  | .progVar n => .var (2 * n)
  | .testVar n => .cod (.var (2 * n + 1))
  | .zero => .cod .zero
  | .choice p q => .add (trProg p) (trProg q)
  | .seq p q => .mul (trProg p) (trProg q)
  | .plus p => .mul (trProg p) (.kstar (trProg p))
  | .imp p f => .cod (.rres (trProg p) (.adj (trForm f)))

/-- Translation `tr*(Γ)` of an environment `Γ : SEnv` into `SKATTerm` (Definition 8,
`main.tex:482-483`). -/
@[expose] def trEnv : SEnv → SKATTerm
  | [] => .one
  | x :: xs => .mul (trItem x) (trEnv xs)

/-- Coherence of `trForm` and `trTest` on embedded tests. -/
@[simp] theorem trForm_toForm (b : STest) : trForm b.toForm = trTest b := by
  induction b with
  | var n => rfl
  | zero => rfl
  | imp b c _ ihc => simp [STest.toForm_imp, trForm, trProg, trTest, ihc]

/-- Coherence of `trItem` and `trProg` on embedded programs. -/
@[simp] theorem trItem_ofProg (p : SProg) : trItem p.toItem = trProg p := by
  cases p with
  | var n => rfl
  | ofTest b =>
    cases b with
    | var n => rfl
    | zero => rfl
    | imp b c => simp [SProg.toItem_ofTest, STest.toItem_imp, trItem, trProg, trTest, trForm_toForm]
  | choice p q => rfl
  | seq p q => rfl
  | plus p => rfl

/-- Coherence of `trItem` and `trForm` on embedded formulas. -/
@[simp] theorem trItem_ofForm (f : SForm) : trItem f.toItem = trForm f := by
  cases f <;> rfl

/-- Coherence of `trItem` and `trTest` on embedded tests. -/
@[simp] theorem trItem_ofTest (b : STest) : trItem b.toItem = trTest b := by
  rw [← SProg.toItem_ofTest, trItem_ofProg]
  rfl

/-- `trForm f` is always of the form `cod t` (`main.tex:523`). -/
theorem trForm_eq_cod (f : SForm) : ∃ t : SKATTerm, trForm f = .cod t := by
  cases f with
  | testVar n => exact ⟨.var (2 * n + 1), rfl⟩
  | zero => exact ⟨.zero, rfl⟩
  | imp p f => exact ⟨.rres (trProg p) (.adj (trForm f)), rfl⟩

/-- `cod (evalTerm v (trForm f)) = evalTerm v (trForm f)` in every `SKAT`-algebra. -/
theorem cod_evalTerm_trForm {K : Type u} [SKAT K] (v : ℕ → K) (f : SForm) :
    cod (evalTerm v (trForm f)) = evalTerm v (trForm f) := by
  rcases trForm_eq_cod f with ⟨t, ht⟩
  rw [ht, evalTerm, cod_cod]

/-- `evalTerm v (trForm f) ≤ 1` in every `SKAT`-algebra. -/
theorem evalTerm_trForm_le_one {K : Type u} [SKAT K] (v : ℕ → K) (f : SForm) :
    evalTerm v (trForm f) ≤ 1 := by
  rw [← cod_evalTerm_trForm v f]
  exact cod_le_one _

/-- Environment concatenation evaluates to multiplication under `evalTerm`. -/
@[simp] theorem evalTerm_trEnv_append {K : Type u} [SKAT K] (v : ℕ → K) (Γ Δ : SEnv) :
    evalTerm v (trEnv (Γ ++ Δ)) = evalTerm v (trEnv Γ) * evalTerm v (trEnv Δ) := by
  induction Γ with
  | nil => simp [trEnv, evalTerm]
  | cons x xs ih => simp [trEnv, evalTerm, ih, mul_assoc]

/-- Singleton environment evaluates to its item under `evalTerm`. -/
@[simp] theorem evalTerm_trEnv_singleton {K : Type u} [SKAT K] (v : ℕ → K) (x : SItem) :
    evalTerm v (trEnv [x]) = evalTerm v (trItem x) := by
  simp [trEnv, evalTerm]

/-! ### Lemma 1 (`lem:embedding-1`, `main.tex:493-498`) -/

/-- The `RelAlg W`-valuation associated to a Kozen-Tiuryn model `M` (`main.tex:502-506`):
`x_{2n} ↦ V(p_n)` and `x_{2n+1} ↦ V(b_n)`. -/
def relVal {W : Type u} (M : KozenTiurynModel W) (k : ℕ) : RelAlg W :=
  if k % 2 = 0 then ⟨M.progVal (k / 2)⟩ else ⟨M.testVal (k / 2)⟩

private theorem relVal_even {W : Type u} (M : KozenTiurynModel W) (n : ℕ) :
    relVal M (2 * n) = ⟨M.progVal n⟩ := by
  simp [relVal]

private theorem relVal_odd {W : Type u} (M : KozenTiurynModel W) (n : ℕ) :
    relVal M (2 * n + 1) = ⟨M.testVal n⟩ := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [relVal, hdiv]

/-- Agreement of `relVal M` with `evalTest M` on all tests (`main.tex:507-514`). -/
theorem evalTerm_relVal_test {W : Type u} (M : KozenTiurynModel W) (b : STest) :
    (evalTerm (relVal M) (trTest b)).val = evalTest M b := by
  induction b with
  | var n =>
    simp only [trTest, evalTerm, RelAlg.val_cod, relVal_odd, evalTest_var]
    exact relCod_eq_self_of_subset_id (M.testVal_subset_id n)
  | zero =>
    simp only [trTest, evalTerm, cod_zero, RelAlg.val_zero, evalTest_zero]
  | imp b c ihb ihc =>
    simp only [trTest, evalTerm, RelAlg.val_cod, RelAlg.val_rres, RelAlg.val_adj, ihb, ihc,
      prop_teTo]
    have h := evalForm_toForm M (.imp b c)
    simpa only [STest.toForm_imp, evalForm_imp, evalProg_ofTest, evalForm_toForm] using h

/-- Agreement of `relVal M` with `evalProg M` on all programs (`main.tex:514`). -/
theorem evalTerm_relVal_prog {W : Type u} (M : KozenTiurynModel W) (p : SProg) :
    (evalTerm (relVal M) (trProg p)).val = evalProg M p := by
  induction p with
  | var n => simp [trProg, evalTerm, relVal_even, evalProg_var]
  | ofTest b => exact evalTerm_relVal_test M b
  | choice p q ihp ihq => simp only [trProg, evalTerm, RelAlg.val_add, ihp, ihq, evalProg_choice]
  | seq p q ihp ihq => simp only [trProg, evalTerm, RelAlg.val_mul, ihp, ihq, evalProg_seq]
  | plus p ih =>
    simp only [trProg, evalTerm, RelAlg.val_mul, RelAlg.val_kstar, ih, evalProg_plus,
      relPlus_eq_comp_relStar]

/-- Agreement of `relVal M` with `evalForm M` on all formulas (`main.tex:514`). -/
theorem evalTerm_relVal_form {W : Type u} (M : KozenTiurynModel W) (f : SForm) :
    (evalTerm (relVal M) (trForm f)).val = evalForm M f := by
  induction f with
  | testVar n =>
    simp only [trForm, evalTerm, RelAlg.val_cod, relVal_odd, evalForm_testVar]
    exact relCod_eq_self_of_subset_id (M.testVal_subset_id n)
  | zero =>
    simp only [trForm, evalTerm, cod_zero, RelAlg.val_zero, evalForm_zero]
  | imp p f ih =>
    simp only [trForm, evalTerm, RelAlg.val_cod, RelAlg.val_rres, RelAlg.val_adj,
      evalTerm_relVal_prog, ih, prop_teTo, evalForm_imp]

/-- Agreement of `relVal M` with `evalItem M` on all environment items. -/
theorem evalTerm_relVal_item {W : Type u} (M : KozenTiurynModel W) (x : SItem) :
    (evalTerm (relVal M) (trItem x)).val = evalItem M x := by
  rcases x.eq_prog_or_form with ⟨p, rfl⟩ | ⟨f, rfl⟩
  · rw [trItem_ofProg, evalItem_ofProg]
    exact evalTerm_relVal_prog M p
  · rw [trItem_ofForm, evalItem_ofForm]
    exact evalTerm_relVal_form M f

/-- Agreement of `relVal M` with `evalEnv M` on all environments (`main.tex:514`). -/
theorem evalTerm_relVal_env {W : Type u} (M : KozenTiurynModel W) (Γ : SEnv) :
    (evalTerm (relVal M) (trEnv Γ)).val = evalEnv M Γ := by
  induction Γ with
  | nil => rfl
  | cons x xs ih =>
    simp only [trEnv, evalTerm, RelAlg.val_mul, evalTerm_relVal_item, ih, evalEnv_cons]

/-- **Lemma 1** (`lem:embedding-1`, `main.tex:493-498`): for every Kozen-Tiuryn model `M = (W, V)`,
there is a valuation into the `*`-continuous relational `SKAT`-algebra `RelAlg W` agreeing with
the `M`-interpretation along `tr*` on all tests, programs, formulas, items, and environments. -/
theorem lem_embedding_1 {W : Type u} (M : KozenTiurynModel W) :
    ∃ v : ℕ → RelAlg W,
      (∀ b : STest, (evalTerm v (trTest b)).val = evalTest M b) ∧
      (∀ p : SProg, (evalTerm v (trProg p)).val = evalProg M p) ∧
      (∀ f : SForm, (evalTerm v (trForm f)).val = evalForm M f) ∧
      (∀ x : SItem, (evalTerm v (trItem x)).val = evalItem M x) ∧
      (∀ Γ : SEnv, (evalTerm v (trEnv Γ)).val = evalEnv M Γ) :=
  ⟨relVal M, evalTerm_relVal_test M, evalTerm_relVal_prog M, evalTerm_relVal_form M,
    evalTerm_relVal_item M, evalTerm_relVal_env M⟩

/-! ### Lemma 2 (`lem:embedding-2`, `main.tex:517-588`) -/

/-- **Lemma 2** (`lem:embedding-2`, `main.tex:517-519`): if `Γ ⊢ f` is provable in $\mathsf{S}$,
then `cod(tr*(Γ)) ⪯ tr*(f)` belongs to the equational theory of `SKAT*`. -/
theorem lem_embedding_2 {Γ : SEnv} {f : SForm} (h : Provable Γ f) :
    LeValidInSKATStar.{u} (.cod (trEnv Γ)) (trForm f) := by
  rw [leValidInSKATStar_iff]
  intro K _ _ v
  induction h with
  | id b =>
    simp only [evalTerm, evalTerm_trEnv_singleton, trItem_ofTest, trForm_toForm]
    rw [← trForm_toForm b, cod_evalTerm_trForm]
  | i0 Γ Δ f =>
    simp only [evalTerm, evalTerm_trEnv_append, evalTerm_trEnv_singleton, trItem, cod_zero,
      mul_zero, zero_mul, zero_le]
  | tc Γ Δ b f _ _ ih1 ih2 =>
    simp only [evalTerm, evalTerm_trEnv_append, evalTerm_trEnv_singleton,
      trItem_ofTest] at ih1 ih2 ⊢
    set x := evalTerm v (trEnv Γ)
    set z := evalTerm v (trEnv Δ)
    set a := evalTerm v (trForm f)
    rcases trForm_eq_cod b.toForm with ⟨t, ht⟩
    have hb : evalTerm v (trTest b) = cod (evalTerm v t) := by
      rw [← trForm_toForm b, ht, evalTerm]
    set y := evalTerm v t
    have hneg : evalTerm v (trTest b.neg) = KleeneAlgebraWithCodomain.ant y := by
      change evalTerm v (trTest (.imp b .zero)) = KleeneAlgebraWithCodomain.ant y
      simp only [trTest, evalTerm, hb, cod_zero, adj_zero]
      exact (ant_eq_cod_rres_zero y).symm
    rw [hb] at ih1
    rw [hneg] at ih2
    have hsum : cod (x * cod y * z + x * KleeneAlgebraWithCodomain.ant y * z) ≤ a := by
      rw [cod_add]
      exact add_le ih1 ih2
    have hlem : cod y + KleeneAlgebraWithCodomain.ant y = 1 := by
      rw [add_comm, cod_eq_ant_ant]
      exact KleeneAlgebraWithCodomain.ant_add_ant_ant y
    have heq : x * cod y * z + x * KleeneAlgebraWithCodomain.ant y * z = x * z := by
      calc x * cod y * z + x * KleeneAlgebraWithCodomain.ant y * z
          = (x * cod y + x * KleeneAlgebraWithCodomain.ant y) * z := (add_mul _ _ _).symm
        _ = x * (cod y + KleeneAlgebraWithCodomain.ant y) * z := by rw [← mul_add]
        _ = x * 1 * z := by rw [hlem]
        _ = x * z := by rw [mul_one]
    rwa [heq] at hsum
  | cut Γ Δ g f _ _ ih1 ih2 =>
    simp only [evalTerm, evalTerm_trEnv_append, evalTerm_trEnv_singleton,
      trItem_ofForm] at ih1 ih2 ⊢
    set x := evalTerm v (trEnv Γ)
    set y := evalTerm v (trEnv Δ)
    set a₂ := evalTerm v (trForm g)
    have hxy : x * y ≤ x * a₂ * y := by
      calc x * y = x * cod x * y := by rw [mul_cod_eq]
        _ ≤ x * a₂ * y := by gcongr
    exact (cod_mono hxy).trans ih2
  | rImp Γ p f _ ih =>
    simp only [evalTerm, evalTerm_trEnv_append, evalTerm_trEnv_singleton, trItem_ofProg] at ih
    simp only [evalTerm, trForm]
    have h1 : evalTerm v (trEnv Γ) * evalTerm v (trProg p) ≤ SKAT.adj (evalTerm v (trForm f)) :=
      (cod_le_iff_le_adj _ _).mp ih
    have h2 : evalTerm v (trEnv Γ) ≤
        RightResiduatedIdemSemiring.rres (evalTerm v (trProg p))
          (SKAT.adj (evalTerm v (trForm f))) :=
      (RightResiduatedIdemSemiring.mul_le_iff_le_rres _ _ _).mp h1
    exact cod_mono h2
  | iImp Γ Δ p f g _ ih =>
    simp only [evalTerm, evalTerm_trEnv_append, trItem_ofForm, trItem_ofProg, trEnv,
      mul_one] at ih ⊢
    set x := evalTerm v (trProg p)
    set y := evalTerm v (trForm f)
    have hstep : cod (RightResiduatedIdemSemiring.rres x (SKAT.adj y)) * x ≤ x * y := by
      calc cod (RightResiduatedIdemSemiring.rres x (SKAT.adj y)) * x
          ≤ RightResiduatedIdemSemiring.rres x (x * cod (SKAT.adj y)) * x := by
            gcongr; exact cod_rres_le x (SKAT.adj y)
        _ ≤ x * cod (SKAT.adj y) := rres_mul_le x (x * cod (SKAT.adj y))
        _ ≤ x * y := by gcongr; rw [cod_eq_ant_ant]; exact SKAT.cod_adj_le y
    have hle : evalTerm v (trEnv Γ) *
          (cod (RightResiduatedIdemSemiring.rres x (SKAT.adj y)) * x) * evalTerm v (trEnv Δ) ≤
        evalTerm v (trEnv Γ) * (x * y) * evalTerm v (trEnv Δ) := by
      gcongr
    exact (cod_mono hle).trans ih
  | iSeq Γ Δ p q f _ ih =>
    simp only [evalTerm, evalTerm_trEnv_append, trItem_ofProg, trEnv, trProg, mul_one] at ih ⊢
    exact ih
  | eSeq Γ Δ p q f _ ih =>
    simp only [evalTerm, evalTerm_trEnv_append, trItem_ofProg, trEnv, trProg, mul_one] at ih ⊢
    exact ih
  | iChoice Γ Δ p q f _ _ ih1 ih2 =>
    simp only [evalTerm, evalTerm_trEnv_append, evalTerm_trEnv_singleton, trItem_ofProg,
      trProg] at ih1 ih2 ⊢
    rw [mul_add, add_mul, cod_add]
    exact add_le ih1 ih2
  | eChoice1 Γ Δ p q f _ ih =>
    simp only [evalTerm, evalTerm_trEnv_append, evalTerm_trEnv_singleton, trItem_ofProg,
      trProg] at ih ⊢
    have hle : evalTerm v (trProg p) ≤ evalTerm v (trProg p) + evalTerm v (trProg q) := by
      rw [add_eq_sup]; exact le_sup_left
    exact (cod_mono (by gcongr)).trans ih
  | eChoice2 Γ Δ p q f _ ih =>
    simp only [evalTerm, evalTerm_trEnv_append, evalTerm_trEnv_singleton, trItem_ofProg,
      trProg] at ih ⊢
    have hle : evalTerm v (trProg q) ≤ evalTerm v (trProg p) + evalTerm v (trProg q) := by
      rw [add_eq_sup]; exact le_sup_right
    exact (cod_mono (by gcongr)).trans ih
  | iPlus g f p _ _ ihf ihg =>
    simp only [evalTerm, trEnv, trItem_ofForm, trItem_ofProg, trProg, mul_one] at ihf ihg ⊢
    set y := evalTerm v (trForm g)
    set x := evalTerm v (trProg p)
    set z := evalTerm v (trForm f)
    have hpow : ∀ n : ℕ, cod (y * x * x ^ n) ≤ z := by
      intro n
      induction n with
      | zero => simpa only [pow_zero, mul_one] using ihf
      | succ n ihn =>
        have hstep : cod (y * x * x ^ (n + 1)) ≤ cod (y * x * x ^ n) := by
          calc cod (y * x * x ^ (n + 1))
              = cod ((y * x) * (x * x ^ n)) := by rw [pow_succ', mul_assoc]
            _ = cod (cod (y * x) * (x * x ^ n)) := cod_mul _ _
            _ ≤ cod (y * (x * x ^ n)) := by gcongr
            _ = cod (y * x * x ^ n) := by rw [mul_assoc]
        exact hstep.trans ihn
    have hadj : ∀ n : ℕ, (y * x) * x ^ n * 1 ≤ SKAT.adj z := fun n ↦ by
      rw [mul_one]
      exact (cod_le_iff_le_adj _ _).mp (hpow n)
    have hstar : (y * x) * x∗ * 1 ≤ SKAT.adj z := starContinuous_le_iff.mpr hadj
    rw [mul_one, mul_assoc] at hstar
    exact (cod_le_iff_le_adj _ _).mpr hstar
  | ePlus Γ Δ p f _ ih =>
    simp only [evalTerm, evalTerm_trEnv_append, evalTerm_trEnv_singleton, trItem_ofProg,
      trProg] at ih ⊢
    have hle : evalTerm v (trProg p) ≤ evalTerm v (trProg p) * (evalTerm v (trProg p))∗ := by
      calc evalTerm v (trProg p) = evalTerm v (trProg p) * 1 := (mul_one _).symm
        _ ≤ evalTerm v (trProg p) * (evalTerm v (trProg p))∗ := by
          gcongr; exact KleeneAlgebra.one_le_kstar _
    exact (cod_mono (by gcongr)).trans ih
  | ccPlus Γ Δ p f _ ih =>
    simp only [evalTerm, evalTerm_trEnv_append, trItem_ofProg, trEnv, trProg, mul_one] at ih ⊢
    set x := evalTerm v (trProg p)
    have hle : (x * x∗) * (x * x∗) ≤ x * x∗ := by
      calc (x * x∗) * (x * x∗) = x * (x∗ * (x * x∗)) := by simp only [mul_assoc]
        _ ≤ x * (x∗ * x∗) := by gcongr; exact KleeneAlgebra.mul_kstar_le_kstar x
        _ = x * x∗ := by rw [kstar_mul_kstar]
    exact (cod_mono (by gcongr)).trans ih
  | wf Γ Δ f g _ ih =>
    simp only [evalTerm, evalTerm_trEnv_append, evalTerm_trEnv_singleton, trItem_ofForm] at ih ⊢
    have hle : evalTerm v (trEnv Γ) * evalTerm v (trForm f) * evalTerm v (trEnv Δ) ≤
        evalTerm v (trEnv Γ) * evalTerm v (trEnv Δ) := by
      calc evalTerm v (trEnv Γ) * evalTerm v (trForm f) * evalTerm v (trEnv Δ)
          ≤ evalTerm v (trEnv Γ) * 1 * evalTerm v (trEnv Δ) := by
            gcongr; exact evalTerm_trForm_le_one v f
        _ = evalTerm v (trEnv Γ) * evalTerm v (trEnv Δ) := by rw [mul_one]
    exact (cod_mono hle).trans ih
  | wp p Γ f _ ih =>
    simp only [evalTerm, trEnv, trItem_ofProg] at ih ⊢
    exact (cod_mul_le _ _).trans ih

/-! ### Theorem 2 (`thm:embedding`, `main.tex:487-489`) -/

/-- **Theorem 2 (Main Embedding Theorem)** (`thm:embedding`, `main.tex:487-489`):
a sequent `Γ ⊢ f` is provable in Kozen-Tiuryn logic $\mathsf{S}$ if and only if the inequality
`cod(tr*(Γ)) ⪯ tr*(f)` belongs to the equational theory of `*`-continuous `SKAT`-algebras. -/
theorem thm_embedding (Γ : SEnv) (f : SForm) :
    Provable Γ f ↔ LeValidInSKATStar.{u} (.cod (trEnv Γ)) (trForm f) := by
  constructor
  · exact lem_embedding_2.{u}
  · intro hskat
    rw [leValidInSKATStar_iff] at hskat
    rw [kozen_tiuryn_completeness.{u}]
    intro W _ M s t hst
    obtain ⟨v, _, _, hform, _, henv⟩ := lem_embedding_1 M
    have hle : (evalTerm v (.cod (trEnv Γ))).val ⊆ (evalTerm v (trForm f)).val :=
      (RelAlg.le_iff _ _).mp (hskat (RelAlg W) v)
    have hcod : (t, t) ∈ (evalTerm v (.cod (trEnv Γ))).val := by
      simp only [evalTerm, RelAlg.val_cod, mem_relCod, henv]
      exact ⟨trivial, s, hst⟩
    rw [← hform f]
    exact hle hcod

/-! ### Non-degenerate joint-hypothesis witnesses -/

/-- Non-degenerate witness of a nontrivial provable sequent `(p_0 ⇒ b_1), p_0 ⊢ b_1` and its
valid `SKAT*` translation. -/
theorem witness_modus_ponens :
    Provable [(SForm.imp (.var 0) (.testVar 1)).toItem, (SProg.var 0).toItem] (.testVar 1) ∧
    LeValidInSKATStar.{u}
      (.cod (trEnv [(SForm.imp (.var 0) (.testVar 1)).toItem, (SProg.var 0).toItem]))
      (trForm (.testVar 1)) := by
  have hprov : Provable [(SForm.imp (.var 0) (.testVar 1)).toItem, (SProg.var 0).toItem]
      (.testVar 1) := by
    have h1 : Provable ([] ++ [(SProg.var 0).toItem, (SForm.testVar 1).toItem] ++ [])
        (.testVar 1) :=
      Provable.wp (.var 0) [(SForm.testVar 1).toItem] (.testVar 1) (Provable.id (.var 1))
    simpa only [List.nil_append, List.append_nil] using
      Provable.iImp [] [] (.var 0) (.testVar 1) (.testVar 1) h1
  exact ⟨hprov, (thm_embedding.{u} _ _).mp hprov⟩

/-- Non-degenerate counterexample witness showing `p_0 ⊢ b_0` is neither provable in $\mathsf{S}$
nor valid in `SKAT*` (witnessed on the two-element carrier `ULift Bool`). -/
theorem witness_unprovable_sequent :
    ¬ Provable [(SProg.var 0).toItem] (.testVar 0) ∧
    ¬ LeValidInSKATStar.{u}
      (.cod (trEnv [(SProg.var 0).toItem])) (trForm (.testVar 0)) := by
  have hnotval : ¬ Valid.{u} [(SProg.var 0).toItem] (.testVar 0) := by
    intro hval
    let M : KozenTiurynModel (ULift.{u} Bool) :=
      { testVal := fun _ ↦ ∅
        progVal := fun _ ↦ {(ULift.up false, ULift.up true)}
        testVal_subset_id := fun _ ↦ Set.empty_subset _ }
    have hmem : (ULift.up.{u} false, ULift.up.{u} true) ∈
        evalEnv M [(SProg.var 0).toItem] := by
      simp [evalEnv_singleton, evalItem_ofProg, evalProg_var, M]
    exact hval (ULift.{u} Bool) M (ULift.up false) (ULift.up true) hmem
  have hnotprov : ¬ Provable [(SProg.var 0).toItem] (.testVar 0) :=
    fun hp ↦ hnotval (soundness.{u} hp)
  exact ⟨hnotprov, fun hle ↦ hnotprov ((thm_embedding.{u} _ _).mpr hle)⟩

end Papers.arxiv_2209_10610
