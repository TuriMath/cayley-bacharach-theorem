import Theorems.CayleyBacharachTheorem.Equiv
import Theorems.CayleyBacharachTheorem.CB.Reid

/-!
# Cayley–Bacharach theorem: proof

We prove statement B (nine representatives) and transfer to A with `equiv`.
-/

namespace TuriMath.CayleyBacharachTheorem

open MvPolynomial
open scoped Matrix Classical
open CB

namespace CB

variable {k : Type*} [Field k]

lemma Ind.false_of_eq_smul {x y : Fin 3 → k} (h : Ind x y) {c : k} (hc : x = c • y) : False := by
  have := h 1 (-c) (by rw [hc]; simp)
  exact one_ne_zero this.1

lemma pInd_comp {ι κ : Type*} {w : ι → Fin 3 → k} (hw : PInd w) {f : κ → ι}
    (hf : Function.Injective f) : PInd (w ∘ f) :=
  fun i j hij => hw (f i) (f j) (hf.ne hij)

lemma card_filter_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ] (P : ι → Prop) {f : κ → ι}
    (hf : Function.Injective f) :
    (Finset.univ.filter fun i => P (f i)).card ≤ (Finset.univ.filter P).card :=
  Finset.card_le_card_of_injOn f (fun i hi => by simpa using hi) (fun _ _ _ _ h => hf h)

/-- Extract `n` distinct indices from a finset of card `≥ n`. -/
lemma exists_emb_of_le_card {ι : Type*} [LinearOrder ι] {s : Finset ι} {n : ℕ} (h : n ≤ s.card) :
    ∃ e : Fin n → ι, Function.Injective e ∧ ∀ i, e i ∈ s := by
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq h
  exact ⟨t.orderEmbOfFin htc, (t.orderEmbOfFin htc).injective,
    fun i => hts (t.orderEmbOfFin_mem htc i)⟩

end CB

section Config

variable {k : Type*} [Field k] [IsAlgClosed k] {C₁ C₂ : MvPolynomial (Fin 3) k}
  {p : Fin 9 → Fin 3 → k}

omit [IsAlgClosed k] in
/-- A vector independent of all nine points is not a common zero. -/
lemma not_common_zero
    (hall : ∀ x : Fin 3 → k, x ≠ 0 → eval x C₁ = 0 → eval x C₂ = 0 → ∃ i, ∃ c : k, x = c • p i)
    {x : Fin 3 → k} (hx : ∀ j, Ind x (p j)) (h₁ : eval x C₁ = 0) (h₂ : eval x C₂ = 0) : False := by
  obtain ⟨i, c, hc⟩ := hall x (hx 0).ne_zero_left h₁ h₂
  exact (hx i).false_of_eq_smul hc

lemma nc4 (hC₁ : B.IsCubic C₁) (hC₂ : B.IsCubic C₂) (hp0 : ∀ i, p i ≠ 0) (hp : PInd p)
    (hon : ∀ i, eval (p i) C₁ = 0 ∧ eval (p i) C₂ = 0)
    (hall : ∀ x : Fin 3 → k, x ≠ 0 → eval x C₁ = 0 → eval x C₂ = 0 → ∃ i, ∃ c : k, x = c • p i)
    (c : Fin 3 → k) (hc : c ≠ 0) : (Finset.univ.filter fun i => c ⬝ᵥ p i = 0).card ≤ 3 := by
  by_contra hlt
  obtain ⟨e, he, hes⟩ := exists_emb_of_le_card (n := 4)
    (s := Finset.univ.filter fun i => c ⬝ᵥ p i = 0) (by omega)
  have hw : PInd (p ∘ e) := pInd_comp hp he
  have hwc : ∀ i, c ⬝ᵥ (p ∘ e) i = 0 := fun i => by simpa using hes i
  obtain ⟨H₁, -, hH₁⟩ := line_dvd (n := 2) hC₁.1 hc (p ∘ e) hw hwc (fun i => (hon _).1)
  obtain ⟨H₂, -, hH₂⟩ := line_dvd (n := 2) hC₂.1 hc (p ∘ e) hw hwc (fun i => (hon _).2)
  obtain ⟨z, hz⟩ := exists_ind_on_line (hw 0 1 (by decide)) p hp0
  have hx : c ⬝ᵥ ((p ∘ e) 0 + z • (p ∘ e) 1) = 0 := by
    rw [dotProduct_add, dotProduct_smul, hwc, hwc]; simp
  refine not_common_zero hall hz ?_ ?_
  · rw [hH₁, map_mul, eval_lin, hx, zero_mul]
  · rw [hH₂, map_mul, eval_lin, hx, zero_mul]

lemma nc7 (hC₁ : B.IsCubic C₁) (hC₂ : B.IsCubic C₂) (hp0 : ∀ i, p i ≠ 0) (hp : PInd p)
    (hon : ∀ i, eval (p i) C₁ = 0 ∧ eval (p i) C₂ = 0)
    (hall : ∀ x : Fin 3 → k, x ≠ 0 → eval x C₁ = 0 → eval x C₂ = 0 → ∃ i, ∃ c : k, x = c • p i)
    (Q : MvPolynomial (Fin 3) k) (hQ : Q.IsHomogeneous 2) (hQ0 : Q ≠ 0) :
    (Finset.univ.filter fun i => eval (p i) Q = 0).card ≤ 6 := by
  by_cases hirr : Irreducible Q
  · by_contra hlt
    obtain ⟨e, he, hes⟩ := exists_emb_of_le_card (n := 7)
      (s := Finset.univ.filter fun i => eval (p i) Q = 0) (by omega)
    have hw : PInd (p ∘ e) := pInd_comp hp he
    have hwQ : ∀ i, eval ((p ∘ e) i) Q = 0 := fun i => by simpa using hes i
    obtain ⟨H₁, hH₁⟩ := conic_dvd hQ hirr hC₁.1 (p ∘ e) hw hwQ (fun i => (hon _).1)
    obtain ⟨H₂, hH₂⟩ := conic_dvd hQ hirr hC₂.1 (p ∘ e) hw hwQ (fun i => (hon _).2)
    obtain ⟨x, hxQ, hx⟩ := conic_exists_pt hQ hirr (hw 0 1 (by decide)) (hwQ 0) (hwQ 1) p hp0
    refine not_common_zero hall hx ?_ ?_
    · rw [hH₁, map_mul, hxQ, zero_mul]
    · rw [hH₂, map_mul, hxQ, zero_mul]
  · obtain ⟨a, b, ha, hb, rfl⟩ := conic_factor hQ hQ0 hirr
    calc (Finset.univ.filter fun i => eval (p i) (lin a * lin b) = 0).card
        ≤ ((Finset.univ.filter fun i => a ⬝ᵥ p i = 0) ∪
            (Finset.univ.filter fun i => b ⬝ᵥ p i = 0)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, eval_lin,
            mul_eq_zero, Finset.mem_union] at hi ⊢
          exact hi
      _ ≤ 3 + 3 := (Finset.card_union_le _ _).trans
          (add_le_add (nc4 hC₁ hC₂ hp0 hp hon hall a ha) (nc4 hC₁ hC₂ hp0 hp hon hall b hb))

end Config

section Indep

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- A polynomial with no zero on the affine line `x + z y` is constant along it. -/
lemma line_const (C : MvPolynomial (Fin 3) k) {x y : Fin 3 → k}
    (hno : ∀ z : k, eval (x + z • y) C ≠ 0) : ∀ z : k, eval (x + z • y) C = eval x C := by
  let g : Fin 3 → Polynomial k := fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)
  have hg : ∀ z, (aeval g C).eval z = eval (x + z • y) C := by
    intro z; rw [eval_aeval]; congr 2; funext i
    simp only [g, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hd : (aeval g C).degree = 0 := by
    by_contra hd
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hd
    exact hno z (by rw [← hg]; exact hz)
  have hC := Polynomial.eq_C_of_degree_eq_zero hd
  intro z
  have h0 : eval x C = eval (x + (0 : k) • y) C := by simp
  rw [h0, ← hg, ← hg, hC, Polynomial.eval_C, Polynomial.eval_C]

/-- A nonzero cubic cannot have all its zeros among finitely many points. -/
lemma cubic_false {C : MvPolynomial (Fin 3) k} (hC : C.IsHomogeneous 3) (hC0 : C ≠ 0)
    {p : Fin 9 → Fin 3 → k} (hp0 : ∀ i, p i ≠ 0) (hon : ∀ i, eval (p i) C = 0)
    (h : ∀ x : Fin 3 → k, x ≠ 0 → eval x C = 0 → ∃ i, ∃ c : k, x = c • p i) : False := by
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hC0
  have hix : ∀ i, Ind (p i) x := fun i => (ind_iff (hp0 i)).2 fun c hc =>
    hx (by rw [hc, hC.eval_smul, hon, mul_zero])
  have hL : (∏ i, lin (p i ⨯₃ x)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => lin_ne_zero (cross_ne_zero (hix i))
  obtain ⟨y, hy⟩ := exists_eval_ne_zero hL
  have hD : ∀ i, (p i ⨯₃ x) ⬝ᵥ y ≠ 0 := by
    intro i
    rw [map_prod] at hy
    have := Finset.prod_ne_zero_iff.1 hy i (Finset.mem_univ _)
    simpa using this
  have key : ∀ v, eval v C = 0 → ∃ i, (p i ⨯₃ x) ⬝ᵥ v = 0 := by
    intro v hv
    by_cases hv0 : v = 0
    · exact ⟨0, by simp [hv0]⟩
    · obtain ⟨i, c, rfl⟩ := h v hv0 hv
      exact ⟨i, by rw [dotProduct_smul, cross_dot_left, smul_zero]⟩
  have h1 : ∀ z : k, eval (x + z • y) C = eval x C := line_const C fun z hz => by
    obtain ⟨i, hi⟩ := key _ hz
    rw [dotProduct_add, dotProduct_smul, cross_dot_right, smul_eq_mul, zero_add] at hi
    rcases mul_eq_zero.1 hi with h0 | h0
    · exact hx (by simpa [h0] using hz)
    · exact hD i h0
  have h2 : ∀ z : k, eval (y + z • x) C = eval y C := line_const C fun z hz => by
    obtain ⟨i, hi⟩ := key _ hz
    rw [dotProduct_add, dotProduct_smul, cross_dot_right, smul_zero, add_zero] at hi
    exact hD i hi
  have h3 : ∀ z : k, z ≠ 0 → eval y C = z ^ 3 * eval x C := by
    intro z hz
    have : y + z • x = z • (x + z⁻¹ • y) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hz, one_smul, add_comm]
    rw [← h2 z, this, hC.eval_smul, h1]
  have h31 := h3 1 one_ne_zero
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert 0 (Polynomial.nthRootsFinset 3 (1 : k)))
  rw [Finset.mem_insert, not_or, Polynomial.mem_nthRootsFinset (by norm_num)] at hz
  have := h3 z hz.1
  rw [h31, one_pow, one_mul] at this
  exact hz.2 (mul_right_cancel₀ hx (this.symm.trans (one_mul _).symm))

/-- The two cubics of the configuration are linearly independent. -/
lemma cubics_indep {C₁ C₂ : MvPolynomial (Fin 3) k} {p : Fin 9 → Fin 3 → k}
    (hC₁ : B.IsCubic C₁) (hp0 : ∀ i, p i ≠ 0)
    (hon : ∀ i, eval (p i) C₁ = 0 ∧ eval (p i) C₂ = 0)
    (hall : ∀ x : Fin 3 → k, x ≠ 0 → eval x C₁ = 0 → eval x C₂ = 0 → ∃ i, ∃ c : k, x = c • p i)
    {a b : k} (hab : a • C₁ + b • C₂ = 0) : a = 0 ∧ b = 0 := by
  by_contra hne
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha => hne ⟨ha, hb⟩
    rw [hb, zero_smul, add_zero, smul_eq_zero] at hab
    exact hC₁.2 (hab.resolve_left ha)
  · refine cubic_false hC₁.1 hC₁.2 hp0 (fun i => (hon i).1) fun x hx h₁ => hall x hx h₁ ?_
    have := congrArg (eval x) hab
    rw [map_add, smul_eval, smul_eval, h₁, mul_zero, zero_add, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hb

end Indep

theorem mainB : B.Statement.{0} := by
  intro k _ _ C₁ C₂ p hC₁ hC₂ hp0 hpp hon hall C hC j hj
  by_contra hCj
  have hp : PInd p := fun i j hij => (ind_iff (hp0 i)).2 (hpp i j hij)
  let S : Fin 8 → Fin 3 → k := p ∘ j.succAbove
  have hS : PInd S := pInd_comp hp Fin.succAbove_right_injective
  have h4 : ∀ c : Fin 3 → k, c ≠ 0 → (Finset.univ.filter fun i => c ⬝ᵥ S i = 0).card ≤ 3 :=
    fun c hc => (card_filter_comp_le (fun i => c ⬝ᵥ p i = 0) Fin.succAbove_right_injective).trans
      (nc4 hC₁ hC₂ hp0 hp hon hall c hc)
  have h7 : ∀ Q : MvPolynomial (Fin 3) k, Q.IsHomogeneous 2 → Q ≠ 0 →
      (Finset.univ.filter fun i => eval (S i) Q = 0).card ≤ 6 :=
    fun Q hQ hQ0 => (card_filter_comp_le (fun i => eval (p i) Q = 0)
      Fin.succAbove_right_injective).trans (nc7 hC₁ hC₂ hp0 hp hon hall Q hQ hQ0)
  obtain ⟨a, b, c, hne, habc⟩ := eight_points_dep S hS h4 h7 hC₁.1 hC₂.1 hC.1
    fun i => ⟨(hon _).1, (hon _).2, hj _ (Fin.succAbove_ne j i)⟩
  have hc : c = 0 := by
    have := congrArg (eval (p j)) habc
    simp only [map_add, smul_eval, (hon j).1, (hon j).2, mul_zero, zero_add, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hCj
  rw [hc, zero_smul, add_zero] at habc
  obtain ⟨ha, hb⟩ := cubics_indep hC₁ hp0 hon hall habc
  rcases hne with h | h | h <;> contradiction

theorem main : A.Statement := equiv.mpr mainB

end TuriMath.CayleyBacharachTheorem
