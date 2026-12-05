import Mathlib

/-!
# Cayley–Bacharach: line lemma (prove-stage infrastructure)

A plane cubic with four pairwise non-proportional zeros on a projective line vanishes on the whole
affine chart of that line (`line_of_four`). No Bézout needed: restrict to the line and count roots.
-/

namespace TuriMath.CayleyBacharachTheorem.Lines

open Polynomial

theorem natDegree_line_le {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k)
    (hF : F.IsHomogeneous 3) (u v : Fin 3 → k) :
    (MvPolynomial.aeval (fun i => (C (u i) + C (v i) * X : k[X])) F).natDegree ≤ 3 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hd3 : ∑ i, d i = 3 := by
    have := hF (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  refine (natDegree_mul_le).trans ?_
  have h0 : (algebraMap k k[X] (F.coeff d)).natDegree = 0 := natDegree_C _
  rw [h0, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (( C (u i) + C (v i) * X : k[X]) ^ d i).natDegree ≤ ∑ i, d i := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (natDegree_pow_le).trans ?_
        have : ( C (u i) + C (v i) * X : k[X]).natDegree ≤ 1 := by
          refine (natDegree_add_le _ _).trans ?_
          simp only [natDegree_C, zero_le, max_le_iff, true_and]
          exact (natDegree_C_mul_le (v i) (X : k[X])).trans natDegree_X_le
        nlinarith
    _ = 3 := hd3

theorem eval_line {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k) (a b : Fin 3 → k) (z : k) :
    (MvPolynomial.aeval (fun i => (C (a i) + C (b i) * X : k[X])) F).eval z
      = MvPolynomial.eval (a + z • b) F := by
  have : (Polynomial.evalRingHom z).comp (MvPolynomial.aeval (fun i => (C (a i) + C (b i) * X : k[X]))
      : MvPolynomial (Fin 3) k →ₐ[k] k[X]).toRingHom
      = (MvPolynomial.eval (a + z • b) : MvPolynomial (Fin 3) k →+* k) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp; ring
  have h := congrArg (fun f => f F) this
  exact h

theorem line_zero {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k) (hF : F.IsHomogeneous 3)
    (a b : Fin 3 → k) (y : Fin 4 → k) (hy : Function.Injective y)
    (hz : ∀ i, MvPolynomial.eval (a + y i • b) F = 0) :
    ∀ z : k, MvPolynomial.eval (a + z • b) F = 0 := by
  set Q := MvPolynomial.aeval (fun i => (C (a i) + C (b i) * X : k[X])) F with hQ
  have hdeg : Q.natDegree ≤ 3 := natDegree_line_le F hF a b
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hy (fun i => ?_) (by simp; omega)
    rw [hQ, eval_line]; exact hz i
  intro z
  rw [← eval_line, ← hQ, hQ0]; simp

theorem line_of_four {k : Type*} [Field k] [Infinite k] (F : MvPolynomial (Fin 3) k)
    (hF : F.IsHomogeneous 3) (p q : Fin 3 → k) (hpq : LinearIndependent k ![p, q])
    (w : Fin 4 → Fin 3 → k) (hw : ∀ i, ∃ s t : k, w i = s • p + t • q)
    (hnz : ∀ i, w i ≠ 0) (hnp : ∀ i j, i ≠ j → ∀ c : k, w j ≠ c • w i)
    (hz : ∀ i, MvPolynomial.eval (w i) F = 0) :
    ∃ a b : Fin 3 → k, LinearIndependent k ![a, b] ∧
      ∀ z : k, MvPolynomial.eval (a + z • b) F = 0 := by
  classical
  choose s t hst using hw
  have ht : ∀ i, s i = 0 → t i ≠ 0 := by
    intro i hs ht0
    apply hnz i; rw [hst i, hs, ht0]; simp
  have hdet : ∀ i j, i ≠ j → s i * t j ≠ s j * t i := by
    intro i j hij h
    refine hnp i j hij (if s i = 0 then t j / t i else s j / s i) ?_
    by_cases hs : s i = 0
    · have hti := ht i hs
      have hsj : s j = 0 := by
        have : s j * t i = 0 := by rw [← h, hs]; simp
        simpa [hti] using this
      rw [if_pos hs, hst j, hst i, hs, hsj]
      ext x; simp; field_simp
    · rw [if_neg hs, hst j, hst i]
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : t j = s j * t i / s i := by field_simp; linear_combination h
      rw [this]; field_simp
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image (fun i : Fin 4 => -t i / s i))
  have hne : ∀ i, t i + μ * s i ≠ 0 := by
    intro i h
    by_cases hs : s i = 0
    · exact ht i hs (by simpa [hs] using h)
    · apply hμ
      refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
      field_simp; linear_combination -h
  have hind : LinearIndependent k ![q, p - μ • q] := by
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    rw [LinearIndependent.pair_iff] at hpq
    have := hpq y (x - y * μ) (by rw [← hxy]; simp only [smul_sub, sub_smul, smul_smul]; abel)
    refine ⟨?_, this.1⟩
    have h1 := this.2; rw [this.1] at h1; simpa using h1
  refine ⟨q, p - μ • q, hind, ?_⟩
  refine line_zero F hF q (p - μ • q) (fun i => s i / (t i + μ * s i)) ?_ ?_
  · intro i j h
    by_contra hij
    apply hdet i j hij
    simp only at h
    rw [div_eq_div_iff (hne i) (hne j)] at h
    linear_combination h
  · intro i
    have hw' : w i = (t i + μ * s i) • (q + (s i / (t i + μ * s i)) • (p - μ • q)) := by
      rw [hst i]
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have key : (t i + μ * s i) * (s i / (t i + μ * s i)) = s i := by field_simp [hne i]
      linear_combination (-(p x - μ * q x)) * key
    have := hz i
    rw [hw', hF.eval_smul] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (hne i))

end TuriMath.CayleyBacharachTheorem.Lines
