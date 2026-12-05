import Theorems.CayleyBacharachTheorem.A
import Theorems.CayleyBacharachTheorem.B

/-!
# Cayley–Bacharach: A ↔ B

A speaks of a 9-element finset of points of `ℙ k (Fin 3 → k)`; B speaks of nine nonzero
representatives, pairwise non-proportional. We translate the data both ways (finset ↔ indexed
family via representatives / `mk`) and match hypotheses and conclusions. Neither side is proved on
its own.
-/

namespace TuriMath.CayleyBacharachTheorem

open MvPolynomial
open scoped LinearAlgebra.Projectivization

theorem equiv : A.Statement ↔ B.Statement.{0} := by
  constructor
  · -- A → B
    intro hA k _ _ C₁ C₂ p hC₁ hC₂ hp0 hpp hon hall C hC j hj
    classical
    let P : Fin 9 → ℙ k (Fin 3 → k) := fun i => Projectivization.mk k (p i) (hp0 i)
    have hPinj : Function.Injective P := by
      intro i j hij
      by_contra hne
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ (hp0 j) (hp0 i)).1 hij.symm
      exact hpp i j hne c hc.symm
    have hS : (Finset.univ.image P).card = 9 := by
      rw [Finset.card_image_of_injective _ hPinj]; simp
    have hmem : ∀ q, q ∈ Finset.univ.image P ↔
        A.PassesThrough C₁ q ∧ A.PassesThrough C₂ q := by
      intro q
      constructor
      · intro hq
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
        rw [A.passesThrough_mk hC₁.1 _ (hp0 i), A.passesThrough_mk hC₂.1 _ (hp0 i)]
        exact hon i
      · rintro ⟨h1, h2⟩
        have hr := q.rep_ne_zero
        have h1' : eval q.rep C₁ = 0 := h1
        have h2' : eval q.rep C₂ = 0 := h2
        obtain ⟨i, c, hc⟩ := hall _ hr h1' h2'
        refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
        refine Eq.trans ?_ (Projectivization.mk_rep q)
        have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hr hc
        exact (Projectivization.mk_eq_mk_iff' k _ _ (hp0 i) hr).2 ⟨c⁻¹, by
          rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
    have := hA k C₁ C₂ hC₁ hC₂ _ hS hmem C hC (P j) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (by
        intro p' hp' hne
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp'
        have hij : i ≠ j := fun h => hne (by rw [h])
        rw [A.passesThrough_mk hC.1 _ (hp0 i)]
        exact hj i hij)
    rwa [A.passesThrough_mk hC.1 _ (hp0 j)] at this
  · -- B → A
    intro hB k _ _ C₁ C₂ hC₁ hC₂ S hS hmem C hC q hq hall
    classical
    let e : Fin 9 ≃ S := (S.equivFinOfCardEq hS).symm
    let p : Fin 9 → Fin 3 → k := fun i => (e i : ℙ k (Fin 3 → k)).rep
    have hp0 : ∀ i, p i ≠ 0 := fun i => Projectivization.rep_ne_zero _
    have hmk : ∀ i, Projectivization.mk k (p i) (hp0 i) = (e i : ℙ k (Fin 3 → k)) :=
      fun i => Projectivization.mk_rep _
    obtain ⟨j, hj⟩ : ∃ j, (e j : ℙ k (Fin 3 → k)) = q := by
      obtain ⟨j, hj⟩ := e.surjective ⟨q, hq⟩
      exact ⟨j, by rw [hj]⟩
    have hz : ∀ (F : MvPolynomial (Fin 3) k), A.PassesThrough F (e j) ↔ eval (p j) F = 0 :=
      fun F => Iff.rfl
    have key := hB k C₁ C₂ p hC₁ hC₂ hp0
      (by
        intro i i' hii' c hc
        have : (e i : ℙ k (Fin 3 → k)) = e i' := by
          rw [← hmk i, ← hmk i']
          exact (Projectivization.mk_eq_mk_iff' k _ _ (hp0 i') (hp0 i)).2 ⟨c, hc.symm⟩ |>.symm
        exact hii' (e.injective (Subtype.ext this)))
      (by
        intro i
        have := (hmem _).1 (e i).2
        exact this)
      (by
        intro x hx h1 h2
        have hm : Projectivization.mk k x hx ∈ S := by
          rw [hmem]
          exact ⟨(A.passesThrough_mk hC₁.1 x hx).2 h1, (A.passesThrough_mk hC₂.1 x hx).2 h2⟩
        obtain ⟨i, hi⟩ := e.surjective ⟨_, hm⟩
        have hi' : (e i : ℙ k (Fin 3 → k)) = Projectivization.mk k x hx := by rw [hi]
        rw [← hmk i] at hi'
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ hx (hp0 i)).1 hi'.symm
        exact ⟨i, c, hc.symm⟩) C hC j
      (by
        intro i hij
        have hne : (e i : ℙ k (Fin 3 → k)) ≠ q := by
          rw [← hj]; intro h; exact hij (e.injective (Subtype.ext h))
        exact hall _ (e i).2 hne)
    rw [← hj]
    exact (hz C).2 key

end TuriMath.CayleyBacharachTheorem
