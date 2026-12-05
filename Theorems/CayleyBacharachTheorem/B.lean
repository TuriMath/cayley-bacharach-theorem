import Mathlib

/-!
# Cayley–Bacharach theorem: statement B (Gauss, Formalizer B)

Source (Wikipedia, "Cayley–Bacharach theorem", original form):
> Assume that two cubics C₁ and C₂ in the projective plane meet in nine (different) points, as they
> do in general over an algebraically closed field. Then every cubic that passes through any eight of
> the points also passes through the ninth point.

This phrasing is deliberately elementary: no `Projectivization`. A point of P²(k) is given by a
nonzero representative vector `x : Fin 3 → k`; two representatives give the same projective point
exactly when one is a scalar multiple of the other. The nine points are a list `p : Fin 9 → Fin 3 → k`
of representatives.

Mapping, source → Lean:
* "over an algebraically closed field"       → `k : Type u`, `[Field k]`, `[IsAlgClosed k]` (any characteristic).
* "in the projective plane"                  → points are nonzero `x : Fin 3 → k`, up to `x ↦ c • x`.
* "cubic C₁ / C₂ / every cubic C"            → `F : MvPolynomial (Fin 3) k` with `F.IsHomogeneous 3` and `F ≠ 0`
                                                (reducible / degenerate cubics allowed).
* "passes through the point x"               → `MvPolynomial.eval x F = 0` (independent of the representative,
                                                by homogeneity).
* "nine points"                              → `p : Fin 9 → Fin 3 → k`, each `p i ≠ 0`.
* "(different)"                              → for `i ≠ j`, `p j` is not a scalar multiple of `p i`.
* "C₁ and C₂ meet in [these] nine points"    → each `p i` is a common zero of C₁, C₂ (`hon`), and every nonzero
                                                common zero is a multiple of some `p i` (`hall`). So the common
                                                zero set in P²(k) is exactly the nine points.
* "every cubic that passes through any eight
   of the points"                            → for every cubic `C` and every index `j`, `C` vanishes at all
                                                `p i` with `i ≠ j`,
* "also passes through the ninth point"      → `MvPolynomial.eval (p j) C = 0`.
-/

universe u

namespace TuriMath.CayleyBacharachTheorem.B

open MvPolynomial

/-- `F` is a plane cubic: a nonzero homogeneous polynomial of degree 3 in three variables. -/
def IsCubic {k : Type u} [Field k] (F : MvPolynomial (Fin 3) k) : Prop :=
  F.IsHomogeneous 3 ∧ F ≠ 0

/-- Cayley–Bacharach (original form), elementary phrasing. -/
def Statement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (C₁ C₂ : MvPolynomial (Fin 3) k) (p : Fin 9 → Fin 3 → k),
    IsCubic C₁ → IsCubic C₂ →
    -- nine points of P²(k): nonzero representatives, pairwise not proportional
    (∀ i, p i ≠ 0) →
    (∀ i j, i ≠ j → ∀ c : k, p j ≠ c • p i) →
    -- C₁ and C₂ both pass through all nine points ...
    (∀ i, eval (p i) C₁ = 0 ∧ eval (p i) C₂ = 0) →
    -- ... and meet nowhere else in P²(k)
    (∀ x : Fin 3 → k, x ≠ 0 → eval x C₁ = 0 → eval x C₂ = 0 → ∃ i, ∃ c : k, x = c • p i) →
    -- every cubic through eight of the points passes through the ninth
    ∀ C : MvPolynomial (Fin 3) k, IsCubic C →
      ∀ j : Fin 9, (∀ i, i ≠ j → eval (p i) C = 0) → eval (p j) C = 0

/-! ## Sanity section

Over `ℂ`, take `C₁ = x³ - x z²  = x (x - z) (x + z)` and `C₂ = y³ - y z² = y (y - z) (y + z)`
(each three lines). They meet in exactly the nine points `[a : b : 1]` with `a, b ∈ {0, 1, -1}`:
if `z = 0` then `x³ = 0` and `y³ = 0`, so the vector is zero. We prove every hypothesis of
`Statement` holds for this data, so the hypotheses are jointly satisfiable. -/

section Sanity

/-- `x³ - x z²`. -/
noncomputable def C₁ : MvPolynomial (Fin 3) ℂ := X 0 ^ 3 - X 0 * X 2 ^ 2
/-- `y³ - y z²`. -/
noncomputable def C₂ : MvPolynomial (Fin 3) ℂ := X 1 ^ 3 - X 1 * X 2 ^ 2

/-- The nine points `[a : b : 1]`, `a, b ∈ {0, 1, -1}`. -/
noncomputable def pts : Fin 9 → Fin 3 → ℂ :=
  ![![0, 0, 1], ![0, 1, 1], ![0, -1, 1],
    ![1, 0, 1], ![1, 1, 1], ![1, -1, 1],
    ![-1, 0, 1], ![-1, 1, 1], ![-1, -1, 1]]

lemma hom_aux (i j : Fin 3) : (X i ^ 3 - X i * X j ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 3 :=
  (isHomogeneous_X_pow i 3).sub ((isHomogeneous_X ℂ i).mul (isHomogeneous_X_pow j 2))

example : IsCubic C₁ := by
  refine ⟨hom_aux 0 2, fun h => ?_⟩
  have := congrArg (eval ![2, 0, 1]) h
  simp [C₁] at this
  norm_num at this

example : IsCubic C₂ := by
  refine ⟨hom_aux 1 2, fun h => ?_⟩
  have := congrArg (eval ![0, 2, 1]) h
  simp [C₂] at this
  norm_num at this

example : ∀ i, pts i ≠ 0 := by
  intro i h
  have := congrFun h 2
  fin_cases i <;> simp [pts] at this

example : ∀ i j, i ≠ j → ∀ c : ℂ, pts j ≠ c • pts i := by
  intro i j hij c h
  have last : ∀ t, pts t 2 = 1 := by intro t; fin_cases t <;> simp [pts]
  have hc : c = 1 := by simpa [last] using (congrFun h 2).symm
  subst hc
  rw [one_smul] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hn : (-1 : ℂ) ≠ 1 := by norm_num
  fin_cases i <;> fin_cases j <;> simp [pts, hn, hn.symm] at hij h0 h1

example : ∀ i, eval (pts i) C₁ = 0 ∧ eval (pts i) C₂ = 0 := by
  intro i
  fin_cases i <;> simp [pts, C₁, C₂] <;> norm_num

example : ∀ x : Fin 3 → ℂ, x ≠ 0 → eval x C₁ = 0 → eval x C₂ = 0 →
    ∃ i, ∃ c : ℂ, x = c • pts i := by
  intro x hx h1 h2
  simp only [C₁, C₂, map_sub, map_mul, map_pow, eval_X] at h1 h2
  have f1 : x 0 * (x 0 - x 2) * (x 0 + x 2) = 0 := by linear_combination h1
  have f2 : x 1 * (x 1 - x 2) * (x 1 + x 2) = 0 := by linear_combination h2
  by_cases hz : x 2 = 0
  · exfalso; apply hx
    rw [hz] at f1 f2
    have a : x 0 = 0 := by simpa using f1
    have b : x 1 = 0 := by simpa using f2
    funext t; fin_cases t <;> simp [a, b, hz]
  · have ha : x 0 = 0 ∨ x 0 = x 2 ∨ x 0 = -x 2 := by
      rcases mul_eq_zero.1 f1 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (sub_eq_zero.1 h))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))
    have hb : x 1 = 0 ∨ x 1 = x 2 ∨ x 1 = -x 2 := by
      rcases mul_eq_zero.1 f2 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (sub_eq_zero.1 h))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exact ⟨0, x 2, by funext t; fin_cases t <;> simp [pts, ha, hb]⟩
    · exact ⟨1, x 2, by funext t; fin_cases t <;> simp [pts, ha, hb]⟩
    · exact ⟨2, x 2, by funext t; fin_cases t <;> simp [pts, ha, hb]⟩
    · exact ⟨3, x 2, by funext t; fin_cases t <;> simp [pts, ha, hb]⟩
    · exact ⟨4, x 2, by funext t; fin_cases t <;> simp [pts, ha, hb]⟩
    · exact ⟨5, x 2, by funext t; fin_cases t <;> simp [pts, ha, hb]⟩
    · exact ⟨6, x 2, by funext t; fin_cases t <;> simp [pts, ha, hb]⟩
    · exact ⟨7, x 2, by funext t; fin_cases t <;> simp [pts, ha, hb]⟩
    · exact ⟨8, x 2, by funext t; fin_cases t <;> simp [pts, ha, hb]⟩

/-! ### Concrete checks of the conclusion on this configuration

1. `C = x³ - x z² + y³ - y z²` (a cubic in the pencil) passes through all nine points,
   in particular through `[1 : 1 : 1]`: `1 - 1 + 1 - 1 = 0`.
2. `C = x y z` passes through `[0 : b : 1]`, `[a : 0 : 1]` (five of the nine points) but not
   through `[1 : 1 : 1]`: `1·1·1 = 1 ≠ 0`. This is consistent with the theorem: it misses four
   of the nine points, so "through eight" fails and nothing is claimed.
3. Representative-independence of "passes through": for a cubic, `F(c • x) = c³ F(x)`. -/

example : eval (pts 4) (C₁ + C₂) = 0 := by simp [pts, C₁, C₂]

example : eval (pts 4) (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) ≠ 0 := by simp [pts]

example : eval (pts 1) (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) = 0 := by simp [pts]

example {k : Type u} [Field k] (F : MvPolynomial (Fin 3) k) (hF : IsCubic F) (c : k) (x : Fin 3 → k) :
    eval (c • x) F = c ^ 3 * eval x F :=
  hF.1.eval_smul c x

end Sanity

end TuriMath.CayleyBacharachTheorem.B
