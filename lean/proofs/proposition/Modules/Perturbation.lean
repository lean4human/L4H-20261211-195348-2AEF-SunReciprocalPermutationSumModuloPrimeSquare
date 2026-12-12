import Mathlib

open scoped BigOperators

theorem Sun.prod_perturb {R I : Type*} [CommRing R] [DecidableEq I]
    (s : Finset I) (u v : I → R) (e : R) (he : e * e = 0) :
    (∏ i ∈ s, (u i + e * v i)) =
      (∏ i ∈ s, u i) + e * (∑ i ∈ s, v i * ∏ j ∈ s.erase i, u j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb, ih, Finset.prod_insert hb, Finset.sum_insert hb,
      Finset.erase_insert hb]
    have htail :
        (∑ i ∈ s, v i * ∏ j ∈ (insert b s).erase i, u j) =
          u b * (∑ i ∈ s, v i * ∏ j ∈ s.erase i, u j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hbi : b ≠ i := fun h => hb (h.symm ▸ hi)
      rw [Finset.erase_insert_of_ne hbi, Finset.prod_insert (by simp [hb])]
      ring
    rw [htail]
    linear_combination
      (v b * ∑ i ∈ s, v i * ∏ j ∈ s.erase i, u j) * he

theorem Sun.inverse_perturb {R : Type*} [CommRing R]
    (d : Rˣ) (e a : R) (he : e * e = 0) :
    ((d : R) + e * a) * ((↑d⁻¹ : R) - e * a * (↑d⁻¹ : R) ^ 2) = 1 := by
  have hd : (d : R) * (↑d⁻¹ : R) = 1 := d.mul_inv
  linear_combination
    (1 - e * a * (↑d⁻¹ : R)) * hd - (a * (↑d⁻¹ : R)) ^ 2 * he
