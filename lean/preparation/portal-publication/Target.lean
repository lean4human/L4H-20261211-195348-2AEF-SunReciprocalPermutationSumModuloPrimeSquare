import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (p : ℕ), Nat.Prime p → 3 < p → ∀ a : ℤ, ¬ ((p : ℤ) ∣ a) →
    let denominator (τ : Equiv.Perm (Fin p)) (j : Fin p) : ℤ :=
      a * ((j.val : ℤ) + 1) + (((τ j).val : ℤ) + 1)
    let admissible : Finset (Equiv.Perm (Fin p)) :=
      Finset.univ.filter fun τ =>
        (Finset.univ.filter fun j : Fin p => denominator τ j % (p : ℤ) = 0) = ∅
    let total : ℚ :=
      admissible.sum fun τ =>
        Finset.prod Finset.univ fun j : Fin p =>
          (1 : ℚ) / (denominator τ j : ℚ)
    (p : ℤ) ^ 2 ∣ total.num
