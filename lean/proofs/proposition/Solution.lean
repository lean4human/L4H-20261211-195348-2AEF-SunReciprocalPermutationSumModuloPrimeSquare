import Target
import RationalReduction

open scoped BigOperators

private theorem Sun.permanent_equiv {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : J → J → R) (e : I ≃ J) :
    Sun.permanent (fun i j => M (e i) (e j)) = Sun.permanent M := by
  unfold Sun.permanent
  apply Fintype.sum_equiv e.permCongr
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp

theorem wishpool_solution : wishpool_target_prop := by
  intro p hprime hp a ha
  let : Fact p.Prime := ⟨hprime⟩
  let e : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv.trans (Equiv.addRight 1)
  let f : Fin p → ℤ := fun j => (j.val : ℤ) + 1
  let g : ZMod p → Sun.Square p := fun x => (f (e.symm x) : Sun.Square p)
  have he (j : Fin p) : (f j : ZMod p) = e j := by
    have hj : (j.val : ZMod p) = (ZMod.finEquiv p) j := by
      cases p with
      | zero => exact Fin.elim0 j
      | succ p => exact ZMod.natCast_zmod_val ((ZMod.finEquiv (p+1)) j)
    show (↑((j.val : ℤ) + 1) : ZMod p) = (ZMod.finEquiv p) j + 1
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, hj]
  have hg (x : ZMod p) : Sun.reduce p (g x) = x := by
    rw [show g x = (f (e.symm x) : Sun.Square p) from rfl, map_intCast, he, e.apply_symm_apply]
  have hared : Sun.reduce p (a : Sun.Square p) ≠ 0 := by
    rw [map_intCast]
    exact fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  let D : Fin p → Fin p → ℤ := fun i j => a * f i + f j
  let M : Fin p → Fin p → Sun.Square p := fun i j => Sun.invAt p (D i j : Sun.Square p)
  let Q : Fin p → Fin p → ℚ := fun i j =>
    if (D i j : ZMod p) = 0 then 0 else 1 / (D i j : ℚ)
  let good : Finset (Equiv.Perm (Fin p)) := Finset.univ.filter fun τ =>
    (Finset.univ.filter fun j => D j (τ j) % (p : ℤ) = 0) = ∅
  change (p : ℤ)^2 ∣
    (∑ τ ∈ good, ∏ j, (1 : ℚ) / (D j (τ j) : ℚ)).num
  have hperm : Sun.permanent M = 0 := by
    calc
      Sun.permanent M =
          Sun.permanent (fun x y => Sun.invAt p ((a : Sun.Square p) * g x + g y)) := by
        rw [← Sun.permanent_equiv _ e]
        congr 1
        funext i j
        simp [M, D, g]
      _ = _ := by
        rw [Sun.grid_invariant p hp _ hared g g hg hg, Sun.lifted_permanent_zero p hp]
  have hr : Sun.rel p (Sun.permanent Q) (Sun.permanent M) := by
    unfold Sun.permanent
    apply Sun.rel_sum
    intro σ hσ
    apply Sun.rel_prod
    intro i hi
    exact Sun.rel_reciprocal p (D i (σ i))
  have hgood (τ : Equiv.Perm (Fin p)) :
      τ ∈ good ↔ ∀ i, (D i (τ i) : ZMod p) ≠ 0 := by
    have hzero (i : Fin p) : (D i (τ i) : ZMod p) = 0 ↔ D i (τ i) % (p : ℤ) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (D i (τ i)) p).trans Int.dvd_iff_emod_eq_zero
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.filter_eq_empty_iff,
      true_implies]
    exact ⟨fun h i hi => h ((hzero i).mp hi), fun h i hi => h i ((hzero i).mpr hi)⟩
  have hq : Sun.permanent Q = ∑ τ ∈ good, ∏ j, (1 : ℚ) / (D j (τ j) : ℚ) := by
    unfold Sun.permanent
    conv_rhs => unfold good
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro τ hτ
    by_cases ht : τ ∈ good
    · have hh := (hgood τ).mp ht
      have hf : (Finset.univ.filter fun j => D j (τ j) % (p : ℤ) = 0) = ∅ :=
        (Finset.mem_filter.mp ht).2
      simp only [hf, ite_true, Q, ite_eq_right (hh _)]
    · have hf : (Finset.univ.filter fun j => D j (τ j) % (p : ℤ) = 0) ≠ ∅ :=
        fun e => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
      simp only [ite_eq_right hf]
      obtain ⟨i, hi⟩ := not_forall.mp (fun h => ht ((hgood τ).mpr h))
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Q, not_not.mp hi])
  rw [hperm, hq] at hr
  exact Sun.rel_num_dvd p _ hr
