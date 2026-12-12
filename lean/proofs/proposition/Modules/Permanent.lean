import SquareRing

open scoped BigOperators

def Sun.permanent {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (M : I → I → R) : R :=
  ∑ σ : Equiv.Perm I, ∏ i, M i (σ i)

theorem Sun.permanent_reindex {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (M : I → I → R) (r c : Equiv.Perm I) :
    Sun.permanent (fun x y => M (r x) (c y)) = Sun.permanent M := by
  unfold Sun.permanent
  let e : Equiv.Perm (Equiv.Perm I) := (Equiv.mulRight r⁻¹).trans (Equiv.mulLeft c)
  apply Fintype.sum_equiv e
  intro σ
  apply Fintype.prod_equiv r
  intro i
  simp [e, Equiv.Perm.mul_apply]

theorem Sun.permanent_scale {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (M : I → I → R) (b : R) :
    Sun.permanent (fun x y => b * M x y) = b ^ Fintype.card I * Sun.permanent M := by
  simp only [Sun.permanent, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.mul_sum]

theorem Sun.permanent_perturb {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (M V : I → I → R) (e : R) (he : e*e = 0) :
    Sun.permanent (fun x y => M x y + e * V x y) =
      Sun.permanent M + e * (∑ σ : Equiv.Perm I,
        ∑ i, V i (σ i) * ∏ j ∈ Finset.univ.erase i, M j (σ j)) := by
  unfold Sun.permanent
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  simpa only [Finset.mul_sum] using
    Sun.prod_perturb Finset.univ (fun i => M i (σ i)) (fun i => V i (σ i)) e he

theorem Sun.transpose_variation {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (M : I → I → R) (v : I → R) :
    (∑ σ : Equiv.Perm I, ∑ i,
      (v (σ i) * M i (σ i)^2) * ∏ j ∈ Finset.univ.erase i, M j (σ j)) =
    ∑ σ : Equiv.Perm I, ∑ i,
      (v i * M (σ i) i^2) * ∏ j ∈ Finset.univ.erase i, M (σ j) j := by
  apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm I))
  intro σ
  apply Fintype.sum_equiv σ
  intro i
  simp only [Equiv.inv_apply]
  rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]
  congr 1
  refine Finset.prod_equiv σ ?_ ?_
  · simp
  · intro j hj
    rw [show σ⁻¹ (σ j) = j from σ.symm_apply_apply j]

theorem Sun.row_variation {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (M : I → I → R) (v : I → R) :
    (∑ σ : Equiv.Perm I, ∑ i,
      (v i * M i (σ i)^2) * ∏ j ∈ Finset.univ.erase i, M j (σ j)) =
    ∑ i, v i * Sun.rowSensitivity M i := by
  rw [Finset.sum_comm]
  simp only [Sun.rowSensitivity, Finset.mul_sum, mul_assoc]

theorem Sun.variation_eq_zero (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (a : ZMod p) (ha : a ≠ 0) (v w : ZMod p → ZMod p) :
    let M : ZMod p → ZMod p → ZMod p := fun i j => (a*i+j)⁻¹
    (∑ σ : Equiv.Perm (ZMod p), ∑ i,
      ((v i + w (σ i)) * M i (σ i)^2) * ∏ j ∈ Finset.univ.erase i, M j (σ j)) = 0 := by
  dsimp only
  simp only [add_mul, Finset.sum_add_distrib]
  let M : ZMod p → ZMod p → ZMod p := fun i j => (a*i+j)⁻¹
  rw [Sun.row_variation M v, Sun.transpose_variation M w,
    Sun.row_variation (fun i j => M j i) w]
  dsimp only [M]
  simp [Sun.field_row_eq_zero p hp, Sun.field_transpose_row_eq_zero p hp a ha]

theorem Sun.grid_invariant (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (a : Sun.Square p) (ha : Sun.reduce p a ≠ 0)
    (X Y : ZMod p → Sun.Square p)
    (hx : ∀ i, Sun.reduce p (X i) = i) (hy : ∀ i, Sun.reduce p (Y i) = i) :
    Sun.permanent (fun i j => Sun.invAt p (a * X i + Y j)) =
      Sun.permanent (fun i j => Sun.invAt p (a * Sun.lift p i + Sun.lift p j)) := by
  let M : ZMod p → ZMod p → Sun.Square p :=
    fun i j => Sun.invAt p (a * Sun.lift p i + Sun.lift p j)
  choose u hu using fun i => Sun.multiple_difference p (show
    Sun.reduce p (X i) = Sun.reduce p (Sun.lift p i) by rw [hx, Sun.reduce_lift])
  choose v hv using fun i => Sun.multiple_difference p (show
    Sun.reduce p (Y i) = Sun.reduce p (Sun.lift p i) by rw [hy, Sun.reduce_lift])
  let V : ZMod p → ZMod p → Sun.Square p :=
    fun i j => (-(a*u i) + -v j) * (M i j)^2
  have hpoint (i j : ZMod p) :
      Sun.invAt p (a * X i + Y j) = M i j + (p : Sun.Square p) * V i j := by
    rw [hu i, hv j]
    rw [show a * (Sun.lift p i + p * u i) + (Sun.lift p j + p * v j) =
      a * Sun.lift p i + Sun.lift p j + p * (a*u i + v j) by ring, Sun.invAt_perturb]
    dsimp [M, V]
    ring
  simp only [hpoint, Sun.permanent_perturb _ _ _ (Sun.square_zero p)]
  let L : Sun.Square p := ∑ σ : Equiv.Perm (ZMod p), ∑ i,
    V i (σ i) * ∏ j ∈ Finset.univ.erase i, M j (σ j)
  have hL : Sun.reduce p L = 0 := by
    dsimp only [L, V, M]
    simp only [map_sum, map_mul, map_add, map_pow, map_neg, map_prod, Sun.reduce_invAt,
      Sun.reduce_lift]
    exact Sun.variation_eq_zero p hp (Sun.reduce p a) ha
      (fun i => -(Sun.reduce p a * Sun.reduce p (u i))) (fun j => -Sun.reduce p (v j))
  change Sun.permanent M + (p : Sun.Square p) * L = Sun.permanent M
  obtain ⟨z, hz⟩ := Sun.kernel_multiple p L hL
  rw [hz, ← mul_assoc, Sun.square_zero, zero_mul, add_zero]

theorem Sun.lifted_permanent_zero (p : ℕ) [Fact p.Prime] (hp : 3 < p) (a : Sun.Square p) :
    Sun.permanent (fun i j => Sun.invAt p (a * Sun.lift p i + Sun.lift p j)) = 0 := by
  let M : ZMod p → ZMod p → Sun.Square p :=
    fun i j => Sun.invAt p (a * Sun.lift p i + Sun.lift p j)
  change Sun.permanent M = 0
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have q := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide) q)
  let e : Equiv.Perm (ZMod p) := Equiv.mulLeft₀ 2 htwo
  let b := Sun.lift p (2 : ZMod p)
  have hb : Sun.reduce p b = 2 := Sun.reduce_lift p _
  have hb0 : Sun.reduce p b ≠ 0 := by rw [hb]; exact htwo
  have hsc (i j : ZMod p) : M (e i) (e j) = b⁻¹ * M i j := by
    change Sun.invAt p (a * Sun.lift p (2*i) + Sun.lift p (2*j)) = _
    rw [Sun.lift_mul, Sun.lift_mul]
    change Sun.invAt p (a * (b * Sun.lift p i) + b * Sun.lift p j) = _
    rw [show a * (b * Sun.lift p i) + b * Sun.lift p j =
      b * (a * Sun.lift p i + Sun.lift p j) by ring, Sun.invAt_mul p b hb0]
  have h := Sun.permanent_reindex M e e
  rw [show (fun x y => M (e x) (e y)) = (fun x y => b⁻¹ * M x y) from funext fun i => funext (hsc i),
    Sun.permanent_scale, ZMod.card] at h
  have hf : Sun.reduce p (b⁻¹) = (2 : ZMod p)⁻¹ := by
    have hh := Sun.reduce_invAt p b
    rw [Sun.invAt, ite_eq_right hb0, hb] at hh
    exact hh
  have hunit : IsUnit (b⁻¹ ^ p - 1) := by
    apply Sun.isUnit_of_reduce_ne_zero p
    rw [map_sub, map_one, map_pow, hf, ZMod.pow_card]
    intro he
    have h₂ : (2 : ZMod p)⁻¹ = 1 := sub_eq_zero.mp he
    have h₁ : (2 : ZMod p) = 1 := by
      simpa [h₂] using mul_inv_cancel₀ htwo
    have : (1 : ZMod p) = 0 := by linear_combination h₁
    exact one_ne_zero this
  have hz : (b⁻¹ ^ p - 1) * Sun.permanent M = 0 := by linear_combination h
  obtain ⟨u, hu⟩ := hunit
  rw [← hu] at hz
  exact (u.mul_right_inj.mp (by simpa [mul_zero] using hz : (u : Sun.Square p) * _ = u * 0))
