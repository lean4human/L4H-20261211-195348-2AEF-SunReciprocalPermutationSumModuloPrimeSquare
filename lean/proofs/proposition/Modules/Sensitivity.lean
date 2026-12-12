import Perturbation

open scoped BigOperators

def Sun.rowSensitivity {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (M : I → I → R) (i : I) : R :=
  ∑ σ : Equiv.Perm I, M i (σ i) ^ 2 * ∏ j ∈ Finset.univ.erase i, M j (σ j)

theorem Sun.row_reindex {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (M : I → I → R) (r c : Equiv.Perm I) (i : I) :
    Sun.rowSensitivity (fun x y => M (r x) (c y)) i = Sun.rowSensitivity M (r i) := by
  unfold Sun.rowSensitivity
  let e : Equiv.Perm (Equiv.Perm I) := (Equiv.mulRight r⁻¹).trans (Equiv.mulLeft c)
  apply Fintype.sum_equiv e
  intro σ
  have h (j : I) : e σ (r j) = c (σ j) := by simp [e, Equiv.Perm.mul_apply]
  rw [h]
  congr 1
  refine Finset.prod_equiv r ?_ ?_
  · intro j
    simp
  · intro j hj
    rw [h]

theorem Sun.row_scale {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (M : I → I → R) (α : R) (i : I) :
    Sun.rowSensitivity (fun x y => α * M x y) i =
      α ^ (Fintype.card I + 1) * Sun.rowSensitivity M i := by
  unfold Sun.rowSensitivity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, mul_pow, show Fintype.card I + 1 = 2 + (Fintype.card I - 1) by
      have := Fintype.card_pos_iff.mpr ⟨i⟩
      omega, pow_add]
  ring

theorem Sun.field_row_eq_zero (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (a : ZMod p) (i : ZMod p) :
    Sun.rowSensitivity (fun x y : ZMod p => (a * x + y)⁻¹) i = 0 := by
  let M : ZMod p → ZMod p → ZMod p := fun x y => (a*x+y)⁻¹
  change Sun.rowSensitivity M i = 0
  have same (j : ZMod p) : Sun.rowSensitivity M j = Sun.rowSensitivity M 0 := by
    have h := Sun.row_reindex M (Equiv.addRight j) (Equiv.addRight (-a*j)) 0
    have hm (x y : ZMod p) : M (x+j) (y + -a*j) = M x y := by
      unfold M
      congr 1
      ring
    change Sun.rowSensitivity (fun x y => M (x+j) (y + -a*j)) 0 =
      Sun.rowSensitivity M (0 + j) at h
    simpa only [zero_add, hm] using h.symm
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have q := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide) q)
  let e : Equiv.Perm (ZMod p) := Equiv.mulLeft₀ 2 htwo
  have hs (x y : ZMod p) : M (e x) (e y) = (2 : ZMod p)⁻¹ * M x y := by
    change (a*(2*x)+2*y)⁻¹ = _
    rw [show a*(2*x)+2*y = 2*(a*x+y) by ring, mul_inv]
  have he := Sun.row_reindex M e e 0
  simp only [hs, Sun.row_scale, ZMod.card, same] at he
  rw [same]
  have hpw : ((2 : ZMod p)⁻¹) ^ (p+1) = ((2 : ZMod p)⁻¹) ^ 2 := by
    rw [pow_succ, ZMod.pow_card, pow_two]
  rw [hpw] at he
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro h
    have q := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) q)
  have hf : ((2 : ZMod p)⁻¹) ^ 2 ≠ 1 := by
    intro h
    have h' : (2 : ZMod p)^2 * ((2 : ZMod p)⁻¹)^2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ htwo, one_pow]
    rw [h, mul_one] at h'
    apply hthree
    linear_combination h'
  have hh : (((2 : ZMod p)⁻¹)^2 - 1) * Sun.rowSensitivity M 0 = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hf)

theorem Sun.field_transpose_row_eq_zero (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (a : ZMod p) (ha : a ≠ 0) (i : ZMod p) :
    Sun.rowSensitivity (fun x y : ZMod p => (a * y + x)⁻¹) i = 0 := by
  have e (x y : ZMod p) : a * y + x = a * (a⁻¹ * x + y) := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, add_comm]
  simp only [e, mul_inv, Sun.row_scale, Sun.field_row_eq_zero p hp, mul_zero]
