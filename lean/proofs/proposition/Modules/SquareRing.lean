import Sensitivity

open scoped BigOperators

abbrev Sun.Square (p : ℕ) := ZMod (p ^ 2)

def Sun.reduce (p : ℕ) : Sun.Square p →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

theorem Sun.square_zero (p : ℕ) : (p : Sun.Square p) * (p : Sun.Square p) = 0 := by
  rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]

theorem Sun.kernel_multiple (p : ℕ) [Fact p.Prime] (x : Sun.Square p)
    (hx : Sun.reduce p x = 0) : ∃ k : Sun.Square p, x = (p : Sun.Square p) * k := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have hx' : (x.val : ZMod p) = 0 := by
    rw [← map_natCast (Sun.reduce p) x.val, ZMod.natCast_zmod_val, hx]
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hx'
  refine ⟨k, ?_⟩
  rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]

theorem Sun.multiple_difference (p : ℕ) [Fact p.Prime] {x y : Sun.Square p}
    (h : Sun.reduce p x = Sun.reduce p y) : ∃ k : Sun.Square p,
      x = y + (p : Sun.Square p) * k := by
  obtain ⟨k, hk⟩ := Sun.kernel_multiple p (x-y) (by rw [map_sub, h, sub_self])
  exact ⟨k, by rw [← hk]; ring⟩

theorem Sun.pow_lift_invariant (p : ℕ) [Fact p.Prime] {x y : Sun.Square p}
    (h : Sun.reduce p x = Sun.reduce p y) : x ^ p = y ^ p := by
  obtain ⟨k, hk⟩ := Sun.multiple_difference p h
  rw [hk]
  have hh := Sun.prod_perturb (Finset.univ : Finset (Fin p))
    (fun _ => y) (fun _ => k) (p : Sun.Square p) (Sun.square_zero p)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.sum_const, nsmul_eq_mul] at hh
  rw [hh]
  have hz := Sun.square_zero p
  rw [show (p : Sun.Square p) * ((p : Sun.Square p) * (k * y ^ (p - 1))) =
    ((p : Sun.Square p) * (p : Sun.Square p)) * (k * y ^ (p - 1)) by ring,
    hz, zero_mul, add_zero]

def Sun.lift (p : ℕ) (x : ZMod p) : Sun.Square p :=
  (x.val : Sun.Square p) ^ p

theorem Sun.reduce_lift (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    Sun.reduce p (Sun.lift p x) = x := by
  unfold Sun.lift
  rw [map_pow, map_natCast, ZMod.natCast_zmod_val, ZMod.pow_card]

theorem Sun.lift_mul (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    Sun.lift p (x * y) = Sun.lift p x * Sun.lift p y := by
  unfold Sun.lift
  rw [← mul_pow]
  apply Sun.pow_lift_invariant
  simp only [map_mul, map_natCast, ZMod.natCast_zmod_val]

theorem Sun.isUnit_of_reduce_ne_zero (p : ℕ) [Fact p.Prime] (x : Sun.Square p)
    (hx : Sun.reduce p x ≠ 0) : IsUnit x := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  rw [← ZMod.natCast_zmod_val x]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 2)).mpr
  rw [← ZMod.natCast_eq_zero_iff]
  simpa only [← map_natCast (Sun.reduce p) x.val, ZMod.natCast_zmod_val] using hx

theorem Sun.mul_inv_of_reduce_ne_zero (p : ℕ) [Fact p.Prime] (x : Sun.Square p)
    (hx : Sun.reduce p x ≠ 0) : x * x⁻¹ = 1 := by
  obtain ⟨u, rfl⟩ := Sun.isUnit_of_reduce_ne_zero p x hx
  simpa only [ZMod.inv_coe_unit] using u.mul_inv

def Sun.invAt (p : ℕ) (d : Sun.Square p) : Sun.Square p :=
  if Sun.reduce p d = 0 then 0 else d⁻¹

theorem Sun.reduce_invAt (p : ℕ) [Fact p.Prime] (x : Sun.Square p) :
    Sun.reduce p (Sun.invAt p x) = (Sun.reduce p x)⁻¹ := by
  by_cases h : Sun.reduce p x = 0
  · simp [Sun.invAt, h]
  · have hh := congrArg (Sun.reduce p) (Sun.mul_inv_of_reduce_ne_zero p x h)
    simp only [map_mul, map_one] at hh
    rw [Sun.invAt, ite_eq_right h]
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hh)

theorem Sun.invAt_perturb (p : ℕ) [Fact p.Prime] (d a : Sun.Square p) :
    Sun.invAt p (d + (p : Sun.Square p)*a) =
      Sun.invAt p d - (p : Sun.Square p) * a * (Sun.invAt p d)^2 := by
  have hcast : Sun.reduce p (p : Sun.Square p) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have hred : Sun.reduce p (d + (p : Sun.Square p)*a) = Sun.reduce p d := by
    simp [hcast]
  by_cases h : Sun.reduce p d = 0
  · simp [Sun.invAt, hred, h]
  simp only [Sun.invAt, hred, ite_eq_right h]
  obtain ⟨u, rfl⟩ := Sun.isUnit_of_reduce_ne_zero p d h
  obtain ⟨v, hv⟩ := Sun.isUnit_of_reduce_ne_zero p ((u : Sun.Square p) + p * a) (hred ▸ h)
  have hh := Sun.inverse_perturb u (p : Sun.Square p) a (Sun.square_zero p)
  rw [← hv] at hh ⊢
  simp only [ZMod.inv_coe_unit]
  exact Units.inv_eq_of_mul_eq_one_right hh

theorem Sun.invAt_mul (p : ℕ) [Fact p.Prime] (u : Sun.Square p)
    (hu : Sun.reduce p u ≠ 0) (d : Sun.Square p) :
    Sun.invAt p (u*d) = u⁻¹ * Sun.invAt p d := by
  by_cases h : Sun.reduce p d = 0
  · simp [Sun.invAt, h]
  have hd : Sun.reduce p (u*d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hu h
  simp only [Sun.invAt, ite_eq_right hd, ite_eq_right h]
  obtain ⟨v, rfl⟩ := Sun.isUnit_of_reduce_ne_zero p u hu
  obtain ⟨w, rfl⟩ := Sun.isUnit_of_reduce_ne_zero p d h
  rw [← Units.val_mul, ZMod.inv_coe_unit, ZMod.inv_coe_unit, ZMod.inv_coe_unit,
    mul_inv_rev, Units.val_mul, mul_comm]
