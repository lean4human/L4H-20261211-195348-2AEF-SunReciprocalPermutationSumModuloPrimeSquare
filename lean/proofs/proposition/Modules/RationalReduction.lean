import Permanent

open scoped BigOperators

def Sun.rel (p : ℕ) (q : ℚ) (x : Sun.Square p) : Prop :=
  ∃ n d : ℤ, (d : ZMod p) ≠ 0 ∧ q = (n : ℚ) / (d : ℚ) ∧
    (d : Sun.Square p) * x = (n : Sun.Square p)

theorem Sun.rel_zero (p : ℕ) [Fact p.Prime] : Sun.rel p 0 0 :=
  ⟨0, 1, by simp, by simp, by simp⟩

theorem Sun.rel_one (p : ℕ) [Fact p.Prime] : Sun.rel p 1 1 :=
  ⟨1, 1, by simp, by simp, by simp⟩

theorem Sun.rel_add (p : ℕ) [Fact p.Prime] {q r : ℚ} {x y : Sun.Square p}
    (hx : Sun.rel p q x) (hy : Sun.rel p r y) : Sun.rel p (q+r) (x+y) := by
  obtain ⟨n, d, hd, rfl, hx⟩ := hx
  obtain ⟨m, e, he, rfl, hy⟩ := hy
  have hd0 : (d : ℚ) ≠ 0 := by
    intro h
    have h' : d = 0 := by exact_mod_cast h
    simp [h'] at hd
  have he0 : (e : ℚ) ≠ 0 := by
    intro h
    have h' : e = 0 := by exact_mod_cast h
    simp [h'] at he
  refine ⟨n*e+m*d, d*e, ?_, ?_, ?_⟩
  · simpa only [Int.cast_mul] using mul_ne_zero hd he
  · push_cast
    simpa only [mul_comm (d : ℚ) (m : ℚ)] using div_add_div (n : ℚ) (m : ℚ) hd0 he0
  · push_cast
    rw [← hx, ← hy]
    ring

theorem Sun.rel_mul (p : ℕ) [Fact p.Prime] {q r : ℚ} {x y : Sun.Square p}
    (hx : Sun.rel p q x) (hy : Sun.rel p r y) : Sun.rel p (q*r) (x*y) := by
  obtain ⟨n, d, hd, rfl, hx⟩ := hx
  obtain ⟨m, e, he, rfl, hy⟩ := hy
  refine ⟨n*m, d*e, ?_, ?_, ?_⟩
  · simpa only [Int.cast_mul] using mul_ne_zero hd he
  · push_cast
    exact div_mul_div_comm _ _ _ _
  · push_cast
    rw [← hx, ← hy]
    ring

theorem Sun.rel_sum (p : ℕ) [Fact p.Prime] {I : Type*} (s : Finset I)
    (q : I → ℚ) (x : I → Sun.Square p)
    (h : ∀ i ∈ s, Sun.rel p (q i) (x i)) : Sun.rel p (∑ i ∈ s, q i) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using Sun.rel_zero p
  | @cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact Sun.rel_add p (h i (Finset.mem_cons_self _ _))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem Sun.rel_prod (p : ℕ) [Fact p.Prime] {I : Type*} (s : Finset I)
    (q : I → ℚ) (x : I → Sun.Square p)
    (h : ∀ i ∈ s, Sun.rel p (q i) (x i)) : Sun.rel p (∏ i ∈ s, q i) (∏ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using Sun.rel_one p
  | @cons i s hi ih =>
    simp only [Finset.prod_cons]
    exact Sun.rel_mul p (h i (Finset.mem_cons_self _ _))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem Sun.rel_reciprocal (p : ℕ) [Fact p.Prime] (d : ℤ) :
    Sun.rel p (if (d : ZMod p) = 0 then 0 else 1 / (d : ℚ)) (Sun.invAt p (d : Sun.Square p)) := by
  by_cases h : (d : ZMod p) = 0
  · simpa [Sun.invAt, h] using Sun.rel_zero p
  have hd : Sun.reduce p (d : Sun.Square p) ≠ 0 := by simpa using h
  simp only [ite_eq_right h, Sun.invAt, ite_eq_right hd]
  exact ⟨1, d, h, by simp, by simpa using Sun.mul_inv_of_reduce_ne_zero p _ hd⟩

theorem Sun.rel_num_dvd (p : ℕ) [Fact p.Prime] (q : ℚ) (h : Sun.rel p q 0) :
    (p : ℤ)^2 ∣ q.num := by
  obtain ⟨n,d,hd,hq,hn⟩ := h
  have hn0 : (n : Sun.Square p) = 0 := by simpa using hn.symm
  have hd0 : (d : ℚ) ≠ 0 := by
    intro h
    have h' : d = 0 := by exact_mod_cast h
    simp [h'] at hd
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hcrossRat : (q.num : ℚ) * (d : ℚ) = (n : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff hden hd0).mp ((Rat.num_div_den q).trans hq)
  have hcross : q.num * d = n * (q.den : ℤ) := by exact_mod_cast hcrossRat
  have hr := congrArg (fun k : ℤ => (k : Sun.Square p)) hcross
  simp only [Int.cast_mul, hn0, zero_mul] at hr
  have hunit : IsUnit (d : Sun.Square p) :=
    Sun.isUnit_of_reduce_ne_zero p _ (by simpa using hd)
  obtain ⟨u, hu⟩ := hunit
  rw [← hu] at hr
  have hnum : (q.num : Sun.Square p) = 0 :=
    u.mul_left_inj.mp (by simpa using hr : (q.num : Sun.Square p) * u = 0 * u)
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd q.num (p ^ 2)).mp hnum
