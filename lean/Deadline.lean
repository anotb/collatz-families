module

public import Low

@[expose] public section
/-! Converting the two residue cases into ordinary Collatz deadlines. -/
namespace FamilyDrop

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

theorem halves {y r : Nat} (h : y % 2^r = 0) :
    odds r y = 0 ∧ 2^r * run r y = y := by
  have h0 : ∀ j, run j 0 = 0 ∧ odds j 0 = 0 := by
    intro j
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih => simpa [run, odds, T] using ih
  obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero h
  obtain ⟨a,b⟩ := shift r 0 q
  simp only [(h0 r).1, (h0 r).2, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at a b
  exact ⟨b, by rw [a]⟩

theorem early {x M : Nat} (hp : 2≤M) (hx : 2^(399*M) ≤ x)
    (ho : odds (260*M) x=250*M) (hz : run (260*M) x % 2^(139*M) = 0) :
    Drops x (649*M) := by
  obtain ⟨ha,hb⟩ := halves hz
  have hm : 2*3^(250*M) ≤ 2^(399*M) := by
    rw [Nat.pow_mul 3, Nat.pow_mul 2]
    have h2 : 2 ≤ 2^M := by
      simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤M by omega))
    exact Nat.le_trans (Nat.mul_le_mul_right _ h2) (by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by decide) _)
  refine ⟨(260*M+139*M)+odds (260*M+139*M) x, ?_, ?_⟩
  · rw [odds_add, ho, ha]
    omega
  rw [clock, run_add]
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(399*M))
  have hu := (scale (260*M) x).2
  rw [ho] at hu
  have h2x : 2^(260*M) ≤ x :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hx
  calc
    2^(399*M) * run (139*M) (run (260*M) x)
        = 2^(260*M) * run (260*M) x := by
            rw [show 399*M=260*M+139*M by omega, Nat.pow_add, Nat.mul_assoc, hb]
    _ < 3^(250*M) * (x+2^(260*M)) := hu
    _ ≤ 3^(250*M) * (2*x) := Nat.mul_le_mul_left _ (by omega)
    _ = (2 * 3^(250*M)) * x := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ 2^(399*M) * x := Nat.mul_le_mul_right x hm

theorem count_le (j x : Nat) : odds j x ≤ j := by
  induction j generalizing x with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [odds]
    have := ih (T x)
    omega

theorem prefix_le {i j x : Nat} (h : i≤j) : odds i x ≤ odds j x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [odds_add]
  exact Nat.le_add_right _ _

theorem full_prefix {i j x : Nat} (h : i≤j) (he : odds j x=j) :
    odds i x=i := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [odds_add] at he
  have := count_le r (run i x)
  have := count_le i x
  omega

/-- Four shortcuts take 10 + 16k to 2 + 3k. -/
theorem tail_full {r y : Nat} (h : (y+6) % 2^(4+r)=0) :
    odds r (run 4 y)=r := by
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero h
  rw [Nat.pow_add, Nat.mul_assoc] at hq
  let k := 2^r*q - 1
  have he : y=10+2^4*k := by
    dsimp [k]
    omega
  have hv : run 4 y + 1 = 2^r * (3*q) := by
    rw [he, (shift 4 10 k).1, show run 4 10 = 2 by decide,
        show odds 4 10 = 1 by decide, Nat.pow_one, Nat.mul_left_comm (2^r) 3]
    dsimp [k]
    omega
  exact (streak (r:=r) (x:=run 4 y) (by rw [hv, Nat.mul_mod_right])).1

/-- The ordinary clock includes an intermediate 3y+1 for each odd departure. -/
theorem above_clock {x t : Nat}
    (h : ∀ i, 0<i → i≤t → x < run i x) :
    Above x (t+odds t x) := by
  induction t with
  | zero =>
    intro j hj hj'
    simp [odds] at hj'
    omega
  | succ t ih =>
    intro j hj hle
    by_cases hprev : j ≤ t+odds t x
    · exact ih (fun i hi hil => h i hi (by omega)) j hj hprev
    have hlast := h (t+1) (by omega) (by omega)
    by_cases hend : j=t+1+odds (t+1) x
    · rw [hend, clock]
      exact hlast
    rw [odds_add, show odds 1 (run t x) = run t x%2 by simp [odds]] at hle hend
    have hp : run t x%2=1 := by omega
    have hmid : j=t+odds t x+1 := by omega
    have hstart : x ≤ run t x := by
      by_cases ht : t=0
      · simp [ht, run]
      exact Nat.le_of_lt (h t (by omega) (by omega))
    rw [hmid, step_add, clock]
    simp [atStep, C, hp]
    omega

private theorem extra_scale (e : Nat) : 2^(e+e/2) ≤ 3^e := by
  calc
    2^(e+e/2) = (2^3)^(e/2) * 2^(e%2) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, show e+e/2=3*(e/2)+e%2 by omega]
    _ ≤ (3^2)^(e/2) * 3^(e%2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = 3^e := by rw [← Nat.pow_mul, ← Nat.pow_add, show 2*(e/2)+e%2=e by omega]

/-- After a safe prefix charge every remaining ordinary step as one halving. -/
private theorem deadline {x t L : Nat} (hx : 0<x)
    (hs : ∀ i, 0<i → i≤t → 2^i < 3^(odds i x))
    (hf : 2^(L-odds t x) < 3^(odds t x)) : Above x L := by
  intro j hj hjL
  by_cases h : j≤t+odds t x
  · apply above_clock (x:=x) (t:=t) _ j hj h
    intro i hi hit
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hs i hi hit) hx) (scale i x).1
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show t+odds t x ≤ j by omega)
  have hv : 2^(t+r) < 3^(odds t x) :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hf
  rw [hr, step_add, clock]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(t+r))
  calc
    2^(t+r)*x < 3^(odds t x)*x := Nat.mul_lt_mul_of_pos_right hv hx
    _ ≤ 2^t * run t x := (scale t x).1
    _ ≤ 2^t * (2^r * atStep r (run t x)) :=
      Nat.mul_le_mul_left _ (ordinary_min r (run t x))
    _ = 2^(t+r) * atStep r (run t x) := by rw [Nat.pow_add, Nat.mul_assoc]

theorem late_strong {x M e : Nat} (hp : 2≤M) (hx : 0<x)
    (hr : odds (237*M) x = 237*M) (ho : odds (260*M) x=250*M)
    (hz : (run (260*M) x+6) % 2^(139*M+e) = 0) :
    Above x (1000*M+2*e+e/2) := by
  let a := 260*M+4
  let b := 139*M+e-4
  have hc : odds b (run a x) = b := by
    dsimp [a]
    rw [run_add]
    apply tail_full
    rw [show 4+b=139*M+e by dsimp [b]; omega]
    exact hz
  have ha : 250*M ≤ odds a x := by
    rw [← ho]
    exact prefix_le (by dsimp [a]; omega)
  have hm : 2^a < 3^(237*M) := by
    have h0 : a ≤ 262*M := by dsimp [a]; omega
    refine Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h0) ?_
    rw [Nat.pow_mul 2, Nat.pow_mul 3]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  apply deadline (t:=a+b) hx
  · intro i hi hit
    by_cases hi0 : i ≤ 237*M
    · rw [full_prefix hi0 hr]
      exact Nat.pow_lt_pow_left (by decide) (by omega)
    by_cases hi1 : i ≤ a
    · have hx1 : 237*M ≤ odds i x := by
        rw [← hr]
        exact prefix_le (by omega)
      exact Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hi1) hm)
        (Nat.pow_le_pow_right (by decide) hx1)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
    rw [odds_add, full_prefix (show k ≤ b by omega) hc, Nat.pow_add 2, Nat.pow_add 3]
    have ht : 2^a < 3^(odds a x) := Nat.lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ht (Nat.two_pow_pos k))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) k))
  · have hn : 387*M+e ≤ odds (a+b) x := by
      rw [odds_add, hc]
      dsimp [b]
      omega
    have hgoal : 2^(613*M+(e+e/2)) < 3^(387*M+e) := by
      rw [Nat.pow_add 2, Nat.pow_add 3, Nat.pow_mul 2, Nat.pow_mul 3]
      have hu : (2^613)^M < (3^387)^M := Nat.pow_lt_pow_left (by decide) (by omega)
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos (e+e/2)))
        (Nat.mul_le_mul_left _ (extra_scale e))
    exact Nat.lt_of_lt_of_le
      (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hgoal)
      (Nat.pow_le_pow_right (by decide) hn)

theorem late {x M e : Nat} (hp : 2≤M) (hx : 0<x)
    (hr : odds (237*M) x = 237*M) (ho : odds (260*M) x=250*M)
    (hz : (run (260*M) x+6) % 2^(139*M+e) = 0) :
    Above x (1000*M+2*e) := by
  intro j hj hle
  exact late_strong hp hx hr ho hz j hj (by omega)

end FamilyDrop
end
