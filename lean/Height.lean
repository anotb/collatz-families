module

public import Family

@[expose] public section
/-! A macroscopic separation after exactly one ordinary step per input bit. -/
namespace FamilyDrop

set_option exponentiation.threshold 1024

theorem small_at_length {x M : Nat} (hp : 2≤M) (hx : 2^(260*M)≤x)
    (ho : odds (260*M) x=250*M)
    (hz : run (260*M) x%2^(139*M+(400*M+1))=0) :
    atStep (900*M+1) x % 2 = 0 ∧ 2^(225*M+1)*atStep (900*M+1) x < x := by
  have h0 : run (260*M) x % 2^(390*M+1)=0 :=
    (keep (by omega : 390*M+1≤139*M+(400*M+1))
      (hz.trans (Nat.zero_mod _).symm)).trans (Nat.zero_mod _)
  obtain ⟨a,w⟩:=halves h0
  have tc : 2^(390*M+1)*atStep (900*M+1) x=run (260*M) x := by
    rw [show 900*M+1=260*M+odds (260*M) x+(390*M+1) by omega,step_add,clock]
    have e:=clock (390*M+1) (run (260*M) x)
    rw [a,Nat.add_zero] at e
    rw [e,w]
  have ev : atStep (900*M+1) x % 2 = 0 := by
    have t0 : run (260*M) x % 2^((390*M+1)+1)=0 :=
      (keep (by omega : (390*M+1)+1≤139*M+(400*M+1))
        (hz.trans (Nat.zero_mod _).symm)).trans (Nat.zero_mod _)
    rw [← tc,Nat.pow_succ 2 (390*M+1),Nat.mul_mod_mul_left] at t0
    exact Nat.mul_left_cancel (Nat.two_pow_pos (390*M+1)) (by rw [t0, Nat.mul_zero])
  refine ⟨ev,?_⟩
  have h2 : 2*3^(250*M) ≤ 2^(425*M) := by
    have b:=Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤M)
    rw [Nat.pow_mul 3, Nat.pow_mul 2]
    exact Nat.le_trans (Nat.mul_le_mul_right _ b) (by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) _)
  have u := (scale (260*M) x).2
  rw [ho] at u
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(425*M))
  calc
    2^(425*M)*(2^(225*M+1)*atStep (900*M+1) x)
        = 2^(260*M)*(2^(390*M+1)*atStep (900*M+1) x) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc (2^(260*M)),← Nat.pow_add,← Nat.pow_add,
            show 425*M+(225*M+1)=260*M+(390*M+1) by omega]
    _ = 2^(260*M)*run (260*M) x := by rw [tc]
    _ < 3^(250*M)*(x+2^(260*M)) := u
    _ ≤ 3^(250*M)*(2*x) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*3^(250*M)*x := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ 2^(425*M)*x := Nat.mul_le_mul_right _ h2

theorem multiplier {M : Nat} (hp : 2≤M) :
    2^(455*M+2)*2^(225*M+1)<3^(445*M-1) := by
  have g : 2^(682*M)<3^(443*M) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  rw [← Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) <|
    Nat.lt_of_lt_of_le g (Nat.pow_le_pow_right (by decide) (by omega))

theorem large_at_length {x M : Nat} (hp : 2≤M) (hx : 0<x)
    (ho : odds (260*M) x=250*M)
    (hz : (run (260*M) x + 6)%2^(139*M+(400*M+1))=0) :
    atStep (900*M+1) x % 2 = 1 ∧ 2^(225*M+1)*x < atStep (900*M+1) x ∧
    odds (455*M+2) x=445*M-1 ∧
    atStep (900*M+1) x = run (455*M+2) x := by
  let t:=195*M-2
  let y:=run (260*M) x
  have h0 : (y+6)%2^(4+t)=0 :=
    (keep (by unfold t; omega : 4+t≤139*M+(400*M+1))
      (hz.trans (Nat.zero_mod _).symm)).trans (Nat.zero_mod _)
  have first : odds 4 y=1 := by
    have g:=keep (by omega : 4≤4+t) (h0.trans (Nat.zero_mod _).symm)
    have e : y%2^(4+0)=10%2^(4+0) := by omega
    exact (track e).1.trans (by decide : odds 4 10=1)
  let k:=455*M+2
  have o : odds k x=445*M-1 := by
    rw [show k=260*M+(4+t) by unfold k t;omega,odds_add,ho,
        odds_add, first, tail_full h0]
    unfold t;omega
  have time : k+odds k x=900*M+1 := by unfold k at *;omega
  have odd : atStep (900*M+1) x % 2 = 1 := by
    have a1 : (y+6)%2^(4+(t+1))=0 :=
      (keep (by unfold t; omega : 4+(t+1)≤139*M+(400*M+1))
        (hz.trans (Nat.zero_mod _).symm)).trans (Nat.zero_mod _)
    have b:=tail_full a1
    rw [odds_add,tail_full h0] at b
    have p : odds 1 (run t (run 4 y))=1 := by omega
    rw [odds,odds,Nat.add_zero] at p
    rw [← time,clock,show k=260*M+(4+t) by unfold k t; omega,run_add,run_add]
    exact p
  refine ⟨odd,?_,o,?_⟩
  case refine_2 =>
    rw [← time,clock]
  have b : 2^(k+225*M+1) < 3^(odds k x) := by
    rw [o,Nat.add_assoc k, Nat.pow_add 2 k]
    exact multiplier hp
  apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
  calc
    2^k*(2^(225*M+1)*x) = 2^(k+225*M+1)*x := by
       rw [Nat.add_assoc k (225*M) 1,Nat.pow_add 2 k,Nat.mul_assoc]
    _ < 3^(odds k x)*x := Nat.mul_lt_mul_of_pos_right b hx
    _ ≤ 2^k*run k x := (scale k x).1
    _ = 2^k*atStep (900*M+1) x := by rw [← clock,time]

/-- On this translation the comparison after one ordinary step per bit
    detects exactly the same assignments as the first descent question. -/
theorem height_gap (d c : Nat) (h : 2≤(d+1)*c) :
    let M:=(d+1)*c
    let e:=400*M+1
    let D:=spacing d c e
    0<D ∧ ∀ f : List (Row d), f.length=c →
      0<base f e ∧ ∀ u : Assignment d,
        let A :=base f e
        let x := A+D*pattern u
        Width x (900*M+1) ∧ x%2=1 ∧ x%3^(40*M)=3 ∧
        (Slow x ↔ Satisfies f u) ∧ (Output x ↔ Satisfies f u) ∧
        (Satisfies f u → Above x (2000*M) ∧
            2^(225*M+1)*x < atStep (900*M+1) x) ∧
        (¬ Satisfies f u → Drops x (649*M) ∧
            2^(225*M+1)*atStep (900*M+1) x < x) := by
  intro M e D
  have ⟨hD,r⟩:=placed (400*M+1) rfl h
  refine ⟨hD,?_⟩
  intro f len
  let A:=base f e
  have w:=r f len
  have lo:=(w zeroBits).1.1
  rw [pattern_zero,Nat.mul_zero,Nat.add_zero] at lo
  refine ⟨Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo,?_⟩
  intro u
  obtain ⟨p,ho,yes,no,_⟩:=w u
  have low : 2^(260*M) ≤ A+D*pattern u :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold M;omega)) p.1
  refine ⟨?_,p.2.2.1,p.2.2.2.1,p.slow,?_,?_,?_⟩
  · rw [show 900*M+1=500*M+(400*M+1) by omega]
    exact ⟨p.1,p.2.1⟩
  · unfold Output
    rw [length_eq (show Width _ _ from ⟨p.1,p.2.1⟩),
        show 500*((d+1)*c)+(400*M+1)=900*M+1 by unfold M;omega]
    by_cases ok : Satisfies f u
    · have l := (large_at_length h (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) low) ho (yes ok)).1
      exact iff_of_true l ok
    · have l := (small_at_length h low ho (no ok)).1
      rw [l];exact iff_of_false (by decide) ok
  · intro good
    have up :=p.2.2.2.2.2.2.1 good
    refine ⟨?_,(large_at_length h (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) low) ho (yes good)).2.1⟩
    intro j hj hl
    exact up j hj (by unfold M at *;omega)
  · intro bad
    exact ⟨p.2.2.2.2.2.2.2 bad,(small_at_length h low ho (no bad)).2⟩

#print axioms height_gap
end FamilyDrop
end
