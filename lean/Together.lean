module

public import Blocks

@[expose] public section
/-! The closing block and the scale are chosen before the formula.
The step m here is the number of low binary positions in the block. -/
namespace FamilyDrop

def EarlyAnswers (x M : Nat) (P : Prop) : Prop :=
    (P → Above x (2000*M) ∧ 2^(225*M+1)*x < atStep (900*M+1) x ∧
       atStep (900*M+1) x%2=1) ∧
    (¬P → Drops x (649*M) ∧ 2^(225*M+1)*atStep (900*M+1) x < x ∧
       atStep (900*M+1) x%2=0)

variable {d : Nat}

theorem copy (f : List (Row d)) (h : 2≤(d+1)*f.length)
    (u : Assignment d) (x : Nat) :
    let M:=(d+1)*f.length
    let e:=400*M+1
    let b:=base f e+spacing d f.length e*pattern u
    x%2^(900*M+1)=b%2^(900*M+1) → 2^(399*M)≤x →
    EarlyAnswers x M (Satisfies f u) := by
  intro M e b eq lo
  have ⟨p,o,yes,no,_⟩:=(placed e rfl h).2 f rfl u
  have a:=(track (k:=237*M) (t:=0) (keep (by omega) eq)).1.trans p.2.2.2.2.1
  have z:=track (k:=260*M) (t:=139*M+e) (keep (by unfold e;omega) eq)
  have w:=z.1.trans o
  constructor
  · intro ok
    have g : (run (260*M) x+6)%2^(139*M+e)=0 := by
      rw [Nat.add_comm, add_same z.2,Nat.add_comm]
      exact yes ok
    have hx:=Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo
    have t:=late_strong h hx a w g
    have b1:=large_at_length h hx w g
    refine ⟨?_,b1.2.1,b1.1⟩
    exact fun i hi l => t i hi (by unfold e M;omega)
  · intro bad
    have l:=Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 260*M≤399*M)) lo
    have a1:=(high_lifts f h u x (keep (by unfold M;omega) eq) lo).2 bad
    have b1:=small_at_length h l w (z.2.trans (no bad))
    exact ⟨a1,b1.2,b1.1⟩

end FamilyDrop
end
