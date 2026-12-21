module

public import Outcome

@[expose] public section
/-!
One instance of the ordinary Collatz map. There is no parameter in
the map, no mask on the input or output, and no time in the query.
-/
namespace FamilyDrop

def Width (x m : Nat) := 2^(m-1) ≤ x ∧ x < 2^m

/-- A start is slow if it has no strict descent in its first
    twice-as-many ordinary steps as binary digits. -/
def Slow (x : Nat) := ¬ Drops x (2*(x.log2+1))

def Output (x : Nat) := atStep (x.log2+1) x % 2 = 1

def Uniform (D A d : Nat) :=
  ∀ u : Assignment d, Drops (A+D*pattern u) (2*((A+D*pattern u).log2+1))

theorem length_eq {m x : Nat} (h : Width x m) : x.log2+1=m := by
  have p : 0<x := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h.1
  have lo:=Nat.log2_self_le (Nat.ne_of_gt p)
  have hi:=Nat.lt_log2_self (n:=x)
  have a : x.log2<m := by
    apply Nat.lt_of_not_ge
    intro b
    exact Nat.not_le.mpr h.2 (Nat.le_trans (Nat.pow_le_pow_right (by decide) b) lo)
  have b : m-1 < x.log2+1 := by
    apply Nat.lt_of_not_ge
    intro c
    exact Nat.not_le.mpr (show x<2^(x.log2+1) from hi)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) c) h.1)
  omega

theorem Test.slow {M e x : Nat} {P : Prop} (h : Test M e x P) :
    Slow x ↔ P := by
  obtain ⟨lo,hi,_,_,_,_,a,b⟩:=h
  unfold Slow
  rw [length_eq (show Width x (500*M+e) from ⟨lo,hi⟩)]
  constructor
  · intro ok
    exact Classical.byContradiction (fun n => ok (by
      obtain ⟨i,l,v⟩:=b n
      exact ⟨i,by omega,v⟩))
  · rintro ok ⟨i,l,v⟩
    cases i with
    | zero => exact Nat.lt_irrefl x v
    | succ i => exact Nat.lt_asymm v (a ok _ (by omega) (by omega))

theorem Test.both {M x : Nat} {P : Prop} (h : Test M (10*M+1) x P) :
    (Slow x ↔ P) ∧ (Output x ↔ P) := by
  refine ⟨h.slow,?_⟩
  have le := length_eq (show Width x (500*M+(10*M+1)) from ⟨h.1,h.2.1⟩)
  rw [Output,le,show 500*M+(10*M+1)=510*M+1 by omega]
  exact h.2.2.2.2.2.1

theorem distinct {d D : Nat} (hD : 0<D) (A : Nat) {u v : Assignment d}
    (he : A+D*pattern u=A+D*pattern v) : u=v :=
  pattern_injective (Nat.mul_left_cancel hD (Nat.add_left_cancel he))

theorem pattern_zero : pattern (d:=d) zeroBits=0 := by
  have aux (k : Nat) : pattern (d:=k) zeroBits=0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pattern]
      change _ * 0 + 2^23 * pattern (d:=k) zeroBits=0
      rw [ih, Nat.mul_zero,Nat.mul_zero]
  exact aux d

/-- With just a translation, both ordinary tests give the truth table
    on the original variables. The spacing is fixed before the formula. -/
theorem family (d m : Nat) (h : 2≤(d+1)*m) :
    ∃ D : Nat, 0<D ∧ ∀ f : List (Row d), f.length=m →
      ∃ A : Nat, 0<A ∧ ∀ u : Assignment d,
        let x := A+D*pattern u
        Width x (510*((d+1)*m)+1) ∧
        (Slow x ↔ Satisfies f u) ∧ (Output x ↔ Satisfies f u) := by
  let M := (d+1)*m
  obtain ⟨D,hD,w⟩:=truth_table (10*M+1) rfl h
  refine ⟨D,hD,?_⟩
  intro f hf
  obtain ⟨A,hA⟩:=w f hf
  have lo:=(hA zeroBits).1
  rw [pattern_zero,Nat.mul_zero,Nat.add_zero] at lo
  refine ⟨A,Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo,?_⟩
  intro u
  have t:=hA u
  refine ⟨?_,t.both⟩
  rw [show 510*((d+1)*m)+1=500*M+(10*M+1) by unfold M;omega]
  exact ⟨t.1,t.2.1⟩

#print axioms family
end FamilyDrop
end
