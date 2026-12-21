module

public import Gates

@[expose] public section
/-! One row for a disjunction. A list of rows is their conjunction. -/
namespace FamilyDrop

abbrev Row (d : Nat) := Fin d → Mark
abbrev Assignment (d : Nat) := Fin d → Bool

variable {d : Nat}

def Satisfies (f : List (Row d)) (u : Assignment d) : Prop :=
  ∀ c ∈ f, ∃ i, (c i).holds (u i)=true

def readRow (c : Row d) (u : Assignment d) : List Action :=
  List.ofFn (fun i => .read (c i) (u i))

def row (c : Row d) (u : Assignment d) : List Action :=
  readRow c u ++ [.close]

def program : List (Row d) → Assignment d → List Action
  | [], _ => []
  | c::cs, u => row c u ++ program cs u

theorem row_size (c : Row d) (u : Assignment d) :
    (row c u).length=d+1 := by simp [row,readRow]

theorem size (f : List (Row d)) (u : Assignment d) :
    (program f u).length=(d+1)*f.length := by
  induction f with
  | nil => simp [program]
  | cons c cs ih => rw [program,List.length_append,row_size,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem scan (c : Row d) (u : Assignment d) :
    play (readRow c u) .satisfied = .satisfied ∧
    play (readRow c u) .failed = .failed ∧
    (play (readRow c u) .waiting = .satisfied ↔ ∃ i, (c i).holds (u i)=true) ∧
    (play (readRow c u) .waiting = .waiting ↔ ¬ ∃ i, (c i).holds (u i)=true) := by
  induction d with
  | zero => simp [readRow,play]
  | succ d ih =>
    let v := fun i : Fin d => u i.succ
    let q := fun i : Fin d => c i.succ
    have cons : readRow c u = Action.read (c 0) (u 0) :: readRow q v :=
      List.ofFn_succ
    have test : (∃ i, (c i).holds (u i)=true) ↔
        (c 0).holds (u 0) = true ∨ (∃ j, (q j).holds (v j)=true) := by
      constructor
      · rintro ⟨i,h⟩
        cases i using Fin.cases with
        | zero => exact .inl h
        | succ j => exact .inr ⟨j,h⟩
      · rintro (h|⟨j,h⟩)
        · exact ⟨0,h⟩
        · exact ⟨j.succ,h⟩
    obtain ⟨sat,fail,yes,no⟩:=ih q v
    cases h : (c 0).holds (u 0) <;>
      simp [cons,play,advance,h,sat,fail,test,yes,no]

theorem dead_row (c : Row d) (u : Assignment d) :
    play (row c u) .failed=.failed := by
  rw [row,play_append,(scan c u).2.1]; rfl

theorem decide_row (c : Row d) (u : Assignment d) :
    ( (∃ i, (c i).holds (u i)=true) → play (row c u) .waiting = .waiting ) ∧
    ( (¬∃ i, (c i).holds (u i)=true) → play (row c u) .waiting = .failed ) := by
  rw [row,play_append]
  obtain ⟨_,_,yes,no⟩:=scan c u
  constructor
  · intro ok; rw [yes.mpr ok];rfl
  · intro bad;rw [no.mpr bad];rfl

theorem evaluate (f : List (Row d)) (u : Assignment d) :
    play (program f u) .failed = .failed ∧
    (Satisfies f u → play (program f u) .waiting = .waiting) ∧
    (¬ Satisfies f u → play (program f u) .waiting = .failed) := by
  induction f with
  | nil => simp [program,Satisfies,play]
  | cons c cs ih =>
    rw [program,play_append,dead_row,play_append]
    have all : Satisfies (c::cs) u ↔ (∃ i, (c i).holds (u i)=true) ∧ Satisfies cs u := by
      simp [Satisfies]
    rw [all]
    obtain ⟨dead,yes,no⟩ := ih
    refine ⟨dead,?_,?_⟩
    · rintro ⟨ok,h⟩;rw [(decide_row c u).1 ok]; exact yes h
    · intro bad;by_cases ok : (∃ i, (c i).holds (u i)=true)
      · rw [(decide_row c u).1 ok]; exact no (fun h => bad ⟨ok,h⟩)
      · rw [(decide_row c u).2 ok];exact dead

#print axioms evaluate
end FamilyDrop
end
