module

public import Std

/-! Searching for slow Collatz starts. See the definitions and proofs in the accompanying paper. -/
@[expose] public section
namespace FamilyDrop

def C (x : Nat) := if x%2=0 then x/2 else 3*x+1

def atStep : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => atStep n (C x)

/-- Every ordinary value at dates 1 through t exceeds the start. -/
def Above (x t : Nat) : Prop :=
  ∀ j, 0<j → j≤t → x < atStep j x

def Drops (x t : Nat) : Prop :=
  ∃ j, j≤t ∧ atStep j x < x

def T (x : Nat) := if x%2=0 then x/2 else (3*x+1)/2

def odds : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => x%2 + odds n (T x)

def Width (x m : Nat) := 2^(m-1) ≤ x ∧ x < 2^m

inductive Mark where
  | absent
  | always
  | pos
  | neg
  deriving DecidableEq

def Mark.holds : Mark → Bool → Bool
  | .absent, _ => false
  | .always, _ => true
  | .pos, b => b
  | .neg, b => !b

abbrev Row (d : Nat) := Fin d → Mark
abbrev Assignment (d : Nat) := Fin d → Bool

variable {d : Nat}

def Satisfies (f : List (Row d)) (u : Assignment d) : Prop :=
  ∀ c ∈ f, ∃ i, (c i).holds (u i)=true

def pattern : {d : Nat} → (Fin d → Bool) → Nat
  | 0, _ => 0
  | d+1, u =>
    (3^13)^d * (u 0).toNat + 2^23 * pattern (d := d) (fun i => u i.succ)

def assignments : (d : Nat) → List (Assignment d)
  | 0 => [fun _ => false]
  | d+1 => (assignments d).map (fun u => Fin.cases false u) ++
           (assignments d).map (fun u => Fin.cases true u)

def total (d A D t : Nat) :=
  ((assignments d).map (fun u => atStep t (A+D*pattern u))).sum

noncomputable def solutions (f : List (Row d)) : Nat := by
  classical
  exact ((assignments d).filter (fun u => decide (Satisfies f u))).length

def EarlyAnswers (x M : Nat) (P : Prop) : Prop :=
    (P → Above x (2000*M) ∧ 2^(225*M+1)*x < atStep (900*M+1) x ∧
       atStep (900*M+1) x%2=1) ∧
    (¬P → Drops x (649*M) ∧ 2^(225*M+1)*atStep (900*M+1) x < x ∧
       atStep (900*M+1) x%2=0)

def Clear (k b : Nat) : Prop :=
  ∀ j, 0<j → j≤k → 2^j<3^(odds j b)

def First (x y j : Nat) := atStep j x=y ∧ ∀ i, i<j → y<atStep i x

def BlockLate (k b y : Nat) : Prop :=
  ∀ t L, ∃ x j, L≤x ∧ x%2^k=0 ∧
    (∀ i, i<2^k → First (x+i) y j) ∧ Above (x+b%2^k) t

def span (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => span f n+f n

def sumWindow (m a d : Nat) :=
  span (fun i => atStep m (a+d*i)) (2^m)

/-- One scale for every formula of a given shape. Only the translation
A changes. Integer division of the total recovers the number of solutions. -/
theorem translated_formulas (d c : Nat) (h : 2≤(d+1)*c) :
    let M:=(d+1)*c
    let m:=900*M+1
    ∃ D : Nat, 0<D ∧ ∀ f : List (Row d), f.length=c →
      ∃ A : Nat, 0<A ∧
      (∀ u : Assignment d,
        let x:=A+D*pattern u
        Width x m ∧ x%2=1 ∧ x%3^(40*M)=3 ∧ EarlyAnswers x M (Satisfies f u)) ∧
      total d A D m / (3^(445*M-1)*2^(445*M-2)) = solutions f ∧
      ((∃ u, Satisfies f u) → 2^(224*M)*total d A D 0 < total d A D m) ∧
      (¬(∃ u, Satisfies f u) → 2^(225*M+1)*total d A D m < total d A D 0) := by
  sorry

/-- The test for arbitrarily late drops is unchanged if all consecutive
starts in the entire aligned block must first arrive at y together. -/
theorem return_test (k b y : Nat) (hy : y%3≠0) :
    BlockLate k b y ↔ Clear k b := by
  sorry

/-- The K-bit residues are distinct. A selected position admits
arbitrary delays inside blocks of common arrivals iff its assignment
satisfies the formula. This holds for every target prime to three. -/
theorem delayed_translates (d c : Nat) (h : 2≤(d+1)*c) :
    let K:=399*((d+1)*c)
    ∃ D : Nat, 0<D ∧ ∀ f : List (Row d), f.length=c →
      ∃ A : Nat, 0<A ∧
      (∀ u v : Assignment d,
         (A+D*pattern u)%2^K=(A+D*pattern v)%2^K → u=v) ∧
      ∀ u : Assignment d, ∀ y, y%3≠0 →
        (BlockLate K (A+D*pattern u) y ↔ Satisfies f u) := by
  sorry

/-- Choose the block, common first arrival and positive spacing before
seeing any formula. The two sums are taken in its two halves. -/
theorem common_arrival (d c y L : Nat) (h : 2≤(d+1)*c) (hy : y%3≠0) :
    let M:=(d+1)*c
    let m:=900*M+1
    ∃ D W J : Nat, 0<D ∧ L≤W ∧ W%2^m=0 ∧
      (∀ i, i<2^(m+1) → First (W+i) y J) ∧
      ∀ f : List (Row d), f.length=c →
        ∃ A : Nat, (∀ u : Assignment d,
          let b:=A+D*pattern u
          Width b m ∧ EarlyAnswers (W+b) M (Satisfies f u)) ∧
        total d (A+W+2^m) D m =
          total d (A+W) D m + 2^d*6^(250*M) +
            solutions f * (6^(445*M-1)-6^(250*M)) := by
  sorry

/-- For a full dyadic block, even with any odd stride, the corresponding
change in total is independent of the shift and has a closed form. -/
theorem whole_window (m a d : Nat) (hd : d%2=1) :
    7*((sumWindow m (a+2^m) d : Int)-sumWindow m a d)+3*((-3:Int)^m)=10*(4:Int)^m := by
  sorry

end FamilyDrop
end
