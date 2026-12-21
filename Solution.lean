module

public import Full

/-! Searching for slow Collatz starts. See the definitions and proofs in the accompanying paper. -/
@[expose] public section
namespace FamilyDrop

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
  intro M m
  let e:=400*M+1
  have g:= height_gap d c h
  refine ⟨spacing d c e,g.1,?_⟩
  intro f l
  have t:=g.2 f l
  refine ⟨base f e,t.1,?_,?_,?_⟩
  · intro u x
    have a:=(t.2 u)
    have b := copy f (by rw [l]; exact h) u x
    dsimp only at b
    rw [l] at b
    have lo : 2^(399*M) ≤ x := Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (by unfold M;omega)) a.1.1
    exact ⟨a.1,a.2.1,a.2.2.1,b rfl lo⟩
  · have b := count_from_total f (by rw [l]; exact h)
    dsimp only at b
    rw [l] at b
    have u : unitHeight M=3^(445*M-1)*2^(445*M-2) := by
      unfold unitHeight allowance
      rw [Nat.mul_left_comm, ← Nat.pow_add, show 8*M+(437*M-2)=445*M-2 by unfold M;omega]
    rw [←u]
    exact b
  · have b:=growth_gap f (by rw [l]; exact h)
    dsimp only at b
    rw [l] at b
    exact b

/-- The test for arbitrarily late drops is unchanged if all consecutive
starts in the entire aligned block must first arrive at y together. -/
theorem return_test (k b y : Nat) (hy : y%3≠0) :
    BlockLate k b y ↔ Clear k b := by
  exact aligned_late hy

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
  intro K
  let e:=400*((d+1)*c)+1
  have g:=height_gap d c h
  refine ⟨spacing d c e,g.1,?_⟩
  intro f l
  refine ⟨base f e,(g.2 f l).1,distinct_classes c (base f e) h,?_⟩
  intro u y hy
  have b:=class_iff f (by rw [l];exact h) u
  dsimp only at b
  rw [l] at b
  exact (aligned_late hy).trans b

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
  intro M m
  have ⟨hd,_,W,J,l,p,s,g⟩:= one_block d c y L h hy
  refine ⟨spacing d c (400*M+1),W,J,hd,l,p,s,?_⟩
  exact fun f r => ⟨base f (400*M+1),g f r⟩

/-- For a full dyadic block, even with any odd stride, the corresponding
change in total is independent of the shift and has a closed form. -/
theorem whole_window (m a d : Nat) (hd : d%2=1) :
    7*((sumWindow m (a+2^m) d : Int)-sumWindow m a d)+3*((-3:Int)^m)=10*(4:Int)^m := by
  rw [window_difference m a d hd,Int.natCast_add]
  have h:=closed_form m
  omega

end FamilyDrop
end
