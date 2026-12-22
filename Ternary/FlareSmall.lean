import Ternary.FlareAtom
/-! A small nonzero parity sheet is invisible modulo four on
all coordinate planes. The remaining masks must pay for every plane. -/
namespace Ternary.FlareAtom
open Lower Chart DawnMix EmberPattern FlarePick
set_option maxHeartbeats 2200000
variable {α : Type} {A M : List α} {u v w : α → Side} {m : α → Nat}

def reds (P : Array3) := fun i j k => P i j k % 2
def corrected (P R : Array3) := ∀ i j k, (P i j k + P i j k%2 + 2*R i j k)%4 = 2

private theorem pair (x y z : Nat) (a : (x+y+z)%2=0) :
    2*(x%2) ≤ x%2+y%2+z%2 ∧ 2*(y%2) ≤ x%2+y%2+z%2 ∧
    2*(z%2) ≤ x%2+y%2+z%2 := by omega

theorem smallPlane (P : Array3)
    (l : ∀ j k, tri (fun i => P i j k)%2=0)
    (r : ∀ i k, tri (fun j => P i j k)%2=0)
    (s : ∀ i j, tri (fun k => P i j k)%2=0)
    (h : cube (reds P) ≤ 11) (j : I) : plane (reds P) j % 4 = 0 := by
  have p (i k : I) : 2*reds P i j k ≤ tri (fun j => reds P i j k) := by
    have f := r i k
    simp only [tri] at f
    have := pair _ _ _ f
    rcases (show j=0 ∨ j=1 ∨ j=2 by revert j;decide) with rfl|rfl|rfl <;>
      simp only [tri,reds] <;> omega
  have bound : 2*plane (reds P) j ≤ cube (reds P) := by
    have q (i : I) : 2*tri (fun k => reds P i j k) ≤ tri (fun j => tri (fun k => reds P i j k)) := by
      have := p i 0;have := p i 1;have := p i 2;simp only [tri] at *;omega
    have := q 0;have := q 1;have := q 2
    simp only [tri,cube,plane] at *;omega
  let f := fun k => tri fun i => reds P i j k
  have a (k) : f k = 0 ∨ f k = 2 := by
    have := l j k;simp only [f,reds,tri] at *;omega
  have y (i) := pair (P i j 0) (P i j 1) (P i j 2) (by simpa only [tri] using s i j)
  have b : 2*f 0 ≤ tri f ∧ 2*f 1 ≤ tri f ∧ 2*f 2 ≤ tri f := by
    have := y 0;have := y 1;have := y 2
    simp only [tri,f,reds];omega
  change 2*tri f ≤ _ at bound
  change tri f % 4 = 0
  have := a 0;have := a 1;have := a 2
  unfold tri at b bound ⊢;omega

theorem planeCost (x : wide A u) (y : wide A v) (z : wide A w)
    (t : corrected (arr A u v w m) (arr M u v w m))
    (e : cube (reds (arr A u v w m)) ≤ 11) :
    3 ≤ planeBill M u v w m := by
  let P := arr A u v w m
  let R := arr M u v w m
  have g (j : I) : 1 ≤ shadow M u v w m j := by
    have q (k : I) : (tri (fun i => P i j k) + tri (fun i => reds P i j k) +
        2*tri (fun i => R i j k))%4 = 2 := by
      have := t 0 j k;have := t 1 j k;have := t 2 j k
      simp only [P,R,reds,tri];omega
    obtain ⟨a,b,c⟩ := evenLines (m:=m) x y z
    have f : plane P j % 4 = 0 := evenPlane A u v w m x z j
    have i := smallPlane P a b c e j
    have v1 (k) : tri (fun i => R i j k) % 2 = lineVal M u v w m j k % 2 :=
      lineMod M u v w m j k
    have := q 0;have := q 1;have := q 2
    have := v1 0;have := v1 1;have := v1 2
    have := shadowMod M u v w m j
    simp only [plane,FlarePick.row,tri] at *;omega
  rw [←(sums M u v w m).2]
  have := g 0;have := g 1;have := g 2
  unfold tri;omega

theorem smallCost (x : wide A u) (y : wide A v) (z : wide A w)
    (t : corrected (arr A u v w m) (arr M u v w m))
    (e : cube (reds (arr A u v w m)) ≤ 11) :
    3 ≤ left M u v w m ∧ 9 ≤ tax M u v w m := by
  have next (i j k : I) (D : List α) :
      arr D v w u m i j k = arr D u v w m k i j := by
    unfold arr;apply congrArg (total D);funext d;ac_rfl
  have prev (i j k : I) (D : List α) :
      arr D w u v m i j k = arr D u v w m j k i := by
    unfold arr;apply congrArg (total D);funext d;ac_rfl
  have a := planeCost x y z t e
  have b : 3 ≤ planeBill M v w u m := by
    apply planeCost y z x
    · intro i j k;rw [next,next];exact t k i j
    simp only [cube,reds,tri,next] at e ⊢;omega
  have c : 3 ≤ planeBill M w u v m := by
    apply planeCost z x y
    · intro i j k;rw [prev,prev];exact t j k i
    simp only [cube,reds,tri,prev] at e ⊢;omega
  have := (budget M u v w m).2
  have q := (toll M u v w m).1
  unfold planeSum at q;omega

end Ternary.FlareAtom
