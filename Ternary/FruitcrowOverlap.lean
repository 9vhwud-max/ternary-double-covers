import Ternary.FruitcrowSurface

/-! Two differently oriented saturated planes meet at a point. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

theorem twice_total {α : Type} {S : List α} {a b : α}
    (f : α → Nat) (m : a∈S) (n : b∈S) (h : a≠b) :
    f a+f b≤total S f := by
  induction S with
  | nil => cases m
  | cons c S ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with rfl|r
    · rcases List.mem_cons.mp n with e|t
      · exact False.elim (h e.symm)
      have := top f t;omega
    rcases List.mem_cons.mp n with rfl|t
    · have := top f r;omega
    have := ih r t;omega

theorem crossing {s t : Pattern 3} {B : List (Box 3)}
    (e : s≠t) (m : P∈V) (x : shape P=s) (n : B∈V) (y : shape B=t)
    (f : List (Box 3) → Letter → Nat)
    (u : f P 0+f P 1+f P 2=2) (v : f B 0+f B 1+f B 2=2) :
    ∃ i : Letter, 2≤total V (fun C => f C i) := by
  have z : P≠B := by rintro rfl;exact e (x.symm.trans y)
  have g (i) := twice_total (fun C => f C i) m n z
  apply Classical.byContradiction
  intro a
  have q (i : Letter) : total V (fun C => f C i)≤1 :=
    Nat.le_of_not_gt (fun k => a ⟨i,k⟩)
  have a0 := g 0;have a1 := g 1;have a2 := g 2
  have := q 0;have := q 1;have := q 2
  omega

theorem overlap7 (h : Filled V) (n : V.length≤7) :
    ∃ a b c, 2≤total V (fun C => surface C a b c) := by
  rcases two_planes h n with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
  · obtain ⟨P,m,x,a,f⟩ := plane4 r
    obtain ⟨B,l,y,b,g⟩ := plane5 s
    exact ⟨a,b,crossing (by intro e;cases e) m x l y (fun C k => surface C a b k)
      (f.rows b) (g.rows a)⟩
  · obtain ⟨P,m,x,a,f⟩ := plane4 r
    obtain ⟨B,l,y,c,g⟩ := plane6 s
    obtain ⟨b,q⟩ := crossing (by intro e;cases e) m x l y (fun C k => surface C a k c)
      (f.cols c) (g.rows a)
    exact ⟨a,b,c,q⟩
  obtain ⟨P,m,x,b,f⟩ := plane5 r
  obtain ⟨B,l,y,c,g⟩ := plane6 s
  obtain ⟨a,q⟩ := crossing (by intro e;cases e) m x l y (fun C k => surface C k b c)
    (f.cols c) (g.cols b)
  exact ⟨a,b,c,q⟩

end Ternary.Fruitcrow
