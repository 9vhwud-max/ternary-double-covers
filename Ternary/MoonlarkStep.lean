import Ternary.MoonlarkTables

/-! A first-coordinate difference independent of letter and tail. -/
namespace Ternary.Moonlark
open Cycle Lift
set_option maxHeartbeats 6830000
set_option maxRecDepth 6836

open Rustywing Amberwing Sandwing Windhover
variable {d k : Nat} {x y : Pt} {g : Hue → Pt → Nat}

def changeAt (g : Table) (a : Hue) (x : Pt) : Int :=
  (diag g a x : Int) - off g a x

theorem at_tail (v : Layer (d+1) k g) (m : x.length=d) (a b : Hue) :
    changeAt g a x = changeAt g b x := by
  have j (i : Hue) := v.cover (i::x) (by simp [m])
  have r := j 0
  have s := j 1
  have u := j 2
  simp [tri,head_value v.track m] at r s u
  unfold changeAt
  rcases hues a with rfl|rfl|rfl <;> rcases hues b with rfl|rfl|rfl <;> omega

theorem on_tail (v : Tracks (d+1) g) (m : x.length=d) (n : y.length=d)
    (a : Hue) (q : paint a x=paint a y) : changeAt g a x=changeAt g a y := by
  have j (i : Hue) : g a (i::x)=g a (i::y) := by
    apply v a _ _ (by simp [m]) (by simp [n])
    change paintSide a i :: paint a x = paintSide a i :: paint a y
    rw [q]
  unfold changeAt diag off
  rw [j a,j (other a)]

def wash (x : Pt) : Pt := x.map fun i => if i=0 then 0 else 1

theorem wash0 (x : Pt) : paint 0 x = paint 0 (wash x) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    change paintSide 0 a :: paint 0 x =
      paintSide 0 (if a=0 then 0 else 1) :: paint 0 (wash x)
    rw [ih]
    rcases hues a with rfl|rfl|rfl <;> rfl

theorem wash2 (x : Pt) :
    paint 2 (wash x) = paint 2 (List.replicate x.length 0) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons,List.replicate_succ]
    change paintSide 2 (if a=0 then 0 else 1) :: paint 2 (wash x) =
      paintSide 2 0 :: paint 2 (List.replicate x.length 0)
    rw [ih]
    rcases hues a with rfl|rfl|rfl <;> rfl

theorem uniform_step (v : Layer (d+1) k g) (m : x.length=d) (a : Hue) :
    changeAt g a x=changeAt g 0 (List.replicate d 0) := by
  have w : (wash x).length=d := by simp [wash,m]
  have n : (List.replicate d (0:Hue)).length=d := List.length_replicate
  have q := wash2 x
  rw [m] at q
  exact (at_tail v m a 0).trans ((on_tail v.track m w 0 (wash0 x)).trans
    ((at_tail v w 0 2).trans ((on_tail v.track w n 2 q).trans (at_tail v n 2 0))))

end Ternary.Moonlark
