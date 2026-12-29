import Ternary.RosybillRow

/-! Arbitrary symmetric edge weights telescope along deletions. -/
namespace Ternary.Rosybill
open Lower Chart
set_option maxHeartbeats 4070000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
def sum (L : List (Box d)) (F f : Matrix d) : Nat :=
  duos L (fun s t => F s t*f s t)

theorem Graph.erase_sum (g : Graph L x F) (m : Edge L F a b)
    (f : Matrix d) (r : ∀ s t, f s t=f t s) :
    sum L F f=f a b+sum L (drop F a b) f := by
  obtain ⟨A,q⟩ := front m.1 m.2.1 (g.ne m)
  obtain ⟨u,v⟩ := g.unique m q
  let R (F : Matrix d) (s t : Box d) := F s t*f s t
  have eq (s t) (l : t∈A) : R (drop F a b) s t=R F s t := by
    unfold R
    rw [clear_right (a:=a) (b:=b) (s:=t)
      (fun k => u (k.symm ▸ l)) (fun k => v (k.symm ▸ l))]
  have z (s) : total A (R (drop F a b) s)=total A (R F s) := sum_eq (eq s)
  have w : duos A (R (drop F a b))=duos A (R F) :=
    pairs_eq (fun s _ t l => eq s t l)
  have sym (K : Matrix d) (k : Graph L x K) (s t) : R K s t=R K t s := by
    unfold R
    rw [k.sym s t,r s t]
  have zero : R (drop F a b) a b=0 := by simp [R,drop,Is]
  have one : R F a b=f a b := by simp [R,m.2.2]
  change duos L (R F)=f a b+duos L (R (drop F a b))
  rw [pairs_perm q _ (sym F g),pairs_perm q _ (sym _ (g.erase a b))]
  simp only [duos,total_cons,w,z,one,zero]
  omega

theorem Graph.empty_sum (g : Graph L x F) (w : duos L F=0) (f : Matrix d) :
    sum L F f=0 := by
  rw [← w]
  apply pairs_eq
  intro a i b j
  have e : F a b=0 := by
    have := g.bit a b
    have p : F a b=1 → 1≤duos L F := fun l => g.pos ⟨i,j,l⟩
    omega
  simp [e]

end Ternary.Rosybill
