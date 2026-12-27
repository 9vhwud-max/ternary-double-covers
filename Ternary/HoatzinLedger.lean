import Ternary.GallinulePrice

namespace Ternary.Hoatzin
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule Skua

/-! Two charges on a clean direction, keeping the light and heavy entries separate. -/

section
theorem line_cap (h : Cell L J v) (hi : i∈J) (a : Ink) :
    2*halfAt L (child v i a)≤loadAt L v i := by
  let p := put v i none
  have ht : axis p i=none := axis_put_self _ _ _
  have hz := h.clean i hi p ((same J v).update hi _) ht
  have hp : child v i a=child p i a := by unfold p child; rw [put_twice]
  rw [←twice h.exactCover,h.edges_eq hi,hp,countAt,child_edges L p hz i ht]
  exact List.length_filter_le _ _

def oneBit (a : Nat) := if 2*a=2 then 1 else 0

def rimBit (e a : Nat) := if a=0 ∧ e=2 then 1 else 0

def tollBit (e a : Nat) := oneBit a * (e%2)

def darkBit (e a : Nat) := (if 4≤2*a then 1 else 0) * (e%2)

theorem plain_sum (a b c e : Nat) (eq : a+b+c=e)
    (ha : 2*a≤e) (hb : 2*b≤e) (hc : 2*c≤e) :
    2*(rimBit e a+rimBit e b+rimBit e c)+
      (tollBit e a+tollBit e b+tollBit e c) ≤ oneBit a+oneBit b+oneBit c := by
  by_cases h : e=2
  · rw [h] at eq ha hb hc ⊢
    simp only [tollBit,oneBit,rimBit,Nat.mod_self,Nat.mul_zero,and_true]
    grind
  have he (x : Nat) : tollBit e x≤oneBit x :=
    Nat.le_trans (Nat.mul_le_mul_left _ (show e%2≤1 by omega)) (by simp)
  have := he a; have := he b; have := he c
  simp only [rimBit,h,and_false,ite_false]; omega

theorem live_sum (a b c e : Nat) (eq : a+b+c=e)
    (ha : 2*a≤e) (hb : 2*b≤e) (hc : 2*c≤e) :
    2*(tollBit e a+tollBit e b+tollBit e c) ≤ 2*(3*(if e=3 then 1 else 0))+
      (darkBit e a+darkBit e b+darkBit e c) := by
  by_cases z : e%2=0
  · simp [tollBit,darkBit,z]
  have p : e%2=1 := by omega
  by_cases f : e=3
  · have a' : 2*a=2 := by omega
    have b' : 2*b=2 := by omega
    have c' : 2*c=2 := by omega
    simp [tollBit,oneBit,darkBit,a',b',c',f]
  have g (x : Nat) (hx : 0<x) :
      darkBit e x+oneBit x=1 := by
    simp only [darkBit,oneBit,p,Nat.mul_one]
    grind
  have := g a (by omega); have := g b (by omega); have := g c (by omega)
  have bit : oneBit a+oneBit b+oneBit c≤1 := by
    unfold oneBit
    grind
  simp only [tollBit,p,Nat.mul_one]
  omega

theorem read_index (h : Cell L J v) (hi : i∈J) (a : Ink) :
    live L (child v i a) i=loadAt L v i%2 :=
  ((h.move hi a).parity hi).trans (by rw [steady])

theorem plain (h : Cell L J v) (hi : i∈J) :
    lineSum i (fun w => 2*rim L w i+lit L w*live L w i) v≤lineSum i (lit L) v := by
  have e := plain_sum (halfAt L (child v i 0)) (halfAt L (child v i 1))
    (halfAt L (child v i 2)) (loadAt L v i) rfl
    (line_cap h hi 0) (line_cap h hi 1) (line_cap h hi 2)
  rw [line_add,line_scale]
  simp only [lineSum,sum3,rim,lit,steady,twice h.exactCover,read_index h hi]
  exact e

theorem active (h : Cell L J v) (hi : i∈J) :
    lineSum i (fun w => 2*(lit L w*live L w i)) v ≤
    lineSum i (fun w => 2*arm L w i+storm L w*live L w i) v := by
  have e := live_sum (halfAt L (child v i 0)) (halfAt L (child v i 1))
    (halfAt L (child v i 2)) (loadAt L v i) rfl
    (line_cap h hi 0) (line_cap h hi 1) (line_cap h hi 2)
  rw [line_scale,line_add,line_scale]
  have u : lineSum i (fun w => arm L w i) v=3*(if loadAt L v i=3 then 1 else 0) := by
    simp only [lineSum,sum3,Flamingo.arm,steady]
    omega
  rw [u]
  simp only [lineSum,sum3,storm,lit,twice h.exactCover,read_index h hi]
  exact e
end

/-! First moments on a clean grid and the two line budgets. -/

section
open Dotterel

def degreeAt (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  total J (live L v)

def lightDegree (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  lit L v*degreeAt L J v

def heavyDegree (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  storm L v*degreeAt L J v

def heavySecond (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  storm L v*degreeAt L J v^2

def under (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  if countAt L v=2 then J.length-useAt L J v else 0

theorem use_eq (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    useAt L J v=2*degreeAt L J v := rfl

theorem degree_sum (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    degreeAt L J v+total J (off L v)=J.length := by
  have e (i : Fin d) : live L v i+off L v i=1 := by
    unfold off; have := live_bit L v i; omega
  rw [degreeAt,←total_plus,funext e,total_const,Nat.one_mul]

theorem heavy_first (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    account L J v+heavyDegree L J v=J.length*storm L v := by
  unfold account held heavyDegree
  rw [total_scale]
  rw [←Nat.mul_add,Nat.add_comm,degree_sum,Nat.mul_comm]

theorem heavy_second (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    offSquare L J v+2*J.length*heavyDegree L J v=
      J.length^2*storm L v+heavySecond L J v := by
  have h := degree_sum L J v
  unfold offSquare heavyDegree heavySecond
  rw [←h]
  grind

theorem light_first (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    2*lightDegree L J v+under L J v=J.length*lit L v+over L J v := by
  by_cases e : countAt L v=2
  · simp [over,under,lightDegree,lit,e,use_eq]; omega
  simp [over,under,lightDegree,lit,e]

theorem weak_eq (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    weak L J v=2*under L J v := by
  unfold weak gap under
  split <;> omega

theorem both (h : Double L) (J : List (Fin d)) (v : Window d) :
    useAt L J v=2*lightDegree L J v+2*heavyDegree L J v := by
  have p : countAt L v%2=0 := even_units h v
  by_cases e : countAt L v=0
  · have q := ceiling_count h J v
    simp only [e,Nat.mul_zero,Nat.le_zero] at q
    simp [e,q,lit,storm,lightDegree,heavyDegree]
  by_cases t : countAt L v=2
  · simp [use_eq,lightDegree,heavyDegree,lit,storm,t]
  simp [use_eq,lightDegree,heavyDegree,lit,storm,t,show 4≤countAt L v by omega]

theorem mass_points (L : List (Box d)) (v : Window d) :
    2*lit L v+4*storm L v≤countAt L v := by
  unfold lit storm
  split <;> split <;> omega

variable (P : Field L J)

theorem rim_budget :
    2*P.sum (rims L J)+P.sum (lightDegree L J) ≤ J.length*P.sum (lit L) := by
  have z (i : Fin d) (hi : i∈J) :
      P.sum (fun w => 2*rim L w i+lit L w*live L w i)≤P.sum (lit L) :=
    P.transfer hi (fun _ h => plain h hi)
  have t := total_le _ _ _ z
  rw [←P.swap,total_const,Nat.mul_comm (P.sum _)] at t
  simp only [total_plus,total_scale,P.add,P.mul] at t
  exact t

theorem arm_budget :
    2*P.sum (lightDegree L J) ≤ 2*P.sum (rays L J)+P.sum (heavyDegree L J) := by
  have z (i : Fin d) (hi : i∈J) :
      P.sum (fun w => 2*(lit L w*live L w i)) ≤
      P.sum (fun w => 2*arm L w i+storm L w*live L w i) :=
    P.transfer hi (fun _ h => active h hi)
  have t := total_le _ _ _ z
  rw [←P.swap,←P.swap] at t
  simp only [total_plus,total_scale,P.add,P.mul] at t
  exact t
end

end Ternary.Hoatzin
