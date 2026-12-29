import Ternary.GouldianPorts

/-! Both letter and star cuts have even projected tails, with exact twofold incidence. -/
namespace Ternary.Gouldian
open Lower Chart
set_option maxHeartbeats 4770000
set_option maxRecDepth 4776

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}

def group (G : List (Box (d+1))) (x : Option (Fin 3)) :=
  G.filter (fun b => port b.1 x)

def projected (G : List (Box (d+1))) (x : Option (Fin 3)) : List (Box d) :=
  (group G x).map (fun b => b.2)

def orders (G : List (Box (d+1))) (x : Option (Fin 3)) := (group G x).length

theorem projection_size (G : List (Box (d+1))) (x : Option (Fin 3)) :
    (projected G x).length=orders G x := List.length_map _

theorem next_order (b : Box (d+1)) (G : List (Box (d+1))) (x : Option (Fin 3)) :
    orders (b::G) x=val b.1 x+orders G x := by
  by_cases h : port b.1 x=true <;> simp [orders,group,val,h,Nat.add_comm]

theorem twice_length (G : List (Box (d+1))) :
    orders G none+orders G (some 0)+orders G (some 1)+orders G (some 2)=2*G.length := by
  induction G with
  | nil => rfl
  | cons b G ih =>
    rw [next_order,next_order,next_order,next_order,List.length_cons]
    have := four b.1
    omega

theorem contribution (b : Box (d+1)) (G : List (Box (d+1))) (x : Option (Fin 3))
    (p : Point d) : tally (projected (b::G) x) p=
        val b.1 x*hit b.2 p+tally (projected G x) p := by
  by_cases h : port b.1 x=true <;> simp [projected,group,h,tally,val]

theorem letter (G : List (Box (d+1))) (v : Fin 3) (p : Point d) :
    tally (projected G (some v)) p=tally G (v,p) := by
  induction G with
  | nil => rfl
  | cons b G ih =>
    rw [contribution,physical,ih]
    have e : hit b (v,p)=b.1.hit v*hit b.2 p := by cases b;rfl
    rw [←e];rfl

theorem sum_projection (G : List (Box (d+1))) (p : Point d) :
    tally (projected G none) p+tally (projected G (some 0)) p+
      tally (projected G (some 1)) p+tally (projected G (some 2)) p=
    2*total G (fun b => hit b.2 p) := by
  induction G with
  | nil => rfl
  | cons b G ih =>
    rw [contribution,contribution,contribution,contribution,total_cons]
    have y := congrArg (· * hit b.2 p) (four b.1)
    simp only [Nat.add_mul] at y
    change _=2*(hit b.2 p+total G (fun b => hit b.2 p))
    omega

theorem letter_twice (h : CometCore.Twice G) (v : Fin 3) :
    CometCore.Twice (projected G (some v)) := by
  intro p
  rw [letter]
  exact h _

theorem row_even (h : CometCore.Twice G) (x : Option (Fin 3)) (p : Point d) :
    tally (projected G x) p%2=0 := by
  cases x with
  | some v => have := letter_twice h v p; omega
  | none =>
    have := sum_projection G p
    have := letter_twice h 0 p
    have := letter_twice h 1 p
    have := letter_twice h 2 p
    omega

end Ternary.Gouldian
