import Ternary.SkatebirdSignal

/-! Two crossings per child on every pressure line. -/
namespace Ternary.Skatebird
open Lower Chart
set_option maxHeartbeats 4170000
set_option maxRecDepth 4176

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}

noncomputable def toll (G : Switch d) (i : Fin d) (x : Window d) (b c : Box d) :=
  if axis x i=none then 0 else sum3 (fun v => cross (colour G i x v) x b c)

theorem three (L : List (Box d)) (F : Fin 3 → Box d → Box d → Nat) :
    duos L (fun b c => sum3 fun v => F v b c)=sum3 fun v => duos L (F v) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [duos,sum3,total_plus] at ih ⊢
    omega

variable {U : List (Box (d+1))}

theorem two (h : Double U) (G : Switch (d+1)) {j : Fin (d+1)}
    (m : Pressure U j (extendAt x j none)) (k : Fin 3) :
    2 ≤ duos U (toll G j (extendAt x j (some k))) := by
  have e := fun v w => pass h G m (v:=v) (k:=k) w
  let f (v : Fin 3) := cross (colour G j (extendAt x j (some k)) v) (extendAt x j (some k))
  have a : toll G j (extendAt x j (some k)) = (fun b c => sum3 (fun v => f v b c)) := by
    funext b c
    simp [toll,at_new,f]
  rw [a,three,sum3]
  change ∀ v, v≠k → duos U (f v)%2=1 at e
  have := e 0
  have := e 1
  have := e 2
  omega

noncomputable def need (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if Pressure L i x then 6 else 0

theorem line (h : Double U) (G : Switch (d+1))
    (j : Fin (d+1)) (x : Window d) :
    Greylag.four (fun u => need U j (extendAt x j u)) ≤
      Greylag.four (fun u => duos U (toll G j (extendAt x j u))) := by
  have e (k : Fin 3) : need U j (extendAt x j (some k))=0 := by
    have n : ¬Pressure U j (extendAt x j (some k)) := fun p => by
      have := p.1
      rw [at_new] at this
      contradiction
    simp [need,n]
  simp only [Greylag.four,e]
  by_cases m : Pressure U j (extendAt x j none)
  · have := two h G m 0
    have := two h G m 1
    have := two h G m 2
    rw [need,ite_eq_left m]
    omega
  rw [need,ite_eq_right m]
  omega

end Ternary.Skatebird
