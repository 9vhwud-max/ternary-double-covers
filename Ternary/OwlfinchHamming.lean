import Ternary.OwlfinchParity

/-! Total Hamming distance pays all the odd split axes times K-1. -/
namespace Ternary.Owlfinch
open Lower Chart
set_option maxHeartbeats 4310000
set_option maxRecDepth 4316

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
open Waterthrush
variable {I : List (Fin d)}
open Silverwing
variable {C : List (Box d)}
def changeAt (I : List (Fin d)) (b c a : Box d) (i : Fin d) :=
  if i∈I then 0 else differs i b c a

def distance (I : List (Fin d)) (b c a : Box d) :=
  sumI (changeAt I b c a)

theorem trimmed (u : Waterthrush.bit b A x=0) (I : List (Fin d)) (i : Fin d) :
    (marks b A x-1)*fresh I b A x i ≤
      duos A (fun c a => changeAt I b c a i*together x b c a) := by
  by_cases z : i∈I
  · rw [fresh,ite_eq_left z,Nat.mul_zero]
    exact Nat.zero_le _
  simpa only [fresh,changeAt,z,ite_false] using Owlfinch.cut u i

theorem hamming (u : Waterthrush.bit b A x=0) (I : List (Fin d)) :
    (marks b A x-1)*Silverwing.score I b A x ≤
      duos A (fun c a => distance I b c a*together x b c a) := by
  have t := sumI_mono (trimmed u I)
  rw [sumI_mul,axis_pairs] at t
  simp only [Crestedlark.multiply] at t
  exact t

theorem pair_count (b : Box d) (x : Window d) (A : List (Box d)) :
    2*duos A (together x b)=(marks b A x-1)*marks b A x := by
  have f (c : Box d) : together x b c c=lit x b c := by
    rcases (show lit x b c=0 ∨ lit x b c=1 by unfold lit;omega) with t|t <;> simp [together,t]
  have s (c a : Box d) : together x b c a+together x b a c=2*together x b c a := by
    rw [show together x b a c=together x b c a by unfold together;ac_rfl];omega
  have g (c : Box d) : total A (together x b c)=lit x b c*marks b A x := by
    change total A (fun a => lit x b c*lit x b a) = _
    rw [total_scale];rfl
  have e := Tuftedduck.aggregate A (together x b)
  simp only [g,f,s,Mangotree.scale,Nat.mul_comm _ (marks b A x),total_scale] at e
  change marks b A x*marks b A x=marks b A x+2*duos A (together x b) at e
  rw [Nat.sub_mul,Nat.one_mul]
  omega

end Ternary.Owlfinch
