import Ternary.FairywrenTree

/-! Count cuts between marked cells inside one physical box. -/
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
theorem paired (A : List (Box d)) (f g : Box d → Nat) (u : ∀ c, f c*g c=0) :
    duos A (fun c a => f c*g a+f a*g c)=total A f*total A g := by
  induction A with
  | nil => simp [duos,total]
  | cons c A ih =>
    rw [duos,total_cons,total_cons,total_plus,total_scale,ih]
    have t : total A (fun a => f a*g c)=g c*total A f := by
      simp only [Nat.mul_comm _ (g c),total_scale]
    rw [t]
    have := u c
    grind

def differs (i : Fin d) (b c a : Box d) :=
  if splits i b c=splits i b a then 0 else 1

def together (x : Window d) (b c a : Box d) :=
  lit x b c*lit x b a

theorem flag (i : Fin d) (b c : Box d) :
    splits i b c=0 ∨ splits i b c=1 := by
  unfold splits Stoneturner.drop
  have t : isPair (axis b i)≤1 := by cases axis b i <;> simp [isPair]
  omega

def outside (b : Box d) (x : Window d) (i : Fin d) (c : Box d) :=
  (1-splits i b c)*lit x b c

theorem complete (b : Box d) (x : Window d) (i : Fin d) (A : List (Box d)) :
    sideSum A b x i+total A (outside b x i)=marks b A x := by
  unfold sideSum marks
  rw [←total_plus]
  apply Sittella.sum_eq
  intro c _
  rcases flag i b c with t|t <;> simp [outside,t]

end Ternary.Owlfinch
