import Ternary.StonechatLimit

/-! Sum the three letter layers, charging an odd centre when the fourth price is one. -/
namespace Ternary.Stonechat
open Lower Chart
set_option maxHeartbeats 2950000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
open Koel
open Leafbird
abbrev Group := Ltr → Layer
def groupA (G : Group) : Band := fun i => sheetA (G i)
def groupB (G : Group) : Band := fun i => sheetB (G i)
def groupC (G : Group) : Band := fun i => sheetC (G i)
def groupX (G : Group) : Rays := fun i => lineX (G i)
def groupY (G : Group) : Rays := fun i => lineY (G i)
def groupZ (G : Group) : Rays := fun i => lineZ (G i)
def top (G : Group) : Votes := fun i => G i none none none

def Cost (z a b c o p f e : Nat) (A B C : Band) (X Y Z : Rays) :=
  43203+due f X+due f Y+due e Z≤
    pay X+pay Y+pay Z+bill o a A+bill o b B+bill p c C+900*z

def GroupCost (z a b c o p f e : Nat) (G : Group) :=
  Cost z a b c o p f e (groupA G) (groupB G) (groupC G)
    (groupX G) (groupY G) (groupZ G)

theorem sum_values (G : Group) (o p a b c : Nat) :
    tri (fun i => value (G i) a b c o p) =
      pay (groupX G)+pay (groupY G)+pay (groupZ G)+
        bill o a (groupA G)+bill o b (groupB G)+bill p c (groupC G) := by
  simp only [value,layerCash,add3];rfl

theorem sum_levy (G : Group) (f e : Nat) :
    tri (fun i => levy (G i) f e) =
      due f (groupX G)+due f (groupY G)+due e (groupZ G) := by
  simp only [levy,add3];rfl

theorem cost {z a b c o p f e : Nat} {G : Group} {bonus : Votes}
    (h : ∀ i, bonus i+levy (G i) f e≤value (G i) a b c o p)
    (m : 43203≤tri bonus+900*z) : GroupCost z a b c o p f e G := by
  have y := le3 h
  rw [add3,sum_values,sum_levy] at y
  unfold GroupCost Cost
  omega

structure Bundle (z a b c : Nat) (G : Group) : Prop where
  balanced : ∀ i, Balance (G i) a b c
  even : (tri (top G)+z)%2=0

variable {z a b c : Nat} {G : Group}

theorem normal (v : Bundle z a b c G) (m : 0<z) : GroupCost z a b c 3 3 2 2 G := by
  apply cost (bonus:=fun i => 14001+300*(top G i%2)) (fun i => (v.balanced i).plain)
  have := v.even
  simp only [tri] at *
  omega

theorem regular (v : Bundle z a b c G) : GroupCost z a b c 0 1 0 1 G :=
  cost (bonus:=fun _ => 14401) (fun i => (v.balanced i).regular)
    (by simp only [tri];omega)

theorem special (v : Bundle z a b c G) (g : ∀ i, 2≤top G i) :
    GroupCost z a b c 2 2 1 1 G :=
  cost (bonus:=fun _ => 14401) (fun i => (v.balanced i).special (g i))
    (by simp only [tri];omega)

end Ternary.Stonechat
