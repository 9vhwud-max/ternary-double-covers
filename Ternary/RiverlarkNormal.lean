import Ternary.IcewingBudget

/-! An integral normal form with one coefficient pair per position. -/
namespace Ternary.Riverlark
open Cycle Lift
set_option maxHeartbeats 6850000
set_option maxRecDepth 6856

open Rustywing Amberwing Sandwing Windhover Moonlark Icewing
variable {d k : Nat} {x y : Pt} {g : Table}


abbrev Weights := List (Nat × Nat)

def normed : Weights → Prop
  | [] => True
  | (u,v)::ws => (u=0 ∨ v=0) ∧ normed ws

def plus (ws : Weights) := (ws.map Prod.fst).sum
def minus (ws : Weights) := (ws.map Prod.snd).sum

def weight (B : Hue → Nat) (ws : Weights) := tri B + plus ws + 2*minus ws

def formula (B : Hue → Nat) : Weights → Table
  | [],a,_ => B a
  | _::_,_,[] => 0
  | (u,v)::ws,a,i::x => formula B ws a x + if i=a then u else v

theorem weight_cons (B : Hue → Nat) (u v : Nat) (ws : Weights) :
    weight B ((u,v)::ws) = weight B ws + u + 2*v := by
  simp only [weight,plus,minus,List.map_cons,List.sum_cons]
  omega

theorem extension (B : Hue → Nat) (u v : Nat) (ws : Weights) :
    Extends ws.length (formula B ((u,v)::ws)) (formula B ws) u v := by
  intro x _ a i
  rfl

theorem normalized (z : Layer d k g) :
    ∃ (B : Hue → Nat) (ws : Weights), ws.length=d ∧ normed ws ∧
      weight B ws=k ∧ ∀ a x, x.length=d → g a x=formula B ws a x := by
  induction d generalizing k g with
  | zero =>
    refine ⟨fun a => g a [],[],rfl,True.intro,z.cover [] rfl,?_⟩
    intro a x h
    have e := List.eq_nil_of_length_eq_zero h
    subst x
    rfl
  | succ d ih =>
    obtain ⟨r,n,u,v,t,l,j,m⟩ := peel z
    obtain ⟨B,ws,f,q,h,e⟩ := ih t
    refine ⟨B,(u,v)::ws,by rw [List.length_cons,f],⟨j,q⟩,?_,?_⟩
    · rw [weight_cons,h,l]
    intro a x p
    cases x with
    | nil => cases p
    | cons i x =>
      have y := Nat.succ.inj p
      rw [m x y a i,e a x y]
      rfl

end Ternary.Riverlark
