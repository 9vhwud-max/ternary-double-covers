import Ternary.PipitSplice

/-! Two independent parameters attaining the joint price and the minimal completion. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Elm CometCore DawnMix Cycle

def Front (s t : Nat) :=
  ∃ G C : List (Box (5*s+4*t)), Pure G ∧ Mixed G C ∧ G.length = 8*s+7*t+2 ∧
    G.length+C.length = 2^(5*s+4*t)+1+t ∧
    16*CometCore.bill G = (139*s+128*t+16)*2^(5*s+4*t)

theorem Front.point : Front 0 0 := by
  refine ⟨[(),()],[],fun _ _ => True.intro,fun _ => rfl,rfl,rfl,rfl⟩

theorem Front.five : Front 1 0 := by
  refine ⟨wide 5,masks 5,pure_wide 5,Cycle.certificate,len_wide 5,?_,?_⟩
  · have u := Cycle.len_masks 5 (by decide)
    rw [len_wide];omega
  · have := Dawn.billWide 5;omega

theorem Front.nine : Front 0 1 := by
  refine ⟨model,cells,?_,fill_model,rfl,rfl,?_⟩
  · intro b hb
    obtain ⟨r,s,rfl⟩ := model_mem _ hb;trivial
  · decide +kernel

theorem Front.add {s t a b : Nat} (l : Front s t) (w : Front a b) :
    Front (s+a) (t+b) := by
  obtain ⟨G,M,p,h,g,n,y⟩ := l
  obtain ⟨H,N,f,z,k,m,x⟩ := w
  cases G with
  | nil => simp at g
  | cons u A =>
    cases H with
    | nil => simp at k
    | cons v B =>
      obtain ⟨C,c,cl⟩ := splice_mixed z h (f v List.mem_cons_self) (p u List.mem_cons_self)
      have e := splice_cost (b:=u) (B:=A) f (fun i => by have := z i;omega)
      unfold Front
      rw [show 5*(s+a)+4*(t+b)=(5*s+4*t)+(5*a+4*b) by omega]
      refine ⟨_,C,pureInsert f p,c,?_,?_,?_⟩
      · rw [Dawn.insertLen];rw [List.length_cons] at g k;omega
      · rw [Dawn.insertLen,cl,Nat.pow_add]
        rw [List.length_cons] at g k n m
        have a0 := Nat.two_pow_pos (5*a+4*b)
        have s0 := Nat.two_pow_pos (5*s+4*t)
        have i : 2^(5*a+4*b)-1+1=2^(5*a+4*b) := by omega
        have j : 2^(5*s+4*t)-1+1=2^(5*s+4*t) := by omega
        have p := congrArg (fun v => v*(2^(5*s+4*t)-1)) i
        have r := congrArg (fun v => v*2^(5*a+4*b)) j
        grind
      · have i := congrArg (fun v => v*2^(5*s+4*t)) x
        have j := congrArg (fun v => v*2^(5*a+4*b)) y
        rw [Nat.pow_add] at e ⊢
        grind

end Ternary.Pipit
