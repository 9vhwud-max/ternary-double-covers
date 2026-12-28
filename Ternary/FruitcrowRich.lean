import Ternary.FruitcrowSeven

/-! A uniquely affordable plane must attain its projected price. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

def Rich (V : List (List (Box 3))) (z : Pattern 3) :=
  ∃ P∈V, Panel P ∧ shape P=z ∧ sumAt z (firstBit P)=6

theorem find_row {z : Pattern 3} (h : 0<freq V z) :
    ∃ P∈V, shape P=z := by
  induction V with
  | nil => simp [freq,total] at h
  | cons C V ih =>
    by_cases e : flag z (shape C)=1
    · have q (a b : Pattern 3) (y : flag a b=1) : b=a := by
        obtain ⟨i,j,k,⟨⟩⟩ := a
        obtain ⟨r,s,t,⟨⟩⟩ := b
        simp [flag] at y
        rcases y with ⟨rfl,rfl,rfl⟩
        rfl
      exact ⟨C,List.mem_cons_self,q _ _ e⟩
    have y : flag z (shape C)=0 := by
      unfold flag at e ⊢;exact ite_eq_right (fun r => e (ite_eq_left r))
    have r : freq (C::V) z=flag z (shape C)+freq V z := rfl
    rw [r,y] at h
    obtain ⟨b,m,q⟩ := ih (by omega)
    exact ⟨b,List.mem_cons_of_mem _ m,q⟩

theorem exact_row {z : Pattern 3} (h : Filled V) (b : cap z z=6)
    (q : 0<freq V z) (e : total V (fun C => cap (shape C) z)≤sizeAt z) :
    Rich V z := by
  obtain ⟨P,m,p⟩ := find_row q
  have v := sum_mono z (f:=fun _ => 1) h.2
  rw [sum_unit,Nat.mul_one,sum_groups] at v
  have u := close_total V (fun C => sumAt z (firstBit C)) (fun C => cap (shape C) z)
    (fun C a => bound (fitting (h.1 C a)) z) (Nat.le_trans e v) P m
  have a := bound (fitting (h.1 P m)) z
  rw [p,b] at u a
  exact ⟨P,m,h.1 P m,p,by omega⟩

end Ternary.Fruitcrow
