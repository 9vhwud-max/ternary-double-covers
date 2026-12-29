import Ternary.FlyeaterMerge

/-! A projected contradiction using the same price against all allowed pairs. -/
namespace Ternary.Flyeater
open Lower Chart
set_option maxHeartbeats 3550000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird
variable {R : Nat → Nat → Prop} {Z : List (Window d)}
theorem fail (a : R 0 0) (p : Lit A) (s : J.Nodup)
    (b c : Nat) (u : ∀ i, ¬Ready A D W R J i) :
    ∃ (Q : List (Box d)) (Z : List (Window d)) (q w : Nat),
      R q w ∧ b*Q.length+c*Z.length ≤ (d-J.length)*(b*q+c*w) ∧
      Blocked A (D++Q) J (W++Z) := by
  obtain ⟨K,f,t⟩ := Pintail.remainder s
  obtain ⟨Q,Y,q,w,h,l,v⟩ := merge a b c K (fun i _ => u i)
  rw [f] at l
  refine ⟨Q,Y,q,w,h,l,?_⟩
  intro x z y g
  rw [Stilts.append] at y
  by_cases m : x∈W
  · exact List.mem_append.mpr (.inl m)
  obtain ⟨i,r⟩ := p.serves x z
  have n := t i (fun a => g i a r)
  exact List.mem_append.mpr (.inr (v i n x ⟨r,by omega,g⟩ m (by omega)))

/-- One price is chosen at each length, before the additional lists. -/
def Fits (d m q₀ w₀ j : Nat) (R : Nat → Nat → Prop) :=
  ∃ b e c, Low j b c ∧ ExactFloor j (b+e) ∧
    ∀ q w, R q w →
      2^(d-j)*(m+2*q₀)+c*w₀+(d-j)*(2^(d-j)*2*q+c*w)<b*4^(d-j)+e*3^(d-j)

theorem project (f : Low r b c) (l : ExactFloor r (b+e)) (v : J.length≤r)
    (y : r≤d) (p : Double A) (t : Blocked A D J W) :
    Charge b e c (d-r) A.length D.length W.length := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le y
  rw [Nat.add_sub_cancel_left]
  exact double_walk f l v p t

theorem choose (a : R 0 0) (p : Double A) (s : J.Nodup)
    (f : Fits d A.length D.length W.length J.length R) :
    ∃ i, Ready A D W R J i := by
  apply Classical.byContradiction
  intro h
  have y : J.length≤d := by
    have l := s.length_le_of_subset (l₂:=List.finRange d) (fun _ _ => List.mem_finRange _)
    simpa using l
  obtain ⟨b,e,c,v,l,g⟩ := f
  obtain ⟨Q,Z,q,w,z,m,t⟩ := fail (D:=D) (W:=W) a (of_double p) s
    (2^(d-J.length)*2) c (fun i n => h ⟨i,n⟩)
  have r := project v l (Nat.le_refl _) y p t
  have := g q w z
  simp only [Charge,List.length_append,Nat.mul_add,←Nat.mul_assoc] at r this m
  omega

end Ternary.Flyeater
