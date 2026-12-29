import Ternary.GouldianClosure

/-! Every partial double of order at most four admits a strict physical mask saving. -/
namespace Ternary.Parrotfinch
open Lower Chart
set_option maxHeartbeats 4780000
set_option maxRecDepth 4786

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active

theorem twice_move (h : CometCore.Twice A) (q : A.Perm B) : CometCore.Twice B := by
  intro p
  have t : tally A p=tally B p := total_perm q (fun a => hit a p)
  rw [←t];exact h _

theorem single (h : CometCore.Twice (a::B)) :
    Pay (a::B) (1+CometInd.edges B) := by
  have v : Longclaw.Partition [a] [a] := by
    intro p
    have := CometCore.hitBit a p
    change (hit a p+0=0 ∧ hit a p+0=0) ∨ (0<hit a p+0 ∧ hit a p+0=1)
    omega
  obtain ⟨N,u,w⟩ := Longclaw.parts (A:=[a]) (B:=B) v h
  exact ⟨N,Nat.le_of_eq u,w⟩

theorem small (h : CometCore.Twice A) (v : A.length≤3) :
    Pay A (A.length-1) := by
  cases A with
  | nil => exact ⟨[],by simp,fun _ => rfl⟩
  | cons a B =>
    obtain ⟨Q,e,f⟩ := single h
    have r := (EmberLift.tight B).1
    rw [List.length_cons] at v ⊢
    have t : B.length=1 ∨ B.length=2 := by
      by_cases m : B.length=0
      · have w := List.eq_nil_of_length_eq_zero m
        subst B
        obtain ⟨p,n⟩ := pin a
        have g : hit a p+0=0 ∨ hit a p+0=2 := h p
        omega
      omega
    refine ⟨Q,?_,f⟩
    rcases t with l|l <;> rw [l] at r ⊢ <;> omega

theorem two (h : CometCore.Twice (a::b::B)) :
    Pay (a::b::B) (1+Redbird.cost a b+CometInd.edges B) := by
  obtain ⟨N,v,f⟩ := Longclaw.two a b
  obtain ⟨Q,w,j⟩ := Longclaw.parts (A:=[a,b]) (B:=B) v h
  rw [f] at w
  exact ⟨Q,Nat.le_of_eq w,j⟩

theorem at_four (h : CometCore.Twice A) (e : A.length=4) : Pay A 3 := by
  apply Classical.byContradiction
  intro r
  have w (a b : Box d) (B : List (Box d)) (t : A.Perm (a::b::B)) :
      2≤Saltator.depth a b := by
    obtain ⟨N,q,f⟩ := two (twice_move h t)
    have lim : 3<N.length := Nat.lt_of_not_ge (fun m => r (pay_perm t.symm ⟨N,m,f⟩))
    have y : B.length=2 := by rw [t.length_eq,List.length_cons,List.length_cons] at e;omega
    have z := (EmberLift.tight B).1
    rw [y] at z
    unfold Redbird.cost at q
    split at q <;> omega
  cases A with
  | nil => contradiction
  | cons a B =>
    have u (b : Box d) (m : b∈B) : 4*Scaup.headcount a b≤2^d :=
      Beecreeper.quarter (w a b _ ((List.perm_cons_erase m).cons a))
    have g := total_le B _ _ u
    rw [total_scale,total_const] at g
    have i := Swamphen.partition h (List.Perm.refl _)
    have p : B.length=3 := by rw [List.length_cons] at e;omega
    rw [p] at g
    have : 0<2^d := Nat.pow_pos (by decide)
    omega

theorem up_to_four (h : CometCore.Twice A) (e : A.length≤4) : Pay A (A.length-1) := by
  by_cases r : A.length=4
  · rw [r];exact at_four h r
  exact small h (by omega)

end Ternary.Parrotfinch
