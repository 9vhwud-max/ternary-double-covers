import Ternary.OspreyPanel

/-! Two mixed four-cycles at triple mass eight. The skew one leaves a bare diagonal. -/
namespace Ternary.Osprey
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail hiding ledger room
open Finch
open Merlin
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

open Wren (room)

def bent : Ten := ⟨0,2,3,0,3,4,0,0,0,0⟩
def skew : Ten := ⟨0,2,3,0,4,3,0,0,0,0⟩
def result (p q : Ten) := identical p skew && decide (q.a+q.b+q.c=0)

def fuel (p : Ten) := 5*direct p+ledger p+96-360

theorem loss_at_eight (H : Hub L s o) (fr : Zinc.Five s i j k l) (t : C L 3=8) :
    Spruce.mass (losses (pairs5 L i j k l s) (triples5 L i j k l s)) ≤
      fuel (pairs5 L i j k l s) := by
  have u := losses_eq (pairs5 L i j k l s) (triples5 L i j k l s)
  rw [mass_triples L fr,t] at u
  have := current H fr
  unfold fuel; omega

def walk (p : Ten) :=
  visit (cost 1 p.e p.g p.i) 8 (fuel p) fun h n r =>
  visit (cost 0 p.b p.c p.h) n r fun d n r =>
  visit (cost 0 p.e p.f p.h) n r fun g n r =>
  visit (cost 1 p.c p.d p.j) n r fun f n r =>
  visit (cost 0 p.a p.b p.e) n r fun a n r =>
  visit (cost 0 p.a p.c p.f) n r fun b n r =>
  visit (cost 1 p.a p.d p.g) n r fun c n r =>
  visit (cost 1 p.b p.d p.i) n r fun e n r =>
  visit (cost 1 p.h p.i p.j) n r fun j n r =>
  let q : Ten := ⟨a,b,c,d,e,f,g,h,n,j⟩
  decide (r < cost 1 p.f p.g p.j n) || !rows p q || result p q

theorem walk_use (p q : Ten) (ok : walk p=true) (n : Spruce.mass q=8)
    (left : Spruce.mass (losses p q)≤fuel p) (r : rows p q=true) :
    result p q=true := by
  have a0 : q.h+(q.d+(q.g+(q.f+(q.a+(q.b+(q.c+(q.e+(q.j+(q.i)))))))))=8 := by
    unfold Spruce.mass at n; omega
  have b0 : cost 1 p.e p.g p.i q.h+(
    cost 0 p.b p.c p.h q.d+(
    cost 0 p.e p.f p.h q.g+(
    cost 1 p.c p.d p.j q.f+(
    cost 0 p.a p.b p.e q.a+(
    cost 0 p.a p.c p.f q.b+(
    cost 1 p.a p.d p.g q.c+(
    cost 1 p.b p.d p.i q.e+(
    cost 1 p.h p.i p.j q.j+(
    cost 1 p.f p.g p.j q.i))))))))) ≤ fuel p := by
    simp only [Spruce.mass,losses] at left; omega
  unfold walk at ok
  obtain ⟨a1,b1,u1⟩ := next_step ok a0 b0
  obtain ⟨a2,b2,u2⟩ := next_step u1 a1 b1
  obtain ⟨a3,b3,u3⟩ := next_step u2 a2 b2
  obtain ⟨a4,b4,u4⟩ := next_step u3 a3 b3
  obtain ⟨a5,b5,u5⟩ := next_step u4 a4 b4
  obtain ⟨a6,b6,u6⟩ := next_step u5 a5 b5
  obtain ⟨a7,b7,u7⟩ := next_step u6 a6 b6
  obtain ⟨a8,b8,u8⟩ := next_step u7 a7 b7
  obtain ⟨a9,b9,u9⟩ := next_step u8 a8 b8
  simp only [← a9] at u9
  have m := decide_eq_false (Nat.not_lt_of_le b9)
  simpa only [m,r,Bool.not_true,Bool.false_or] using u9

set_option maxHeartbeats 30000000 in
theorem bent_ok : walk bent=true := by decide +kernel

set_option maxHeartbeats 30000000 in
theorem skew_ok : walk skew=true := by decide +kernel

theorem readout (H : Hub L s o) (fr : Zinc.Five s i j k l)
    (t : C L 3=8) (p : Ten) (e : pairs5 L i j k l s=p) (ok : walk p=true) :
    result p (triples5 L i j k l s)=true := by
  subst p
  exact walk_use _ _ ok ((mass_triples L fr).trans t) (loss_at_eight H fr t) (row_test H fr)

end Ternary.Osprey
