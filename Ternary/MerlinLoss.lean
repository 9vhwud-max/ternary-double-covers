import Ternary.MerlinRows

/-! Keep nonnegative losses, so an over-budget partial assignment can be discarded. -/
namespace Ternary.Merlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail hiding ledger room
open Finch
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

open Wren (room)

def cost (r x y z n : Nat) := fund r x y z+12*n-5*offer3 r x y z n

def budget (p : Ten) := 5*direct p+ledger p+132-360

def losses (p q : Ten) : Ten :=
  ⟨cost 0 p.a p.b p.e q.a, cost 0 p.a p.c p.f q.b,
    cost 1 p.a p.d p.g q.c, cost 0 p.b p.c p.h q.d,
    cost 1 p.b p.d p.i q.e, cost 1 p.c p.d p.j q.f,
    cost 0 p.e p.f p.h q.g, cost 1 p.e p.g p.i q.h,
    cost 1 p.f p.g p.j q.i, cost 1 p.h p.i p.j q.j⟩

theorem cost_eq (r x y z n : Nat) (h : r≤1) :
    cost r x y z n+5*offer3 r x y z n=fund r x y z+12*n := by
  unfold cost; apply Nat.sub_add_cancel
  unfold offer3 fund
  apply reserve_cap; intro e
  unfold coin at e
  have t : Magpie.present y*r+Magpie.present z*r≤Magpie.present y+Magpie.present z := by
    rw [←Nat.add_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq (Nat.mul_one _))
  omega

theorem losses_eq (p q : Ten) :
    Spruce.mass (losses p q)+5*bonus3 p q=ledger p+12*Spruce.mass q := by
  have := cost_eq 0 p.a p.b p.e q.a (by decide)
  have := cost_eq 0 p.a p.c p.f q.b (by decide)
  have := cost_eq 1 p.a p.d p.g q.c (by decide)
  have := cost_eq 0 p.b p.c p.h q.d (by decide)
  have := cost_eq 1 p.b p.d p.i q.e (by decide)
  have := cost_eq 1 p.c p.d p.j q.f (by decide)
  have := cost_eq 0 p.e p.f p.h q.g (by decide)
  have := cost_eq 1 p.e p.g p.i q.h (by decide)
  have := cost_eq 1 p.f p.g p.j q.i (by decide)
  have := cost_eq 1 p.h p.i p.j q.j (by decide)
  simp only [losses,bonus3,ledger,Spruce.mass]
  omega

theorem loss_bound (H : Hub L s o) (fr : Zinc.Five s i j k l) (t : C L 3=11) :
    Spruce.mass (losses (pairs5 L i j k l s) (triples5 L i j k l s)) ≤
      budget (pairs5 L i j k l s) := by
  have u := losses_eq (pairs5 L i j k l s) (triples5 L i j k l s)
  rw [mass_triples L fr,t] at u
  have := current H fr
  unfold budget; omega

end Ternary.Merlin
