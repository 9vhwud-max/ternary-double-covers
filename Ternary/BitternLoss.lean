import Ternary.BitternCash

/-! A joint budget on the ten triples using the price on the suspended cover. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Hazel (rise atop doublet_sum atop_one atop_pair twins rise_X rise_Xij rise_hits rise_zero rise_next)
open Spruce (Ten)
open Ibis hiding degree
open Wagtail hiding ledger room
open Magpie
open Finch hiding direct bonus3 ledger
variable {L : List (Box 5)} {A : List (Box 6)} {s i j k l : Fin 5}
open Merlin (cost cost_eq)

def solvent (p : Ten) (t : Nat) := decide (400≤5*direct p+ledger p+12*t)
def fuel (p : Ten) (t : Nat) := 5*direct p+ledger p+12*t-400

def losses (p q : Ten) : Ten :=
  ⟨cost 0 p.a p.b p.e q.a, cost 0 p.a p.c p.f q.b,
    cost 0 p.a p.d p.g q.c, cost 0 p.b p.c p.h q.d,
    cost 0 p.b p.d p.i q.e, cost 0 p.c p.d p.j q.f,
    cost 0 p.e p.f p.h q.g, cost 0 p.e p.g p.i q.h,
    cost 0 p.f p.g p.j q.i, cost 0 p.h p.i p.j q.j⟩

theorem losses_eq (p q : Ten) :
    Spruce.mass (losses p q)+5*bonus3 p q=ledger p+12*Spruce.mass q := by
  have := cost_eq 0 p.a p.b p.e q.a (by decide)
  have := cost_eq 0 p.a p.c p.f q.b (by decide)
  have := cost_eq 0 p.a p.d p.g q.c (by decide)
  have := cost_eq 0 p.b p.c p.h q.d (by decide)
  have := cost_eq 0 p.b p.d p.i q.e (by decide)
  have := cost_eq 0 p.c p.d p.j q.f (by decide)
  have := cost_eq 0 p.e p.f p.h q.g (by decide)
  have := cost_eq 0 p.e p.g p.i q.h (by decide)
  have := cost_eq 0 p.f p.g p.j q.i (by decide)
  have := cost_eq 0 p.h p.i p.j q.j (by decide)
  simp only [losses,bonus3,ledger,Spruce.mass]
  omega

theorem fuel_ok (H : Raised L A) (fr : Zinc.Five s i j k l) :
    solvent (pairs5 L i j k l s) (C L 3)=true ∧
    Spruce.mass (losses (pairs5 L i j k l s) (triples5 L i j k l s)) ≤
      fuel (pairs5 L i j k l s) (C L 3) := by
  have u := losses_eq (pairs5 L i j k l s) (triples5 L i j k l s)
  rw [mass_triples L fr] at u
  have := account H fr
  simp only [solvent,decide_eq_true_eq,fuel]
  omega

end Ternary.Bittern
