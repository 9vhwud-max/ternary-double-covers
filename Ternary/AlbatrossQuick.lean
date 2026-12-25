import Ternary.AlbatrossPairs

/-! Reject insufficient totals before consulting the catalog. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Sora (Hub)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
open Zinc (Keeps Five)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}
def early (p q : Ten) := decide (138≤price p+2*price q)

def cash0 (p q : Ten) := early
    ⟨0,0,0,3,p.e,p.f,p.g,p.h,p.i,p.j⟩
    ⟨p.a,p.b,p.c,p.d,q.a,q.b,q.c,q.d,q.e,q.f⟩

def cash1 (p q : Ten) := early
    ⟨0,0,0,3,p.b,p.c,p.d,p.h,p.i,p.j⟩
    ⟨p.a,p.e,p.f,p.g,q.a,q.b,q.c,q.g,q.h,q.i⟩

def cash2 (p q : Ten) := early
    ⟨0,0,0,3,p.a,p.c,p.d,p.f,p.g,p.j⟩
    ⟨p.b,p.e,p.h,p.i,q.a,q.d,q.e,q.g,q.h,q.j⟩

def cash3 (p q : Ten) := early
    ⟨0,0,0,3,p.a,p.b,p.d,p.e,p.g,p.i⟩
    ⟨p.c,p.f,p.h,p.j,q.b,q.d,q.f,q.g,q.i,q.j⟩

def quick (p q : Ten) :=
  cash0 p q && cash1 p q && cash2 p q && cash3 p q

theorem early_ok {p q : Ten} (h : allRows p q=true) : quick p q=true := by
  simp only [allRows,pay0,pay1,pay2,pay3,gate,Bool.and_eq_true] at h
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨h.1.1.1.2.1,h.1.1.2.1⟩,h.1.2.1⟩,h.2.1⟩

def fuel (p : Ten) (t : Nat) := 5*Finch.direct p+Finch.ledger p+12*t-360

theorem fuel_ok (H : Hub L s o) (fr : Five s i j k l) :
    Spruce.mass (Merlin.losses (pairs5 L i j k l s) (triples5 L i j k l s)) ≤
      fuel (pairs5 L i j k l s) (C L 3) := by
  have u := Merlin.losses_eq (pairs5 L i j k l s) (triples5 L i j k l s)
  rw [Finch.mass_triples L fr] at u
  have := Finch.current H fr
  unfold fuel; omega

end Ternary.Albatross
