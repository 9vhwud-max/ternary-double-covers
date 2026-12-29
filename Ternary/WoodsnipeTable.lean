import Ternary.OchrewingTriple

/-! A single nonnegative table on every partial assignment of the selected axes. -/
namespace Ternary.Woodsnipe
open Lower Chart
set_option maxHeartbeats 3420000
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
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
open Stilts
open Wheatears
open Cattleegret
open Crake
variable {Q : List (Box d)} {e : Nat}
open Firefinch
open Greatauk
open Crossbill
variable {o : Nat} {D P : List (Box o)} {g : Fin o → Fin d}
open Tody
variable {J : List (Fin d)}
open Turaco
variable {n : Nat} {K : List (Fin o)}
variable {k l : Fin d}
/-- A partial assignment using any subset, in any order, of J. -/
def Part (J : List (Fin d)) (X : Path (Fin d)) :=
  ∃ K, (K++X.map Prod.fst).Nodup ∧ J.Perm (K++X.map Prod.fst)

theorem empty (s : J.Nodup) : Part J [] :=
  ⟨J,by simpa using s,by simp⟩

theorem valid (x : Part J X) : Valid X := by
  obtain ⟨_,s,_⟩ := x
  exact (List.nodup_append.mp s).2.1

theorem add (x : Part J X) (m : i∈J) (f : Free X i) (u : Cut) :
    Part J ((i,u)::X) := by
  obtain ⟨K,s,t⟩ := x
  have y := (List.mem_append.mp (t.mem_iff.mp m)).resolve_right f
  obtain ⟨L,_,e,_⟩ := Campion.last (List.nodup_append.mp s).1 y
  have p := List.Perm.append_right (X.map Prod.fst) e
  simp only [List.append_assoc,List.singleton_append] at p
  exact ⟨L,p.nodup s,t.trans p⟩

structure Table (A N : List (Box d)) (J : List (Fin d)) : Prop where
  simple : J.Nodup
  ok : ∀ X, Part J X → Crossbill.due A X≤Crossbill.price A N X

theorem table (r : Critical A M) (s : J.Nodup) (b : J≠[]) (q : Shields A M Q J) :
    Table A (M++Q) J := by
  refine ⟨s,?_⟩
  rintro X ⟨K,h,t⟩
  have u : Shields A M Q (K++X.map Prod.fst) := by
    intro w e
    exact q w ⟨e.1,e.2.1,by rw [Campion.perm t];exact e.2.2⟩
  have k : K++X.map Prod.fst≠[] := by
    intro v
    apply b
    exact List.eq_nil_of_length_eq_zero (by rw [t.length_eq,v];rfl)
  have w := fees r (Q:=Q) X K.reverse (by simpa using h) (by simpa using k) (by simpa using u)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) w) (Nat.two_pow_pos _)

noncomputable def cost (A N : List (Box d)) (X : Path (Fin d)) :=
  Crossbill.price A N X-2^(d-X.length)

end Ternary.Woodsnipe
