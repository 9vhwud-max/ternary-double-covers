import Ternary.TuracoCredit

/-! A joint shield inequality for an arbitrary nonempty subset of axes. -/
namespace Ternary.Turaco
open Lower Chart
set_option maxHeartbeats 3380000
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
theorem fees (r : Critical A M) (X : Path (Fin d)) (J : List (Fin d))
    (s : (J.reverse++X.map Prod.fst).Nodup)
    (b : J.reverse++X.map Prod.fst≠[])
    (q : Shields A M Q (J.reverse++X.map Prod.fst)) :
    2^J.length*Crossbill.due A X + credit Q X ≤
    2^J.length*Crossbill.price A (M++Q) X := by
  induction J generalizing X with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.pow_zero,Nat.one_mul] at *
    exact leaf r s (fun t => b (by rw [t];rfl)) q
  | cons i J ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at s b q
    have e := (List.nodup_append.mp s).2.1
    obtain ⟨f,a⟩ := List.nodup_cons.mp e
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2]
    apply combine (i:=i) a f
    intro u
    exact ih ((i,u)::X) s b q

theorem root (r : Critical A M) (s : J.Nodup) (b : J≠[]) (q : Shields A M Q J) :
    2^J.length*(2^d+1)+Q.length ≤ 2^J.length*(A.length+(M.length+Q.length)) := by
  have t := fees r (Q:=Q) [] J.reverse (by simpa using s) (by simpa using b) (by simpa using q)
  have a : ¬Trogon.Starred ([] : Path (Fin d)) := by simp [Trogon.Starred]
  simpa only [List.length_reverse,credit,ite_eq_right a,Crossbill.due,
    Crossbill.flag,Crossbill.price,mass_empty,List.length_nil,Nat.sub_zero,
    yes r.active,List.length_append] using t

end Ternary.Turaco
