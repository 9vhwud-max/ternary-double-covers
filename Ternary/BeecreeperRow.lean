import Ternary.WaterpipitDistinct

/-! Every row at order five would have exactly four cells of weight one quarter. -/
namespace Ternary.Beecreeper
open Lower Chart
set_option maxHeartbeats 4630000
set_option maxRecDepth 4636

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
theorem quarter (w : 2≤depth b c) : 4*headcount b c≤2^d := by
  by_cases e : live b c
  · have p : 4≤2^depth b c := Nat.pow_le_pow_right (by decide : 0<2) w
    have := Nat.mul_le_mul_right (headcount b c) p
    rwa [first_bill e] at this
  simp [null_end e]

theorem tight (e : live b c) (w : 2≤depth b c)
    (z : 2^d≤4*headcount b c) : depth b c=2 := by
  by_cases r : 3≤depth b c
  · have p : 8≤2^depth b c := Nat.pow_le_pow_right (by decide : 0<2) r
    have t := Nat.mul_le_mul_right (headcount b c) p
    rw [first_bill e] at t
    have : 0<2^d := Nat.pow_pos (by decide)
    omega
  omega

theorem uniform (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (p : A.length=5) (t : A.Perm (b::c::B)) :
    depth b c=2 := by
  have e := clique_five h z s p b (t.mem_iff.mpr (by simp)) c (t.mem_iff.mpr (by simp))
  apply tight e (Longclaw.at_five h z s p t)
  have v := Swamphen.partition (s.left (Pipipi.ordinary h)) t
  have l : B.length=3 := by rw [t.length_eq,List.length_cons,List.length_cons] at p;omega
  have k (a) (u : a∈B) : 4*headcount b a≤2^d := by
    have g := (List.perm_cons_erase u).cons c
    have i := g.trans (.swap a c _)
    exact quarter (Longclaw.at_five h z s p (t.trans (i.cons b)))
  have o := total_le B _ _ k
  rw [total_scale,total_const,l] at o
  rw [total_cons] at v
  omega

end Ternary.Beecreeper
