import Ternary.BronzemannikinCells

/-! The directed distance sum over seven solid all-pair products lies between 112 and 119. -/
namespace Ternary.Eremomela
open Lower Chart
set_option maxHeartbeats 4950000
set_option maxRecDepth 4956

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront
open Oriolefinch
open Woodshrike
variable {j o : Fin 3} {N : List (Box d)}
open Malimbe
variable {D : Nat} {F : Box d → Box D}
open Brushfinch
open Helmetshrike Saltator Redhead Turnstone Weka
open Cisticola Forktail Stoneturner Frogmouth
open Active.Refine SupportCode Beacon Scaup
open Active.Refine.Foot.Offset.Carrier
open Mangotree Coppersmith Crestedlark
open Bronzemannikin

theorem pair_key (h : Wall.AllPair b) (g : Wall.AllPair c) : key b=key c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    cases s <;> cases t <;> try contradiction
    exact congrArg (fun x => (none,x)) (ih h g)

theorem far_solid (z : Solid A) (t : A.Perm (b::c::B)) (e : key b=key c) :
    2≤Saltator.depth b c := by
  by_cases f : Saltator.depth b c=0
  · have g := (Weaverbird.pair e).2.2 f
    exact False.elim (z.different t (by subst c;intro;rfl))
  by_cases v : Saltator.depth b c=1
  · apply False.elim
    apply z.no_box t (Weaverbird.third b c)
    intro p
    have := Waterpipit.twins e v p
    have := hit_small (Weaverbird.third b c) p
    omega
  omega

theorem depth_row (h : CometCore.Twice A) (z : Solid A) (u : Elm.Pure A)
    (e : A.length=7) (b : Box d) (w : b∈A) :
    16≤total A (Saltator.depth b) ∧ total A (Saltator.depth b)≤17 := by
  have r := List.perm_cons_erase w
  have t := Swamphen.partition h r
  have n := r.length_eq
  rw [List.length_cons] at n
  have j (c) (i : c∈A.erase b) : key b=key c :=
    pair_key (u b w) (u c (r.mem_iff.mpr (.tail _ i)))
  have f (c) (i : c∈A.erase b) : 2≤Saltator.depth b c :=
    far_solid z (r.trans ((List.perm_cons_erase i).cons _)) (j c i)
  have q := six_cells (by omega) (fun c i => Redhead.clique (j c i)) f t
  rw [total_perm r,total_cons,Whipbird.loop_depth,Nat.zero_add]
  exact q.2

/-- Sum over ordered pairs, including diagonal terms which are zero. -/
def distanceSum (A : List (Box d)) := total A (fun b => total A (Saltator.depth b))

theorem from_rows (h : CometCore.Twice A) (z : Solid A) (u : Elm.Pure A)
    (e : A.length=7) : 112≤distanceSum A ∧ distanceSum A≤119 := by
  have x := total_le A _ _ (fun b i => (depth_row h z u e b i).1)
  have y := total_le A _ _ (fun b i => (depth_row h z u e b i).2)
  rw [total_const,e] at x y
  exact ⟨x,y⟩

end Ternary.Eremomela
