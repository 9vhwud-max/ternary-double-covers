import Ternary.TuftbillInsert

/-! An intersecting solid pair has independent factors across every differing slot. -/
namespace Ternary.Tuftbill
open Lower Chart
set_option maxHeartbeats 4820000
set_option maxRecDepth 4826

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

theorem different_axis (z : Solid [a,b]) :
    ∃ i : Fin d, axis a i≠axis b i := by
  apply Classical.byContradiction
  intro r
  have t := Roughleg.coordinate (x:=a) (y:=b)
    (fun i => Classical.byContradiction fun w => r ⟨i,w⟩)
  exact z.different (.refl _) (by rw [t];intro;rfl)

theorem independence (z : Solid [l,m]) (r : live l m)
    (n : axis l i≠axis m i) :
    ¬∀ p, hit (shrink l i) p=hit (shrink m i) p := by
  intro f
  obtain ⟨v,u,w⟩ := common_value r i
  obtain ⟨s,t⟩ := (same_port u w).resolve_left n
  apply z.no_box (.refl _) (extendAt (shrink m i) i s)
  intro x
  obtain ⟨p,j,rfl⟩ := peel i x
  rw [Roughleg.extension_hit,Roughleg.extension_hit,together,f]
  rcases CometCore.hitBit (shrink m i) p with e|e <;> simp [e,t]

theorem pivot (z : Solid [l,m]) (r : live l m) :
    ∃ i : Fin (d+1), axis l i≠axis m i ∧
      ¬∀ p, hit (shrink l i) p=hit (shrink m i) p := by
  obtain ⟨i,j⟩ := different_axis z
  exact ⟨i,j,independence z r j⟩

end Ternary.Tuftbill
