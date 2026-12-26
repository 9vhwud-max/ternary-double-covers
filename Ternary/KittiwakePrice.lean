import Ternary.KittiwakeRule

/-! Verify a branching ticket certificate by induction on dimension. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


theorem close_node {C : List (Ticket (d+1))} {i : Fin (d+1)} {F : List (Ticket d)}
    (r : Fee L C i F)
    (y : ∀ v, Enough (restrictList L i v) (restrictList U i v) (route C i (some v)).length)
    (z : Enough (singles L i) (singles U i) (F ++ route C i none).length) :
    Enough L U C.length := by
  have a := y 0
  have b := y 1
  have c := y 2
  have h := NovaCover.lengths L i
  have g := NovaCover.lengths U i
  have e := route_total C i
  simp only [Fee,reach,Enough,Nat.pow_succ,List.length_append,Greylag.four,sum3] at *
  omega

/-- The variable cost of exemptions is their number, not the number of
windows in their union or a sum of uniform upper bounds on the children. -/
theorem sound_tree {C : List (Ticket d)} (t : Tree A M C) (p : FlareCut.Balanced A)
    (h : Financed A M C) : Enough A M C.length := by
  induction d with
  | zero => exact finish p ⟨fun j => Fin.elim0 j,fun _ _ j => Fin.elim0 j⟩ h
  | succ d ih =>
    rw [Tree] at t
    rcases t with b|⟨i,F,r,e,y,z⟩
    · exact finish p b h
    exact close_node e (fun v => ih (y v) (LimeProfile.fixed p i v) (letter_funded h i v))
      (ih z (LimeFree.evenSingles p i) (free_funded h r))

theorem certified (p : FlareCut.Balanced A) (h : Fills A M) (t : Tree A M []) :
    2^d+live A ≤ A.length+M.length :=
  sound_tree t p (fun x => Or.inl (h x))

end Ternary.Kittiwake
