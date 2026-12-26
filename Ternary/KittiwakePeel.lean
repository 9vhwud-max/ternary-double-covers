import Ternary.KittiwakeGuard

/-! Eliminate coordinates by successively covering source sets in pairs. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


theorem build_pairs {S : Fin d → Prop} {C : List (Ticket d)} (p : FlareCut.Balanced A)
    (m : ∀ j, Solo A j → S j) (q : Peel A M S) (s : LeanStock C S) : Tree A M C := by
  induction d with
  | zero => trivial
  | succ d ih =>
    rw [Tree]
    by_cases t : ∃ i, S i
    · obtain ⟨i,e,r⟩ := q S (fun _ h => h) t
      obtain ⟨F,b,y,z⟩ := issue_pair p m s e r
      refine Or.inr ⟨i,F,b,y,?_,?_⟩
      · intro v
        exact ih (S:=sub i S) (LimeProfile.fixed p i v)
          (fun j a => m _ (solo_old (child_fixed A i v) a))
          (peel_down q (pull_letter A M i v) (fun _ h => h)) (lean_down s i _)
      exact ih (S:=sub i S) (LimeFree.evenSingles p i)
        (fun j a => m _ (solo_old (child_free A i) a))
        (peel_down q (pull_free A M i) (fun _ h => h)) z
    exact Or.inl ⟨fun j a => t ⟨j,m j a⟩,
      fun _ b j => (s _ b j).1 (fun y => t ⟨j,y⟩)⟩

theorem peel_tree (p : FlareCut.Balanced A) (q : Peel A M (Solo A)) : Tree A M [] :=
  build_pairs p (fun _ h => h) q (by simp [LeanStock])

end Ternary.Kittiwake
