import Ternary.BlueplumeRegroup

/-! Two actual occurrences force each terminal pattern. -/
namespace Ternary.Feathertail
open Lower Chart
set_option maxHeartbeats 6210000
set_option maxRecDepth 6216

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open Ravenhawk Fairyfly Bandbird Hihi Monarchfly Goldenthroat Pinkwing Silveryeye Russetwing
open Silvercap Blackspur Sharpwing Rockpigeon Paintedwing Rufftail
open scoped Classical
variable {d k j r : Nat} {e f : Sheet d} {A D M : List (Box d)} {V W : List (List (Box d))}
  {Z Y : List (Sheet d)} {w : Window d} {b : Box d} {x : Point d} {mode : Bool}
open Sootywing
open Leafbirdtail
open Greenbreast
open Bluebreast
open Greycap
open Thrushlet
open Flamefinch
open Pearleye
open Peregrinus
open Blueplume

theorem forced_free {f : Sheet (d+1)} {b c : Box (d+1)}
    (a : Matches f b) (t : Matches f c) (z : b.1≠c.1) : f.1=none := by
  cases h : f.1 with
  | none => rfl
  | some s =>
    have i := (obeys_of_match a).1 s h
    have j := (obeys_of_match t).1 s h
    exact False.elim (z (i.trans j.symm))

theorem forced_one {f : Sheet (d+1)} {b : Box (d+1)}
    (a : Matches f b) (t : b.1=.one 0) : f.1=some (.one 0) := by
  cases h : f.1 with
  | none =>
    have i := a.1
    simp [h,t,isPair] at i
  | some s =>
    have i := (obeys_of_match a).1 s h
    exact congrArg some (i.symm.trans t)

theorem forced_core {f : Sheet 4} (a : Starchaser.Fit f core6) : f=centreForm := by
  have i := a (.omitOne 1,.omitOne 0,.omitOne 0,.omitOne 1,())
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have j := a (.omitOne 0,.omitOne 1,.omitOne 1,.omitOne 0,())
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  refine Prod.ext (forced_free i j (by decide)) (Prod.ext
    (forced_free i.2 j.2 (by decide)) (Prod.ext (forced_free i.2.2 j.2.2 (by decide))
      (Prod.ext (forced_free i.2.2.2 j.2.2.2 (by decide)) ?_)))
  exact @Subsingleton.elim Unit _ _ _

theorem forced_wing {f : Sheet 4} {m : Bool}
    (a : Starchaser.Fit f (arm m)) : f=sideForm m := by
  cases m with
  | false =>
    have i := a (.omitOne 0,.omitOne 1,.one 0,.one 0,()) List.mem_cons_self
    have j := a (.omitOne 1,.omitOne 0,.one 0,.one 0,())
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact Prod.ext (forced_free i j (by decide)) (Prod.ext (forced_free i.2 j.2 (by decide))
      (Prod.ext (forced_one i.2.2 rfl) (Prod.ext (forced_one i.2.2.2 rfl)
        (@Subsingleton.elim Unit _ _ _))))
  | true =>
    have i := a (.one 0,.one 0,.omitOne 0,.omitOne 1,()) List.mem_cons_self
    have j := a (.one 0,.one 0,.omitOne 1,.omitOne 0,())
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact Prod.ext (forced_one i rfl) (Prod.ext (forced_one i.2 rfl)
      (Prod.ext (forced_free i.2.2 j.2.2 (by decide))
        (Prod.ext (forced_free i.2.2.2 j.2.2.2 (by decide)) (@Subsingleton.elim Unit _ _ _))))

end Ternary.Feathertail
