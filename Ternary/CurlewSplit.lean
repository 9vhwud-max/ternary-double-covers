import Ternary.CurlewCalls

/-! The split-centre contradiction from the two degree budgets. -/
namespace Ternary.Curlew
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret Stilt
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem Ten.split (T : Ten A) (F : Split A r s) : False := by
  obtain ⟨i,j,a,b,f⟩ := frame_at F.rs
  have x := F.blank i f.ri f.si; have y := F.blank j f.rj f.sj
  have z := F.blank a f.ra f.sa; have w := F.blank b f.rb f.sb
  have t := T.total; have h := sp_sum A
  rw [f.sum] at t; rw [f.sum,T.c] at h
  have many : 7≤spoke A r+spoke A s := by
    have := T.second F.left; have := T.third F.right
    have := T.hard F x; have := T.hard F y; have := T.hard F z; have := T.hard F w
    omega
  have cap (l) (u : Xi A l=0) : spoke A l≤4 := by
    have := T.deep F x; have := T.deep F y; have := T.deep F z; have := T.deep F w
    have := F.left; have := F.right
    rcases f.all l with e|e|e|e|e|e <;> subst l <;> omega
  have q : spoke A s = Xij A s r+Xij A s i+Xij A s j+Xij A s a+Xij A s b := by
    rw [spoke,f.sum,diag,Nat.add_zero]
  have := hub A f
  have := T.beam F x cap; have := T.beam F y cap
  have := T.beam F z cap; have := T.beam F w cap
  omega

end Ternary.Curlew
