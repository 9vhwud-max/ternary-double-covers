import Ternary.FreesiaBinaryColour

/-! The paths of a binary array with distinct entries are distinct. -/
namespace Ternary.FreesiaBinary
open Cycle Lift
set_option maxHeartbeats 17330000
set_option maxRecDepth 17336

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPaint FreesiaRecord FreesiaRank FreesiaCube
variable {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}
theorem double_paths (a b : α) (G : List (List α)) :
    paths ([a,b]::G)=(paths G).map (a::·) ++ (paths G).map (b::·) := by
  simp [paths,product,Function.comp_def]

theorem simple_paths {G : List (List α)} (w : Rows 2 G)
    (nd : G.flatten.Nodup) : (paths G).Nodup := by
  induction G with
  | nil => simp [paths]
  | cons t G ih =>
    obtain ⟨hs,w⟩ := w.cons
    rw [List.flatten_cons,List.nodup_append] at nd
    have h := ih w nd.2.1
    match t with
    | [] => contradiction
    | [_] => simp at hs
    | a::b::t =>
      have e : t=[] := by simpa using hs
      subst t
      rw [double_paths]
      exact distinct_twice _ h a b (fun r => (List.nodup_cons.mp nd.1).1 (by simp [r]))

end Ternary.FreesiaBinary
