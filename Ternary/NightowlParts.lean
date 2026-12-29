import Ternary.NightowlExchange

/-! The exclusion passes to arbitrary sublists and forces distinctness. -/
namespace Ternary.Nightowl
open Lower Chart
set_option maxHeartbeats 4760000
set_option maxRecDepth 4766

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing

theorem Solid.perm (e : Solid A) (q : A.Perm B) : Solid B :=
  fun _ _ _ r => e _ _ _ (q.trans r)

theorem Solid.prefix (e : Solid (A++B)) : Solid A := by
  intro b c D r
  exact e b c (D++B) (r.append_right B)

theorem Solid.select (e : Solid A) (p : Box d → Bool) : Solid (A.filter p) :=
  (e.perm (List.filter_append_perm p A).symm).prefix

theorem on_part (h : DawnMix.Mixed L M) (z : Reduced L M) (s : Ploverling.Split L A C) :
    Solid A := ((solid h z).perm s.perm).prefix

theorem Solid.different (e : Solid A) (q : A.Perm (a::b::B))
    (f : ∀ p, hit a p=hit b p) : False := by
  have t := e _ _ _ q [] (by
    intro p
    rw [f]
    rcases CometCore.hitBit b p with u|u <;> rw [u] <;> rfl)
  contradiction

theorem Solid.no_box (e : Solid A) (q : A.Perm (a::b::B)) (c : Box d)
    (f : ∀ p, (hit a p+hit b p)%2=hit c p) : False := by
  have t := e _ _ _ q [c] (fun p => f p)
  contradiction

theorem Solid.nodup (e : Solid A) : A.Nodup := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.nodup_cons]
    constructor
    · intro n
      exact e.different ((List.perm_cons_erase n).cons a) (fun _ => rfl)
    apply ih
    exact (e.perm (List.perm_append_comm (l₁:=[a]) (l₂:=A))).prefix

end Ternary.Nightowl
