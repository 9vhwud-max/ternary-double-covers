import Ternary.PratincoleJam

/-! Read a numerical bound off any one original omission colour. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def colour (v : Fin 3) : List (Box (j+1)) → List (Box j)
  | [] => []
  | b::B => if b.1=Side.omitOne v then b.2::colour v B else colour v B

theorem colour_size (B : List (Box (j+1))) (v : Fin 3) :
    (colour v B).length=Hoopoe.pop B 0 v := by
  unfold Hoopoe.pop
  induction B with
  | nil => rfl
  | cons b B ih =>
    rw [colour,total_cons,show axis b 0=b.1 from rfl]
    split <;> simp [ih,Nat.add_comm]

theorem mark_colour {b : Box (j+1)} {v : Fin 3} (hb : b∈B)
    (he : b.1=Side.omitOne v) {w : Window j} (hm : mark w b.2=1) :
    total (colour v B) (mark w)≠0 := by
  induction B with
  | nil => cases hb
  | cons c B ih =>
    rw [colour]
    rcases List.mem_cons.mp hb with e|e
    · subst c;rw [ite_eq_left he,total_cons,hm];omega
    have := ih e
    split
    · rw [total_cons];omega
    exact this

theorem local_cap (B : List (Box (j+1))) (v : Fin 3) :
    bill (Triple B) ≤ Hoopoe.pop B 0 v := by
  rw [←colour_size]
  refine Nat.le_trans (restrict ?_) (price_marks _)
  intro w h
  obtain ⟨b,hb,he,hm⟩ := h v
  exact mark_colour hb he hm

theorem tail_pop (B : List (Box (j+1))) (i : Fin j) (v : Fin 3) :
    Hoopoe.pop B i.succ v=Hoopoe.pop (B.map (fun b => b.2)) i v := by
  unfold Hoopoe.pop
  induction B with
  | nil => rfl
  | cons b B ih =>
    rw [List.map_cons,total_cons,total_cons,ih]
    rfl

theorem capacity (L : List (Box j)) (i : Fin j) (v : Fin 3) :
    rate L i ≤ Hoopoe.pop L i v := by
  induction j with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rw [rate_zero]; exact local_cap _ _
    | succ k => rw [rate_succ,tail_pop]; exact ih _ _

end Ternary.Pratincole
