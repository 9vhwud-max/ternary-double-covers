import Ternary.DovekieSwitch

/-! Cut the next ordered axis, not the exceptional axis. -/
namespace Ternary.Dovekie
open Lower Chart
set_option maxHeartbeats 2620000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}

theorem take_member {b : Box (d+2)} (h : b∈B) (u : Cut) (z : shows u b.2.1=1) :
    (b.1,b.2.2) ∈ branch u B :=
  crop_mem (B:=turn B) (b:=swap b) (List.mem_map.mpr ⟨b,h,rfl⟩) u z

theorem take_order (p : Ordered B) (u : Cut) : Ordered (branch u B) := by
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (Rosefinch.crop_row (turn B) u hb)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact (p a ha).1

theorem empty_star (p : Ordered B) (e : branch none B=[]) : Wide B := by
  intro b hb
  obtain ⟨i,z⟩ := Tattler.pair_first e (swap b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
  change b.2.1=.omitOne i at z
  have w := (p b hb).2 (by rw [z];rfl)
  rw [AllPair,z]
  exact w

theorem take_cover (h : Covers B P T) (v : Fin 3) :
    Covers (branch (some v) B) (branch (some v) P) T := by
  intro y w g
  have a := (swap_test B P (some v) y w).mpr (h y (some v,w) g)
  unfold paidAt at a
  erw [hits_crop (turn B),hits_crop (turn P),bit_crop _ _ (by simp)] at a
  exact a

theorem take_live (B : List (Box (d+2))) :
    2*live B ≤ Greylag.four (fun u => live (branch u B)) := by
  simpa [turn,branch,live] using crop_live (turn B)

def q (B P : List (Box (d+2))) (u : Cut) := (branch u B).length+(branch u P).length

theorem cut_cost (B P : List (Box (d+2))) :
    Greylag.four (q B P)=2*(B.length+P.length) := by
  have e := Greenshank.four_cost (turn B) (turn P)
  rw [show (turn B).length=B.length by simp [turn],
      show (turn P).length=P.length by simp [turn]] at e
  exact e

end Ternary.Dovekie
