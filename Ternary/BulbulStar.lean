import Ternary.BulbulQuiet

/-! Restarting the tests and earning full prices at the letters. -/
namespace Ternary.Bulbul
open Lower Chart
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {w : Window d}
variable {R D : List (Box d)} {U V : List (Box (d+1))} {a k : Nat}

theorem back_star (e : Even B) (g : Back B U V k a) {s : Nat}
    (safe : ∀ w, Eligible s w → ∃ v, Quiet B w v) :
    Back (crop none B) (crop none U) (crop none V) k s := by
  intro w
  have r := g (none,w)
  rw [hits_crop,hits_crop,hits_crop] at r
  refine ⟨r.1,r.2.1,fun hw => ?_⟩
  by_cases h : 0<hits (crop none B) w
  · exact Nat.le_trans (r.2.1 h) (Nat.le_add_right _ _)
  have z := r.2.2 (.inr (Nat.succ_pos _))
  obtain ⟨v,p⟩ := safe w hw
  have y := (quiet_parity p (by omega)).trans (even_crop e (some v) w)
  rw [bit_crop none w (fun _ => y)] at z
  exact z

theorem star0 (e : Even B) (g : Back B U V k a) (q : ¬Three B) :
    Back (crop none B) (crop none U) (crop none V) k 0 := by
  apply back_star e g
  intro w _
  obtain ⟨v,r⟩ := Classical.not_forall.mp q
  exact ⟨v,fun b hb t => (r ⟨b,hb,t⟩).elim⟩

theorem star1 (e : Even B) (g : Back B U V k a) (q : Clean B) :
    Back (crop none B) (crop none U) (crop none V) k 1 :=
  back_star e g (fun _ h => quiet_star q (h.resolve_left (by decide)))

theorem two_letters (p : Full B) : ∃ i, ∀ v, v≠i → Full (crop (some v) B) := by
  obtain ⟨b,hb,f⟩ := p
  obtain ⟨g,i,e⟩ := Greenshank.pure_tail f
  refine ⟨i,fun v n => ⟨b.2,crop_mem hb _ ?_,g⟩⟩
  rw [Goldcrest.at_letter,e]
  simp [Side.hit,n]

theorem all_letters (p : Three B) (q : Clean B) (v : Fin 3) :
    Full (crop (some v) B) := by
  obtain ⟨i,r⟩ := q.1
  obtain ⟨j,a,b⟩ : ∃ j, j≠i ∧ v≠j :=
    (by decide : ∀ i v : Fin 3, ∃ j, j≠i ∧ v≠j) i v
  obtain ⟨c,hc,e⟩ := p j
  refine ⟨c.2,crop_mem hc _ ?_,r c hc j e a⟩
  rw [Goldcrest.at_letter,e]
  simp [Side.hit,b]

end Ternary.Bulbul
