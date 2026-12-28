import Ternary.DovekieLights

/-! A new exception needs a pure-head witness at every letter. -/
namespace Ternary.Dovekie
open Lower Chart
set_option maxHeartbeats 2620000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}

theorem letter_witness (o : Ordered B) (v : Fin 3)
    (h : ¬ Quiet (turn B) (y,w) v) :
    (∀ i, i≠v → lit (branch (some i) B) y) ∧ Fulmar.stars w=0 := by
  obtain ⟨c,q⟩ := Classical.not_forall.mp h
  obtain ⟨hc,f⟩ := Classical.not_forall.mp q
  obtain ⟨e,g⟩ := Classical.not_forall.mp f
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  change b.2.1=.omitOne v at e
  have hp := (o b hb).2 (by rw [e];rfl)
  have m : (overlap y b.1*vol w b.2.2)%2 ≠ 0 := g
  rw [Nat.mul_mod] at m
  have z : vol w b.2.2%2≠0 := by intro j;simp [j] at m
  have s : shows y b.1=1 := by
    unfold shows
    by_cases j : overlap y b.1%2=0
    · simp [j] at m
    omega
  refine ⟨fun i t => ⟨(b.1,b.2.2),take_member hb _ ?_,hp,s⟩,?_⟩
  · rw [Goldcrest.at_letter,e]
    simp [Side.hit,t]
  · by_cases l : 0<Fulmar.stars w
    · exact (z (pure_zero hp l)).elim
    omega

theorem find_quiet (o : Ordered B) (g : 0<Fulmar.stars w ∨ ¬common B y) :
    ∃ v, Quiet (turn B) (y,w) v := by
  apply Classical.byContradiction
  intro n
  have r (v : Fin 3) := letter_witness (B:=B) (y:=y) (w:=w) o v (fun e => n ⟨v,e⟩)
  rcases g with l|l
  · have := (r 0).2; omega
  apply l
  intro i
  obtain ⟨v,j⟩ := (by decide : ∀ i : Fin 3, ∃ v, i≠v) i
  exact (r v).1 i j

theorem new_exceptions (e : Even B) (o : Ordered B) (h : Covers B P T) :
    Covers (branch none B) (branch none P) (common B) := by
  intro y w g
  have r := (swap_test B P none y w).mpr (h y (none,w) (.inl (Nat.succ_pos _)))
  unfold paidAt at r ⊢
  erw [hits_crop (turn B),hits_crop (turn P)] at r
  by_cases m : 0<hits (crop none (turn B)) (y,w)
  · exact .inl m
  obtain ⟨v,q⟩ := find_quiet o g
  have z := (quiet_parity q (Nat.eq_zero_of_not_pos m)).trans
    (even_crop (swap_even e) (some v) (y,w))
  erw [bit_crop none _ (fun _ => z)] at r
  exact r

end Ternary.Dovekie
