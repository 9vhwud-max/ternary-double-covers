import Ternary.DovekieExceptions

/-! The exceptional-slot projection for lists with all heads pure. -/
namespace Ternary.Dovekie
open Lower Chart
set_option maxHeartbeats 2620000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}

theorem back_of_paid {j : Nat} {L U : List (Box j)}
    (p : Even L) (a : Nat) (f : ∀ w, Eligible a w → paidAt L U w) :
    Back L (L++U) [] 1 a := by
  intro w
  have t := hits_even p w
  have k := f w
  unfold paidAt at k
  rw [hits_join,show hits ([] : List (Box j)) w=0 from rfl]
  refine ⟨by omega,fun _ => by omega,fun g => ?_⟩
  have := k g
  omega

theorem crop_wide (p : Wide A) (y : Cut) : Pure (crop y A) := by
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (Rosefinch.crop_row A y hb)
  exact p c hc

theorem wide_carry (p : Wide A) (s : 0<Fulmar.stars w) : carry A w%2=0 := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have k := ih (fun c h => p c (List.mem_cons_of_mem b h))
    have z : vol w b.2%2=0 := pure_zero (p b List.mem_cons_self) s
    unfold carry at k ⊢
    rw [total_cons,Nat.add_mod,Nat.mul_mod,z,k]
    simp

theorem outside (e : Even A) (p : Wide A) (h : Covers A M T) (y : Cut) :
    2^d+2*(if lit A y then 1 else 0) ≤ (crop y A).length+(crop y M).length+1 := by
  have r := even_crop e y
  have l := crop_wide p y
  have g : Back (crop y A) (crop y A ++ crop y M) [] 1 1 := by
    apply back_of_paid r
    intro w t
    have u := t.resolve_left (by decide)
    have v := h y w (.inl u)
    unfold paidAt at v
    rw [hits_crop,hits_crop,bit_crop _ _ (fun _ => wide_carry p u)] at v
    exact v
  have b := live_price r (stair_ok (fun c a => pure_stair (l c a))) g (by decide)
  simp only [List.length_append,List.length_nil] at b
  have z := small (crop y A) 1
  split
  · next q =>
    obtain ⟨b',hb,pp,j⟩ := q
    have f := free_full (L:=crop y A) ⟨b'.2,crop_mem hb _ j,pp⟩ 1
    have d := crop_shows hb y
    omega
  omega

end Ternary.Dovekie
