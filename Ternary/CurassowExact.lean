import Ternary.CurassowBalance

/-! Every partial-double panel has integral saving exactly its size minus one when nonempty. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

theorem parent (h : Panel L) (p : Twice L)
    (ih : ∀ a : Fin 3, Greylag.live (crop (some a) L)+save (bit (crop (some a) L))
      =(crop (some a) L).length) :
    2*Greylag.live L+Greylag.four (fun u => save (cut (bit L) u))=2*L.length := by
  rcases fork h with k|⟨v,k⟩
  · have a := equal_star h p k
    have f (b : Fin 3) : cut (bit L) (some b)=bit (crop (some b) L) := fixed _ high b
    have q := crop_len L
    have z : Greylag.live ([] : List (Box d))=0 := rfl
    have := ih 0;have := ih 1;have := ih 2
    simp only [Greylag.four,f,pair_nil k,List.length_nil,z] at q a ⊢
    omega
  have v₀ := ih v
  rw [singleton_row k] at v₀
  have t : (Row L).length=L.length := List.length_map _
  have g : Greylag.live (Row L)=Greylag.live L := by unfold Greylag.live;rw [t]
  rw [g,t] at v₀
  have a : Greylag.four (fun u => save (cut (bit L) u))=2*save (bit (Row L)) :=
    single k high rfl
  rw [a];omega

theorem exact_save (h : Panel A) (p : Twice A) :
    Greylag.live A+save (bit A)=A.length := by
  induction d with
  | zero =>
    have s := p ()
    have u : tally A ()=A.length := by
      change total A (fun _ => 1)=_;rw [total_const,Nat.one_mul]
    have v : total A (vol ())=A.length := by
      change total A (fun _ => 1)=_;rw [total_const,Nat.one_mul]
    rw [u] at s
    change Greylag.live A+total A (vol ())/2%2%2=A.length
    rw [v];unfold Greylag.live;split <;> omega
  | succ d ih =>
    have q := parent h p (fun a => ih (panel_sub h (crop_row _ _)) (project_twice p a))
    rw [save];omega

theorem quiet (h : Panel L) (p : Twice L) : pulse (bit L)=0 := by
  have g := parent h p (fun a => exact_save (panel_sub h (crop_row _ _)) (project_twice p a))
  unfold pulse;omega

end Ternary.Curassow
