import Ternary.RailbirdLow

/-! A live-group unit pays the entire star side at a pair slot. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

theorem charge_free (e : Even L) (h : Panel L) (k : DoubleSide L) :
    2*Greylag.live L+save (cut (bit L) none)≤
      Greylag.four (fun u => Greylag.live (crop u L)) := by
  by_cases b : ∃ w, carry L w%2≠0
  · obtain ⟨w,y⟩ := b
    have a := three_children (all_colours e y (by rw [pair_nil k];simp [Active,bit]))
    have := free_price h k;omega
  have x : cut (bit L) none = (fun _ => 0) := by
    funext w
    change bit L (none,w)=0
    rw [bit_crop none w (fun _ => by
      apply Classical.byContradiction;exact fun y => b ⟨w,y⟩),pair_nil k]
    simp [bit]
  rw [x,blank,Nat.add_zero]
  exact crop_live _

theorem step (e : Even L) (h : Panel L) :
    2*Greylag.live L+Greylag.four (fun u => save (cut (bit L) u))≤
      Greylag.four (fun u => Greylag.live (crop u L)+save (bit (crop u L))) := by
  have f (a : Fin 3) : cut (bit L) (some a) = bit (crop (some a) L) := fixed L high a
  rw [four_add]
  rcases fork h with k|⟨v,k⟩
  · have a := charge_free e h k
    simp only [Greylag.four,f] at a ⊢
    omega
  have a := crop_live L
  have u : crop none L = Row L := by
    clear h a f e
    induction L with
    | nil => rfl
    | cons c L ih =>
      rw [crop,k c List.mem_cons_self,
        show shows none (.one v)=1 from (by decide : ∀ x, shows none (.one x)=1) v,
        ite_eq_left rfl,ih (fun b m => k b (List.mem_cons_of_mem c m))]
      rfl
  have g : cut (bit L) none = bit (Row L) := by
    funext w
    have y := single_sum k none w
    rw [(by decide : ∀ v, overlap none (.one v)=1) v,Nat.one_mul] at y
    exact congrArg high y
  simp only [Greylag.four,f,u,g] at a ⊢;omega

end Ternary.Railbird
