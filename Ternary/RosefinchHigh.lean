import Ternary.RosefinchLow

/-! The matching coefficient is the exact shortfall in ordinary parity mass. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

theorem high_empty_dim {A : List (Box 0)} (h : Twice A) :
    high (total A (vol ()))+high (total A (vol ()))=A.length := by
  have x := h ()
  have c : tally A ()=A.length := by
    change total A (fun _ => 1)=_
    rw [total_const,Nat.one_mul]
  have k : total A (vol ())=A.length := by
    change total A (fun _ => 1)=_
    rw [total_const,Nat.one_mul]
  unfold high
  omega

theorem second (h : Panel L) (e : Aligned b L) (p : Twice L) :
    coeff b (sheet L high)+↑(census 1 1 (sheet L high)) =
      ↑(2^j*L.length : Nat) := by
  induction j with
  | zero =>
    change (↑(high (total L (vol ()))) : Int)+↑(high (total L (vol ())))=
      ↑(2^0*L.length : Nat)
    have := high_empty_dim p
    simp only [Nat.pow_zero,Nat.one_mul];omega
  | succ j ih =>
    by_cases m : L=[]
    · subst L
      obtain ⟨x,y⟩ := no_panel b high rfl
      simp [x,y]
    obtain ⟨c,x⟩ := List.exists_mem_of_ne_nil L m
    rcases fork h with g|⟨v,g⟩
    · obtain ⟨u,t⟩ := pair_first g x e
      have l (a : Fin 3) := ih (panel_sub h (crop_row _ (some a)))
        (align_sub e (crop_row _ (some a))) (project_twice p a)
      have s := parity (panel_sub h (L:=Row L) (fun _ q => q)) (align_sub e (fun _ q => q))
      have q := crop_len L
      rw [Greylag.four,pair_nil g,List.length_nil,Nat.add_zero] at q
      have y := congrArg (fun n => 2^j*n) q
      simp only [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_succ] at y
      rw [pair_coeff g,pair_count g,t,high_shift]
      have := l 0;have := l 1;have := l 2
      simp only [pick]
      rw [←y]
      omega
    have f := project_twice p v
    rw [singleton_row g] at f
    have t := ih (panel_sub h (L:=Row L) (fun _ q => q)) (align_sub e (fun _ q => q)) f
    rw [one_coeff b g high rfl,one_count g high rfl,one_first g x e]
    rw [show (Row L).length=L.length from List.length_map _] at t
    rw [Nat.pow_succ,Nat.mul_right_comm]
    omega

theorem diagonal (h : Panel L) (e : Aligned b L) (p : Twice L) :
    coeff b (bit L)+↑(CometCore.weight L)=↑(2^j*L.length : Nat) :=
  second h e p

end Ternary.Rosefinch
