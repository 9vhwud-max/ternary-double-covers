import Ternary.FulvettaSurplus

/-! A live complete block pays for the entire edge set. -/
namespace Ternary.Fulvetta
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open FiberPair Junco Tilia
open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

theorem small_fit (v : Valid I L) (d : I.Nodup) (g : Live I L)
    (n : 0<L.length) (u : I.length<2) : Fits L.length (rank I L) (score I L) := by
  have w := rank_square I L
  rw [rank_all g] at w ⊢
  by_cases y : I.length=0
  · have e := class0 v d y;unfold Good0 at e
    rw [show L.length=2 by omega,y,show score I L=0 by rw [y] at w;omega]
    unfold Fits Charge;omega
  obtain ⟨i,m,_⟩ := beyond d [] (by simp;omega)
  have a (z : Z) : 0<size L i z := by
    obtain ⟨x,k,b⟩ := g i m z
    exact List.length_pos_of_mem (mem_part.mpr ⟨k,b⟩)
  have t := len3 L i;unfold sum3 at t
  have := a 0;have := a 1;have := a 2
  rw [show I.length=1 by omega] at w ⊢
  refine ⟨by omega,?_⟩
  unfold Charge;omega

theorem solid_fit (v : Valid I L) (d : I.Nodup) (g : Live I L) (u : 2≤I.length)
    (c : Complete I L) : Fits L.length (rank I L) (score I L) := by
  obtain ⟨k,hk,_⟩ := beyond d [] (by simp;omega)
  have q := (classify v d).2 k hk u (c k hk)
  have w := rank_square I L
  rw [rank_all g] at w ⊢
  rcases q with ⟨r,m,_⟩|⟨r,m,_⟩
  · rw [m]
    refine ⟨by omega,?_,?_⟩
    · omega
    rw [show 2*I.length-I.length-2=I.length-2 by omega]
    have y : I.length*I.length=(I.length-2+2)*(I.length-2+2) := by
      rw [show I.length-2+2=I.length by omega]
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at y
    omega
  rw [r] at w
  rw [r,m];unfold Fits Charge;omega

end Ternary.Fulvetta
