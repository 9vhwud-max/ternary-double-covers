import Ternary.OrioleAffine

/-! A universal pivot determines the complete list up to symmetries. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}

def IsAffine (I : Ax) (L : Fam) :=
  ∃ i j k l : Nat, I = [i,j,k,l] ∧ ∃ c, GoodColours [i,j,k,l] c ∧
    (L.map (write c [i,j,k,l])).Perm model

theorem is_affine (h : Valid I L) (d : I.Nodup) (n : Nine I L) : IsAffine I L := by
  have r := n.1
  match I with
  | [i,j,k,l] => exact ⟨i,j,k,l,rfl,grid_four (nine_grid h d n) d n.2.1⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ =>
    simp only [List.length_cons,List.length_nil] at r;omega

theorem connected (h : Valid I L) (d : I.Nodup) (ha : a ∈ I) (n : 2 ≤ I.length)
    (v : Star I L a) : IsCycle I L ∨ IsAffine I L := by
  rcases (classify h d).2 a ha n v with s|s
  · exact .inl (normal_cycle h d s)
  · exact .inr (is_affine h d s)

theorem decompose (h : Valid I L) (d : I.Nodup) (n : 2 ≤ I.length) :
    (∃ i ∈ I, ∃ b, Constant L i b) ∨
    (∃ J K A B x y, Split I L J K A B x y) ∨ IsCycle I L ∨ IsAffine I L := by
  by_cases live : Live I L
  · by_cases ok : Complete I L
    · obtain ⟨a,ha,_⟩ := beyond d [] (by simp;omega)
      exact .inr (.inr (connected h d ha n (ok a ha)))
    · exact .inr (.inl (split_exists (transitive h d) live ok))
  · exact .inl (dark h d live)

end Ternary.Oriole
