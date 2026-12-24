import Ternary.OrioleClass

/-! Validity in the reverse direction of the decomposition. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}
variable {A B : Fam} {b : Z}

theorem join_valid (e : Split I L J K A B x y)
    (v : Valid J (y::A)) (w : Valid K (x::B)) : Valid I L := by
  intro t
  have eq : freq I L t = freq I A t + freq I B t := by
    unfold freq
    rw [total_perm e.words];simp [total]
  have p := v t
  have q := w t
  have a : freq J (y::A) t = hitOn J y t + freq J A t := rfl
  have b : freq K (x::B) t = hitOn K x t + freq K B t := rfl
  have g {P : Ax} : Agree P t t := fun _ _ => rfl
  rw [a] at p
  rw [b] at q
  rw [eq,fixed_sum e.axes g g e.left,fixed_sum e.flip.axes g g e.right]
  rcases hit_bit J y t with c|c <;> rcases hit_bit K x t with f|f <;>
    simp [c,f] at p q ⊢ <;> omega

theorem insert_const (e : Constant L i b) (hi : i ∈ I)
    (v : Valid (I.erase i) L) : Valid I L := by
  intro w
  rw [freq_perm (bring hi)]
  by_cases c : b = w i
  · left
    have z : freq (i::I.erase i) L w = total L (fun _ => 0) := by
      exact total_eq fun x hx => by simp [hitOn,e x hx,c]
    rw [z,total_const,Nat.zero_mul]
  · have z : freq (i::I.erase i) L w = freq (I.erase i) L w := by
      exact total_eq fun x hx => by simp [hitOn,e x hx,c]
    rw [z];exact v _

theorem model_twice : CometCore.Twice model := by
  rintro ⟨a,b,c,d,⟨⟩⟩
  revert a b c d
  decide +kernel

theorem IsCycle.valid (q : IsCycle I L) : Valid I L := by
  obtain ⟨J,r,c,g,h⟩ := q.equivalent
  intro w
  rw [h]
  exact Dawn.twiceWide _ _

theorem IsAffine.valid (q : IsAffine I L) : Valid I L := by
  obtain ⟨i,j,k,l,rfl,c,g,r⟩ := q
  intro w
  let u := read c [i,j,k,l] w
  have t : tally (L.map (write c [i,j,k,l])) u = tally model u :=
    total_perm r (fun b => hit b u)
  rw [←write_freq g]
  change tally _ u = _ ∨ tally _ u = _
  rw [t];exact model_twice _

end Ternary.Oriole
