import Ternary.FieldfareCharge

/-! The binary subtraction preserves the replacement rule and lowers the root by exactly one. -/
namespace Ternary.Fieldfare
open Lower Chart
set_option maxHeartbeats 3190000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p : Crane.Cuts n → Nat} {X Y : Crane.Cuts n} {i : Fin n}
variable {c : Fin n → Fin 3}
theorem valid (s : Valid X) (i : Fin n) (v : Fin 3) :
    Valid (Trogon.replaceStar X i v) := by
  have a : (Trogon.replaceStar X i v).map Prod.fst=X.map Prod.fst := by
    rw [Trogon.replaceStar,List.map_map]
    apply List.map_congr_left
    intro y _
    simp only [Function.comp_apply]
    split
    · rename_i h;exact h.symm
    rfl
  unfold Valid;rw [a];exact s

theorem fixed (p : Crane.Cuts n → Nat) (c : Fin n → Fin 3) (r : Trogon.Starred X) :
    subtract p c X=p X := by rw [subtract,stars c r,Nat.sub_zero]

theorem regular (a : Twite.Regular p) (r : Flat p c) : Twite.Regular (subtract p c) := by
  refine ⟨⟨?_,fun s _ e => charge a r s e,?_⟩,charge a r⟩
  · intro X Y e
    unfold subtract;rw [a.same e,perm c e]
  intro X s w t z
  rw [fixed p c t] at z
  obtain ⟨i,h,b⟩ := a.high s w t z
  refine ⟨i,h,?_⟩
  intro v
  have g := b v
  have e := bound c (Trogon.replaceStar X i v)
  by_cases d : unitBox c (Trogon.replaceStar X i v)=1
  · have := r _ (valid s i v) (by simp [Trogon.replaceStar,w]) d
    omega
  unfold subtract
  omega

theorem drop (a : Twite.Regular p) (r : Flat p c) : subtract p c []+1=p [] := by
  have u := funded a r (X:=[]) (by simp [Valid])
  change 1≤p [] at u
  rw [subtract,unitBox];omega

end Ternary.Fieldfare
