import Ternary.BulbulTest

/-! A colour absent among tail marks cannot generate a new loss. -/
namespace Ternary.Bulbul
open Lower Chart
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {w : Window d}
variable {R D : List (Box d)} {U V : List (Box (d+1))} {a k : Nat}

def Quiet (B : List (Box (d+1))) (w : Window d) (v : Fin 3) :=
  ∀ b∈B, b.1=.omitOne v → mark w b.2=0

theorem quiet_parity {v : Fin 3} (q : Quiet B w v)
    (z : hits (crop none B) w=0) :
    carry B w%2=total (crop (some v) B) (vol w)%2 := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have r := ih (fun c h => q c (List.mem_cons_of_mem b h))
    have h := q b List.mem_cons_self
    unfold carry at r ⊢
    unfold hits at r z
    rw [total_cons,crop,Goldcrest.at_letter]
    rw [crop] at z
    cases e : b.1 with
    | one x =>
      rw [e] at z
      have st : shows none (.one x)=1 := (by decide : ∀ x, shows none (.one x)=1) x
      rw [st,ite_eq_left rfl,total_cons] at z
      have u := r (by omega)
      unfold mark at z
      change (0*vol w b.2+_)%2=_
      split
      · rw [total_cons]; omega
      · omega
    | omitOne x =>
      rw [e] at z
      have st : shows none (.omitOne x)=0 :=
        (by decide : ∀ x, shows none (.omitOne x)=0) x
      rw [st,ite_eq_right (by decide : (0:Nat)≠1)] at z
      have u := r z
      change (1*vol w b.2+_)%2=_
      by_cases a : v=x
      · subst x
        have j := h e
        unfold mark at j
        simp [Side.hit]
        omega
      · simp [Side.hit,a,total_cons]
        omega

theorem pure_zero {b : Box d} (p : AllPair b) (h : 0<Fulmar.stars w) :
    mark w b=0 := by
  have u := volume_pair p w
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show 1≤Fulmar.stars w from h)
  rw [e,Nat.pow_add,Nat.pow_one] at u
  unfold mark
  omega

theorem quiet_star (h : Clean B) (j : 0<Fulmar.stars w) : ∃ v, Quiet B w v := by
  obtain ⟨i,r⟩ := h.1
  obtain ⟨v,e⟩ : ∃ v, v≠i := (by decide : ∀ i : Fin 3, ∃ v, v≠i) i
  exact ⟨v,fun b hb a => pure_zero (r b hb v a e) j⟩

end Ternary.Bulbul
