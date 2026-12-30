import Ternary.RubythroatFilter

/-! Buying one colour with a guaranteed net gain. -/
namespace Ternary.Rubythroat
open Cycle Lift
set_option maxHeartbeats 6450000
set_option maxRecDepth 6456

open Maskedowl Harlequin Queenbird Stripehead Wrenlet
variable {α : Type} {d h : Nat}

theorem part_mem {L : List α} {c : α → Nat} {i : Nat} {x : α}
    (e : x ∈ part L c i) : x ∈ L ∧ c x = i := by
  simpa [part] using e

theorem grant {P : Pack d} (v : Valid P) (w : safe P (h+1))
    (a : (2^(h+1))*2^d ≤ 2*total P P.keys) (p t : Nat) :
    ∃ r b, Built d r b ∧
      p*2^(h+1)*2^(h+1)*b + 2*t*2^d ≤ 2*(p+t)*2^(h+1)*r := by
  let K := 2^(h+1)
  let J := 2^h
  have pos : 0 < K := Nat.pow_pos (by decide)
  have pos' : 0 < J := Nat.pow_pos (by decide)
  let f := fun x => P.fst x % K
  let g := fun x => P.snd x % J
  have first : p*K*K*P.keys.length + K*(J*(2*t*2^d)) ≤
      2*(p+t)*K*mass P.keys (gain P) := by
    rw [v.size]
    have u := Nat.mul_le_mul_left ((p+t)*K) a
    change p*K*K*2^d + K*(J*(2*t*2^d)) ≤ 2*(p+t)*K*total P P.keys
    change (p+t)*K*(K*2^d) ≤ (p+t)*K*(2*total P P.keys) at u
    have e : K = J*2 := Nat.pow_succ _ _
    calc
      _ = (p+t)*K*(K*2^d) := by rw [e]; grind
      _ ≤ (p+t)*K*(2*total P P.keys) := u
      _ = _ := by grind
  obtain ⟨i,_,m⟩ := choose_class P.keys f (gain P) K (2*(p+t)*K) (p*K*K) (J*(2*t*2^d))
    pos (fun _ _ => Nat.mod_lt _ pos) first
  obtain ⟨j,_,o⟩ := choose_class (part P.keys f i) g (gain P) J (2*(p+t)*K) (p*K*K) (2*t*2^d)
    pos' (fun _ _ => Nat.mod_lt _ pos') m
  let C := part (part P.keys f i) g j
  have n : P.keys.Nodup := separate P.box P.keys (fun x => Nat.le_of_eq (v.tiles x))
  have x : C.Nodup := (n.filter _).filter _
  have y : monochrome P (h+1) C := by
    intro p hp q hq
    obtain ⟨up,zp⟩ := part_mem hp
    obtain ⟨uq,zq⟩ := part_mem hq
    exact ⟨by_residue ((part_mem up).2.trans (part_mem uq).2.symm),
           by_residue (zp.trans zq.symm)⟩
  exact ⟨total P C,C.length,pack v w x y (fun _ e => (part_mem (part_mem e).1).1),o⟩

end Ternary.Rubythroat
