import Ternary.AukTile

/-! Every clean light section of a cover has a common witness list. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


variable {i j k : Fin d}

def triple (i j : Fin d) (x y z : Ink) : Row :=
  fun n => if n=i.val then x else if n=j.val then y else z

theorem word_count (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hp : Common L [i,j,k] c) (x y z : Ink) :
    countAt L (tile c i j k x y z) =
    pairs3 (rows [i,j,k] c L) (fun w => w i.val) (fun w => w j.val) (fun w => w k.val) x y z := by
  have ji : j.val≠i.val := fun e => ij (Fin.ext e.symm)
  have ki : k.val≠i.val := fun e => ik (Fin.ext e.symm)
  have kj : k.val≠j.val := fun e => jk (Fin.ext e.symm)
  have ht : stamp [i,j,k] c (triple i j x y z) = tile c i j k x y z := by
    simp [stamp,tile,triple,ji,ki,kj]
  rw [←ht,←frequency hp]
  unfold FiberPair.freq pairs3
  apply congrArg
  funext w
  by_cases a : w i.val=x <;> by_cases b : w j.val=y <;> by_cases q : w k.val=z <;>
    simp [names,FiberPair.hitOn,triple,ji,ki,kj,allow,a,b,q]

theorem bundle (h : Double L) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hc : Firm L [i,j,k] c) : Book (half L c i j k) := by
  have hs : [i,j,k] ⊆ core L [i,j,k] c :=
    fun l hl => (core_iff ..).mpr ⟨hl,hc.1 l hl⟩
  have hp : Common L [i,j,k] c := from_panel
    (fun v hv b hb l hl => all_pair L [i,j,k] c v hv b hb l (hs hl))
    (List.Subset.refl _) (same [i,j,k] c)
  apply to_book (l:=rows [i,j,k] c L) (u:=fun w => w i.val)
    (v:=fun w => w j.val) (w:=fun w => w k.val)
  · intro a b t
    have he := hc.2 _ (inside c i j k a b t)
    rw [actual h] at he
    omega
  intro a b t
  rw [←actual h,word_count ij ik jk hp]

end Ternary.Auk
