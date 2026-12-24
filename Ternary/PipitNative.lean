import Ternary.PipitJoin
import Ternary.DawnMix

/-! Compute costs in the original mixed-cover model. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Elm CometCore DawnMix

variable {d q : Nat} {G C : List (Box d)}

def restrictBox : (d : Nat) → Crate → Box d
  | 0, _ => ()
  | d+1, b => (b d, restrictBox d b)

def unpack : {d : Nat} → Box d → Crate
  | 0, _ => fun _ => .one 0
  | d+1, a => fun i => if i = d then a.1 else unpack a.2 i

theorem roundtrip (a : Box d) : restrictBox d (unpack a) = a := by
  have once {d : Nat} (a : Box d) (b : Crate) (e : ∀ i < d, b i = unpack a i) :
      restrictBox d b = a := by
    induction d with
    | zero => cases a;rfl
    | succ d ih =>
      obtain ⟨s,z⟩ := a
      have v : b d = s := by
        rw [e d (by omega)]
        exact ite_eq_left (rfl : d=d)
      have a (i) (hi : i < d) : b i = unpack z i := by
        rw [e _ (by omega)]
        exact ite_eq_right (by omega : i ≠ d)
      rw [restrictBox,v,ih z a]
  exact once _ _ fun _ _ => rfl

theorem native_hit (d : Nat) (b : Crate) (t : W) :
    hit (restrictBox d b) (proj d t) = lit (axes d) b t := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg (fun n => (b d).hit (t d) * n) ih

theorem native_mask (d : Nat) (M : Cargo) (t : W) :
    tally (M.map (restrictBox d)) (proj d t) = visits (axes d) M t := by
  unfold tally visits total
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun b _ => native_hit d b t)

theorem imported (p : Pure G) (h : Mixed G C) :
    Fits (axes d) (G.map omitted) (C.map unpack) := by
  intro w
  rw [←eval_list p,←native_mask,List.map_map]
  have x : (restrictBox d) ∘ (@unpack d) = id := funext roundtrip
  rw [x,List.map_id];exact h _

theorem exported (p : Pure G) {M : Cargo} (h : Fits (axes d) (G.map omitted) M) :
    Mixed G (M.map (restrictBox d)) := by
  intro t
  obtain ⟨x,rfl⟩ := Tilia.realize t
  rw [native_mask,eval_list p];exact h x

theorem necessary (p : Pure G) (s : Tree (axes d) (G.map omitted) q) (h : Mixed G C) :
    2^d+1+q ≤ G.length+C.length := by
  have a := lower s (axes_nodup d) (imported p h)
  simpa only [axes_len,List.length_map] using a

theorem sufficient (p : Pure G) (s : Tree (axes d) (G.map omitted) q) :
    ∃ C, Mixed G C ∧ G.length+C.length = 2^d+1+q := by
  obtain ⟨M,h,m⟩ := realize_tree s (axes_nodup d)
  rw [List.length_map,axes_len] at m
  exact ⟨_,exported p h,by rw [List.length_map];exact m⟩

end Ternary.Pipit
