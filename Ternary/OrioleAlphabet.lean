import Ternary.OrioleOrder

/-! The normalized ternary alphabet, reordering words and points on arbitrary lists of axes. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}

abbrev Alphabet := Nat → Z → Z

def GoodColours (I : Ax) (c : Alphabet) :=
  ∀ i ∈ I, (∀ x y, c i x = c i y → x = y) ∧ ∀ v, ∃ w, c i w = v

def label (u v : W) : Alphabet :=
  fun i x => if x = u i then 0 else if x = v i then 1 else 2

theorem nice : ∀ a b : Z, a ≠ b →
    let r : Z → Z := fun x => if x=a then 0 else if x=b then 1 else 2
    (∀ x y, r x = r y → x = y) ∧ ∀ v, ∃ w, r w = v := by decide +kernel

variable {s t : Nat → W} {u v : W} {c : Alphabet}

theorem Frame.colours (p : Frame I L a z u v s t) : GoodColours I (label u v) :=
  fun i hi => nice _ _ (p.tri i hi).2.2

def write (c : Alphabet) : (I : Ax) → W → Box I.length
  | [], _ => ()
  | i::J, w => (.omitOne (c i (w i)),write c J w)

def read (c : Alphabet) : (I : Ax) → W → Point I.length
  | [], _ => ()
  | i::J, w => (c i (w i),read c J w)

theorem write_hit (e : GoodColours I c) (b w : W) :
    hit (write c I b) (read c I w) = hitOn I b w := by
  induction I with
  | nil => rfl
  | cons i J ih =>
    have u := ih (fun k hk => e _ (List.mem_cons_of_mem i hk))
    have eq : c i (w i) = c i (b i) ↔ b i = w i :=
      ⟨fun v => ((e i List.mem_cons_self).1 _ _ v).symm,fun v => congrArg _ v.symm⟩
    simp [write,read,hit,Side.hit,eq,hitOn,u];split <;> simp

theorem write_freq (e : GoodColours I c) (L : Fam) (w : W) :
    tally (L.map (write c I)) (read c I w) = freq I L w := by
  simp [tally,freq,total,List.map_map,Function.comp_def,write_hit e]

theorem good_perm (e : GoodColours I c) (p : I.Perm J) : GoodColours J c :=
  fun _ hj => e _ (p.mem_iff.mpr hj)

end Ternary.Oriole
