import Ternary.PipitShare

/-! A child completion is visible on every point of the opposite marked occurrence. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

theorem attached (e : Split I L J K A B x y) (d : I.Nodup) (h : Fits I L M)
    (ht : hitOn K x t = 1) : Fits J (y::A) (select K t M) := by
  have vb := e.flip.valid d h.valid t
  change hitOn K x t + freq K B t = 0 ∨ hitOn K x t + freq K B t = 2 at vb
  have b : freq K B t = 1 := by omega
  intro s
  have r := h (mixin J s t)
  have u : Agree J (mixin J s t) s := fun i hi => ite_eq_left hi
  have v : Agree K (mixin J s t) t :=
    fun i hi => ite_eq_right (fun g => (e.nodup d).2.2 i g hi)
  have p := (projections e.axes d L M s t).2
  have eq : freq I L (mixin J s t) =
      freq I A (mixin J s t) + freq I B (mixin J s t) := by
    unfold freq;rw [total_perm e.words];simp [total]
  rw [p,eq,fixed_sum e.axes u v e.left,fixed_sum e.flip.axes v u e.right,ht,b,
    Nat.one_mul,Nat.mul_one] at r
  change hitOn J y s + freq J A s + _ = _
  omega

def Paid (I : Ax) (L : Fam) (q : Nat) :=
  ∀ M, Fits I L M → q*2^I.length ≤ 2*bank I M

theorem Paid.glue {q r : Nat} (e : Split I L J K A B x y) (d : I.Nodup)
    (l : Paid J (y::A) q) (u : Paid K (x::B) r) : Paid I L (q+r) := by
  intro M h
  have a := subbank h d e.axes (q:=q) x (fun _ ht => l _ (attached e d h ht))
  have b := subbank h d e.flip.axes (q:=r) y (fun _ ht => u _ (attached e.flip d h ht))
  have w : 0 < L.length := List.length_pos_of_mem
    (e.words.mem_iff.mpr (List.mem_append.mpr (.inl e.hx)))
  have v := independent h d w e.axes
  rw [Nat.add_mul];omega

theorem Paid.idle {q : Nat} {v : Z} (d : I.Nodup) (m : 0 < L.length)
    (hi : i ∈ I) (e : Constant L i v) (l : Paid (I.erase i) L q) : Paid I L q := by
  intro M h
  have a : I.Perm (I.erase i ++ [i]) :=
    (bring hi).trans (show ([i] ++ I.erase i).Perm (I.erase i ++ [i]) from List.perm_append_comm)
  have g (t : W) (ht : hitOn [i] (fun _ => v) t = 1) :
      q*2^(I.erase i).length ≤ 2*bank (I.erase i) (select [i] t M) := by
    have eq : active [i] t L = L := by
      apply List.filter_eq_self.mpr
      intro w hw
      simp only [hitOn] at ht
      simp [hitOn,e _ hw,ht]
    have z := h.restrict d a t
    rw [eq] at z;exact l _ z
  have s := subbank h d a (fun _ => v) g
  have z := independent h d m a
  omega

end Ternary.Pipit
