import Ternary.OuzelPack

/-! One more query isolates a matched pair from every other old support. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

open Wagtail (line line_total)
open Finch (point)

def StarOrZero (L : List (Box d)) :=
  ∀ x, Xi L x=0 ∨ ∃ o, Hub L x o

theorem lone (H : StarOrZero L) (D : Distinct i j k)
    (x : Xij L i k=0) (y : Xij L j k=0) (v w u : Z) :
    cells L (line k) i j k v w u%2=0 := by
  rcases H k with z|⟨o,Q⟩
  · have := cells_total L (line k) i j k v w u
    rw [line_total,z] at this; omega
  have p : cells L (line k) i j k v w u=
      stem L k u*(if v=o i then 1 else 0)*(if w=o j then 1 else 0) := by
    unfold stem
    rw [Nat.mul_assoc,Nat.mul_comm (total L _),←total_scale]
    apply same; intro b hb
    change line k b*touch b i v*touch b j w*touch b k u=_
    by_cases e : pairs b=1
    · rw [Q.fixed hb e D.2.1 x v,Q.fixed hb e D.2.2 y w]
      simp only [line,e,Q.main hb e,ite_true,Nat.one_mul]
    simp [line,e]
  rw [p]; have := Q.stem_even u
  split <;> split <;> simp [*]

set_option maxHeartbeats 2300000 in
theorem plane_split (D : Distinct i j k) (b : Box d) :
    planar i j k b=point b+line i b+pack i j b+line k b+
       pair i k b+pair j k b+cube i j k b := by
  have := wide3 b D.1 D.2.1 D.2.2
  unfold planar width point pack line pair cube
  rcases wide_bit b i with p|p <;> rcases wide_bit b j with q|q <;>
    rcases wide_bit b k with r|r <;> simp only [p,q,r] at * <;> grind

theorem exterior_even (h : Double L) (a : Twins L) (H : StarOrZero L)
    (D : Distinct i j k) (z : Xi L i=0)
    (x : Xij L i k=0) (y : Xij L j k=0) (q : count L i j k=0) (v w u : Z) :
    cells L (pack i j) i j k v w u%2=0 := by
  have f : cells L (planar i j k) i j k v w u =
      cells L point i j k v w u+cells L (pack i j) i j k v w u+cells L (line k) i j k v w u := by
    rw [←cell_add,←cell_add]
    unfold cells face tap; apply same
    intro b hb
    rw [plane_split D,line_empty z hb,pair_empty D.2.1 x hb,pair_empty D.2.2 y hb,
      empty_cube q hb]; simp
  have p := plane_even h D v w u
  rw [f] at p
  have m : cells L point i j k v w u%2=0 := by
    unfold cells face tap; simp only [Nat.mul_assoc]; exact a _
  have := lone H D x y v w u; omega

theorem pack_clean (h : Double L) (a : Twins L) (H : StarOrZero L)
    (ij : i≠j) (z : Xi L i=0) (p : ∀ v, Y L i j v≤3)
    (c : ∀ k, i≠k → j≠k → Xij L i k=0 ∧ Xij L j k=0 ∧ count L i j k=0) :
    Clean L (pack i j) := by
  refine Dimer.clean ?_ ij (fun _ _ => pack_inside ij)
  refine ⟨?_,pack_even h a ij z,?_⟩
  · intro v w
    have b := face_sub L (pack i j) i j v w
    rw [pack_Y L ij] at b
    have := p v
    have := pack_even h a ij z v w; omega
  intro k ik jk v w u
  obtain ⟨x,y,q⟩ := c k ik jk
  exact exterior_even h a H ⟨ij,ik,jk⟩ z x y q v w u

end Ternary.Ouzel
