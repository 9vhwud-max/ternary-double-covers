import Ternary.FreeList
import Ternary.FreeAxis

/-! Count simultaneous completions across all ranks. Every bill uses
only distinct actual partners of the first occurrence at a window. -/
namespace Ternary.Active.Refine.Foot.Offset.Free
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
open Dual Carrier
variable {p : Pair d} {C : List (Pair d)}

noncomputable def share (L : List (Box d)) (x : Window d) (p : Pair d) (i : Fin d) :=
  if axis p.1 i ≠ axis p.2 i then bit L x i else 0

noncomputable def width (L : List (Box d)) (x : Window d) (p : Pair d) :=
  sumI (share L x p)

def Hot (L : List (Box d)) (x : Window d) :=
  3 * (count L x - 1) < deg L x

def Seen (L : List (Box d)) (p : Pair d) (x : Window d) :=
  First L p x ∧ Hot L x ∧ 4 ≤ width L x p

def Index (L : List (Box d)) (C : List (Pair d)) :=
  ∀ p x, Seen L p x → p ∈ C

noncomputable def billAt (L : List (Box d)) (x : Window d) (p : Pair d) :=
  if First L p x ∧ Hot L x then width L x p - 3 else 0

theorem widths (L : List (Box d)) (x : Window d) (p : Pair d) :
    width L x p ≤ deg L x ∧ width L x p ≤ dist p.1 p.2 := by
  constructor
  · apply sumI_mono; intro i; unfold share; split <;> omega
  apply sumI_mono; intro i
  by_cases e : axis p.1 i = axis p.2 i <;> simp [share,e,bit] <;> split <;> omega

theorem co_support (cov : Double L) (s : First L p x) (a : share L x p i ≠ 0) :
    axis p.1 i ≠ axis p.2 i ∧ Common L i x p.1 p.2 := by
  unfold share at a; split at a
  · rename_i t
    exact ⟨t,Free.complete cov a (first_mem s).1 (first_mem s).2⟩
  contradiction

theorem physical (cov : Double L) (m : b ∈ atPoint L x) : deg L x ≤ pairs b := by
  rw [←sumI_pairs]
  apply sumI_mono; intro i
  by_cases h : bit L x i = 0
  · rw [h]; omega
  rw [(Free.complete cov h m m).1]
  unfold bit; split <;> omega

private theorem nonuniform (cov : Double L) (p : bit L x i ≠ 0)
    {T : List (Box d)} (e : atPoint L x = b :: T) :
    ∃ c ∈ T, axis b i ≠ axis c i := by
  have u : field L i x % 2 = 1 ∧ count L (put x i none) = 0 ∧ count L x ≠ 0 := by
    unfold bit at p; split at p <;> simp_all
  have g : Stream.Uses L (rank L i) i x := ⟨rfl,u.1,none,u.2.1⟩
  obtain ⟨v,a,t,s,f,k,n⟩ := Stream.split_marks cov g u.2.2
  have h := Foot.Offset.Carrier.marked.mpr ⟨a,f⟩
  have j := Foot.Offset.Carrier.marked.mpr ⟨s,k⟩
  rw [e,List.mem_cons] at h j
  apply Classical.byContradiction; intro no
  have m (t) (u : t = b ∨ t ∈ T) : axis b i = axis t i := by
    rcases u with rfl|a
    · rfl
    exact Classical.byContradiction fun v => no ⟨t,a,v⟩
  exact n ((m v h).symm.trans (m t j))

theorem hub (cov : Double L) (h : Index L C) (z : count L x ≠ 0) :
    deg L x ≤ 3 * (count L x - 1) + total C (billAt L x) := by
  by_cases hot : Hot L x
  case neg => unfold Hot at hot; omega
  obtain ⟨b,T,e⟩ : ∃ b T, atPoint L x = b :: T := by
    rw [←point_size] at z
    cases q : atPoint L x with
    | nil => rw [q] at z; contradiction
    | cons b T => exact ⟨b,T,rfl⟩
  obtain ⟨D,n,l,g⟩ := once (fun _ => True) T
  have q (i) : bit L x i ≤ total D (fun c => share L x (b,c) i) := by
    by_cases a : bit L x i = 0
    · rw [a]; omega
    obtain ⟨c,m,f⟩ := nonuniform cov a e
    obtain ⟨u,v,t⟩ := List.append_of_mem ((g c).mpr ⟨m,trivial⟩)
    rw [t]
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      show share L x (b,c) i = bit L x i by simp [share,f]]
    omega
  have a := sumI_mono q
  rw [sumI_swap D (fun i c => share L x (b,c) i)] at a
  have j : deg L x ≤ total D (fun c => width L x (b,c)) := a
  let f c := width L x (b,c) - 3
  have t : total D (fun c => width L x (b,c)) ≤ total D (fun c => 3 + f c) :=
    total_le _ _ _ (by intro c _; unfold f; omega)
  rw [total_plus,total_const] at t
  have m : total D f ≤ total C (billAt L x) := by
    apply checkout n f _ (fun c => (b,c)) (by simp)
    intro c r s
    have y : First L (b,c) x := ⟨T,e,((g c).mp r).1⟩
    exact ⟨h (b,c) x ⟨y,hot,by unfold f at s; omega⟩,by simp [billAt,y,hot,f]⟩
  rw [←point_size,e,List.length_cons]
  omega

end Ternary.Active.Refine.Foot.Offset.Free
